import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.InfinityCat.PresheafElements

/-!
# Lifts to discrete right fibrations

A map to the base of a discrete right fibration lifts as soon as its vertices lift in such a way
that there are edges between their lifts.  So a natural system of elements of a presheaf at the
vertices of a simplicial set over the nerve of a category is a map to the elements.

## Main results

* `SatakeTheory.exists_lift_of_vertices`: lifts to discrete right fibrations.
* `SatakeTheory.exists_toElements`: maps to the elements of a presheaf.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace SatakeTheory

/-- **Lifts to a discrete right fibration** are given by lifts of the vertices that are joined by
edges over the images of the edges. -/
theorem exists_lift_of_vertices {N S K : SSet.{u}} {p : N ⟶ S} (hp : IsDiscreteRightFibration p)
    (t : K ⟶ S) (σ : K _⦋0⦌ → N _⦋0⦌) (hσ : ∀ x, p.app _ (σ x) = t.app _ x)
    (he : ∀ {x y : K _⦋0⦌} (a : Edge x y), ∃ b : Edge (σ x) (σ y),
      p.app _ b.edge = t.app _ a.edge) :
    ∃ s : K ⟶ N, s ≫ p = t ∧ ∀ x, s.app _ x = σ x := by
  choose f hf _ using fun (n : ℕ) (x : K _⦋n⦌) =>
    hp n (t.app _ x) (σ (vertexOf x (Fin.last n))) (by rw [hσ, vertexOf_app])
  have hv : ∀ {n : ℕ} (x : K _⦋n⦌) (i : Fin (n + 1)), vertexOf (f n x) i = σ (vertexOf x i) := by
    intro n x i
    obtain ⟨b, hb⟩ := he (edgeOf x i (Fin.last n) (Fin.le_last i))
    have h : (edgeOf (f n x) i (Fin.last n) (Fin.le_last i)).edge = b.edge := by
      refine hp.eq_of_app_eq ?_ ?_
      · exact (NatTrans.naturality_apply p _ _).trans ((congrArg _ (hf n x).1).trans
          ((NatTrans.naturality_apply t _ x).symm.trans hb.symm))
      · rw [vertexOf_last_one, vertexOf_last_one, Edge.tgt_eq, Edge.tgt_eq]
        exact (hf n x).2
    exact (Edge.src_eq _).symm.trans ((congrArg (N.δ 1) h).trans b.src_eq)
  refine ⟨{ app := fun d => ↾fun x => f d.unop.len x, naturality := fun d d' θ =>
    ConcreteCategory.hom_ext _ _ fun x => hp.eq_of_app_eq ?_ ?_ }, NatTrans.ext (funext fun d =>
      ConcreteCategory.hom_ext _ _ fun x => (hf _ x).1), fun x => ?_⟩
  · exact (hf _ _).1.trans ((NatTrans.naturality_apply t θ x).trans
      ((congrArg (S.map θ) (hf _ x).1.symm).trans (NatTrans.naturality_apply p θ _).symm))
  · refine (hv _ _).trans (Eq.trans ?_ (vertexOf_map θ _ _).symm)
    exact (congrArg σ (vertexOf_map θ x _)).trans (hv x _).symm
  · exact (vertexOf_zero_self _).symm.trans ((hv x 0).trans (congrArg σ (vertexOf_zero_self x)))

/-- **Maps to the elements of a presheaf** are natural systems of elements at the vertices. -/
theorem exists_toElements {D : Type (max u v)} [Category.{v} D] {P : Dᵒᵖ ⥤ Type (max u v)}
    {K : SSet.{max u v}} (t : K ⟶ nerve D) (σ : ∀ x : K _⦋0⦌, P.obj (op (nerveEquiv (t.app _ x))))
    (hσ : ∀ {x y : K _⦋0⦌} (a : Edge x y), P.map (nerve.homEquiv (a.map t)).op (σ y) = σ x) :
    ∃ s : K ⟶ nerve (PresheafElements P), s ≫ nerveMap (PresheafElements.proj P) = t ∧
      ∀ x : K _⦋0⦌, s.app _ x = nerveEquiv.symm (PresheafElements.mk _ (σ x)) := by
  refine exists_lift_of_vertices (isDiscreteRightFibration_nerveMap_proj.{v, u} P) t
    (fun x => nerveEquiv.symm (PresheafElements.mk _ (σ x))) (fun x => ?_) fun {x y} a => ?_
  · exact nerveEquiv.symm_apply_apply _
  · let f : PresheafElements.mk _ (σ x) ⟶ PresheafElements.mk _ (σ y) :=
      ⟨nerve.homEquiv (a.map t), hσ a⟩
    refine ⟨nerve.edgeMk f, Eq.trans (b := ComposableArrows.mk₁ f.1) ?_
      ((nerve.mk₁_homEquiv_apply (a.map t)).trans (ComposableArrows.mk₁_hom _))⟩
    exact ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

end SatakeTheory
