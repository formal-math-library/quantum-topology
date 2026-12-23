import Canon.InfinityCat.NerveHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Finite diagrams in the nerve of a filtered category

A finite simplicial set over the nerve of a filtered category has a homotopy to a constant one:
one object receives a compatible map from all the values of the vertices.

## Main results

* `SSet.exists_homotopy_const_nerve_of_isFiltered`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet

variable {C : Type w} [Category.{w} C]

/-- The functor to the objects over `t` given by compatible maps from the values of `G`. -/
private def overLift {n : ℕ} {t : C} {O : Finset C} (m : ∀ {c : C}, c ∈ O → (c ⟶ t))
    (G : ComposableArrows C n) (hG : ∀ i, G.obj i ∈ O)
    (hw : ∀ {i j} (f : i ⟶ j), G.map f ≫ m (hG j) = m (hG i)) :
    ComposableArrows (Over t) n where
  obj i := Over.mk (m (hG i))
  map f := Over.homMk (G.map f) (hw f)
  map_id i := Over.OverMorphism.ext (G.map_id i)
  map_comp f g := Over.OverMorphism.ext (G.map_comp f g)

/-- **Finite diagrams in the nerve of a filtered category have cocones**. -/
theorem exists_homotopy_const_nerve_of_isFiltered [IsFiltered C] (S : SSet.{w}) [S.Finite]
    (s : S ⟶ nerve C) :
    ∃ (v : (nerve C) _⦋0⦌) (H : S ⊗ Δ[1] ⟶ nerve C), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v := by
  classical
  let := Fintype.ofFinite (S _⦋0⦌)
  let := Fintype.ofFinite (S _⦋1⦌)
  let O : Finset C := Finset.univ.image fun x : S _⦋0⦌ => nerveEquiv (s.app _ x)
  have hO : ∀ {n : SimplexCategoryᵒᵖ} (x : S.obj n) (i : Fin (n.unop.len + 1)),
      (s.app n x).obj i ∈ O := fun {n} x i => by
    refine Finset.mem_image.2 ⟨S.map (SimplexCategory.const ⦋0⦌ n.unop i).op x,
      Finset.mem_univ _, ?_⟩
    rw [NatTrans.naturality_apply]
    rfl
  let H : Finset (Σ' (X Y : C) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image fun e : S _⦋1⦌ =>
      ⟨(s.app (op ⦋1⦌) e).obj 0, (s.app (op ⦋1⦌) e).obj 1, hO e 0, hO e 1,
        (s.app (op ⦋1⦌) e).map' 0 1⟩
  obtain ⟨t, m, hm⟩ := IsFiltered.sup_exists O H
  have he : ∀ e : S _⦋1⦌, (s.app (op ⦋1⦌) e).map' 0 1 ≫ m (hO e 1) = m (hO e 0) := fun e =>
    hm (hO e 0) (hO e 1) (Finset.mem_image.2 ⟨e, Finset.mem_univ _, rfl⟩)
  have hw : ∀ {n : SimplexCategoryᵒᵖ} (x : S.obj n) {i j : Fin (n.unop.len + 1)} (f : i ⟶ j),
      (s.app n x).map f ≫ m (hO x j) = m (hO x i) := by
    intro n x i j f
    have key : ∀ G : ComposableArrows C 1,
        G = s.app (op ⦋1⦌) (S.map (SimplexCategory.mkOfLe i j f.le).op x) →
        ∀ (h₀ : G.obj 0 ∈ O) (h₁ : G.obj 1 ∈ O), G.map' 0 1 ≫ m h₁ = m h₀ := by
      rintro G rfl h₀ h₁
      exact he _
    have := key _ (NatTrans.naturality_apply s (SimplexCategory.mkOfLe i j f.le).op x).symm
      (hO x i) (hO x j)
    rw [Subsingleton.elim f (homOfLE f.le)]
    exact this
  have ext : ∀ {n : ℕ} (G G' : ComposableArrows C n) (hG : ∀ i, G.obj i ∈ O)
      (hG' : ∀ i, G'.obj i ∈ O) (h₁ : ∀ {i j} (f : i ⟶ j), G.map f ≫ m (hG j) = m (hG i))
      (h₂ : ∀ {i j} (f : i ⟶ j), G'.map f ≫ m (hG' j) = m (hG' i)), G = G' →
        overLift m G hG h₁ = overLift m G' hG' h₂ := by
    rintro n G _ hG hG' h₁ h₂ rfl
    rfl
  let s' : S ⟶ nerve (Over t) :=
    { app := fun n => ↾fun x => overLift m (s.app n x) (hO x) (hw x)
      naturality := fun n p φ => ConcreteCategory.hom_ext _ _ fun x =>
        ext _ _ (hO _) (fun i => hO x _) (hw _) (fun f => hw x _)
          (NatTrans.naturality_apply s φ x) }
  have hs' : s' ≫ nerveMap (Over.forget t) = s := rfl
  let α : Over.forget t ⟶ (Functor.const (Over t)).obj t :=
    { app := fun c => c.hom
      naturality := fun _ _ f => (Over.w f).trans (Category.comp_id _).symm }
  refine ⟨nerveEquiv.symm t, s' ▷ Δ[1] ≫ InfinityCat.nerveHomotopy α, ?_, ?_⟩
  · rw [ι₀_comp_assoc, InfinityCat.ι₀_nerveHomotopy, hs']
  · rw [ι₁_comp_assoc, InfinityCat.ι₁_nerveHomotopy, InfinityCat.nerveMap_const]
    exact comp_const _ _

end SSet

end
