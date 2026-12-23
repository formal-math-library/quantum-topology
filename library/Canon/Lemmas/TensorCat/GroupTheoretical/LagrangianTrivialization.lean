/-
A Tannakian subcategory of the centre acts trivially on the modules of a connected summand of
its algebra of functions.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.FunctionAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.TrivializedRightModule
import Canon.Lemmas.TensorCat.Functor
import Canon.TensorCat.Lagrangian

/-!
# A Tannakian subcategory acts trivially on some module category

Let a class `E` of objects of the centre of a fusion category be braided equivalent to the
representations of a finite group `K`. The functions on `K` give a commutative separable algebra
of the centre with which every object of `E` tensors to copies of itself; a connected summand `B`
of it in the fusion category has right modules on which every object of `E` acts as a sum of
copies of the identity.

* `TensorCat.GroupTheoretical.decomposition_map`: decompositions pass along algebra maps.
* `TensorCat.GroupTheoretical.Trivialized.nonempty_of_iso`: trivializations pass along
  isomorphisms.
* `TensorCat.GroupTheoretical.exists_trivializing_algebra`: the algebra `B`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonObj

universe w v u v₂ u₂

namespace TensorCat.GroupTheoretical

open scoped Obj

section Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] {X A B : C}
  [MonObj A] [MonObj B]

/-- Decompositions of free modules pass along algebra maps. -/
theorem decomposition_map (φ : A ⟶ B) (hη : η[A] ≫ φ = η[B])
    (hμ : μ[A] ≫ φ = (φ ⊗ₘ φ) ≫ μ[B]) {n : ℕ} (p : Fin n → (X ⟶ A))
    (q : Fin n → (𝟙_ C ⟶ X ⊗ A))
    (h : ∑ i, p i ≫ (λ_ A).inv ≫ q i ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (ρ_ X).inv ≫ X ◁ η[A]) :
    ∑ i, p i ≫ φ ≫ (λ_ B).inv ≫ (q i ≫ X ◁ φ) ▷ B ≫ (α_ X B B).hom ≫ X ◁ μ[B] =
      (ρ_ X).inv ≫ X ◁ η[B] := by
  have h' := congrArg (fun f => f ≫ X ◁ φ) h
  simp only [Preadditive.sum_comp, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hη]
    at h'
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h'
  rw [hμ, MonoidalCategory.whiskerLeft_comp, tensorHom_def', MonoidalCategory.whiskerLeft_comp]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← associator_naturality_middle_assoc, leftUnitor_inv_naturality_assoc]

end Map

section Transfer

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]
  [∀ c : C, PreservesFiniteColimits (actionLeft M c)]

/-- Trivializations pass along isomorphisms of central objects. -/
theorem Trivialized.nonempty_of_iso {X Y : Center C} (e : X ≅ Y) (T : Trivialized k M Y) :
    Nonempty (Trivialized k M X) := by
  refine ⟨⟨T.n, fun i => centerMap k M e.hom ≫ T.t i, fun i => T.s i ≫ centerMap k M e.inv, ?_⟩⟩
  have h : ∀ i, (centerMap k M e.hom ≫ T.t i) ≫ T.s i ≫ centerMap k M e.inv =
      centerMap k M e.hom ≫ (T.t i ≫ T.s i) ≫ centerMap k M e.inv := fun i => by
    simp only [Category.assoc]
  simp only [h]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, T.total, Category.id_comp]
  apply ModuleEnd.hom_ext
  intro m
  change e.hom.f ⊵ₗ m ≫ e.inv.f ⊵ₗ m = 𝟙 _
  rw [← comp_actionHomLeft, ← Center.comp_f, e.hom_inv_id, Center.id_f, id_actionHomLeft]

end Transfer

section Tannakian

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

attribute [local instance] RightModuleDual.actionLinear

open scoped CategoryTheory.RightMod

/-- The images of the representations of a finite group act trivially on the right modules of
some connected separable algebra. -/
theorem exists_trivializing_algebra {K : Type w} [Group K] [Finite K]
    (F : FDRep k K ⥤ Center C) [F.Braided] [(F ⋙ Center.forget C).Additive]
    (hF : (F ⋙ Center.forget C).Faithful) :
    ∃ (B : C) (_ : MonObj B), IsSeparableAlgebra B ∧ Module.finrank k (𝟙_ C ⟶ B) = 1 ∧
      ∀ [∀ c : C, PreservesFiniteColimits (actionLeft (CategoryTheory.RightMod C B) c)]
        (V : FDRep k K), Nonempty (Trivialized k (CategoryTheory.RightMod C B) (F.obj V)) := by
  let G := F ⋙ Center.forget C
  have : IsCommMonObj (funRep k K) := ⟨funRep_comm k K⟩
  have hsep : IsSeparableAlgebra (G.obj (funRep k K)) :=
    isSeparableAlgebra_obj G (funRep k K) (exists_funRep_section k K)
  have hη : η[G.obj (funRep k K)] ≠ 0 := by
    intro h0
    have h1 : 𝟙 (G.obj (funRep k K)) = 0 := by
      rw [← (ρ_ (G.obj (funRep k K))).inv_hom_id, ← MonObj.mul_one, h0,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
    have h2 : 𝟙 (funRep k K) = 0 := G.map_injective (by rw [G.map_id, h1, G.map_zero])
    have h3 : (1 : K → k) = 0 := congrArg (fun f : funRep k K ⟶ funRep k K => f.hom.hom.hom 1) h2
    exact one_ne_zero (congrFun h3 1)
  let _ : MonObj (F.obj (funRep k K)).1 := Functor.monObjObj (F := G) (funRep k K)
  obtain ⟨B, hB, φ, hBsep, hconn, hφη, hφμ, hφc⟩ := exists_connected_summand k
    (F.obj (funRep k K)) hsep (map_center_mul_comm F (funRep k K)) hη
  refine ⟨B, hB, hBsep, hconn, fun {_} V => ?_⟩
  obtain ⟨n, p, q, hpq⟩ := exists_funRep_decomposition k K V
  have h := decomposition_map (X := G.obj V) φ hφη hφμ _ _
    (sum_decomposition_obj G (funRep k K) p q hpq)
  refine RightModuleDual.nonempty_trivialized_of_central (F.obj V) φ hφc (fun i => F.map (p i))
    (fun i => Functor.LaxMonoidal.ε F ≫ F.map (q i) ≫ Functor.OplaxMonoidal.δ F V (funRep k K)) ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  have e : ((Functor.LaxMonoidal.ε F ≫ F.map (q i) ≫
        Functor.OplaxMonoidal.δ F V (funRep k K)).f : 𝟙_ C ⟶ (F.obj V).1 ⊗ (F.obj (funRep k K)).1) =
      Functor.LaxMonoidal.ε G ≫ G.map (q i) ≫ Functor.OplaxMonoidal.δ G V (funRep k K) := by
    change (Functor.LaxMonoidal.ε F).f ≫ (F.map (q i)).f ≫
        (Functor.OplaxMonoidal.δ F V (funRep k K)).f =
      (𝟙 _ ≫ (Functor.LaxMonoidal.ε F).f) ≫ (F.map (q i)).f ≫
        (Functor.OplaxMonoidal.δ F V (funRep k K)).f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  exact congrArg (fun z : 𝟙_ C ⟶ (F.obj V).1 ⊗ (F.obj (funRep k K)).1 =>
    (F.map (p i)).f ≫ φ ≫ (λ_ B).inv ≫ (z ≫ (F.obj V).1 ◁ φ) ▷ B ≫
      (α_ (F.obj V).1 B B).hom ≫ (F.obj V).1 ◁ μ[B]) e

end Tannakian

end TensorCat.GroupTheoretical
