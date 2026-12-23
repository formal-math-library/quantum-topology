/-
The free module on a boson over its condensable algebra.
-/
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.LocalModule.BosonCentralize
import Canon.TensorCat.LocalModule.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The free module on a boson

Let `A` be a commutative algebra in a braided category, and let `j : b ⟶ A` be a morphism such that
the product of `j` with itself is an isomorphism `b ⊗ b ≅ 𝟙` followed by the unit of `A`.

* `Published3.Links.BosonModule.braiding_self_eq_id`: the braiding of `b` with itself is the
  identity.
* `Published3.Links.BosonModule.isIso_whiskerRight_mul`: the map `b ⊗ A ⟶ A` induced by `j` is an
  isomorphism.
* `Published3.Links.BosonModule.nonempty_iso_unit`: a local module that is free on a copy of `b` is
  isomorphic to `A`.
* `Published3.Links.BosonModule.centralize_of_isColimit`: when `A = 𝟙 ⊕ b`, an object that
  centralizes `b` centralizes `A`.
* `Published3.Links.BosonModule.exists_algebra`: a boson has such an algebra `A = 𝟙 ⊕ b`.
-/

universe w v u

namespace Published3.Links.BosonModule

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A b : C} [MonObj A] (j : b ⟶ A) (ε : b ⊗ b ≅ 𝟙_ C)

/-- The braiding of `b` with itself is the identity. -/
theorem braiding_self_eq_id [IsCommMonObj A] [Mono η[A]] (h : (j ⊗ₘ j) ≫ μ[A] = ε.hom ≫ η[A]) :
    (β_ b b).hom = 𝟙 (b ⊗ b) := by
  have h1 : ((β_ b b).hom ≫ ε.hom) ≫ η[A] = ε.hom ≫ η[A] := by
    rw [Category.assoc, ← h, ← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
  rw [← cancel_mono ε.hom, (cancel_mono η[A]).1 h1, Category.id_comp]

/-- The map `b ⊗ A ⟶ A` induced by `j` is an isomorphism. -/
theorem isIso_whiskerRight_mul (h : (j ⊗ₘ j) ≫ μ[A] = ε.hom ≫ η[A]) : IsIso (j ▷ A ≫ μ[A]) := by
  have h1 : b ◁ (j ▷ A ≫ μ[A]) ≫ j ▷ A ≫ μ[A] =
      ((α_ b b A).symm ≪≫ whiskerRightIso ε A ≪≫ λ_ A).hom := by
    have h2 : A ◁ μ[A] ≫ μ[A] = (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] := by
      rw [MonObj.mul_assoc, Iso.inv_hom_id_assoc]
    have h3 : (j ▷ b ≫ A ◁ j ≫ μ[A]) ▷ A ≫ μ[A] = ε.hom ▷ A ≫ (λ_ A).hom := by
      rw [← MonoidalCategory.tensorHom_def_assoc, h, comp_whiskerRight, Category.assoc, MonObj.one_mul]
    rw [whisker_exchange_assoc, whiskerLeft_comp, Category.assoc, h2]
    simp only [comp_whiskerRight, Category.assoc] at h3
    simp [← h3]
  have hepi : IsSplitEpi (j ▷ A ≫ μ[A]) := ⟨⟨⟨_, by rw [Category.assoc, h1]; exact Iso.inv_hom_id _⟩⟩⟩
  have hmono : Mono (j ▷ A ≫ μ[A]) := by
    refine ⟨fun f g hfg => eq_of_whiskerRight_eq ε ?_⟩
    have h2 : b ◁ f = b ◁ g := by
      have h3 := congrArg (fun t => b ◁ t ≫ j ▷ A ≫ μ[A]) hfg
      simp only [whiskerLeft_comp b _ (j ▷ A ≫ μ[A]), Category.assoc, h1] at h3
      exact (cancel_mono _).1 h3
    rw [← cancel_mono (β_ _ b).hom, BraidedCategory.braiding_naturality_left,
      BraidedCategory.braiding_naturality_left, h2]
  exact isIso_of_mono_of_isSplitEpi _

/-- A morphism from `b` to a local module induces a map `b ⊗ A ⟶ N` that commutes with the actions.
-/
theorem whiskerRight_act_whiskerRight_act (N : LocalMod A) (g : b ⟶ N.X) :
    (g ▷ A ≫ N.act) ▷ A ≫ N.act = (α_ b A A).hom ≫ b ◁ μ[A] ≫ g ▷ A ≫ N.act := by
  have h1 : N.act ▷ A ≫ N.act = (α_ N.X A A).hom ≫ N.X ◁ μ[A] ≫ N.act := by
    rw [N.act_mul, Iso.hom_inv_id_assoc]
  rw [comp_whiskerRight, Category.assoc, h1, associator_naturality_left_assoc, whisker_exchange_assoc]

variable [IsCommMonObj A]

/-- A local module that is free on a copy of `b` is isomorphic to `A`. -/
theorem nonempty_iso_unit (h : (j ⊗ₘ j) ≫ μ[A] = ε.hom ≫ η[A]) (N : LocalMod A) (g : b ⟶ N.X)
    (hg : IsIso (g ▷ A ≫ N.act)) : Nonempty (N ≅ LocalMod.unit A) := by
  have ht := isIso_whiskerRight_mul j ε h
  let t : b ⊗ A ≅ A := asIso (j ▷ A ≫ μ[A])
  refine ⟨LocalMod.isoMk (N := LocalMod.unit A) ((asIso (g ▷ A ≫ N.act)).symm ≪≫ t) ?_⟩
  have h1 := whiskerRight_act_whiskerRight_act N g
  have h2 := whiskerRight_act_whiskerRight_act (LocalMod.unit A) j
  have h3 : (g ▷ A ≫ N.act) ≫ inv (g ▷ A ≫ N.act) ≫ j ▷ A ≫ μ[A] = j ▷ A ≫ μ[A] :=
    IsIso.hom_inv_id_assoc _ _
  rw [← cancel_epi ((g ▷ A ≫ N.act) ▷ A)]
  change (g ▷ A ≫ N.act) ▷ A ≫ N.act ≫ inv (g ▷ A ≫ N.act) ≫ j ▷ A ≫ μ[A] =
    (g ▷ A ≫ N.act) ▷ A ≫ (inv (g ▷ A ≫ N.act) ≫ j ▷ A ≫ μ[A]) ▷ A ≫ μ[A]
  rw [reassoc_of% h1, ← comp_whiskerRight_assoc, h3]
  rw [Category.assoc] at h3
  rw [h3]
  exact h2.symm

section Sum

variable [Preadditive C] (hc : IsColimit (BinaryCofan.mk η[A] j))

omit [BraidedCategory C] [IsCommMonObj A] in
include hc in
/-- The unit of `A = 𝟙 ⊕ b` is a monomorphism. -/
theorem mono_one : Mono η[A] :=
  (inferInstance : Mono (BinaryBicone.ofColimitCocone hc).inl)

omit [IsCommMonObj A] in
include hc in
/-- An object that centralizes `b` centralizes `A = 𝟙 ⊕ b`. -/
theorem centralize_of_isColimit [MonoidalPreadditive C] {X : C} (hX : Centralize X b) :
    Centralize X A :=
  (Centralize.of_isBilimit (b := (BinaryBicone.ofColimitCocone hc).toBicone)
    (BinaryBicone.toBiconeIsBilimit _ |>.symm (binaryBiconeIsBilimitOfColimitCoconeOfIsColimit hc))
    fun i => by
      rcases i with _ | _
      · exact centralize_unit_left X
      · exact hX.symm : Centralize A X).symm

end Sum

section Existence

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [HasFiniteBiproducts C]

/-- A boson `b` of order two has a condensable algebra `𝟙 ⊕ b`, when `2` is invertible, the
endomorphisms of the unit object are scalars and the unit object does not map to `b`. -/
theorem exists_algebra (h2 : (2 : k) ≠ 0) (b : C) (ε : b ⊗ b ≅ 𝟙_ C) (hβ : (β_ b b).hom = 𝟙 (b ⊗ b))
    (hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 (𝟙_ C)) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (hb : ∀ f : 𝟙_ C ⟶ b, f = 0) :
    ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A) (j : b ⟶ A), IsCondensable k A ∧
      Nonempty (IsColimit (BinaryCofan.mk η[A] j)) ∧ (j ⊗ₘ j) ≫ μ[A] = ε.hom ≫ η[A] := by
  obtain ⟨A, _, _, hA, B, e, ⟨hB⟩, hη, hμ⟩ := exists_isCondensable_of_boson k h2 b ε hβ hU h1 hb
  refine ⟨A, inferInstance, inferInstance, B.inr ≫ e.inv, hA, ⟨?_⟩, hμ⟩
  exact IsColimit.ofIsoColimit hB.isColimit (BinaryCofan.ext e.symm
    (by exact (Iso.comp_inv_eq e).2 hη.symm) rfl)

end Existence

end Published3.Links.BosonModule
