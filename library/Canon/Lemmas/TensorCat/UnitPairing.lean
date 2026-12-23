import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleUnit
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The pairing of the morphisms out of the unit object given by a duality

Let `X` and `Y` be objects of a fusion category over `k` in duality, with evaluation
`ε : Y ⊗ X ⟶ 𝟙`. For `φ : 𝟙 ⟶ Y` and `ψ : 𝟙 ⟶ X` the composite `(φ ⊗ ψ) ≫ ε` is an
endomorphism of the unit object, that is a scalar. This pairing is perfect
(`TensorCat.exists_linearEquiv_dual_unit_hom`): a non-zero `φ` has a retraction `r : Y ⟶ 𝟙`,
because `Y` is a sum of simple objects and the unit object is simple, and `φ` is paired to `1`
with the mate `𝟙 ⟶ X` of `r`; likewise on the other side.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

section Retraction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- A non-zero morphism from a simple object to a direct sum of finitely many simple objects
has a retraction. -/
theorem IsSemisimpleObject.exists_comp_eq_id {S Y : C} [Simple S]
    (hY : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ i, Simple (T i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    {φ : S ⟶ Y} (hφ : φ ≠ 0) : ∃ r : Y ⟶ S, φ ≫ r = 𝟙 S := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hY
  have h : ∃ i, φ ≫ e.hom ≫ b.π i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hφ
    have h0 : φ ≫ e.hom = 0 := hb.isLimit.hom_ext fun ⟨j⟩ => by simpa using h j
    rw [← cancel_mono e.hom, h0, zero_comp]
  obtain ⟨i, hi⟩ := h
  have := hT i
  have := isIso_of_hom_simple hi
  exact ⟨e.hom ≫ b.π i ≫ inv (φ ≫ e.hom ≫ b.π i), by
    rw [← Category.assoc, ← Category.assoc, Category.assoc φ, IsIso.hom_inv_id]⟩

end Retraction

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For a duality of `X` with `Y`, with evaluation `ε : Y ⊗ X ⟶ 𝟙` and coevaluation
`η : 𝟙 ⟶ X ⊗ Y`, a morphism `r : Y ⟶ 𝟙` has the mate `η ≫ (X ◁ r) : 𝟙 ⟶ X`, and a morphism
`φ : 𝟙 ⟶ Y` is paired with it to `φ ≫ r`. -/
theorem tensorHom_mate_comp_evaluation {X Y : C} [ExactPairing X Y] (φ : 𝟙_ C ⟶ Y)
    (r : Y ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ (η_ X Y ≫ X ◁ r ≫ (ρ_ X).hom)) ≫ ε_ X Y = φ ≫ r := by
  have key : Y ◁ X ◁ r ≫ Y ◁ (ρ_ X).hom ≫ ε_ X Y =
      (α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ 𝟙_ C ◁ r ≫ (ρ_ (𝟙_ C)).hom := by
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    simp
  calc _ = (λ_ (𝟙_ C)).inv ≫ φ ▷ 𝟙_ C ≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ≫
        𝟙_ C ◁ r ≫ (ρ_ (𝟙_ C)).hom := by
        rw [tensorHom_def]
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, key]
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation]
        simp [← unitors_equal]

/-- For a duality of `X` with `Y`, with evaluation `ε : Y ⊗ X ⟶ 𝟙` and coevaluation
`η : 𝟙 ⟶ X ⊗ Y`, a morphism `r : X ⟶ 𝟙` has the mate `η ≫ (r ▷ Y) : 𝟙 ⟶ Y`, and it is paired
with a morphism `ψ : 𝟙 ⟶ X` to `ψ ≫ r`. -/
theorem mate_tensorHom_comp_evaluation {X Y : C} [ExactPairing X Y] (ψ : 𝟙_ C ⟶ X)
    (r : X ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ ((η_ X Y ≫ r ▷ Y ≫ (λ_ Y).hom) ⊗ₘ ψ) ≫ ε_ X Y = ψ ≫ r := by
  have key : (r ▷ Y) ▷ X ≫ (λ_ Y).hom ▷ X ≫ ε_ X Y =
      (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ r ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    simp
  calc _ = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ψ ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫
        r ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom := by
        rw [tensorHom_def']
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, key]
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        simp [← unitors_inv_equal]

end Mate

section Pairing

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- In a fusion category a duality of `X` with `Y`, with evaluation `ε : Y ⊗ X ⟶ 𝟙`, pairs
the morphisms `𝟙 ⟶ Y` perfectly with the morphisms `𝟙 ⟶ X`: there is a linear isomorphism of
the space of morphisms `𝟙 ⟶ Y` with the dual of the space of morphisms `𝟙 ⟶ X` whose value on
`φ` and `ψ` is the scalar of the endomorphism `(φ ⊗ ψ) ≫ ε` of the unit object. -/
theorem exists_linearEquiv_dual_unit_hom [IsFusion k C] (X Y : C) [ExactPairing X Y] :
    ∃ e : (𝟙_ C ⟶ Y) ≃ₗ[k] Module.Dual k (𝟙_ C ⟶ X), ∀ (φ : 𝟙_ C ⟶ Y) (ψ : 𝟙_ C ⟶ X),
      (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ ε_ X Y = e φ ψ • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := IsLocallyFinite.hasKernels k C
  have := IsFusion.simple_unit k C
  let s : End (𝟙_ C) ≃ₗ[k] k :=
    (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
      (IsTensor.unit_end (k := k) (C := C))).symm
  have hs : ∀ f : End (𝟙_ C), f = s f • 𝟙 (𝟙_ C) := fun f => by
    have h : Algebra.linearMap k (End (𝟙_ C)) (s f) = f :=
      (LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C)))
        (IsTensor.unit_end (k := k) (C := C))).apply_symm_apply f
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] at h
    exact h.symm
  have h1 : s (𝟙 (𝟙_ C)) = 1 := by
    have h := hs (𝟙 (𝟙_ C))
    by_contra hne
    have h0 : (s (𝟙 (𝟙_ C)) - 1) • 𝟙 (𝟙_ C) = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    rcases smul_eq_zero.mp h0 with h2 | h2
    · exact hne (sub_eq_zero.mp h2)
    · exact id_nonzero (𝟙_ C) h2
  let B : (𝟙_ C ⟶ Y) →ₗ[k] (𝟙_ C ⟶ X) →ₗ[k] k :=
    LinearMap.mk₂ k (fun φ ψ => s ((λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ ε_ X Y))
      (fun φ φ' ψ => by
        rw [MonoidalPreadditive.add_tensor, Preadditive.add_comp, Preadditive.comp_add]
        exact map_add s _ _)
      (fun a φ ψ => by
        rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.smul_comp, Linear.comp_smul]
        exact map_smul s a _)
      (fun φ ψ ψ' => by
        rw [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add]
        exact map_add s _ _)
      (fun a φ ψ => by
        rw [tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
          Linear.smul_comp, Linear.comp_smul]
        exact map_smul s a _)
  have hB : ∀ φ ψ, B φ ψ = s ((λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ ε_ X Y) := fun φ ψ => rfl
  have hl : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun φ hφ => ?_
    by_contra hne
    obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k Y) hne
    have h := hB φ (η_ X Y ≫ X ◁ r ≫ (ρ_ X).hom)
    rw [hφ, tensorHom_mate_comp_evaluation, hr, h1] at h
    exact zero_ne_one h
  have hr : Function.Injective B.flip := by
    refine (injective_iff_map_eq_zero B.flip).2 fun ψ hψ => ?_
    by_contra hne
    obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k X) hne
    have h := hB (η_ X Y ≫ r ▷ Y ≫ (λ_ Y).hom) ψ
    rw [← LinearMap.flip_apply, hψ, mate_tensorHom_comp_evaluation, hr, h1] at h
    exact zero_ne_one h
  have hp := LinearMap.IsPerfPair.of_injective hl hr
  exact ⟨LinearEquiv.ofBijective B hp.bijective_left, fun φ ψ => hs _⟩

end Pairing

end TensorCat
