/-
The degree of the field of flags, and its integral functions as a tensor product.
-/
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The degree of the field of flags

Lemmas only.  A finite group `W` acts on a field `L`, and its invariants are the fractions of a
domain `R`.

## Main results

* `StatementNotions.GenusOne.isGaloisGroup_fractionRing`: `W` is the Galois group of `L`.
* `StatementNotions.GenusOne.exists_isFractionRing_tensorProduct`: if `W` is the Galois group of a
  free extension `K` of `A`, and `R` and `K` generate `L`, then `L` is the field of fractions of
  `R ⊗[A] K`.
-/

open Module
open scoped TensorProduct

namespace StatementNotions.GenusOne

variable {A K W R L : Type*} [Group W] [CommRing R] [IsDomain R] [Field L] [Algebra R L]
  [FaithfulSMul R L] [MulSemiringAction W L]

/-- **The Galois group of the field of flags.** -/
theorem isGaloisGroup_fractionRing [FaithfulSMul W L] [Algebra (FractionRing R) L]
    [IsScalarTower R (FractionRing R) L]
    (hR : ∀ (w : W) (r : R), w • algebraMap R L r = algebraMap R L r)
    (hinv : ∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r) : IsGaloisGroup W (FractionRing R) L := by
  have h (r : R) : algebraMap (FractionRing R) L (algebraMap R _ r) = algebraMap R L r :=
    (IsScalarTower.algebraMap_apply ..).symm
  have hF (w : W) (x : FractionRing R) : w • algebraMap _ L x = algebraMap _ L x := by
    obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    rw [map_div₀, smul_div₀', h, h, hR, hR]
  refine ⟨inferInstance, ⟨fun w x u => ?_⟩, ⟨fun u hu => ?_⟩⟩
  · rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hF]
  · obtain ⟨r, s, hs, h'⟩ := hinv u hu
    refine ⟨algebraMap R _ r / algebraMap R _ s, ?_⟩
    have hs' : algebraMap R L s ≠ 0 :=
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).2 hs
    rw [map_div₀, h, h, ← h', mul_div_cancel_left₀ _ hs']

/-- **The field of flags** is the field of fractions of a tensor product. -/
theorem exists_isFractionRing_tensorProduct [Finite W] [CommRing A] [CommRing K] [IsDomain K]
    [Algebra A K] [FaithfulSMul A K] [MulSemiringAction W K] [IsGaloisGroup W A K] [Module.Free A K]
    [Module.Finite A K] [Algebra A R] [Algebra K L] [FaithfulSMul K L]
    (hA : ∀ a : A, algebraMap R L (algebraMap A R a) = algebraMap K L (algebraMap A K a))
    (hK : ∀ (w : W) (x : K), w • algebraMap K L x = algebraMap K L (w • x))
    (hR : ∀ (w : W) (r : R), w • algebraMap R L r = algebraMap R L r)
    (hinv : ∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r)
    (hL : ∀ u : L, ∃ s : R, s ≠ 0 ∧
      algebraMap R L s * u ∈ Algebra.adjoin R (Set.range (algebraMap K L))) :
    ∃ _ : Algebra (R ⊗[A] K) L, IsScalarTower R (R ⊗[A] K) L ∧
      (∀ x : K, algebraMap (R ⊗[A] K) L (1 ⊗ₜ x) = algebraMap K L x) ∧
      IsFractionRing (R ⊗[A] K) L := by
  let _ : Algebra A L := ((algebraMap R L).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R L := .of_algebraMap_eq' rfl
  have : IsScalarTower A K L := .of_algebraMap_eq hA
  let m : R ⊗[A] K →ₐ[R] L := Algebra.TensorProduct.lift (Algebra.ofId R L)
    (IsScalarTower.toAlgHom A K L) fun _ _ => Commute.all ..
  have hm (x : K) : m (1 ⊗ₜ x) = algebraMap K L x := by simp [m]
  let _ : Algebra (FractionRing R) L := FractionRing.liftAlgebra R L
  have : IsScalarTower R (FractionRing R) L := FractionRing.isScalarTower_liftAlgebra R L
  have : FaithfulSMul W K := IsGaloisGroup.faithful A
  have : FaithfulSMul W L := ⟨fun {v w} h => FaithfulSMul.eq_of_smul_eq_smul fun x : K =>
    FaithfulSMul.algebraMap_injective K L (by rw [← hK, ← hK, h])⟩
  have := isGaloisGroup_fractionRing hR hinv
  have : IsDomain A := .of_faithfulSMul A K
  let b := Module.finBasis A K
  let b' := b.baseChange R
  have hb (z : R ⊗[A] K) : m z = ∑ i, b'.repr z i • algebraMap K L (b i) := by
    conv_lhs => rw [← b'.sum_repr z]
    simp only [map_sum, map_smul, b', Module.Basis.baseChange_apply, hm]
  have hR0 {s : R} (hs : s ≠ 0) : algebraMap R L s ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).2 hs
  -- the products generate the field
  have hsurj (u : L) : ∃ s : R, s ≠ 0 ∧ ∃ z, m z = algebraMap R L s * u := by
    obtain ⟨s, hs, h⟩ := hL u
    refine ⟨s, hs, (Algebra.adjoin_le (S := m.range) ?_) h⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hm x⟩
  have hli : LinearIndependent (FractionRing R) fun i => algebraMap K L (b i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun u _ => ?_) ?_
    · obtain ⟨s, hs, z, hz⟩ := hsurj u
      have h1 : u = algebraMap (FractionRing R) L (algebraMap R _ s)⁻¹ * m z := by
        rw [hz, map_inv₀, ← IsScalarTower.algebraMap_apply, inv_mul_cancel_left₀ (hR0 hs)]
      rw [h1, ← Algebra.smul_def, hb]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      rw [← algebraMap_smul (FractionRing R)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Fintype.card_fin, ← IsGaloisGroup.card_eq_finrank W, IsGaloisGroup.card_eq_finrank' W A K]
  have hinj : Function.Injective m := by
    refine (injective_iff_map_eq_zero m).2 fun z hz => ?_
    rw [hb] at hz
    have h1 := Fintype.linearIndependent_iff.1 (hli.restrict_scalars' R) _ hz
    exact (LinearEquiv.map_eq_zero_iff b'.repr).1 (Finsupp.ext h1)
  let _ : Algebra (R ⊗[A] K) L := m.toAlgebra
  refine ⟨inferInstance, .of_algebraMap_eq fun r => (m.commutes r).symm, hm, ?_⟩
  have : FaithfulSMul (R ⊗[A] K) L := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  refine IsFractionRing.of_field _ _ fun u => ?_
  obtain ⟨s, hs, z, hz⟩ := hsurj u
  exact ⟨z, algebraMap R _ s, eq_div_of_mul_eq (ne_of_eq_of_ne (m.commutes s) (hR0 hs))
    ((congrArg (u * ·) (m.commutes s)).trans ((mul_comm ..).trans hz.symm))⟩

end StatementNotions.GenusOne
