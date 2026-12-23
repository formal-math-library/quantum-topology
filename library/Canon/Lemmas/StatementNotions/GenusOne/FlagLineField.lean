/-
The charts of the scheme of flags have all functions on it as fractions.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Canon.Lemmas.StatementNotions.GenusOne.FlagPoint
import Canon.Lemmas.StatementNotions.GenusOne.TorusInvariants
import Mathlib.Algebra.BigOperators.Field

/-!
# The line of a flag generates the field of flags

Lemmas only.  A finite group `W` acts on a field `L`, and its invariants are fractions of `R`.  By
Galois theory a subalgebra of `L` over `R` has all of `L` as fractions, if no element of `W` except
`1` fixes it.  The ring of a chart contains the eigenvalue of the general point on its line, so this
holds for a line whose weight has a trivial stabiliser.

## Main results

* `Subalgebra.isFractionRing_of_forall_smul_eq`
* `StatementNotions.GenusOne.isFractionRing_chartRing`
-/

open Multiplicative (ofAdd)

/-- A subalgebra that no element of the Galois group fixes has all fractions. -/
theorem Subalgebra.isFractionRing_of_forall_smul_eq {W R L : Type*} [Group W] [Finite W]
    [CommRing R] [Field L] [Algebra R L] [MulSemiringAction W L]
    (h : ∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, algebraMap R L s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r)
    {B : Subalgebra R L} (hB : ∀ w : W, (∀ u ∈ B, w • u = u) → w = 1) : IsFractionRing B L := by
  have : FaithfulSMul W L := ⟨fun {v w} hvw => by
    have h1 := hB (w⁻¹ * v) fun u _ => by rw [mul_smul, hvw, inv_smul_smul]
    exact (inv_mul_eq_one.1 h1).symm⟩
  let F₀ := Subfield.closure (B : Set L)
  have hF₀ (u : FixedPoints.subfield W L) : (u : L) ∈ F₀ := by
    obtain ⟨r, s, hs, hu⟩ := h u u.2
    have h1 (r : R) : algebraMap R L r ∈ F₀ := Subfield.subset_closure (B.algebraMap_mem r)
    rw [eq_div_of_mul_eq hs ((mul_comm ..).trans hu)]
    exact div_mem (h1 r) (h1 s)
  let F : IntermediateField (FixedPoints.subfield W L) L := F₀.toIntermediateField hF₀
  have hF : F.fixingSubgroup = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
    obtain ⟨w, rfl⟩ := (FixedPoints.toAlgAutMulEquiv W L).surjective σ
    rw [hB w fun u hu => hσ ⟨u, Subfield.subset_closure hu⟩, map_one]
  have hF' : F = ⊤ := by
    rw [← IsGalois.fixedField_fixingSubgroup F, hF, IntermediateField.fixedField_bot]
  refine IsFractionRing.of_field B L fun u => ?_
  have hu : u ∈ F := hF' ▸ IntermediateField.mem_top
  obtain ⟨x, hx, y, hy, h⟩ := Subfield.mem_closure_iff.1 hu
  have hc : Subring.closure (B : Set L) = B.toSubring := Subring.closure_eq B.toSubring
  rw [hc] at hx hy
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, h.symm⟩

namespace StatementNotions.GenusOne

/-- **The charts of the scheme of flags** have all functions on it as fractions, if the stabiliser
of the weight of the line is trivial. -/
theorem isFractionRing_chartRing {k Λ : Type*} [Field k] [AddCommGroup Λ] [Module.Free ℤ Λ]
    {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    [FaithfulSMul R L] [Algebra (torusGerm k Λ) L] [FaithfulSMul (torusGerm k Λ) L]
    [MulSemiringAction W L]
    (hK : ∀ (w : W) (x : torusGerm k Λ), w • algebraMap _ L x = algebraMap _ L (w • x))
    (hR : ∀ u : L, (∀ w : W, w • u = u) → ∃ r s : R, s ≠ 0 ∧
      algebraMap R L s * u = algebraMap R L r)
    -- the line, an eigenvector of the general point
    {ι : Type*} [Fintype ι] {x : ι → L} {i : ι} (hi : x i ≠ 0) (t : Multiplicative Λ →* kˣ) {l : ℕ}
    (hl : l ≠ 0) {μ : Λ} (hμ : ∀ w ∈ W, w μ = μ → w = 1) {c : ι → R}
    (hx : ∑ j, algebraMap R L (c j) * x j =
      algebraMap _ L (torusGerm.point t l (ofAdd μ)) * x i) :
    IsFractionRing (chartRing R x i) L := by
  refine Subalgebra.isFractionRing_of_forall_smul_eq (W := W) (fun u hu => ?_) fun w hw => ?_
  · obtain ⟨r, s, hs, h⟩ := hR u hu
    exact ⟨r, s, (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).2 hs, h⟩
  have h1 : algebraMap _ L (torusGerm.point t l (ofAdd μ)) ∈ chartRing R x i := by
    rw [← mul_div_cancel_right₀ (algebraMap _ L (torusGerm.point t l (ofAdd μ))) hi, ← hx,
      Finset.sum_div]
    refine sum_mem fun j _ => ?_
    rw [mul_div_assoc]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨j, rfl⟩)
  have h2 := FaithfulSMul.algebraMap_injective _ L ((hK w _).symm.trans (hw _ h1))
  have h (y : Λ) : torusGerm.point t l (ofAdd y) =
      algebraMap k _ (t (ofAdd y)) * torusGerm.char k Λ (ofAdd y) ^ l :=
    (torusGerm.expand_single ..).trans (by rw [one_mul]; rfl)
  have h3 : IsUnit (algebraMap k (torusGerm k Λ) (t (ofAdd μ))) := (t (ofAdd μ)).isUnit.map _
  have : IsAddTorsionFree Λ := Module.isTorsionFree_int_iff_isAddTorsionFree.1 inferInstance
  rw [h, smul_mul', smul_algebraMap, h3.mul_right_inj, smul_pow', Subgroup.smul_def,
    torusGerm.smul_char, ← map_pow (torusGerm.char k Λ), ← map_pow (torusGerm.char k Λ)] at h2
  have h4 := pow_left_injective hl (torusGerm.char_injective h2)
  exact Subtype.ext (hμ _ w.2 (ofAdd.injective h4))

end StatementNotions.GenusOne
