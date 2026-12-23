import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Ends
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspData
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# The cusp data of a horoball truncation

In the frame that turns the meridian of each cusp into the translation by one, the longitude is the
translation by the modulus `a i / b i`, and the horoballs of every height at least that of the
truncation are cusp data.

## Main results

* `Canon.IsHoroballTruncationBy.isCuspData`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {ι M : Type*} [TopologicalSpace M]

namespace IsHoroballTruncationBy

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  (H : IsHoroballTruncationBy Γ g h a b j e)

include H in
/-- The meridian translation of a cusp is not trivial. -/
theorem meridian_ne_zero (i : ι) : b i ≠ 0 :=
  (H.linearIndependent i).ne_zero 1

/-- The frame of a cusp in which the meridian is the translation by one. -/
def meridianFrame (i : ι) : SL(2, ℂ) :=
  g i * dilationMatrix (Units.mk0 (b i ^ (2⁻¹ : ℂ))
    fun h0 => H.meridian_ne_zero i ((Complex.cpow_eq_zero_iff _ _).1 h0).1)

/-- A point read in the meridian frame. -/
theorem base_and_height_meridianFrame (i : ι) (p : UpperHalfSpace3) :
    ((g i)⁻¹ • H.meridianFrame i • p).base = b i * p.base ∧
      ((g i)⁻¹ • H.meridianFrame i • p).height = ‖b i‖ * p.height := by
  have hsq : (b i ^ (2⁻¹ : ℂ)) ^ 2 = b i := Complex.cpow_nat_inv_pow (b i) two_ne_zero
  rw [meridianFrame, mul_smul, inv_smul_smul, dilationMatrix_smul_base, dilationMatrix_smul_height,
    Units.val_mk0, hsq, Complex.normSq_eq_norm_sq, ← norm_pow, hsq]
  exact ⟨rfl, rfl⟩

/-- Heights in the meridian frame are those of the cusp divided by the length of the meridian. -/
theorem height_inv_smul_eq (i : ι) (p : UpperHalfSpace3) :
    ((g i)⁻¹ • p).height = ‖b i‖ * ((H.meridianFrame i)⁻¹ • p).height := by
  conv_lhs => rw [← smul_inv_smul (H.meridianFrame i) p]
  exact (H.base_and_height_meridianFrame i _).2

/-- A translation of the cusp, read in the meridian frame. -/
theorem translation_smul_meridianFrame (i : ι) (m n : ℤ) {w : ℂ}
    (hw : b i * w = m * a i + n * b i) (p : UpperHalfSpace3) :
    H.translation i m n • H.meridianFrame i • p = H.meridianFrame i • translationMatrix w • p := by
  refine MulAction.injective (g i)⁻¹ ?_
  show (g i)⁻¹ • _ = (g i)⁻¹ • _
  rw [H.translation_smul, inv_smul_smul]
  ext1
  · rw [translationMatrix_smul_base, (H.base_and_height_meridianFrame i _).1,
      (H.base_and_height_meridianFrame i _).1, translationMatrix_smul_base, mul_add, hw]
  · rw [translationMatrix_smul_height, (H.base_and_height_meridianFrame i _).2,
      (H.base_and_height_meridianFrame i _).2, translationMatrix_smul_height]

/-- The translations of a cusp are the powers of the meridian and the longitude. -/
theorem translation_eq_zpow (i : ι) (m n : ℤ) :
    H.translation i m n = H.translation i 0 1 ^ n * H.translation i 1 0 ^ m := by
  let f : Multiplicative (ℤ × ℤ) →* Γ := MonoidHom.mk'
    (fun x => H.translation i x.toAdd.1 x.toAdd.2) fun x y => (H.translation_mul i _ _ _ _).symm
  have : f (Multiplicative.ofAdd (0, 1) ^ n * Multiplicative.ofAdd (1, 0) ^ m) =
      f (Multiplicative.ofAdd (m, n)) :=
    congrArg f (by simp [← ofAdd_zsmul, ← ofAdd_add])
  rw [map_mul, map_zpow, map_zpow] at this
  exact this.symm

include H in
/-- Above the heights of the truncation every family of horoballs is cusp data. -/
theorem isCuspData [Finite ι] {h' : ι → ℝ} (hh : ∀ i, h i ≤ ‖b i‖ * h' i) :
    IsCuspData Γ H.meridianFrame h' (fun i => H.translation i 0 1)
      (fun i => H.translation i 1 0) fun i => a i / b i where
  properlyDiscontinuous := H.isUniformizingGroup.properlyDiscontinuous
  eq_one_of_smul_eq := H.isUniformizingGroup.eq_one_of_smul_eq
  height_pos i := pos_of_mul_pos_right ((H.height_pos i).trans_le (hh i)) (norm_nonneg _)
  tau_im_ne_zero i := fun h0 => by
    have hb := H.meridian_ne_zero i
    have hr : ((a i / b i).re : ℂ) = a i / b i := Complex.ext rfl h0.symm
    have := LinearIndependent.pair_iff.1 (H.linearIndependent i) 1 (-(a i / b i).re) (by
      rw [one_smul, neg_smul, Complex.real_smul, hr, div_mul_cancel₀ _ hb, add_neg_cancel])
    exact one_ne_zero this.1
  meridian_smul i p := H.translation_smul_meridianFrame i 0 1 (by simp) p
  longitude_smul i p := H.translation_smul_meridianFrame i 1 0
    (by simp [mul_div_cancel₀ _ (H.meridian_ne_zero i)]) p
  eq_of_height_le i k γ p hi hk := by
    obtain ⟨rfl, m, n, hγ⟩ := H.eq_of_mem_closed (i := i) (k := k) (γ := γ) (p := p)
      (show h i ≤ _ by
        rw [H.height_inv_smul_eq]
        exact (hh i).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))
      (show h k ≤ _ by
        rw [H.height_inv_smul_eq]
        exact (hh k).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
    exact ⟨rfl, n, m, by rw [hγ, translation_eq_zpow]⟩
  exists_isCompact := by
    obtain ⟨K, hK, hKmeet⟩ := H.exists_isCompact_forall_exists_smul_mem
    let slab : ι → (ℝ × ℝ) × ℝ → UpperHalfSpace3 := fun i x =>
      g i • ⟨x.1.1 * a i + x.1.2 * b i, max x.2 (h i), lt_max_of_lt_right (H.height_pos i)⟩
    have hslab : ∀ i, Continuous (slab i) := fun i =>
      (continuous_const_smul _).comp
        (continuous_mk (by fun_prop) (continuous_snd.max continuous_const) _)
    refine ⟨K ∪ ⋃ i, slab i '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (h i) (‖b i‖ * h' i)),
      hK.union (isCompact_iUnion fun i =>
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image (hslab i)), fun p => ?_⟩
    by_cases hp : H.proj p ∈ range j
    · obtain ⟨γ, hγ⟩ := hKmeet p hp
      exact ⟨γ, .inl (.inl hγ)⟩
    rw [H.proj_mem_range_iff] at hp
    simp only [not_forall, not_not] at hp
    obtain ⟨i, γ, hγ⟩ := hp
    rw [mem_horoball] at hγ
    by_cases hlt : h' i < ((H.meridianFrame i)⁻¹ • γ • p).height
    · exact ⟨γ, .inr ⟨i, hlt⟩⟩
    have hle : ((g i)⁻¹ • γ • p).height ≤ ‖b i‖ * h' i := by
      rw [H.height_inv_smul_eq]
      exact mul_le_mul_of_nonneg_left (not_lt.1 hlt) (norm_nonneg _)
    obtain ⟨x, hx, -⟩ := H.existsUnique_coordinates i ((g i)⁻¹ • γ • p).base
    refine ⟨H.translation i (-⌊x.1⌋) (-⌊x.2⌋) * γ, .inl (.inr (mem_iUnion.2
      ⟨i, ((Int.fract x.1, Int.fract x.2), ((g i)⁻¹ • γ • p).height),
        ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hγ.le, hle⟩, ?_⟩))⟩
    rw [mul_smul, H.translation_smul]
    refine congrArg (g i • ·) (UpperHalfSpace3.ext ?_ ?_)
    · rw [translationMatrix_smul_base, hx]
      simp only [Int.fract]
      push_cast
      ring
    · rw [translationMatrix_smul_height]
      exact max_eq_left hγ.le

end IsHoroballTruncationBy

end Canon

end
