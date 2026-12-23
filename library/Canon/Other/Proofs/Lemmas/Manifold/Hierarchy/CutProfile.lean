import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The profile of a rounded cut

Across a slab of half width two the profile rises from zero at the middle to one; in a collar the
other factor rises from zero to one between the heights `T / 2` and `T`. Where their product is at
least one half the slab's half width is `cutWidth T t` at height `t`.

## Main definitions

* `Canon.slabProfile`, `Canon.collarProfile`, `Canon.cutWidth`
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon

/-- The profile across a slab. -/
def slabProfile (q : ℝ) : ℝ :=
  smoothTransition (q ^ 2 / 2)

/-- The profile up a collar of depth `T`. -/
def collarProfile (T t : ℝ) : ℝ :=
  smoothTransition (2 * t / T - 1)

theorem slabProfile_eq_one {q : ℝ} (h : 3 / 2 ≤ |q|) : slabProfile q = 1 :=
  smoothTransition.one_of_one_le (by nlinarith [sq_abs q])

theorem contDiff_slabProfile : ContDiff ℝ ∞ slabProfile :=
  smoothTransition.contDiff.comp ((contDiff_id.pow 2).div_const 2)

theorem contDiff_collarProfile (T : ℝ) : ContDiff ℝ ∞ (collarProfile T) :=
  smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const)

theorem collarProfile_eq_zero {T t : ℝ} (hT : 0 < T) (h : t ≤ T / 2) : collarProfile T t = 0 :=
  smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hT]; linarith)

theorem collarProfile_eq_one {T t : ℝ} (hT : 0 < T) (h : T ≤ t) : collarProfile T t = 1 :=
  smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hT]; linarith)

theorem half_le_collarProfile_iff {T t : ℝ} (hT : 0 < T) :
    1 / 2 ≤ collarProfile T t ↔ 3 * T / 4 ≤ t := by
  have h : 2 * t / T - 1 < 1 / 2 ↔ t < 3 * T / 4 := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hT]
    constructor <;> intro <;> linarith
  constructor
  · exact fun h' => le_of_not_gt fun hlt => not_lt.2 h' (smoothTransition_lt_half (h.2 hlt))
  · intro h'
    rw [← smoothTransition_half]
    exact smoothTransition.monotone (not_lt.1 fun hlt => not_lt.2 h' (h.1 hlt))

/-- Where the two profiles multiply to one half the first factor is strictly increasing. -/
theorem exists_pos_hasDerivAt_slabProfile {q : ℝ} (h0 : q ≠ 0) (h1 : slabProfile q ≠ 1) :
    ∃ a ≠ 0, HasDerivAt slabProfile a q := by
  have h2 : q ^ 2 / 2 < 1 := lt_of_not_ge fun h => h1 (smoothTransition.one_of_one_le h)
  refine ⟨deriv smoothTransition (q ^ 2 / 2) * q,
    mul_ne_zero (deriv_smoothTransition_pos (by positivity) h2).ne' h0, ?_⟩
  have h := ((hasDerivAt_id q).pow 2).div_const 2
  have hd := HasDerivAt.comp q (h₂ := smoothTransition)
    ((smoothTransition.contDiff.differentiable (n := 1) (by simp)) _).hasDerivAt h
  refine hd.congr_deriv ?_
  simp

/-- The collar profile is strictly increasing where it is strictly between zero and one. -/
theorem exists_pos_hasDerivAt_collarProfile {T t : ℝ} (hT : 0 < T) (h0 : collarProfile T t ≠ 0)
    (h1 : collarProfile T t ≠ 1) : ∃ a ≠ 0, HasDerivAt (collarProfile T) a t := by
  have h0' : 0 < 2 * t / T - 1 := lt_of_not_ge fun h => h0 (smoothTransition.zero_of_nonpos h)
  have h1' : 2 * t / T - 1 < 1 := lt_of_not_ge fun h => h1 (smoothTransition.one_of_one_le h)
  refine ⟨deriv smoothTransition (2 * t / T - 1) * (2 / T),
    mul_ne_zero (deriv_smoothTransition_pos h0' h1').ne' (by positivity), ?_⟩
  have h := (((hasDerivAt_id t).const_mul 2).div_const T).sub_const 1
  exact (HasDerivAt.comp t (h₂ := smoothTransition)
    ((smoothTransition.contDiff.differentiable (n := 1) (by simp)) _).hasDerivAt h).congr_deriv
      (by simp)

/-- A continuous inverse of the transition. -/
def transitionInv : ℝ → ℝ :=
  Function.invFunOn smoothTransition (Icc 0 1)

theorem transitionInv_spec {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    transitionInv y ∈ Icc (0 : ℝ) 1 ∧ smoothTransition (transitionInv y) = y := by
  have h : ∃ x ∈ Icc (0 : ℝ) 1, smoothTransition x = y :=
    intermediate_value_Icc zero_le_one smoothTransition.continuous.continuousOn
      (by rwa [smoothTransition.zero, smoothTransition.one])
  exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

theorem continuousOn_transitionInv : ContinuousOn transitionInv (Icc 0 1) := by
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let F : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x =>
    ⟨smoothTransition x, smoothTransition.nonneg _, smoothTransition.le_one _⟩
  let e : Icc (0 : ℝ) 1 ≃ Icc (0 : ℝ) 1 :=
    { toFun := F
      invFun := fun y => ⟨transitionInv y, (transitionInv_spec y.2).1⟩
      left_inv := fun x => Subtype.ext (smoothTransition_strictMonoOn.injOn
        (transitionInv_spec (F x).2).1 x.2 (transitionInv_spec (F x).2).2)
      right_inv := fun y => Subtype.ext (transitionInv_spec y.2).2 }
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (Continuous.homeoOfEquivCompactToT2 (f := e)
    ((smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _)).symm.continuous

/-- The half width of the rounded slab at height `t`. -/
def cutWidth (T t : ℝ) : ℝ :=
  Real.sqrt (2 * transitionInv (1 / (2 * max (collarProfile T t) (1 / 2))))

theorem cutWidth_arg_mem (T t : ℝ) :
    1 / (2 * max (collarProfile T t) (1 / 2)) ∈ Icc (1 / 2 : ℝ) 1 := by
  have h1 : max (collarProfile T t) (1 / 2) ≤ 1 := max_le (smoothTransition.le_one _) (by norm_num)
  have h2 := le_max_right (collarProfile T t) (1 / 2)
  constructor
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact (div_le_one (by linarith)).2 (by linarith)

theorem cutWidth_mem (T t : ℝ) : cutWidth T t ∈ Icc (1 : ℝ) (3 / 2) := by
  have hy := cutWidth_arg_mem T t
  obtain ⟨⟨h0, h1⟩, he⟩ := transitionInv_spec (Icc_subset_Icc (by norm_num) le_rfl hy)
  set z := transitionInv (1 / (2 * max (collarProfile T t) (1 / 2))) with hz
  have h2 : 1 / 2 ≤ z := not_lt.1 fun hlt => not_lt.2 hy.1 (he ▸ smoothTransition_lt_half hlt)
  exact ⟨Real.one_le_sqrt.2 (by linarith), (Real.sqrt_le_left (by norm_num)).2 (by linarith)⟩

theorem continuous_cutWidth (T : ℝ) : Continuous (cutWidth T) := by
  have hc : Continuous fun t => 1 / (2 * max (collarProfile T t) (1 / 2)) :=
    continuous_const.div (continuous_const.mul
      ((contDiff_collarProfile T).continuous.max continuous_const)) fun t => by
        linarith [le_max_right (collarProfile T t) (1 / 2)]
  exact Real.continuous_sqrt.comp (continuous_const.mul (continuousOn_transitionInv.comp_continuous
    hc fun t => Icc_subset_Icc (by norm_num) le_rfl (cutWidth_arg_mem T t)))

theorem cutWidth_eq_one {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) : cutWidth T t = 1 := by
  rw [cutWidth, collarProfile_eq_one hT ht, max_eq_left (by norm_num)]
  obtain ⟨h, he⟩ := transitionInv_spec (show (1 : ℝ) / (2 * 1) ∈ Icc (0 : ℝ) 1 by norm_num)
  have : transitionInv (1 / (2 * 1)) = 1 / 2 :=
    smoothTransition_strictMonoOn.injOn h (by norm_num)
      (by rw [he, smoothTransition_half]; norm_num)
  rw [this]
  norm_num

/-- Above the height `3 T / 4` the product of the profiles is at least one half from the width of
the slab on. -/
theorem half_le_mul_iff {T t q : ℝ} (hT : 0 < T) (ht : 3 * T / 4 ≤ t) :
    1 / 2 ≤ collarProfile T t * slabProfile q ↔ cutWidth T t ≤ |q| := by
  have hη := (half_le_collarProfile_iff hT).2 ht
  have hy := cutWidth_arg_mem T t
  obtain ⟨⟨h0, h1⟩, he⟩ := transitionInv_spec (Icc_subset_Icc (by norm_num) le_rfl hy)
  rw [cutWidth, max_eq_left hη] at *
  set z := transitionInv (1 / (2 * collarProfile T t))
  have hη0 : 0 < collarProfile T t := lt_of_lt_of_le (by norm_num) hη
  rw [Real.sqrt_le_left (abs_nonneg q), sq_abs, mul_comm, ← div_le_iff₀ hη0,
    div_div, ← he, slabProfile]
  constructor
  · intro h
    by_contra hlt
    have hq : q ^ 2 / 2 < z := by linarith
    exact h.not_gt (smoothTransition_strictMonoOn ⟨by positivity, by linarith⟩ ⟨h0, h1⟩ hq)
  · intro h
    exact smoothTransition.monotone (by linarith)

end Canon
