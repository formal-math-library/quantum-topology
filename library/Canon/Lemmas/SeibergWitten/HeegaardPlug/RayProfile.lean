/-
The length of a field along a ray from a zero.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Separation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle

/-!
# Profiles of rays

There are functions on the half-line that begin as a third power, grow as slowly as one likes, and
are constant from some point on. The lines may leave the ray at the rate one as long as one likes.

## Main results

* `SeibergWitten.HeegaardPlug.exists_isRayProfile`: the profiles exist.
-/

open Filter Set Topology
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- There are profiles that grow as slowly as one likes, and then are constant with the rate one as
long as one likes. -/
theorem exists_isRayProfile {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s) :
    ∃ (l : ℝ) (k m : ℝ → ℝ), 2 < l ∧ IsRayProfile l k m ∧ (∀ t, deriv k t ≤ ε * m t) ∧ ∃ a : ℝ,
      1 ≤ a ∧ a + s + 1 ≤ l ∧ (∀ t ≥ a, k t = 1) ∧ ∀ t ≤ a + s, m t = 1 := by
  obtain ⟨B, hB, hSB⟩ := EmbeddedContact.Ends.exists_deriv_smoothTransition_le
  obtain ⟨η, hη, hηε, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 / 4 :=
    ⟨min ε (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨L, hL, hLB⟩ : ∃ L, 0 < L ∧ B / L = η / 2 := ⟨2 * B / η, by positivity, by field_simp⟩
  obtain ⟨c, hc, hcη, hcL⟩ : ∃ c, 0 < c ∧ 3 * c * (1 + L) ^ 2 ≤ η / 2 ∧ c * (1 + L) ^ 3 ≤ 1 :=
    ⟨min (η / 2 / (3 * (1 + L) ^ 2)) (1 / (1 + L) ^ 3), by positivity, by
      rw [mul_right_comm, mul_comm]
      exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  let χ (t : ℝ) : ℝ := smoothTransition ((t - 1) / L)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχI (t : ℝ) : χ t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ0 (t : ℝ) (ht : t ≤ 1) : χ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)
  have hχ1 (t : ℝ) (ht : 1 + L ≤ t) : χ t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div hL).2 (by linarith))
  have hχd (t : ℝ) : HasDerivAt χ (deriv χ t) t := (hχ.differentiable (by simp) t).hasDerivAt
  have hχB (t : ℝ) : deriv χ t ∈ Icc 0 (η / 2) := by
    have h1 : HasDerivAt smoothTransition (deriv smoothTransition ((t - 1) / L)) ((t - 1) / L) :=
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt
    have h2 := (h1.comp t (((hasDerivAt_id t).sub_const 1).div_const L)).deriv
    have h3 : deriv χ t = deriv smoothTransition ((t - 1) / L) * (1 / L) := h2
    rw [h3, ← hLB, mul_one_div]
    exact ⟨div_nonneg (Real.smoothTransition.monotone.deriv_nonneg) hL.le,
      div_le_div_of_nonneg_right (hSB _) hL.le⟩
  have hχ0' (t : ℝ) (ht : t ≤ 1) : deriv χ t = 0 :=
    IsLocalMin.deriv_eq_zero (.of_forall fun s => (hχ0 t ht).trans_le (hχI s).1)
  have hχ1' (t : ℝ) (ht : 1 + L ≤ t) : deriv χ t = 0 :=
    IsLocalMax.deriv_eq_zero (.of_forall fun s => (hχI s).2.trans_eq (hχ1 t ht).symm)
  let k (t : ℝ) : ℝ := c * t ^ 3 * (1 - χ t - χ (-t)) + (χ t - χ (-t))
  let m (t : ℝ) : ℝ := 1 - smoothTransition (t - (1 + L + s))
  have hm0 (t : ℝ) : 0 ≤ m t := sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hm1 (t : ℝ) (ht : t ≤ 1 + L + s) : m t = 1 := by
    simp only [m]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  have hk (t : ℝ) (ht : 0 ≤ t) : k t = c * t ^ 3 * (1 - χ t) + χ t := by
    simp only [k, hχ0 (-t) (by linarith), sub_zero]
  have hk1 (t : ℝ) (ht : 1 + L ≤ t) : k t = 1 := by
    rw [hk t (by linarith), hχ1 t ht]
    ring
  have hodd (t : ℝ) : k (-t) = -k t := by
    simp only [k, neg_neg]
    ring
  -- the slope
  have hE (t : ℝ) (ht : 0 ≤ t) :
      3 * c * t ^ 2 * (1 - χ t) + deriv χ t * (1 - c * t ^ 3) ∈
        Icc 0 (if t ≤ 1 + L then η else 0) := by
    split_ifs with h1
    · have h2 : c * t ^ 3 ≤ 1 := (by gcongr : c * t ^ 3 ≤ c * (1 + L) ^ 3).trans hcL
      have h2' : 3 * c * t ^ 2 ≤ η / 2 :=
        (by gcongr : 3 * c * t ^ 2 ≤ 3 * c * (1 + L) ^ 2).trans hcη
      obtain ⟨h3, h4⟩ := hχI t
      obtain ⟨h5, h6⟩ := hχB t
      have h7 : 0 ≤ c * t ^ 3 := by positivity
      have h8 : 0 ≤ 3 * c * t ^ 2 := by positivity
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [hχ1 t (not_le.1 h1).le, hχ1' t (not_le.1 h1).le]
      simp
  have hd (t : ℝ) : deriv k t =
      3 * c * |t| ^ 2 * (1 - χ |t|) + deriv χ |t| * (1 - c * |t| ^ 3) := by
    have h1 : HasDerivAt (fun s => χ (-s)) (deriv χ (-t) * -1) t :=
      (hχd (-t)).comp t (hasDerivAt_neg t)
    have h2 := (((hasDerivAt_pow 3 t).const_mul c).mul (((hχd t).const_sub 1).sub h1)).add
      ((hχd t).sub h1)
    refine h2.deriv.trans ?_
    rcases le_total 0 t with ht | ht
    · simp only [hχ0 (-t) (by linarith), hχ0' (-t) (by linarith), abs_of_nonneg ht, Pi.sub_apply]
      ring
    · simp only [hχ0 t (by linarith), hχ0' t (by linarith), abs_of_nonpos ht, Pi.sub_apply]
      ring
  have hdm {a : ℝ} (ha : η ≤ a) (t : ℝ) : deriv k t ∈ Icc 0 (a * m t) := by
    have h1 := hE |t| (abs_nonneg t)
    rw [← hd] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    split_ifs with h2
    · rwa [hm1 t (by linarith [le_abs_self t]), mul_one]
    · exact mul_nonneg (hη.le.trans ha) (hm0 t)
  refine ⟨L + s + 3, k, m, by linarith, ?_, fun t => (hdm hηε t).2, 1 + L, by linarith, by linarith,
    hk1, hm1⟩
  have hχn : ContDiff ℝ ∞ fun t => χ (-t) := hχ.comp contDiff_neg
  exact
    { contDiff_length := by fun_prop
      contDiff_rate := contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
      odd := hodd
      eventually_eq := by
        refine ⟨c, hc, ?_⟩
        filter_upwards [Ioo_mem_nhds neg_one_lt_zero one_pos] with t ht
        simp only [k, hχ0 t ht.2.le, hχ0 (-t) (neg_lt.1 ht.1).le]
        ring
      pos := fun t ht => by
        rw [hk t ht.le]
        obtain ⟨h1, h2⟩ := hχI t
        rcases h2.eq_or_lt with h3 | h3
        · simp [h3]
        · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hc (pow_pos ht 3)) (sub_pos.2 h3)) h1
      eq_of_le := fun t ht => by
        refine ⟨hk1 t (by linarith), ?_⟩
        simp only [m]
        rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
      deriv_mem_Icc := fun t => by
        have h1 := hdm hη1 t
        rwa [one_div_mul_eq_div] at h1
      rate_eq_one := fun t ht =>
        hm1 t (by linarith [not_lt.1 fun h1 : 1 + L < t => ht.ne (hk1 t h1.le)]) }

end SeibergWitten.HeegaardPlug
