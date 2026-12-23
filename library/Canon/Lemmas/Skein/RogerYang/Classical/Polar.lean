/-
Curves leaving the origin of the plane with nonzero velocity, in polar coordinates.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Polar coordinates along a family of curves leaving a point

Let `z (u, t)` be a family of curves of the plane, parametrised by a compact convex set, that
start at the origin and have a continuous velocity, nonzero at `t = 0`.  For small times the
family has polar coordinates `z (u, t) = t exp (L (u, t))` with `L` continuous up to `t = 0`,
where `exp (L (u, 0))` is the velocity: the angle of position of an arc near a puncture extends
continuously by the angle of its velocity.

## Main statements

* `Skein.RogerYang.Classical.slopeExt`, `continuousOn_slopeExt`: the quotient `z / t`, extended
  by the velocity.
* `Skein.RogerYang.Classical.exists_polar`: the polar coordinates.
-/

open Set Filter Topology

noncomputable section

namespace Skein.RogerYang.Classical

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {z z' : P × ℝ → ℂ}

/-- The quotient `z (u, t) / t`, extended at `t = 0` by the velocity. -/
def slopeExt (z z' : P × ℝ → ℂ) (p : P × ℝ) : ℂ :=
  if p.2 = 0 then z' p else z p / (p.2 : ℂ)

omit [NormedSpace ℝ P] in
/-- The quotient `z (u, t) / t` of a family of curves leaving the origin is continuous up to
`t = 0`. -/
theorem continuousOn_slopeExt (hz' : ContinuousOn z' (K ×ˢ Icc (0 : ℝ) 1))
    (hz : ContinuousOn z (K ×ˢ Icc (0 : ℝ) 1)) (h0 : ∀ u ∈ K, z (u, 0) = 0)
    (hd : ∀ u ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => z (u, t)) (z' (u, t)) (Icc (0 : ℝ) 1) t) :
    ContinuousOn (slopeExt z z') (K ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨u₀, t₀⟩ ⟨hu₀, ht₀⟩
  rcases eq_or_ne t₀ 0 with rfl | hne
  · rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hη'⟩ := Metric.continuousWithinAt_iff.1 (hz' (u₀, 0) ⟨hu₀, ht₀⟩) (ε / 2)
      (half_pos hε)
    have hc0 : slopeExt z z' (u₀, 0) = z' (u₀, 0) := if_pos rfl
    refine ⟨η, hη, ?_⟩
    rintro ⟨u, t⟩ ⟨hu, ht⟩ hdist
    replace hu : u ∈ K := hu
    replace ht : t ∈ Icc (0 : ℝ) 1 := ht
    rw [hc0]
    rcases eq_or_ne t 0 with rfl | htne
    · rw [slopeExt, if_pos rfl]
      exact (hη' ⟨hu, ht⟩ hdist).trans (half_lt_self hε)
    · rw [slopeExt, if_neg htne, dist_eq_norm]
      set w := z' (u₀, 0)
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
      have hder : ∀ r ∈ Icc (0 : ℝ) t, HasDerivWithinAt (fun r : ℝ => z (u, r) - (r : ℂ) * w)
          (z' (u, r) - w) (Icc 0 t) r := fun r hr => by
        have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w r := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const w
        exact ((hd u hu r (hsub hr)).mono hsub).fun_sub h2.hasDerivWithinAt
      have hb : ∀ r ∈ Icc (0 : ℝ) t, ‖z' (u, r) - w‖ ≤ ε / 2 := fun r hr => by
        rw [← dist_eq_norm]
        refine (hη' ⟨hu, hsub hr⟩ (lt_of_le_of_lt ?_ hdist)).le
        rw [Prod.dist_eq, Prod.dist_eq]
        refine max_le_max le_rfl ?_
        simp only [Real.dist_eq, sub_zero]
        rw [abs_of_nonneg hr.1, abs_of_nonneg ht.1]
        exact hr.2
      have hm := (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
        (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1)
      simp only [h0 u hu, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs,
        abs_of_nonneg ht.1] at hm
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
      have e : z (u, t) / (t : ℂ) - w = (z (u, t) - (t : ℂ) * w) / (t : ℂ) := by
        rw [sub_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 htne)]
      rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htpos]
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      rw [div_le_iff₀ htpos]
      exact hm
  · refine ((hz (u₀, t₀) ⟨hu₀, ht₀⟩).div
      (Complex.continuous_ofReal.comp continuous_snd).continuousWithinAt
      (Complex.ofReal_ne_zero.2 hne)).congr_of_eventuallyEq ?_ (if_neg hne)
    filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds hne))] with p hp
    exact if_neg hp

/-- **Polar coordinates near the starting point.**  A family of curves that leaves the origin
with nonzero velocity is, for small times, `t` times the exponential of a function that is
continuous up to `t = 0`, where this exponential is the velocity. -/
theorem exists_polar (hK : IsCompact K) (hKc : Convex ℝ K)
    (hz' : ContinuousOn z' (K ×ˢ Icc (0 : ℝ) 1)) (hz : ContinuousOn z (K ×ˢ Icc (0 : ℝ) 1))
    (h0 : ∀ u ∈ K, z (u, 0) = 0) (hne : ∀ u ∈ K, z' (u, 0) ≠ 0)
    (hd : ∀ u ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => z (u, t)) (z' (u, t)) (Icc (0 : ℝ) 1) t) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ L : P × ℝ → ℂ, ContinuousOn L (K ×ˢ Icc (0 : ℝ) δ) ∧
      (∀ u ∈ K, Complex.exp (L (u, 0)) = z' (u, 0)) ∧
      ∀ u ∈ K, ∀ t ∈ Icc (0 : ℝ) δ, z (u, t) = (t : ℂ) * Complex.exp (L (u, t)) := by
  have hs := continuousOn_slopeExt hz' hz h0 hd
  -- the quotient does not vanish for small times
  obtain ⟨δ, hδ, hδne⟩ : ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ K ×ˢ Icc (0 : ℝ) δ, slopeExt z z' p ≠ 0 := by
    set C := (K ×ˢ Icc (0 : ℝ) 1) ∩ slopeExt z z' ⁻¹' {0}
    have hCK : IsCompact C := by
      refine (hK.prod isCompact_Icc).of_isClosed_subset ?_ inter_subset_left
      exact hs.preimage_isClosed_of_isClosed (hK.prod isCompact_Icc).isClosed isClosed_singleton
    rcases C.eq_empty_or_nonempty with hC | hC
    · exact ⟨1, right_mem_Ioc.2 zero_lt_one, fun p hp h => notMem_empty p (hC ▸ ⟨hp, h⟩)⟩
    · obtain ⟨⟨u, t⟩, ⟨hut, hp⟩, hmin⟩ := hCK.exists_isMinOn hC continuous_snd.continuousOn
      have htne : t ≠ 0 := fun e => hne u hut.1 (by
        have hp' : slopeExt z z' (u, t) = 0 := hp
        rw [slopeExt, if_pos e, e] at hp'
        exact hp')
      have htpos : 0 < t := lt_of_le_of_ne hut.2.1 (Ne.symm htne)
      refine ⟨t / 2, ⟨half_pos htpos, by linarith [hut.2.2]⟩, fun q hq hq0 => ?_⟩
      have : t ≤ q.2 := hmin ⟨⟨hq.1, hq.2.1, hq.2.2.trans (by linarith [hut.2.2])⟩, hq0⟩
      linarith [hq.2.2]
  obtain ⟨L, hL, hexp⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (hK.prod isCompact_Icc)
    (hKc.prod (convex_Icc 0 δ)) (hs.mono (prod_mono le_rfl (Icc_subset_Icc_right hδ.2))) hδne
  refine ⟨δ, hδ, L, hL, fun u hu => ?_, fun u hu t ht => ?_⟩
  · rw [← hexp _ ⟨hu, left_mem_Icc.2 hδ.1.le⟩, slopeExt, if_pos rfl]
  · rw [← hexp _ ⟨hu, ht⟩, slopeExt]
    rcases eq_or_ne t 0 with rfl | hne
    · simp [h0 u hu]
    · rw [if_neg hne, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hne)]

end Skein.RogerYang.Classical
