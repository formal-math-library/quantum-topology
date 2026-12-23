import Canon.Lemmas.Supplements.CobordismAction.BeadHeight
import Canon.Lemmas.Supplements.CobordismAction.CollapseRadial
import Canon.Lemmas.Supplements.CobordismAction.CutGraphs

/-!
# The distance from a bead on the cut region

Along the rays from the centre of a gap the offsets of the collapsed points grow at least linearly.
So the distance from a bead is a regular function on the strata of the cut region over its gap.

## Main results

* `Supplements.exists_distance_mem_cutGraphs`: the vectors that change the distance.
-/

open scoped ContDiff Topology
open Bundle Filter

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ} {e : GapBead len} {q : Fin 3 → ℝ}

/-- The collapse keeps the offsets that are larger than one. -/
theorem abs_gapVector_le_one (hq : ∀ i, |gapVector (regionCollapse 1 q) i| ≤ 1) (i : Fin 3) :
    |gapVector q i| ≤ 1 := by
  by_contra! h
  have h₁ : 1 < gapVector q i ^ 2 := (one_lt_sq_iff_one_lt_abs _).2 h
  refine h.not_ge ((le_of_eq (congrArg abs ?_)).trans (hq i))
  rw [gapVector_regionCollapse zero_le_one le_rfl]
  fin_cases i
  · have h₂ : coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) = 0 := coreWeight_of_le
      (by linarith [show 1 < gapOffset (q 0) ^ 2 from h₁, sq_nonneg (gapOffset (q 1))])
    simp [h₂, gapVector]
  · have h₂ : coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) = 0 := coreWeight_of_le
      (by linarith [show 1 < gapOffset (q 1) ^ 2 from h₁, sq_nonneg (gapOffset (q 0))])
    simp [h₂, gapVector]
  · have h₂ : coreWeight (gapOffset (q 2) ^ 2) = 0 := coreWeight_of_le
      (by linarith [show 1 < gapOffset (q 2) ^ 2 from h₁])
    simp [h₂, gapVector]

/-- Along the rays from the centre of a gap the offsets grow at least linearly under the
collapse. -/
theorem sq_le_gapVector_mul (hq : ∀ i, |gapVector q i| ≤ 1) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1)
    (i : Fin 3) : (1 + t) * gapVector (regionCollapse 1 q) i ^ 2 ≤
      gapVector (regionCollapse 1 q) i * gapVector (regionCollapse 1 (q + t • gapVector q)) i := by
  have hz : ∀ i, gapOffset ((q + t • gapVector q) i) = (1 + t) * gapOffset (q i) := fun i => by
    have h : gapOffset (q i) - -(t * gapOffset (q i)) = (1 + t) * gapOffset (q i) := by ring
    have h' := gapOffset_sub (x := q i) (d := -(t * gapOffset (q i))) (by
      rw [h, abs_mul, abs_of_pos (by linarith)]
      nlinarith [show |gapOffset (q i)| ≤ 1 from hq i])
    rwa [h, sub_neg_eq_add] at h'
  have hsq : ∀ i, gapOffset (q i) ^ 2 ≤ ((1 + t) * gapOffset (q i)) ^ 2 := fun i => by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
  have key : ∀ {a b x : ℝ}, b ≤ a → a ≤ 1 →
      (1 + t) * ((1 - a) * x) ^ 2 ≤ (1 - a) * x * ((1 - b) * ((1 + t) * x)) := by
    intro a b x h h'
    have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + t) (sq_nonneg x))
      (mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h))
    linarith
  have hw := antitone_coreWeight (add_le_add (hsq 0) (hsq 1))
  have hv := antitone_coreWeight (hsq 2)
  obtain ⟨w₀, w₁⟩ := coreWeight_mem (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
  obtain ⟨v₀, v₁⟩ := coreWeight_mem (gapOffset (q 2) ^ 2)
  rw [gapVector_regionCollapse zero_le_one le_rfl, gapVector_regionCollapse zero_le_one le_rfl, hz,
    hz, hz]
  simp only [one_mul]
  fin_cases i
  · exact key hw w₁
  · exact key hw w₁
  · exact key (mul_le_mul hw hv (coreWeight_mem _).1 w₀) (mul_le_one₀ w₁ v₀ v₁)

/-- Over the gap of a bead the distance from it grows along the rays under the collapse. -/
theorem pos_of_regionCollapse_ne (hq : ∀ i, |regionCollapse 1 q i - beadPoint e i| ≤ 1)
    (hne : regionCollapse 1 q ≠ beadPoint e) : 0 < ∑ i, (regionCollapse 1 q i - beadPoint e i) *
      fderiv ℝ (regionCollapse 1) q (gapVector q) i := by
  have hb : ∀ i, beadPoint e i = 4 * (round (beadPoint e i / 4) : ℝ) := fun i =>
    sub_eq_zero.1 (congrFun (gapVector_beadPoint e) i)
  have hv : ∀ {p : Fin 3 → ℝ}, (∀ i, |p i - beadPoint e i| < 2) → ∀ i,
      gapVector p i = p i - beadPoint e i := fun {p} hp i => by
    rw [hb i]
    exact gapOffset_eq (by rw [← hb i]; exact hp i)
  have hF := hv fun i => (hq i).trans_lt one_lt_two
  have hF' : ContDiff ℝ ∞ (regionCollapse 1) :=
    contDiff_regionCollapse.comp (contDiff_prodMk_right (1 : ℝ))
  have hd := ((hF'.differentiable (by simp) q).hasFDerivAt.hasLineDerivAt
    (gapVector q)).tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      |regionCollapse 1 (q + t • gapVector q) i - beadPoint e i| < 2 := by
    refine nhdsWithin_le_nhds (eventually_all.2 fun i => ?_)
    have hc : Continuous fun t : ℝ =>
        |regionCollapse 1 (q + t • gapVector q) i - beadPoint e i| :=
      (((continuous_apply i).comp (hF'.continuous.comp (by fun_prop))).sub continuous_const).abs
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [zero_smul, add_zero]
    exact (hq i).trans_lt one_lt_two
  refine lt_of_lt_of_le (b := ∑ i, (regionCollapse 1 q i - beadPoint e i) ^ 2) ?_ ?_
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (sub_ne_zero.2 hi)⟩
  · refine ge_of_tendsto (tendsto_finsetSum _ fun i _ =>
      (tendsto_pi_nhds.1 hd i).const_mul _) ?_
    filter_upwards [hev, Ioo_mem_nhdsGT one_pos] with t ht ht'
    refine Finset.sum_le_sum fun i _ => ?_
    have h := sq_le_gapVector_mul (abs_gapVector_le_one fun i => by rw [hF]; exact hq i)
      ht'.1 ht'.2 i
    rw [hF, hv ht] at h
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, le_inv_mul_iff₀ ht'.1, Pi.sub_apply]
    linarith

/-- Over the gap of a bead some multiple of the offsets changes the distance from it under the
collapse by a given amount. -/
theorem exists_sum_fderiv_regionCollapse (hq : ∀ i, |regionCollapse 1 q i - beadPoint e i| ≤ 1)
    (hne : regionCollapse 1 q ≠ beadPoint e) (r : ℝ) :
    ∃ c : ℝ, ∑ i, (regionCollapse 1 q i - beadPoint e i) *
      fderiv ℝ (regionCollapse 1) q (c • gapVector q) i = r := by
  refine ⟨r / ∑ i, (regionCollapse 1 q i - beadPoint e i) *
    fderiv ℝ (regionCollapse 1) q (gapVector q) i, ?_⟩
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (r / _), ← Finset.mul_sum]
  exact div_mul_cancel₀ r (pos_of_regionCollapse_ne hq hne).ne'

/-- Over the gap of a bead some vector changes the distance from the bead. -/
theorem exists_distance_mem_cutGraphs {j : Fin 3}
    {z : (gapDatum len).toShape.Graph j.castSucc l} (hz : z ∈ cutGraphs len l j.castSucc)
    (hq : ∀ i, |z.1.1.2.1 i - beadPoint e i| ≤ 1) (hne : z.1.1.2.1 ≠ beadPoint e) (r : ℝ) :
    ∃ z' : (gapDatum len).toShape.Graph j.castSucc l, z' ∈ cutGraphs len l j.castSucc ∧
      z'.1.1 = z.1.1 ∧ ∑ i, (z.1.1.2.1 i - beadPoint e i) * z'.1.2.2 i = r := by
  fin_cases j
  · obtain ⟨q, -, h₀, h₁, hx, -⟩ := mem_cutGraphs_zero_iff.1 hz
    have hp : regionCollapse 1 q = z.1.1.2.1 := congrArg Prod.snd hx
    rw [← hp] at hq hne ⊢
    obtain ⟨c, hc⟩ := exists_sum_fderiv_regionCollapse hq hne r
    have h := (mem_cutGraphs_zero_iff (len := len) (z := ((z.1.1, _), _))).2
      ⟨q, c • gapVector q, h₀, h₁, by exact hx, rfl, rfl⟩
    exact ⟨_, h, rfl, hc⟩
  · exact absurd hz (Set.notMem_empty z)
  · obtain ⟨v, t, -, ht, h₀, hx, -⟩ := mem_cutGraphs_two_iff.1 hz
    have hp : regionCollapse 1 (strandPoint v t) = z.1.1.2.1 := congrArg Prod.snd hx
    rw [← hp] at hq hne ⊢
    obtain ⟨c, hc⟩ := exists_sum_fderiv_regionCollapse hq hne r
    have h := (mem_cutGraphs_two_iff (z := ((z.1.1, _), _))).2
      ⟨v, t, c * gapOffset (strandPoint v t 2), ht, h₀, by exact hx, rfl, rfl⟩
    have hv : gapVector (strandPoint v t) =
        gapOffset (strandPoint v t 2) • (Pi.single 2 1 : Fin 3 → ℝ) := by
      obtain ⟨h₁, h₂⟩ := gapOffset_strandPoint v t
      ext i
      fin_cases i <;> simp [gapVector, h₁, h₂]
    refine ⟨_, h, rfl, ?_⟩
    simp only [hv, smul_smul, map_smul] at hc
    rw [(hasDerivAt_strandCurve v t).deriv]
    exact hc

end Supplements
