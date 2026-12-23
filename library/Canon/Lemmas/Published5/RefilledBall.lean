/-
A Ricci flow in which a ball is cut out of a flat manifold and filled in again.
-/
import Canon.Lemmas.Published5.CutBall
import Canon.Lemmas.Published5.Diameter
import Canon.Lemmas.Published5.FlatFlow
import Canon.Lemmas.Published5.HalfVolume
import Canon.Lemmas.Published5.SurgeryFlow
import Canon.Published5.RicciSurgery.Noncollapsed

/-!
# A ball is cut out of a flat manifold and filled in again

* `Published5.exists_isNoncollapsed_refilled`: a Ricci flow with surgery of a closed flat manifold,
  in which a ball is cut out and filled in again. The large balls about the points of the new cap
  have a small volume, but they have met the surgery, and the flow is noncollapsed.
-/

open scoped Manifold ContDiff
open MeasureTheory Metric Set TopologicalSpace

universe u

namespace Published5

open RicciSurgery Riemannian

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}

/-- A closed flat manifold does not change in the Ricci flow. At some time a ball is cut out of it
and filled in again. After that the balls that are the whole manifold have met this surgery, and the
flow is noncollapsed on a scale on which these balls are collapsed. -/
theorem exists_isNoncollapsed_refilled (hg : HasConstantCurvature g 0) :
    ∃ (F : SurgeryFlow.{u}) (κ ρ : ℝ), F.IsNoncollapsed κ ρ ∧ ∃ (j : Fin (F.card + 1))
      (t : Icc (F.start j) (F.finish j)) (x : F.carrier j), ∃ r ∈ Ioc 0 ρ, F.start 0 ≤ t - r ^ 2 ∧
        (∀ i s z, curvatureNorm (F.metric i s) z ≤ (r ^ 2)⁻¹) ∧
          Riemannian.volumeMeasure (F.metric j t) (Riemannian.ball (F.metric j t) x r) <
            ENNReal.ofReal (κ * r ^ 3) := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have := isFiniteMeasure_volumeMeasure g
  obtain ⟨D, hD, hDg⟩ := exists_ball_eq_univ g
  obtain ⟨κ₀, hκ₀, hvol⟩ := exists_mul_pow_le_volume g hD
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  have hR (y : M) (r : ℝ) : curvatureNorm g y ≤ (r ^ 2)⁻¹ := by
    rw [hg.curvatureNorm_eq, abs_zero, mul_zero]
    positivity
  -- the volume of `M`
  set V := (Riemannian.volumeMeasure g univ).toReal
  have hV : Riemannian.volumeMeasure g univ = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hVD : κ₀ * D ^ 3 ≤ V := by
    have h := hvol x₀ D ⟨hD, le_rfl⟩
    rwa [hDg, hV, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
  -- the balls of radius at least `R` are the whole manifold, and they are the most collapsed ones
  obtain ⟨R, hDR, hVR⟩ : ∃ R, D ≤ R ∧ V ≤ κ₀ * R ^ 3 := by
    have h1 : 1 ≤ V / (κ₀ * D ^ 3) := (one_le_div₀ (by positivity)).2 hVD
    refine ⟨D * (V / (κ₀ * D ^ 3)), le_mul_of_one_le_right hD.le h1, ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ h1 three_ne_zero)
      (mul_pos hκ₀ (pow_pos hD 3)).le
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    rwa [mul_pow, ← mul_assoc]
  have hR0 : 0 < R := hD.trans_le hDR
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hVD
  have hκ : 0 < V / R ^ 3 := by positivity
  have hball (x : M) (r : ℝ) (hr : r ∈ Ioc 0 R) : ENNReal.ofReal (V / R ^ 3 * r ^ 3) ≤
      Riemannian.volumeMeasure g (Riemannian.ball g x r) := by
    rcases le_total r D with h | h
    · refine (ENNReal.ofReal_le_ofReal ?_).trans (hvol x r ⟨hr.1, h⟩)
      gcongr
      · exact pow_nonneg hr.1.le 3
      · exact (div_le_iff₀ (pow_pos hR0 3)).2 hVR
    · rw [eq_univ_of_univ_subset ((hDg x).ge.trans (ball_subset_ball g x h)), hV]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hR0 3)]
      gcongr
      · exact hr.1.le
      · exact hr.2
  -- a ball is cut out and filled in again
  obtain ⟨ρ, K, e, c, hc⟩ := exists_isCapped_of_nonempty M (Fin 1)
  have hK : c.symm 0 ∉ K := fun h => by
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ c.target :=
      (hc.cap_target 0).ge (Metric.mem_ball_self (one_pos.trans hc.one_lt))
    refine (hc.compl_range.ge (mem_iUnion.2 ⟨0, c.map_target h0, ?_⟩)) ⟨⟨_, h⟩, rfl⟩
    rw [mem_preimage, c.right_inv h0]
    exact mem_closedBall_self zero_le_one
  have h0 : 0 < R ^ 2 := pow_pos hR0 2
  have h1 : R ^ 2 < 2 * R ^ 2 := by linarith
  let F : SurgeryFlow.{u} := .cons (isRicciFlowOn_of_flat hg h0)
    (.ofFlow (isRicciFlowOn_of_flat hg h1)) rfl (φ := (Subtype.val : K → M)) ⟨1, ρ, _, _, hc⟩
    fun _ _ _ => rfl
  refine ⟨F, V / R ^ 3, 5 / 4 * R, ⟨hκ, fun j t x r hr H => ?_⟩, Fin.succ (0 : Fin 1),
    ⟨2 * R ^ 2, h1.le, le_rfl⟩, x₀, 5 / 4 * R, ⟨by positivity, le_rfl⟩, ?_, fun i s z => ?_, ?_⟩
  · have hrR : r ≤ R := by
      by_contra! hRr
      have h2 : R ^ 2 < r ^ 2 := pow_lt_pow_left₀ hRr hR0.le two_ne_zero
      have h3 : (t : ℝ) - r ^ 2 ∈ Icc (t - r ^ 2) (t : ℝ) :=
        left_mem_Icc.2 (sub_le_self _ (sq_nonneg r))
      induction j using Fin.cases with
      | zero =>
        obtain ⟨i, z, hs, -⟩ := H x (mem_ball_self g x hr.1) _ h3
        have h4 : 0 ≤ F.start i := by
          induction i using Fin.cases
          exacts [le_rfl, h0.le]
        have h5 : (t : ℝ) ≤ R ^ 2 := t.2.2
        exact h2.not_ge ((sub_nonneg.1 (h4.trans hs.1)).trans h5)
      | succ j =>
        obtain ⟨i, z, hs, hz, -⟩ := H (c.symm 0)
          (ball_subset_ball g x (hDR.trans hRr.le) ((hDg x).ge trivial)) _ h3
        obtain ⟨q, hq⟩ : ∃ q : F.Point, q = ⟨j.succ, c.symm 0⟩ := ⟨_, rfl⟩
        rw [← hq] at hz
        have h5 : (t : ℝ) ≤ 2 * R ^ 2 := t.2.2
        cases hz with
        | refl =>
          cases hq
          have h4 : R ^ 2 ≤ (t : ℝ) - r ^ 2 := hs.1
          linarith
        | @next i' y h =>
          obtain ⟨h4, h6⟩ := Sigma.mk.inj hq
          obtain rfl := Fin.succ_injective _ h4
          obtain rfl : i' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact hK (eq_of_heq h6 ▸ y.2)
    induction j using Fin.cases
    exacts [hball x r ⟨hr.1, hrR⟩, hball x r ⟨hr.1, hrR⟩]
  · change (0 : ℝ) ≤ 2 * R ^ 2 - (5 / 4 * R) ^ 2
    linarith
  · induction i using Fin.cases
    exacts [hR z _, hR z _]
  · refine lt_of_le_of_lt ((measure_mono (subset_univ _)).trans_eq hV)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    rw [mul_pow, mul_left_comm, div_mul_cancel₀ _ (by positivity)]
    linarith

end Published5
