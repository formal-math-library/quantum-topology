/-
Entropy bounds over one interval between surgeries, and non-collapsing.
-/
import Canon.Lemmas.Riemannian.Entropy.EntropyLe
import Canon.Lemmas.Riemannian.Entropy.UpperBound
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityRadius.Doubling
import Canon.Lemmas.RicciFlow.Setting

/-!
# One smooth interval of a flow with surgery

* `Riemannian.Surgery.le_entropy_of_flow`: a bound of the entropy at the start of an interval at
  the scale `τ + (t - t₀)` holds at a later time `t`, the end included, at the scale `τ`.
* `Riemannian.Surgery.exists_mul_pow_le_volume_of_le_entropy`: a bound at the scale `(c r)²`
  gives non-collapsing at the radius `r`.
-/

open scoped Manifold ContDiff ENNReal
open Bundle Set MeasureTheory

namespace Riemannian.Surgery

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Entropy bounds move forward along a smooth interval.** -/
theorem le_entropy_of_flow
    {G : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {t₀ t₁ μ : ℝ}
    (hG : IsRicciFlowOn G (Icc t₀ t₁)) {t : ℝ} (ht : t ∈ Icc t₀ t₁) {τ : ℝ} (hτ : 0 < τ)
    (hμ : ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, u x ∂(Riemannian.volumeMeasure (G t₀)) = 1 →
      μ ≤ Global.entropy (G t₀) (τ + (t - t₀)) u)
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hpos : ∀ x, 0 < φ x)
    (hone : ∫ x, φ x ∂(Riemannian.volumeMeasure (G t)) = 1) :
    μ ≤ Global.entropy (G t) τ φ := by
  have htt : (t - t₀) - -t₀ = t := by ring
  obtain ⟨u, hu, hupos, hu1, hle⟩ := Global.exists_entropy_le (hG.comp_sub (-t₀))
    (t₀ := t - t₀) (fun s hs => show s - -t₀ ∈ Icc t₀ t₁ from
      ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩)
    (by linarith [ht.1]) hτ hφ hpos (by simpa only [htt] using hone)
  simp only [zero_sub, neg_neg, htt] at hu1 hle
  exact (hμ u hu hupos hu1).trans hle

omit M [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **Non-collapsing at one radius from the entropy at one scale.** There are constants `c` and
`C` of the dimension such that, if `|Rm| ≤ r⁻²` on the ball of radius `r`, a bound `μ` of the
entropy at the scale `(c r)²` bounds the volume of the balls of radius `t ≤ r` about its centre
from below by `exp (μ - C) tⁿ`. -/
theorem exists_mul_pow_le_volume_of_le_entropy (n : ℕ) : ∃ c ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ,
    ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
      (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (r μ : ℝ), 0 < r →
      (∀ y ∈ Riemannian.ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹) →
      (∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u → (∀ x, 0 < u x) →
        ∫ x, u x ∂(Riemannian.volumeMeasure g) = 1 → μ ≤ Global.entropy g ((c * r) ^ 2) u) →
      ∀ t ∈ Ioc 0 r, ENNReal.ofReal (Real.exp (μ - C) * t ^ n) ≤
        Riemannian.volumeMeasure g (Riemannian.ball g x t) := by
  obtain ⟨c, hc, L, hL, hcomp⟩ := exists_volume_ball_mul_pow_le n
  refine ⟨c, hc, L * 2 ^ n * (4 * cutoffConst ^ 2 + (n : ℝ) ^ 2 + 3) + Real.log 2 -
    (n : ℝ) / 2 * Real.log (4 * Real.pi) - n - Real.log ((c / 2) ^ n / L),
    fun {M} _ _ _ _ _ _ _ g x r μ hr hRm hμ t ht => ?_⟩
  set s := c * r with hs_def
  have hs : 0 < s := mul_pos hc.1 hr
  have hsr : s ≤ r := mul_le_of_le_one_left hr.le hc.2
  obtain ⟨ψ, hψ, hψI, hψ1, hψsupp, hψd⟩ := exists_contMDiff_cutoff_ball_gradInner g x hs
  obtain ⟨φ, hφ, hpos, hone, hW⟩ := Global.exists_entropy_le_of_cutoff g x (K := cutoffConst)
    (A := (n : ℝ) ^ 2) (L := L * 2 ^ n) hs (sq_nonneg _) (by positivity) hψ
    (fun y => (hψI y).1) (fun y => (hψI y).2) hψ1
    (fun y hy => by_contra fun h => hy (hψsupp (subset_tsupport ψ h))) hψd
    (fun y hy => (Global.abs_scal_le g y).trans <| by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ((hRm y (ball_subset_ball g x hsr hy)).trans ?_)
        (sq_nonneg _)
      gcongr)
    (by
      have h := hcomp g x r hr hRm (s / 2) ⟨half_pos hs, le_rfl⟩
      rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at h
      exact le_of_mul_le_mul_right (h.trans_eq (by ring)) (pow_pos hs n))
  have hlog := (hμ φ hφ hpos hone).trans hW
  set m := Riemannian.volumeMeasure g
  have : IsFiniteMeasure m := isFiniteMeasure_volumeMeasure g
  have hV : 0 < m.real (Riemannian.ball g x s) :=
    ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g (isOpen_ball g x s)
      ⟨x, mem_ball_self g x hs⟩).ne' (measure_ne_top m _)
  set C₁ := L * 2 ^ n * (4 * cutoffConst ^ 2 + (n : ℝ) ^ 2 + 3) + Real.log 2 -
    (n : ℝ) / 2 * Real.log (4 * Real.pi) - n
  have hb : Real.exp (μ - C₁) * s ^ n ≤ m.real (Riemannian.ball g x s) := by
    rw [← le_div_iff₀ (pow_pos hs n), ← Real.exp_log (div_pos hV (pow_pos hs n))]
    exact Real.exp_le_exp.2 (by linarith)
  have hk : 0 < (c / 2) ^ n / L := div_pos (pow_pos (half_pos hc.1) n) hL
  rw [show μ - (C₁ - Real.log ((c / 2) ^ n / L)) = μ - C₁ + Real.log ((c / 2) ^ n / L) by ring,
    Real.exp_add, Real.exp_log hk]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_toReal_le
  rw [← measureReal_def]
  have he := Real.exp_pos (μ - C₁)
  rcases le_total t (s / 2) with hts | hts
  · have h := hcomp g x r hr hRm t ⟨ht.1, hts⟩
    rw [mul_comm (Real.exp _) _, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hL]
    refine le_of_mul_le_mul_right ?_ (pow_pos hs n)
    calc (c / 2) ^ n * (Real.exp (μ - C₁) * t ^ n) * s ^ n
        ≤ 1 * (Real.exp (μ - C₁) * s ^ n * t ^ n) := by
          rw [show (c / 2) ^ n * (Real.exp (μ - C₁) * t ^ n) * s ^ n =
            (c / 2) ^ n * (Real.exp (μ - C₁) * s ^ n * t ^ n) by ring]
          gcongr
          · exact mul_nonneg (mul_nonneg he.le (pow_nonneg hs.le n)) (pow_nonneg ht.1.le n)
          · exact pow_le_one₀ (by linarith [hc.1]) (by linarith [hc.2])
      _ ≤ m.real (Riemannian.ball g x s) * t ^ n := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hb (pow_nonneg ht.1.le n)
      _ ≤ L * s ^ n * m.real (Riemannian.ball g x t) := h
      _ = _ := by ring
  · have h := hcomp g x r hr hRm (s / 2) ⟨half_pos hs, le_rfl⟩
    have hmono : m.real (Riemannian.ball g x (s / 2)) ≤ m.real (Riemannian.ball g x t) :=
      measureReal_mono (ball_subset_ball g x hts) (measure_ne_top m _)
    rw [mul_comm (Real.exp _) _, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hL]
    refine le_of_mul_le_mul_right ?_ (pow_pos hs n)
    calc (c / 2) ^ n * (Real.exp (μ - C₁) * t ^ n) * s ^ n
        ≤ (c / 2) ^ n * (Real.exp (μ - C₁) * r ^ n) * s ^ n := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 n) he.le)
            (pow_nonneg (half_pos hc.1).le n)) (pow_nonneg hs.le n)
      _ = Real.exp (μ - C₁) * s ^ n * (s / 2) ^ n := by rw [hs_def, div_pow, div_pow, mul_pow]; ring
      _ ≤ m.real (Riemannian.ball g x s) * (s / 2) ^ n :=
          mul_le_mul_of_nonneg_right hb (pow_nonneg (half_pos hs).le n)
      _ ≤ L * s ^ n * m.real (Riemannian.ball g x (s / 2)) := h
      _ ≤ L * s ^ n * m.real (Riemannian.ball g x t) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring

end Riemannian.Surgery
