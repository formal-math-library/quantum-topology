/-
Bounds by powers of the scalar curvature from a rate at spatial maxima.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The scheme of the Bernstein estimates on a pinched flow

* `Riemannian.Global.scal_chart_ge`, `tfSq_chart_le`, `sqrt_curvatureNormSq_chart_le`: the bounds
  of a pinched flow, read in a chart.
* `Riemannian.Coord.hasDerivWithinAt_combination`: the derivative in time of
  `f + N (R + K) h - A R ^ p`.
* `Riemannian.Global.IsPinchedFlow.exists_le_rpow_of_rate`: if in the charts the rate of this
  combination is bounded where its Laplacian is nonpositive, then `f ≤ C R ^ p`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

/-- The derivative in time of the Bernstein combination. -/
theorem Coord.hasDerivWithinAt_combination {f h r : ℝ → ℝ} {f' h' r' : ℝ} {I : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f f' I s) (hh : HasDerivWithinAt h h' I s)
    (hr : HasDerivWithinAt r r' I s) (hpos : 0 < r s) (N A K p : ℝ) :
    HasDerivWithinAt (fun t => f t + N * ((r t + K) * h t) - A * r t ^ p)
      (f' + N * (r' * h s + (r s + K) * h') - A * (p * r s ^ (p - 1) * r')) I s :=
  (hf.add (((hr.add_const K).mul hh).const_mul N)).sub
    ((hr.rpow_const (p := p) (Or.inl hpos.ne')).congr_deriv (by ring) |>.const_mul A)

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {T ρ d C t : ℝ}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The lower bound of the scalar curvature in a chart. -/
theorem scal_chart_ge (h : IsPinchedFlow g T ρ d C)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (ht : t ∈ Ico 0 T) (hy : y ∈ e.target) :
    ρ ≤ Coord.scal (chartMetric (g t).inner e) y := by
  have h1 := h.rho_le_scal t ht (e.symm y)
  rwa [scal_eq (g t) he (e.map_target hy), e.right_inv hy] at h1

/-- The bound on the traceless Ricci tensor in a chart. -/
theorem tfSq_chart_le (h : IsPinchedFlow g T ρ d C)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (ht : t ∈ Ico 0 T) (hy : y ∈ e.target) :
    Coord.tfSq (chartMetric (g t).inner e) y ≤
      max C 0 * Coord.scal (chartMetric (g t).inner e) y ^ (2 - d) := by
  have h1 := h.tfSq_le t ht (e.symm y)
  rw [tfSq_eq (g t) he (e.map_target hy), scal_eq (g t) he (e.map_target hy),
    e.right_inv hy] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (h.rho_pos.le.trans (scal_chart_ge h he ht hy)) _))

/-- The bound on the curvature tensor in a chart. -/
theorem sqrt_curvatureNormSq_chart_le (h : IsPinchedFlow g T ρ d C)
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (ht : t ∈ Ico 0 T) (hy : y ∈ e.target) :
    √(curvatureNormSq (chartMetric (g t).inner e) y) ≤
      max C 0 * Coord.scal (chartMetric (g t).inner e) y := by
  have h1 := h.curvatureNorm_le t ht (e.symm y)
  rw [curvatureNorm_eq_sqrt (g t) he (e.map_target hy), scal_eq (g t) he (e.map_target hy),
    e.right_inv hy] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (h.rho_pos.le.trans (scal_chart_ge h he ht hy)))

variable [CompactSpace M]

/-- **The scheme.** Let `φ`, `ψ ≥ 0` be given in charts by `Φ`, `Ψ`, smooth in time and space. If
the rate of `Φ + N (R + K) Ψ - A R ^ p` is at most `B` wherever its Laplacian is nonpositive,
then `φ ≤ C' R ^ p`. -/
theorem IsPinchedFlow.exists_le_rpow_of_rate (h : IsPinchedFlow g T ρ d C) {φ ψ : ℝ → M → ℝ}
    (Φ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) →
      ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hΦ : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Φ e q.1 q.2) (Ico 0 T ×ˢ e.target))
    (hΨ : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => Ψ e q.1 q.2) (Ico 0 T ×ˢ e.target))
    (hφ : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ Ico 0 T, ∀ z ∈ e.source,
      φ s z = Φ e s (e z))
    (hψ : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ Ico 0 T, ∀ z ∈ e.source,
      ψ s z = Ψ e s (e z))
    (hψ0 : ∀ s ∈ Ico 0 T, ∀ z, 0 ≤ ψ s z) {N A K B p : ℝ} (hN : 0 ≤ N) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hp : 0 ≤ p)
    (hrate : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ Ioo 0 T, ∀ y ∈ e.target,
      ∀ f' h' r' : ℝ, HasDerivWithinAt (fun r => Φ e r y) f' (Ico 0 T) s →
      HasDerivWithinAt (fun r => Ψ e r y) h' (Ico 0 T) s →
      r' = Coord.lap (chartMetric (g s).inner e) (Coord.scal (chartMetric (g s).inner e)) y +
        2 * Coord.tensorInner (chartMetric (g s).inner e) (Coord.ric (chartMetric (g s).inner e))
          (Coord.ric (chartMetric (g s).inner e)) y →
      Coord.lap (chartMetric (g s).inner e)
        (fun z => Φ e s z + N * ((Coord.scal (chartMetric (g s).inner e) z + K) * Ψ e s z)
          - A * Coord.scal (chartMetric (g s).inner e) z ^ p) y ≤ 0 →
      f' + N * (r' * Ψ e s y + (Coord.scal (chartMetric (g s).inner e) y + K) * h')
        - A * (p * Coord.scal (chartMetric (g s).inner e) y ^ (p - 1) * r') ≤ B) :
    ∃ C', 0 ≤ C' ∧ ∀ t ∈ Ico 0 T, ∀ x, φ t x ≤ C' * scal (g t) x ^ p := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨0, le_rfl, fun t ht => absurd (ht.1.trans_lt ht.2) hT.not_gt⟩
  have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  let F : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) →
      ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun e s z =>
    Φ e s z + N * ((Coord.scal (chartMetric (g s).inner e) z + K) * Ψ e s z)
      - A * Coord.scal (chartMetric (g s).inner e) z ^ p
  let u : ℝ → M → ℝ := fun s x =>
    φ s x + N * ((scal (g s) x + K) * ψ s x) - A * scal (g s) x ^ p
  have hF : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F e q.1 q.2) (Ico 0 T ×ˢ e.target) := fun e he => by
    have hs := (h.flow.isMetricFamilyOn_chart he).contDiffOn_scal
    exact ((hΦ e he).add (contDiffOn_const.mul ((hs.add contDiffOn_const).mul (hΨ e he)))).sub
      (contDiffOn_const.mul (hs.rpow_const_of_ne fun q hq =>
        (h.rho_pos.trans_le (scal_chart_ge h he hq.1 hq.2)).ne'))
  have hu : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ Ico 0 T, ∀ z ∈ e.source,
      u s z = F e s (e z) := fun e he s hs z hz => by
    simp only [u, F, hφ e he s hs z hz, hψ e he s hs z hz, scal_eq (g s) he hz]
  have hcont : Continuous (u 0) :=
    (continuousOn_of_chart (fun e he => (hF e he).continuousOn) hu).comp_continuous
      (f := fun z : M => ((0 : ℝ), z)) (by fun_prop) fun z => ⟨h0T, mem_univ _⟩
  obtain ⟨A₀, hA₀⟩ := (isCompact_range hcont).bddAbove
  obtain ⟨D, hD⟩ : ∃ D, D = max A₀ 0 + max B 0 * T := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) hT.le)
  refine ⟨A + D * ρ ^ (-p), add_nonneg hA (mul_nonneg hD0 (Real.rpow_nonneg h.rho_pos.le _)),
    fun t ht x => ?_⟩
  have key : u t x ≤ A₀ + max B 0 * t := by
    refine le_add_mul_of_chart (g := g) F hF hu ?_ (fun z => hA₀ (mem_range_self z)) ht x
    intro e he s hs y hy D hD _ hlap
    have hs' : s ∈ Ico 0 T := Ioo_subset_Ico_self hs
    have hfl := h.flow.isFlowOn_chart he
    have hf := (Coord.differentiableWithinAt_time (hΦ e he) hs' hy).hasDerivWithinAt
    have hh := (Coord.differentiableWithinAt_time (hΨ e he) hs' hy).hasDerivWithinAt
    have hr := hfl.hasDerivWithinAt_scal h.flow.ordConnected h.flow.nontrivial hs' hy
    have hc := Coord.hasDerivWithinAt_combination hf hh hr
      (h.rho_pos.trans_le (scal_chart_ge h he hs' hy)) N A K p
    rw [((h.flow.isMetricFamilyOn_chart he).uniqueDiffWithinAt hs').eq_deriv _ hD hc]
    exact (hrate e he s hs y hy _ _ _ hf hh rfl hlap).trans (le_max_left _ _)
  have hR : ρ ≤ scal (g t) x := h.rho_le_scal t ht x
  have hR0 : 0 < scal (g t) x := h.rho_pos.trans_le hR
  have hφle : φ t x ≤ D + A * scal (g t) x ^ p := by
    have : 0 ≤ N * ((scal (g t) x + K) * ψ t x) :=
      mul_nonneg hN (mul_nonneg (by linarith) (hψ0 t ht x))
    have : max B 0 * t ≤ max B 0 * T := mul_le_mul_of_nonneg_left ht.2.le (le_max_right _ _)
    have : A₀ ≤ max A₀ 0 := le_max_left _ _
    simp only [u] at key
    linarith
  have h1 : (1 : ℝ) ≤ ρ ^ (-p) * scal (g t) x ^ p := by
    rw [Real.rpow_neg h.rho_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos h.rho_pos _)]
    exact Real.rpow_le_rpow h.rho_pos.le hR hp
  linarith [mul_le_mul_of_nonneg_left h1 hD0]

end Global

end Riemannian
