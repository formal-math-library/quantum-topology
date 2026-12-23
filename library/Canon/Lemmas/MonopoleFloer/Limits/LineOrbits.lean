/-
Lines of triples and the distance of their orbits.
-/
import Canon.Lemmas.MonopoleFloer.Limits.OrbitPoints
import Canon.Lemmas.MonopoleFloer.Limits.TrajectoryLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LocalRegularity

/-!
# Lines and their orbits

The orbits of triples under constant gauge transformations are points of a pseudometric space.
Bounds and limits of lines of triples there and in all orders are compared.

## Main results

* `MonopoleFloer.exists_norm_le_of_isBounded`: triples with bounded orbits are bounded.
* `MonopoleFloer.eventually_exists_norm_sub_rotate_lt`: **uniform convergence** of the orbits is
  uniform convergence in every order up to rotations, if there are bounds in every order.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SemilinearFlow (IsCircleAction orbitDist_le rotate)
open FurtherProofs.InstantonKnot (norm_embed_sq_le)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- Lines on the blow-up may be translated. -/
theorem IsRatedLine.comp_const_add {q p : Field Y → Field Y} {A L : ℝ}
    {v w : ℝ → FrameFields e.isFrame SpinorPair} (h : IsRatedLine u q A L p v w) (s : ℝ) :
    IsRatedLine u q A L p (fun t => v (s + t)) fun t => w (s + t) where
  isSmoothFamily := h.isSmoothFamily.comp
    ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  hasDerivAt t y _ := (h.hasDerivAt (s + t) y trivial).comp_const_add s t
  radius_nonneg t := h.radius_nonneg (s + t)
  coe_eq t := h.coe_eq (s + t)
  isFiniteLine := by
    simpa only [add_comm s] using h.isFiniteLine.comp_add_right s fun t _ => trivial
  abs_rate_le t := h.abs_rate_le (s + t)

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Paths in Coulomb gauge may be translated. -/
theorem IsCoulombPath.comp_add_const {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ}
    {v : ℝ → FrameFields e.isFrame SpinorPair} (h : IsCoulombPath u γ θ v) (s : ℝ) :
    IsCoulombPath u (fun t => γ (t + s)) (fun t => θ (t + s)) fun t => v (t + s) where
  contMDiff := h.contMDiff.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  coe_eq t := by
    rw [h.coe_eq]
    refine congrArg (fun f => extendedSection (f, _)) (funext fun y => congrArg Neg.neg ?_)
    exact (deriv_comp_add_const (fun s => θ s y) s t).symm

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι : Type}
  {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))} {lam : ι → ℝ}
  {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {hJ : IsCircleAction b lam J}

/-- The orbits along a line are continuous. -/
theorem continuous_orbitPoint (hj : IsJetScale hT) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t)) :
    Continuous fun t => orbitPoint hJ hT (v t) :=
  continuous_iff_continuousAt.2 fun t => tendsto_orbitPoint hJ
    ((hj.continuous_embed hv 2).tendsto t)

/-- Triples with bounded orbits are bounded. -/
theorem exists_norm_le_of_isBounded {α : Type*} {x : α → FrameFields e.isFrame SpinorPair}
    (h : Bornology.IsBounded (range fun n => orbitPoint hJ hT (x n))) : ∃ M, ∀ n, ‖x n‖ ≤ M := by
  obtain ⟨C, hC⟩ := h.subset_closedBall (orbitPoint hJ hT 0)
  refine ⟨‖hT.inclusion ^ 2‖ * C, fun n => ?_⟩
  have h1 : ‖hT.embed 2 (x n)‖ ≤ C := by
    have h1 : dist (orbitPoint hJ hT (x n)) (orbitPoint hJ hT 0) = ‖hT.embed 2 (x n)‖ := by
      rw [SemilinearFlow.OrbitSpace.dist_def]
      simp [orbitPoint, SemilinearFlow.orbitDist]
    exact h1 ▸ hC (mem_range_self n)
  have h2 : (hT.inclusion ^ 2) (hT.embed 2 (x n)) = x n := hT.inclusion_pow_embed 0 2 (x n)
  rw [← Completion.norm_coe, ← h2]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))

/-- Orbits of lines that converge converge. -/
theorem tendstoLocallyUniformly_orbitPoint {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    {w : ℝ → FrameFields e.isFrame SpinorPair}
    (h : TendstoLocallyUniformly (fun n t => hT.embed 2 (v n t)) (fun t => hT.embed 2 (w t))
      atTop) : TendstoLocallyUniformly (fun n t => orbitPoint hJ hT (v n t))
        (fun t => orbitPoint hJ hT (w t)) atTop := by
  refine Metric.tendstoLocallyUniformly_iff.2 fun r hr t => ?_
  obtain ⟨U, hU, h1⟩ := Metric.tendstoLocallyUniformly_iff.1 h r hr t
  refine ⟨U, hU, h1.mono fun n hn s hs => ((orbitDist_le _ _ 0).trans_eq ?_).trans_lt (hn s hs)⟩
  simp [orbitPoint, dist_eq_norm]

/-- **Lines whose orbits converge uniformly** do so in every order, if they are bounded in every
order. -/
theorem eventually_exists_norm_sub_rotate_lt (hu0 : ∀ x, u x ≠ 0)
    (hR : ∀ v : FrameFields e.isFrame SpinorPair, ∃ w : FrameFields e.isFrame SpinorPair,
      ⇑w = extendedSection (0, orbitDirection e.isFrame u (extendedSection.symm ⇑v).2 1) ∧
        ∀ n, J (hT.embed n v) = hT.embed n w)
    {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair} {v' : ℝ → FrameFields e.isFrame SpinorPair}
    (h : TendstoUniformly (fun n t => orbitPoint hJ hT (v n t)) (fun t => orbitPoint hJ hT (v' t))
      atTop) (hb : ∀ m, ∃ M, ∀ᶠ n in atTop, ∀ t, ‖hT.embed m (v n t)‖ ≤ M)
    (hlim : ∀ m t, Tendsto (fun n => hT.embed m (v n t)) atTop (𝓝 (hT.embed m (v' t))))
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ t, ∃ α, ‖hT.embed m (v n t) - rotate J α (hT.embed m (v' t))‖ < r := by
  obtain ⟨M, hM⟩ := hb (2 * m)
  have hM' (t : ℝ) : ‖hT.embed (2 * m) (v' t)‖ ≤ M :=
    le_of_tendsto (hlim _ t).norm (hM.mono fun n hn => hn t)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  set C := ‖hT.inclusion ^ 2‖
  have hη : 0 < r ^ 2 / (C * (2 * M) + 1) := by positivity
  filter_upwards [hM, Metric.tendstoUniformly_iff.1 h _ hη] with n hvn hnt t
  obtain ⟨α, hα⟩ := SemilinearFlow.exists_norm_sub_rotate_lt
    ((dist_comm _ _).trans_lt (hnt t) : dist (orbitPoint hJ hT (v n t)) _ < _)
  change ‖hT.embed 2 (v n t) - rotate J α (hT.embed 2 (v' t))‖ < _ at hα
  have h1 (j : ℕ) := rotate_embed hu0 hR j α (v' t)
  refine ⟨α, ?_⟩
  have h2 : ‖rotate J α (hT.embed (2 * m) (v' t))‖ ≤ M := (hJ.norm_rotate _ _).trans_le (hM' t)
  rw [h1] at hα h2 ⊢
  rw [← map_sub] at hα ⊢
  set z := v n t - turnFields hn hu0 (const_mem_gaugeGroup (Complex.norm_exp_ofReal_mul_I α)) (v' t)
  have h3 : ‖hT.embed (2 * m) z‖ ≤ 2 * M := by
    rw [map_sub, two_mul M]
    exact (norm_sub_le _ _).trans (add_le_add (hvn t) h2)
  have h4 : ‖z‖ ≤ C * ‖hT.embed 2 z‖ := by
    have h4 : (hT.inclusion ^ 2) (hT.embed 2 z) = z := hT.inclusion_pow_embed 0 2 z
    rw [← Completion.norm_coe, ← h4]
    exact ContinuousLinearMap.le_opNorm _ _
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ((norm_embed_sq_le m z).trans_lt
    ((mul_le_mul h4 h3 (norm_nonneg _) (by positivity)).trans_lt ?_))
  rw [lt_div_iff₀ (by positivity)] at hα
  nlinarith [norm_nonneg (hT.embed 2 z)]

end MonopoleFloer
