/-
Trajectories on the blow-up whose points at one time converge.
-/
import Canon.Lemmas.Manifold.FrameHodge.SupBound
import Canon.Lemmas.MonopoleFloer.Limits.LimitTrajectories
import Canon.Lemmas.MonopoleFloer.Limits.SlabLimits
import Canon.Lemmas.MonopoleFloer.Limits.Trajectories
import Canon.Lemmas.MonopoleFloer.Limits.Windows
import Canon.Lemmas.MonopoleFloer.PathSections.Unique
import Canon.Lemmas.MonopoleFloer.Push.PairsBelow
import Canon.Lemmas.MonopoleFloer.Push.PointLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnedLimits

/-!
# Trajectories through converging points

Trajectories on the blow-up with one bound for the energies and the rates are lines in Coulomb
gauge, which subconverge to a line.  If their points at one time converge to a point of a
trajectory, then the line belongs to this trajectory up to a gauge transformation, and therefore the
trajectories converge to it with all derivatives over bounded intervals.

## Main result

* `MonopoleFloer.TendsToPair.tendsToPath_toPair`: **trajectories through converging points**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer (cylinderFrame)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- The triples of a path in Coulomb gauge as a path in a gauge which depends on the time. -/
theorem IsCoulombPath.cylinderTriple_eq {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
    {γ : ℝ → BlownUp Y} {θ : ℝ → Y → ℝ} {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : IsCoulombPath u γ θ v) :
    cylinderTriple v = slabField (phaseTime fun t y => 2 * θ t y)
      (turnPath e.isFrame u (fun t y => 2 * θ t y) 1 fun t => (γ t).toPair) := by
  have h (t : ℝ) : phaseTurn (fun t y => 2 * θ t y) 1 t =
      fun y => Complex.exp (θ t y * Complex.I) := funext fun y => by simp [phaseTurn]
  unfold cylinderTriple
  congr 1
  · funext t y
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply]
    simp [phaseTime]
  · funext t
    rw [hv.coe_eq, LinearEquiv.symm_apply_apply, turnPath, h, toPair_gauge]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y} (hq : IsTame he u q)

include hu hu0 hq

/-- **Trajectories through converging points** converge with all derivatives, if their energies and
rates are bounded. -/
theorem TendsToPair.tendsToPath_toPair
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) {A L : ℝ}
    {a b : ℕ → CriticalClass he u q} {γ : ℕ → ℝ → BlownUp Y}
    (hγ : ∀ n, IsTrajectory he u q (a n) (b n) (γ n))
    (hA : ∀ n s t, ∫ τ in s..t, fieldNorm e 0 (gradient he u q (γ n τ).blowDown) ^ 2 ≤ A)
    (hL : ∀ n t, |rate he u q (γ n t)| ≤ L) {a' b' : CriticalClass he u q} {γ₀ : ℝ → BlownUp Y}
    (hγ₀ : IsTrajectory he u q a' b' γ₀) (h : TendsToPair e (fun n => γ n 0) (γ₀ 0)) :
    FurtherProofs.MonopoleKnot.TendsToPath e univ (fun n t => (γ n t).toPair)
      fun t => (γ₀ t).toPair := by
  obtain ⟨o, e, rfl⟩ := Manifold.FrameHodge.exists_orientedFrame he
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT : SolvableOperator (freeOperator (he := e.isFrame) hn) :=
    solvableOperator_freeOperator hu hu0 hn
  obtain ⟨Q, hQ⟩ := exists_tendsToPerturbation hu hu0 ℝ q
  obtain ⟨ι, β, lam, J, N, hF⟩ := exists_isCoulombFlow hu hu0 (hT := hT) hq Q 1
  obtain ⟨B, hB⟩ := hq.linear_bound
  obtain ⟨M, hM⟩ := exists_isCoulombPath_norm_le hu hu0 (hT := hT) A B
  choose θ v w c d x x' hv hvw hw hwn _ _ _ _ _ using
    fun n => hM q hq hB _ _ (γ n) (hγ n) (hA n)
  have hr (n : ℕ) : IsRatedLine u q M L q (v n) (w n) := ⟨hvw n, hw n, fun t => by
    rw [(hv n).pairPoint_eq hn hu0 (hγ n).2.1,
      rate_gauge hu hu0 hq ((hv n).mem_gaugeGroup t) ((hγ n).2.1 t).1]
    exact hL n t⟩
  -- the lines are bounded at time zero
  obtain ⟨R, hR⟩ : ∃ R, ∀ n, ‖v n 0‖ ≤ R := by
    obtain ⟨D, hD⟩ := (h.tendsto_fieldNorm_blowDown e.isFrame (fun n => ((hγ n).2.1 0).1)
      (hγ₀.2.1 0).1 0).bddAbove_range
    refine ⟨2 * (fieldNorm e.toFun 0 (γ₀ 0).blowDown + D) + M + 1, fun n => ?_⟩
    have h1 := hwn n 0
    have h2 := (hvw n).norm_sub_eq_one 0
    have h3 := norm_le_norm_add_norm_sub' (v n 0) (w n 0)
    have h4 := hD (mem_range_self n)
    have h5 := isSmoothField_blowDown (hγ₀.2.1 0).1
    have h6 := fieldNorm_add_le e.isFrame 0 h5
      (isSmoothField_sub (isSmoothField_blowDown ((hγ n).2.1 0).1) h5)
    rw [add_sub_cancel] at h6
    linarith
  have hs {a b : CriticalClass e.isFrame u q} {γ : ℝ → BlownUp Y}
      (hγ : IsTrajectory e.isFrame u q a b γ) : IsSmoothFamily fun t => (γ t).toPair :=
    ⟨hγ.1.1.1, ((contDiff_const.add hγ.1.2).contMDiff.comp contMDiff_fst).smul hγ.1.1.2⟩
  refine fun s _ t _ k => tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, v', w', hv', hlim⟩ := exists_subseq_isRatedLine hu hu0 hq hQ (hT := hT)
    (fun n => hr (ns n)) fun n => hR (ns n)
  obtain ⟨γ', θ', a₁, b₁, -, -, -, -, hγv', -, -, hγ', -⟩ :=
    hv'.exists_isTrajectory hu hu0 hq hF hc
  -- the paths converge after gauge transformations of the slice
  set l := min (min s t) 0 - 1
  set r := max (max s t) 1 + 1
  have h0 : q + Q.map 0 = q := by rw [map_zero, add_zero]
  have h1 : (1 : Y → ℂ) ∈ gaugeGroup Y := ⟨contMDiff_const, fun _ => norm_one⟩
  have h2 := tendsToPath_of_turnPath e.isFrame hu hu0 (fun n => hs (hγ (ns (φ n)))) (hs hγ')
    (θ := fun n t y => 2 * θ (ns (φ n)) t y) (θ' := fun t y => 2 * θ' t y)
    (fun n => contMDiff_const.mul (hv _).contMDiff) (contMDiff_const.mul hγv'.contMDiff)
    (fun k K hK => by
      simp only [← (hv _).cylinderTriple_eq, ← hγv'.cylinderTriple_eq]
      exact hF.tendsto_sobolevSize_cylinderTriple (ε := 0) hu hu0
        (fun n => by simpa only [h0] using (hvw (ns (φ n))).toIsSmoothLine)
        (fun n t => (hv _).spinor_ne_zero hn hu0 (hγ _).2.1 t)
        (by simpa only [h0] using hv'.toIsSmoothLine)
        (fun t => hγv'.spinor_ne_zero hn hu0 hγ'.2.1 t) hlim hK k) (a := l) (b := r)
    (by linarith [min_le_right (min s t) 0, le_max_right (max s t) 1])
  set g : ℕ → Y → ℂ := fun n => phaseTurn (fun t y => 2 * θ (ns (φ n)) t y) 1 l
  set g' : Y → ℂ := phaseTurn (fun t y => 2 * θ' t y) 1 l
  have hg (n : ℕ) : g n ∈ gaugeGroup Y :=
    phaseTurn_mem_gaugeGroup (contMDiff_const.mul (hv (ns (φ n))).contMDiff) h1 l
  have hg' : g' ∈ gaugeGroup Y :=
    phaseTurn_mem_gaugeGroup (contMDiff_const.mul hγv'.contMDiff) h1 l
  simp only [← toPair_gauge] at h2
  have hγg (n : ℕ) := (hγ (ns (φ n))).gauge hu hu0 hq (hg n)
  have hγg' := hγ'.gauge hu hu0 hq hg'
  have hp {c : BlownUp Y} (hc : IsConfiguration e.toFun c) := hc.isSmoothField_toPair
  -- the gauge transformations converge
  have h3 (k : ℕ) : Tendsto (fun n => fieldNorm e.toFun k
      (((γ (ns (φ n)) 0).gauge e.isFrame u (g n)).toPair -
        ((γ' 0).gauge e.isFrame u g').toPair)) atTop (𝓝 0) :=
    tendsto_fieldNorm_zero fun ε hε => by
      filter_upwards [h2.eventually_fieldNorm_le e.isFrame (fun n => hs (hγg n)) (hs hγg')
        (a := 0) (b := 1) ⟨by linarith [min_le_right (min s t) 0],
          by linarith [le_max_right (max s t) 1]⟩ ⟨by linarith [min_le_right (min s t) 0],
          by linarith [le_max_right (max s t) 1]⟩ (zero_add 1).le k hε] with n hn
      exact hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨ψ, hψ, c, hc, hcw, hlimc⟩ := exists_subseq_gaugeGroup e.isFrame hu hu0
    (zero_lt_one (α := ℝ)) (z := fun n _ => ((γ (ns (φ n)) 0).gauge e.isFrame u (g n)).toPair)
    (w := fun _ => ((γ' 0).gauge e.isFrame u g').toPair) (w' := fun _ => (γ₀ 0).toPair)
    (fun n => isSmoothFamily_const (hp ((hγg n).2.1 0)))
    (isSmoothFamily_const (hp (hγg'.2.1 0))) (isSmoothFamily_const (hp (hγ₀.2.1 0)))
    (fun n => inv_mem_gaugeGroup (hg n))
    (tendsToPath_const e.isFrame (fun n => hp ((hγg n).2.1 0)) (hp (hγg'.2.1 0)) h3 _) (by
      simp only [toPair_gauge, gaugeField_inv_gaugeField hu0 (hg _)]
      exact tendsToPath_const e.isFrame (fun n => hp ((hγ _).2.1 0)) (hp (hγ₀.2.1 0))
        (fun k => (h.tendsto_toPair e.isFrame (fun n => (hγ n).2.1 0) (hγ₀.2.1 0) k).comp
          (hns.comp hφ.tendsto_atTop)) _)
  have h4 := hlimc _ _ _ (fun n => hs (hγg (ψ n))) (hs hγg') (h2.comp hψ.tendsto_atTop)
  simp only [toPair_gauge, gaugeField_inv_gaugeField hu0 (hg _)] at h4
  have h5 := hcw 0 (left_mem_Icc.2 zero_le_one)
  have h6 : γ₀ = fun t => ((γ' t).gauge e.isFrame u g').gauge e.isFrame u c := by
    have h7 := hγg'.gauge hu hu0 hq hc
    refine IsTrajectoryOn.eq_of_apply_eq hu hu0 hq ⟨hγ₀.1, hγ₀.2.1, fun t _ => hγ₀.2.2.1 t⟩
      ⟨h7.1, h7.2.1, fun t _ => h7.2.2.1 t⟩ (t₀ := 0) ?_
    rw [← toPair_gauge] at h5
    rw [← pairPoint_toPair (hγ₀.2.1 0), h5, pairPoint_toPair
      ((hγg'.gauge hu hu0 hq hc).2.1 0)]
  refine ⟨φ ∘ ψ, ?_⟩
  rw [h6]
  simp only [toPair_gauge]
  exact h4 s ⟨by linarith [min_le_left (min s t) 0, min_le_left s t],
    by linarith [le_max_left (max s t) 1, le_max_left s t]⟩ t
    ⟨by linarith [min_le_left (min s t) 0, min_le_right s t],
      by linarith [le_max_left (max s t) 1, le_max_right s t]⟩ k

end MonopoleFloer
