/-
Decaying solutions of the equations linearised at isolated solutions vanish.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRules
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NoObstruction

/-!
# The kernel at isolated solutions

The Seiberg-Witten equations linearised at an isolated solution are onto, and their kernel is
controlled by the products with some fields of compact support. So the adjoint of the linearised
equations has no decaying solutions, and a decaying solution of the linearised equations vanishes
if its products with these fields are zero.

## Main results

* `SeibergWitten.VortexSurface.IsRigidWith.eq_zero_of_solvesPath_neg`: the adjoint equations.
* `SeibergWitten.VortexSurface.IsRigidWith.eq_zero_of_solvesPath`: the linearised equations.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (SolvesPath weightedPaths)
open SeibergWitten (direction)
open SeibergWitten.VortexLine
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A solution in mean square vanishes if an estimate controls it. -/
private theorem eq_zero_of_forall_le {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {s : ℝ} (hs : s = 1 ∨ s = -1) {A φ : ℝ → Y → ℍ[ℝ]}
    {U : ℝ → Y → SpinorPair} {m : ℕ} {W : Fin m → ℝ → Y → SpinorPair}
    (hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => U p.1 p.2)
    (hI : Integrable (fun p : ℝ × Y => ‖U p.1 p.2‖ ^ 2) (volume.prod (frameVolume e)))
    (h0 : ∀ t y, pathHessian he u s A φ U t y = 0)
    (hW : ∀ i, HasCompactSupport fun p : ℝ × Y => W i p.1 p.2)
    (hWU : ∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e)) = 0) {K : ℝ}
    (hK : ∀ V : ℝ → Y → SpinorPair, IsTestField univ V →
      pathMean e V ≤ K * (pathMean e (pathHessian he u s A φ V) +
        ‖fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))‖)) :
    U = 0 := by
  have := isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨M, c, hc⟩ := exists_isTestField_smul hs hU hI h0
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ i t y, R₀ < |t| → W i t y = 0 := by
    choose R h1 using fun i => ((hW i).image continuous_fst).isBounded.exists_norm_le
    obtain ⟨R₀, h2⟩ := (finite_range R).bddAbove
    refine ⟨R₀, fun i t y ht => ?_⟩
    by_contra h3
    exact ((h1 i t ⟨(t, y), subset_tsupport _ h3, rfl⟩).trans (h2 ⟨i, rfl⟩)).not_gt ht
  funext t₀ y₀
  by_contra hne
  have hS : 0 < |t₀| + 1 := by positivity
  set S := |t₀| + 1
  obtain ⟨hc1, hT, -⟩ := hc S hS
  have h2 (R : ℝ) (hR : max (2 * S) R₀ ≤ R) :
      pathMean e (fun t y => c S t • U t y) ≤ |K| * (M / R * pathMean e U) := by
    have hR1 : 2 * S ≤ R := (le_max_left _ _).trans hR
    obtain ⟨hc2, hT2, hR2⟩ := hc R (by linarith)
    have h3 : (fun i => ∫ p : ℝ × Y, ⟪W i p.1 p.2, c R p.1 • U p.1 p.2⟫
        ∂(volume.prod (frameVolume e))) = 0 := funext fun i => by
      refine Eq.trans ?_ (hWU i)
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only
      rcases le_or_gt |p.1| R with h4 | h4
      · rw [(hc2 _).2.1 h4, one_smul]
      · rw [hR₀ _ _ _ (((le_max_right _ _).trans hR).trans_lt h4), inner_zero_left, inner_zero_left]
    have h4 := hK _ hT2
    rw [h3, norm_zero, add_zero] at h4
    refine ((pathMean_le_mul he zero_le_one hT2 fun t y => ?_).trans_eq (one_mul _)).trans
      (h4.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (pathMean_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hR2 (abs_nonneg K))))
    rcases le_total |t| R with h5 | h5
    · rw [(hc2 t).2.1 h5, one_smul, one_mul, norm_smul, Real.norm_of_nonneg (hc1 t).1.1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc1 t).1.2
    · rw [(hc1 t).2.2 (hR1.trans h5), zero_smul, norm_zero]
      positivity
  have h3 : pathMean e (fun t y => c S t • U t y) ≤ 0 := by
    have h4 : Tendsto (fun R => |K| * (M / R * pathMean e U)) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.div_atTop tendsto_id).mul_const (pathMean e U)).const_mul |K|
    exact ge_of_tendsto h4 ((eventually_ge_atTop _).mono h2)
  refine h3.not_gt (Real.sqrt_pos.2 ((hT.1.continuous.norm.pow 2)
    |>.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (t₀, y₀))
      (hT.2.1.mono fun p hp h4 => hp (by simp [h4])) (fun p => sq_nonneg _) ?_))
  simpa [(hc1 t₀).2.1 (by simp [S])] using hne

variable [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

include hu hu0

/-- Decaying solutions of the equation on sections, run forwards or backwards, solve the equations
on the product with the line. -/
private theorem pathHessian_of_solvesPath {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {x : ℝ → MonopoleFloer.Field Y} (hx : ∀ t, IsSmoothField (x t))
    {v : ℝ → FrameFields e.isFrame SpinorPair} (hv : v ∈ weightedPaths hT (-r) r)
    (h0 : SolvesPath (freeOperator hn) (fun t => pairTerm hn isSmoothMap_zero
      (pairSection e.isFrame (hx t))) 0 v) :
    (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => v (s * p.1) p.2) ∧
      Integrable (fun p : ℝ × Y => ‖v (s * p.1) p.2‖ ^ 2) (volume.prod (frameVolume e.toFun)) ∧
      ∀ t y, pathHessian e.isFrame u s (fun t y => imQ ((x (s * t)).1 y)) (fun t => (x (s * t)).2)
        (fun t => v (s * t)) t y = 0 := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hvs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) :=
    (h.isSmoothFamily_iff (hasSmoothCore_freeOperator hu hu0 hn hT)).2 (contDiff_embed_of_mem hv)
  have hU : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => v (s * p.1) p.2 :=
    hvs.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨hU, ?_, fun t y => ?_⟩
  · obtain ⟨n, C, h1⟩ := h.exists_evaluation []
    obtain ⟨D, hD, h2⟩ := exists_norm_embed_le_exp hr hv n
    refine integrable_norm_sq_of_decay e.isFrame (f := fun t y => v (s * t) y) (B := |C| * D)
      hU.continuous hr fun t y => ?_
    obtain ⟨L, hL, hLC⟩ := h1 y
    have h3 := hLC (v (s * t))
    rw [hL] at h3
    have h4 : |s * t| = |t| := by rcases hs with rfl | rfl <;> simp
    have h5 := h2 (s * t)
    rw [h4, neg_mul] at h5
    calc ‖v (s * t) y‖ ≤ C * ‖hT.embed n (v (s * t))‖ := h3
      _ ≤ |C| * (D * Real.exp (-(r * |t|))) := by
        gcongr
        exact le_abs_self C
      _ = _ := by ring
  · rw [pathHessian_eq_pairHessian hn (hx (s * t)) (fun _ => rfl) rfl (v (s * t)).contMDiff]
    have h1 := h.hasDerivAt_of_coe hvs (h0 (s * t)) y
    have h2 : freeOperator hn (v (s * t)) - pairTerm hn isSmoothMap_zero
        (pairSection e.isFrame (hx (s * t))) (v (s * t)) =
          -sliceOperator hn isSmoothMap_zero (hx (s * t)) (v (s * t)) :=
      LinearMap.congr_fun (freeOperator_sub_pairTerm hn isSmoothMap_zero (hx (s * t))) (v (s * t))
    rw [Pi.zero_apply, zero_add, h2] at h1
    have h3 := (h1.scomp t ((hasDerivAt_id t).const_mul s)).deriv
    rw [mul_one] at h3
    refine (congrArg₂ (· + ·) (congrArg (s • ·) h3) (congrFun (coe_sliceOperator hn isSmoothMap_zero
      (hx (s * t)) (v (s * t))) y).symm).trans ?_
    rw [smul_smul, hs2, one_smul]
    exact neg_add_cancel _

variable {m : ℕ} {W : Fin m → ℝ → Y → SpinorPair} {z : ℝ → MonopoleFloer.Field Y}
  (h : IsRigidWith e.isFrame u W z) (hz : IsSmoothFamily z)

include h

/-- **The adjoint of the equations linearised at an isolated solution has no decaying solutions.**
-/
theorem IsRigidWith.eq_zero_of_solvesPath_neg {r : ℝ} (hr : 0 < r)
    {g : ℝ → FrameFields e.isFrame SpinorPair} (hg : g ∈ weightedPaths hT (-r) r)
    (hs : SolvesPath (freeOperator hn) (fun t => pairTerm hn isSmoothMap_zero
      (pairSection e.isFrame (isSmoothField_slice hz (-t)))) 0 g) : g = 0 := by
  obtain ⟨h1, h2, h3⟩ := pathHessian_of_solvesPath hu hu0 hr (.inr rfl)
    (fun t => isSmoothField_slice hz (-t)) hg hs
  simp only [neg_one_mul, neg_neg] at h1 h2 h3
  obtain ⟨K, hK⟩ := h.exists_adjoint_le
  have h4 := eq_zero_of_forall_le (U := fun t => g (-t)) (m := 0) (W := 0) (.inr rfl) h1 h2 h3
    (fun i => i.elim0) (fun i => i.elim0) (K := K) fun V hV => (hK V hV).trans_eq <| by
      rw [Subsingleton.elim (α := Fin 0 → ℝ) (fun i => _) 0, norm_zero, add_zero]
  exact funext fun t => FrameFields.ext' (by simpa using congrFun h4 (-t))

/-- **A decaying solution of the equations linearised at an isolated solution vanishes** if its
products with the given fields do. -/
theorem IsRigidWith.eq_zero_of_solvesPath (hW : ∀ i, HasCompactSupport fun p : ℝ × Y => W i p.1 p.2)
    {r : ℝ} (hr : 0 < r) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : v ∈ weightedPaths hT (-r) r)
    (hs : SolvesPath (freeOperator hn) (fun t => pairTerm hn isSmoothMap_zero
      (pairSection e.isFrame (isSmoothField_slice hz t))) 0 v)
    (h0 : ∀ i, ∫ p : ℝ × Y, ⟪W i p.1 p.2, v p.1 p.2⟫ ∂(volume.prod (frameVolume e.toFun)) = 0) :
    v = 0 := by
  obtain ⟨h1, h2, h3⟩ := pathHessian_of_solvesPath hu hu0 hr (.inl rfl) (isSmoothField_slice hz) hv
    hs
  simp only [one_mul] at h1 h2 h3
  obtain ⟨K, hK⟩ := h.exists_le
  have h4 := eq_zero_of_forall_le (U := fun t => v t) (.inl rfl) h1 h2 h3 hW h0 hK
  exact funext fun t => FrameFields.ext' (congrFun h4 t)

end SeibergWitten.VortexSurface
