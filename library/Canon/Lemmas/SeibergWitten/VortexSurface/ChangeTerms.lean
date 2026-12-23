/-
The terms of degree two and small perturbations along a path of pairs, in every order.
-/
import Canon.Lemmas.MonopoleFloer.Limits.PairFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.FlowPath

/-!
# Small perturbations along a path

The Seiberg-Witten equations for pairs near a path consist of the linearised equations, a term of
degree two and the change of the perturbation. The last two are smooth in every order, and in the
second order they are small near the path if the perturbations are small.

## Main result

* `SeibergWitten.VortexSurface.exists_changeTerms`
-/

open Filter Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction)
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- A family of maps that vanishes for the parameter zero is small near a compact set for small
parameters. -/
private theorem exists_forall_small {E X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X']
    {P : E × X → X'} (hP : ContDiff ℝ 1 P) (h0 : ∀ x, P (0, x) = 0) {K : Set X} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) : ∃ r > 0, ∀ ε, ‖ε‖ ≤ r → ∀ k ∈ K, ‖P (ε, k)‖ ≤ η ∧
      ∀ x ∈ closedBall 0 r, ∀ x' ∈ closedBall 0 r,
        ‖P (ε, k + x) - P (ε, k + x')‖ ≤ η * ‖x - x'‖ := by
  let D (q : E × X) : X →L[ℝ] X' := fderiv ℝ P q ∘L ContinuousLinearMap.inr ℝ E X
  have hD : Continuous D := (hP.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hd (ε : E) (x : X) : HasFDerivAt (fun x => P (ε, x)) (D (ε, x)) x :=
    ((hP.differentiable (by norm_num) (ε, x)).hasFDerivAt).comp x (hasFDerivAt_prodMk_right ε x)
  have hD0 (x : X) : D (0, x) = 0 := by
    refine (hd 0 x).unique ?_
    simp only [h0]
    exact hasFDerivAt_const 0 x
  let U : Set (E × X) := {q | ‖P q‖ < η} ∩ {q | ‖D q‖ < η}
  have hU : IsOpen U := (isOpen_lt hP.continuous.norm continuous_const).inter
    (isOpen_lt hD.norm continuous_const)
  obtain ⟨δ, hδ, h⟩ := (isCompact_singleton.prod hK).exists_thickening_subset_open hU
    (s := {(0 : E)} ×ˢ K) (by
      rintro ⟨ε, x⟩ ⟨rfl, -⟩
      simp [U, h0, hD0, hη])
  have hmem {ε : E} {k x : X} (hε : ‖ε‖ ≤ δ / 2) (hk : k ∈ K) (hx : x ∈ closedBall 0 (δ / 2)) :
      (ε, k + x) ∈ U := h (mem_thickening_iff.2 ⟨(0, k), ⟨rfl, hk⟩, by
        rw [mem_closedBall_zero_iff] at hx
        rw [Prod.dist_eq, dist_zero_right, dist_self_add_left]
        exact (max_le hε hx).trans_lt (by linarith)⟩)
  refine ⟨δ / 2, by positivity, fun ε hε k hk => ⟨?_, fun x hx x' hx' => ?_⟩⟩
  · have h1 := (hmem hε hk (mem_closedBall_self (by positivity : (0 : ℝ) ≤ δ / 2))).1
    rw [add_zero] at h1
    exact h1.le
  · refine (convex_closedBall (0 : X) (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => P (ε, k + x)) (f' := fun x => D (ε, k + x)) (fun y _ => ?_)
      (fun y hy => (hmem hε hk hy).2.le) hx' hx
    exact (((hd ε (k + y)).comp y ((hasFDerivAt_id y).const_add k))).hasFDerivWithinAt

/-- The same for a term of degree two and a constant besides. -/
private theorem exists_forall_small_quadratic {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) (J : X →L[ℝ] X)
    {P : E × X → X} (hP : ContDiff ℝ 1 P) (h0 : ∀ x, P (0, x) = 0) {K : Set X} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) : ∃ r > 0, ∀ ε, ‖ε‖ ≤ r → ∀ k ∈ K, ∀ c, ‖c‖ ≤ η / 2 →
      ‖B 0 (J 0) + (c + P (ε, k + 0))‖ ≤ η ∧ ∀ x ∈ closedBall 0 r, ∀ x' ∈ closedBall 0 r,
        ‖B x (J x) + (c + P (ε, k + x)) - (B x' (J x') + (c + P (ε, k + x')))‖ ≤
          η * ‖x - x'‖ := by
  obtain ⟨r, hr, h⟩ := exists_forall_small hP h0 hK (half_pos hη)
  have hM : 0 < ‖B‖ * ‖J‖ + 1 := by positivity
  refine ⟨min r (η / (4 * (‖B‖ * ‖J‖ + 1))), by positivity, fun ε hε k hk c hc => ?_⟩
  obtain ⟨h1, h2⟩ := h ε (hε.trans (min_le_left _ _)) k hk
  refine ⟨?_, fun x hx x' hx' => ?_⟩
  · rw [map_zero, map_zero, zero_apply, zero_add, add_zero]
    exact (norm_add_le _ _).trans (by linarith)
  · have h3 := h2 x (closedBall_subset_closedBall (min_le_left _ _) hx) x'
      (closedBall_subset_closedBall (min_le_left _ _) hx')
    rw [mem_closedBall_zero_iff] at hx hx'
    have h4 : B x (J x) + (c + P (ε, k + x)) - (B x' (J x') + (c + P (ε, k + x'))) =
        B (x - x') (J x) + B x' (J (x - x')) + (P (ε, k + x) - P (ε, k + x')) := by
      simp only [map_sub, sub_apply]
      abel
    have h5 {y y' : X} : ‖B y (J y')‖ ≤ ‖B‖ * ‖J‖ * ‖y‖ * ‖y'‖ := by
      refine (B.le_opNorm₂ y (J y')).trans ?_
      calc ‖B‖ * ‖y‖ * ‖J y'‖ ≤ ‖B‖ * ‖y‖ * (‖J‖ * ‖y'‖) :=
            mul_le_mul_of_nonneg_left (J.le_opNorm y') (by positivity)
        _ = ‖B‖ * ‖J‖ * ‖y‖ * ‖y'‖ := by ring
    have h6 {y : X} (hy : ‖y‖ ≤ min r (η / (4 * (‖B‖ * ‖J‖ + 1)))) : ‖B‖ * ‖J‖ * ‖y‖ ≤ η / 4 := by
      have h7 := hy.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h7
      linarith [norm_nonneg y]
    rw [h4]
    have h7 := mul_le_mul_of_nonneg_right (h6 hx) (norm_nonneg (x - x'))
    have h8 := mul_le_mul_of_nonneg_right (h6 hx') (norm_nonneg (x - x'))
    have h9 := h5 (y := x - x') (y' := x)
    have h10 := h5 (y := x') (y' := x - x')
    have h11 : ‖B‖ * ‖J‖ * ‖x - x'‖ * ‖x‖ = ‖B‖ * ‖J‖ * ‖x‖ * ‖x - x'‖ := by ring
    exact (norm_add₃_le).trans (by linarith)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}

include hu hu0

/-- The terms of degree two are bilinear in every order. -/
private theorem exists_quadraticLift :
    ∃ (B : ℕ → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
          Completion (FrameFields e.isFrame SpinorPair))
      (J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
        Completion (FrameFields e.isFrame SpinorPair)), ∀ v : FrameFields e.isFrame SpinorPair,
      ∃ w : FrameFields e.isFrame SpinorPair, ⇑w = extendedSection
        (0, quadraticTerm e.isFrame u (extendedSection.symm ⇑v)) ∧
          ∀ n, B n (hT.embed (n + 2) v) (J (hT.embed (n + 2) v)) = hT.embed (n + 2) w := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨J, hJ⟩ := exists_phaseOperator hu0 hT
  obtain ⟨β, hβ⟩ := exists_quadratic
  choose B hB using fun n => exists_bilinear_lift h β (Nat.le_add_left 2 n)
  refine ⟨B, J, fun v => ?_⟩
  obtain ⟨j, hj, hJv⟩ := hJ v
  refine ⟨.mk e.isFrame (fun y => β (v y) (j y)) (contMDiff_bilin β v.contMDiff j.contMDiff),
    funext fun y => ?_, fun n => by rw [hJv, hB]⟩
  have h3 := extendedSection_quadraticTerm e.isFrame u (extendedSection.symm ⇑v) y
  rw [LinearEquiv.apply_symm_apply] at h3
  have h4 : (j y).snd =
      SeibergWitten.spinorSMul (direction e.isFrame u y) Complex.I (v y).snd := by
    rw [hj, orbitDirection_one]
    rfl
  rw [h3, FrameFields.coe_mk, hβ, h4]
  rfl

/-- **Small perturbations along a path**: the terms of degree two, with the change of the
perturbation, are smooth in every order and small in the second one. -/
theorem exists_changeTerms {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    {a b : FrameFields e.isFrame SpinorPair}
    (hab : IsConvergingPath hT a b fun t => pairSection e.isFrame (isSmoothField_slice hz t))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q : TameFamily e.isFrame u E) {ι : Type*} {l : Filter ι} {ε : ι → ℝ → E}
    (hε : ∀ i, ContDiff ℝ ∞ (ε i)) (hε0 : ∀ r > 0, ∀ᶠ i in l, ∀ t, ‖ε i t‖ ≤ r)
    {θ : ι → ℝ → MonopoleFloer.Field Y} (hθ : ∀ i, IsSmoothFamily (θ i))
    (hθ0 : ∀ r > 0, ∀ᶠ i in l, ∀ t, fieldNorm e.toFun 2 (θ i t) ≤ r) :
    ∃ (R : ι → ℝ → FrameFields e.isFrame SpinorPair → FrameFields e.isFrame SpinorPair)
      (N : ι → ℕ → ℝ × Completion (FrameFields e.isFrame SpinorPair) →
        Completion (FrameFields e.isFrame SpinorPair)),
      (∀ i t v, ⇑(R i t v) = extendedSection (0,
        quadraticTerm e.isFrame u (extendedSection.symm ⇑v) +
          (θ i t + Q.map (ε i t) (z t + (extendedSection.symm ⇑v).2)))) ∧
      (∀ i n, ContDiff ℝ ∞ (N i n)) ∧
      (∀ i n t v, N i n (t, hT.embed (n + 2) v) = hT.embed (n + 2) (R i t v)) ∧
      ∀ η > 0, ∃ r > 0, ∀ᶠ i in l, ∀ t, ‖N i 0 (t, 0)‖ ≤ η ∧ ∀ x ∈ closedBall 0 r,
        ∀ x' ∈ closedBall 0 r, ‖N i 0 (t, x) - N i 0 (t, x')‖ ≤ η * ‖x - x'‖ := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨B, J, hBJ⟩ := exists_quadraticLift hu hu0 (hT := hT)
  choose A hA hBA using hBJ
  choose P hP hPv using fun n => exists_contDiff_familyMap h (isTame_zero_of_frame hu hu0) Q
    (Nat.le_add_left 2 n)
  let p (t : ℝ) := pairSection e.isFrame (isSmoothField_slice hz t)
  have hpt (v : FrameFields e.isFrame SpinorPair) (t : ℝ) :
      IsSmoothField (z t + (extendedSection.symm ⇑v).2) :=
    ⟨(isSmoothField_slice hz t).1.add (isSmoothExtended_symm v.contMDiff).2.1,
      (isSmoothField_slice hz t).2.add (isSmoothExtended_symm v.contMDiff).2.2⟩
  refine ⟨fun i t v => A v + (pairSection e.isFrame (isSmoothField_slice (hθ i) t) +
    pairSection e.isFrame (Q.isSmoothField (ε i t) (hpt v t))), fun i n q =>
      B n q.2 (J q.2) + (hT.embed (n + 2) (pairSection e.isFrame (isSmoothField_slice (hθ i) q.1)) +
        P n (ε i q.1, hT.embed (n + 2) (p q.1) + q.2)), fun i t v => ?_, fun i n => ?_,
          fun i n t v => ?_, fun η hη => ?_⟩
  · rw [FrameFields.coe_add, FrameFields.coe_add, hA, pairSection, pairSection, FrameFields.coe_mk,
      FrameFields.coe_mk, ← map_add, ← map_add]
    exact congrArg extendedSection (Prod.ext (by simp) rfl)
  · have h1 : ContDiff ℝ ∞ fun t => hT.embed (n + 2)
        (pairSection e.isFrame (isSmoothField_slice (hθ i) t)) :=
      h.contDiff_embed (isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hθ i⟩) _
    have h2 : ContDiff ℝ ∞ fun t => hT.embed (n + 2) (p t) :=
      h.contDiff_embed (isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, hz⟩) _
    exact ((B n).contDiff.comp contDiff_snd).clm_apply (J.contDiff.comp contDiff_snd) |>.add
      ((h1.comp contDiff_fst).add ((hP n).comp (((hε i).comp contDiff_fst).prodMk
        ((h2.comp contDiff_fst).add contDiff_snd))))
  · have h1 : P n (ε i t, hT.embed (n + 2) (p t) + hT.embed (n + 2) v) =
        hT.embed (n + 2) (pairSection e.isFrame (Q.isSmoothField (ε i t) (hpt v t))) := by
      rw [← map_add]
      refine hPv n (ε i t) (p t + v) _ ?_
      rw [pairSection, FrameFields.coe_mk, FrameFields.coe_add, map_add]
      simp only [p, pairSection, FrameFields.coe_mk, LinearEquiv.symm_apply_apply]
      exact congrArg extendedSection (Prod.ext rfl (zero_add _).symm)
    rw [map_add, map_add, ← h1, ← hBA]
  · have hP0 (x : Completion (FrameFields e.isFrame SpinorPair)) : P 0 (0, x) = 0 := by
      refine congrFun ((hT.denseRange_embed 2).equalizer ((hP 0).continuous.comp
        (continuous_const.prodMk continuous_id)) continuous_const (funext fun v => ?_)) x
      refine (hPv 0 0 v 0 ?_).trans (map_zero _)
      rw [map_zero, add_zero]
      exact (map_zero extendedSection).symm
    obtain ⟨K, hK, hpK⟩ := hab.exists_isCompact 2
    obtain ⟨C, hC0, hC⟩ := exists_norm_embed_pairSection_le h 2
    have hP1 : ContDiff ℝ 1 (P 0) := (hP 0).of_le (by simp)
    have h1 := exists_forall_small_quadratic (B 0) J (P := P 0) hP1 hP0 (K := K) hK (η := η) hη
    obtain ⟨r, hr, h1⟩ := h1
    refine ⟨r, hr, ?_⟩
    filter_upwards [hε0 r hr, hθ0 (η / (2 * (C + 1))) (by positivity)] with i h2 h3 t
    refine h1 (ε i t) (h2 t) _ (hpK t) _ ((hC _ _).trans ?_)
    have h4 := h3 t
    rw [le_div_iff₀ (by positivity)] at h4
    have h5 : 0 ≤ fieldNorm e.toFun 2 (θ i t) := Real.sqrt_nonneg _
    linarith

end SeibergWitten.VortexSurface
