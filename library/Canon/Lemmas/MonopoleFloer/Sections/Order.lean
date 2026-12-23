/-
Sections of the line bundle of a basepoint are differentiable in some Sobolev norm.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.PointFamilies
import Canon.Lemmas.MonopoleFloer.BlownUp.SmoothFamilies
import Canon.Lemmas.MonopoleFloer.Push.Datum
import Canon.Lemmas.MonopoleFloer.Sections.Scale
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Sections in Sobolev norms

The sections of the line bundle of a basepoint are smooth along smooth families of points of the
blow-up.  So they are differentiable in some Sobolev norm at the pairs with spinors that are not
zero, uniformly in a parameter on which they depend smoothly.

## Main results

* `MonopoleFloer.IsSectionFamily.tendsto_embed`: sections are continuous.
* `MonopoleFloer.IsSectionFamily.exists_order`: the derivative.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Filter Metric Set Manifold UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

/-- A function is smooth at zero if it is smooth along the smooth maps into a neighbourhood. -/
private theorem contDiffAt_of_forall_mem {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → G} {U : Set X}
    (hU : U ∈ 𝓝 0)
    (hf : ∀ θ : X → X, ContDiff ℝ ∞ θ → (∀ x, θ x ∈ U) → ContDiff ℝ ∞ fun x => f (θ x)) :
    ContDiffAt ℝ ∞ f 0 := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_ball.mem_iff.1 hU
  let B : ContDiffBump (0 : X) := ⟨r / 2, r, by positivity, by linarith⟩
  refine (hf (fun x => B x • x) (B.contDiff.smul contDiff_id) fun x => hrU ?_).contDiffAt
    |>.congr_of_eventuallyEq ?_
  · rw [mem_ball_zero_iff]
    obtain h | h := le_or_gt r ‖x‖
    · rw [B.zero_of_le_dist (by simpa using h)]
      simpa using hr
    · rw [norm_smul, Real.norm_of_nonneg B.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) B.le_one).trans_lt h
  · filter_upwards [B.eventuallyEq_one] with x hx
    rw [hx, Pi.one_apply, one_smul]

/-- The spinor of a section at a point. -/
private theorem extendedSection_symm_snd_snd {Y : Type*} (v : Y → SpinorPair) (y : Y) :
    (extendedSection.symm v).2.2 y = (v y).snd :=
  rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) [T2Space Y]
  [ConnectedSpace Y] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : Y}
  {S : F → BlownUp Y → ℂ}
include hu hu0

/-- A section is smooth along smooth families of pairs with spinors. -/
private theorem IsSectionFamily.contDiff_of_forall_ne (hS : IsSectionFamily e.isFrame u p S) {k : ℕ}
    {κ : (Fin k → ℝ) → F} (hκ : ContDiff ℝ ∞ κ) {z : (Fin k → ℝ) → FrameFields e.isFrame SpinorPair}
    (hz : ∀ n, ContDiff ℝ ∞ fun x => hT.embed n (z x))
    (h0 : ∀ x, (extendedSection.symm ⇑(z x)).2.2 ≠ 0) :
    ContDiff ℝ ∞ fun x => S (κ x) (pairPoint e.toFun (extendedSection.symm ⇑(z x)).2) := by
  have h1 := extendedValue.symm.contDiff.contMDiff.comp (contMDiff_of_contDiff_embed
    (isJetScale_freeOperator hu hu0 hn hT) (hasSmoothCore_freeOperator hu hu0 hn hT) hz)
  have h2 : IsSmoothFamily fun x => (extendedSection.symm ⇑(z x)).2 :=
    ⟨(contDiff_fst.comp contDiff_snd).contMDiff.comp h1,
      (contDiff_snd.comp contDiff_snd).contMDiff.comp h1⟩
  have h3 := hS.contDiff k κ _ hκ (isSmoothPointFamily_scaledPoint e.isFrame h2 h0 1)
  simp only [scaledPoint, one_mul] at h3
  exact h3

/-- The pairs with spinors are a neighbourhood for some norm. -/
theorem exists_spinor_ne_zero {v₀ : FrameFields e.isFrame SpinorPair}
    (h0 : (extendedSection.symm ⇑v₀).2.2 ≠ 0) : ∃ (m : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ v, ‖hT.embed m (v - v₀)‖ < δ → (extendedSection.symm ⇑v).2.2 ≠ 0 := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  rw [extendedSection_symm_snd_snd, Pi.zero_apply] at hy
  obtain ⟨m, C, h⟩ := (isJetScale_freeOperator hu hu0 hn hT).exists_evaluation []
  obtain ⟨L, hL, hC⟩ := h y
  have h1 : 0 < ‖(v₀ y).snd‖ := norm_pos_iff.2 hy
  refine ⟨m, ‖(v₀ y).snd‖ / max C 1, by positivity, fun v hv hv0 => ?_⟩
  have h3 := congrFun hv0 y
  rw [extendedSection_symm_snd_snd, Pi.zero_apply] at h3
  have h2 := hC (v - v₀)
  rw [hL, List.foldr_nil, FrameFields.coe_sub, Pi.sub_apply] at h2
  have h4 := WithLp.norm_snd_le ℍ[ℝ] (v y - v₀ y)
  rw [WithLp.sub_snd, h3, zero_sub, norm_neg] at h4
  have h5 := (lt_div_iff₀' (by positivity)).1 hv
  have h6 := mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg (hT.embed m (v - v₀)))
  linarith

/-- A section is smooth near every pair with a spinor along smooth families. -/
private theorem IsSectionFamily.contDiffAt (hS : IsSectionFamily e.isFrame u p S) {k : ℕ}
    (κ : (Fin k → ℝ) → F) (z : (Fin k → ℝ) → FrameFields e.isFrame SpinorPair)
    (hκ : ContDiff ℝ ∞ κ) (hz : ∀ n, ContDiff ℝ ∞ fun x => hT.embed n (z x))
    (hz0 : z 0 ∈ {v : FrameFields e.isFrame SpinorPair | (extendedSection.symm ⇑v).2.2 ≠ 0}) :
    ContDiffAt ℝ ∞ (fun x => S (κ x) (pairPoint e.toFun (extendedSection.symm ⇑(z x)).2)) 0 := by
  obtain ⟨m, δ, hδ, hU⟩ := exists_spinor_ne_zero hu hu0 (hT := hT) hz0
  have h1 : Tendsto (fun x => ‖hT.embed m (z x - z 0)‖) (𝓝 0) (𝓝 0) := by
    simp_rw [map_sub]
    exact tendsto_iff_norm_sub_tendsto_zero.1 (hz m).continuous.continuousAt
  exact contDiffAt_of_forall_mem ((h1.eventually_lt_const hδ).mono fun x hx => hU _ hx)
    fun θ hθ hθU => hS.contDiff_of_forall_ne hu hu0 (hκ.comp hθ) (fun n => (hz n).comp hθ) hθU

omit hu hu0 [T2Space Y] [ConnectedSpace Y] in
/-- The orders of the scale increase up to constants. -/
private theorem exists_norm_embed_le (m n : ℕ) (hmn : m ≤ n) :
    ∃ C, ∀ v, ‖hT.embed m v‖ ≤ C * ‖hT.embed n v‖ :=
  (hT.exists_norm_pow_le hmn).imp fun C h v => by simpa only [hT.norm_embed] using h.2 v

/-- Sections are continuous, also in a parameter on which they depend smoothly. -/
theorem IsSectionFamily.tendsto_embed [CompleteSpace F] (hS : IsSectionFamily e.isFrame u p S)
    {v₀ : FrameFields e.isFrame SpinorPair} (h0 : (extendedSection.symm ⇑v₀).2.2 ≠ 0) {κ : ℕ → F}
    {κ₀ : F} (hκ : Tendsto κ atTop (𝓝 κ₀)) {v : ℕ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, Tendsto (fun i => hT.embed n (v i)) atTop (𝓝 (hT.embed n v₀))) :
    Tendsto (fun i => S (κ i) (pairPoint e.toFun (extendedSection.symm ⇑(v i)).2)) atTop
      (𝓝 (S κ₀ (pairPoint e.toFun (extendedSection.symm ⇑v₀).2))) :=
  tendsto_of_families (s := fun κ (v : FrameFields e.isFrame SpinorPair) =>
    S κ (pairPoint e.toFun (extendedSection.symm ⇑v).2)) (ι := hT.embed) (hS.contDiffAt hu hu0)
    hT.embed_injective exists_norm_embed_le h0 hκ hv

/-- **Sections are differentiable in some norm.** -/
theorem IsSectionFamily.exists_order [CompleteSpace F] (hS : IsSectionFamily e.isFrame u p S)
    {v₀ : FrameFields e.isFrame SpinorPair} (h0 : (extendedSection.symm ⇑v₀).2.2 ≠ 0) :
    let s := fun κ (v : FrameFields e.isFrame SpinorPair) =>
      S κ (pairPoint e.toFun (extendedSection.symm ⇑v).2)
    ∃ (n : ℕ) (L : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ] ℂ),
      (∀ v, HasDerivAt (fun t : ℝ => s 0 (v₀ + t • v)) (L (hT.embed (n + 2) v)) 0) ∧
      ∀ η > 0, ∃ r > 0, ∀ κ v v', ‖κ‖ < r → ‖hT.embed (n + 2) (v - v₀)‖ < r →
        ‖hT.embed (n + 2) (v' - v₀)‖ < r →
          ‖s κ v - s κ v' - L (hT.embed (n + 2) (v - v'))‖ ≤ η * ‖hT.embed (n + 2) (v - v')‖ := by
  intro s
  obtain ⟨m, δ, hδ, hU⟩ := exists_spinor_ne_zero hu hu0 (hT := hT) h0
  obtain ⟨L, hL, n, h⟩ := exists_derivative_of_families (s := s) (ι := hT.embed)
    (hS.contDiffAt hu hu0) hT.embed_injective exists_norm_embed_le hδ hU 0
  obtain ⟨⟨C, hC⟩, h⟩ := h (n + 2) (by omega)
  let A := hT.shiftEquiv ^ (n + 2)
  let L' : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ] ℂ :=
    ((L ∘ₗ A.symm.toLinearMap).mkContinuous C fun v => by
      simpa [hT.norm_embed, A] using hC (A.symm v)).fromCompletion
  have hL' (v : FrameFields e.isFrame SpinorPair) : L' (hT.embed (n + 2) v) = L v := by
    simp [L', hT.embed_apply, A]
  refine ⟨n, L', fun v => by rw [hL']; exact hL v, fun η hη => ?_⟩
  simpa only [hL', sub_zero] using h η hη

end MonopoleFloer
