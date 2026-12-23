/-
The linearised equation of a surface near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.LinearStructure
import Canon.Lemmas.EmbeddedContact.Nearby.EndGraphPart
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatPath
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphEnds

/-!
# The linearised equation of a surface at its ends

A surface of a current is near a cylinder over a closed orbit at each of its ends. There its
linearised equation is nearly that of the cylinder.

## Main results

* `SeibergWitten.VortexSurface.HasTubeEnd.eventually_norm_add_le`: the linearised equation at an
  end.
* `SeibergWitten.VortexSurface.HasTubeEnd.tendsto_graphTurn`: the complex structure of the normal
  planes.
* `SeibergWitten.VortexSurface.HasTubeEnd.eventually_norm_graphPart_sub_le`: the part of it that is
  not complex linear.
-/

open Complex EmbeddedContact EmbeddedContact.Flat FarFloer.Taubes Filter Manifold Manifold3 Set
open SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}
  {C : NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : ι} {m : ℕ} {θ a : ℝ}
  {u : ℝ → ℂ} {p : C.curve.Domain} (h : HasTubeEnd C (T i) (m * (T i).period) θ a u p)

include hP hα hn hJ h

/-- **The linearised equation** of a surface at an end. -/
theorem HasTubeEnd.eventually_norm_add_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝[≠] p, ∀ q,
    ‖endTurn C.curve p (C.side p) (C.turn p) z *
        fderiv ℝ (graphTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition C.curve C.frame C.field
          z) (fieldJet C.field C.function z) q +
      framedLoop (m * (T i).period) θ u (fun t => R.flow i (1, t))
        (endCoordinate C.curve p (C.side p) z).im q.1‖ ≤ ε * ‖q‖ := by
  have hv (p : ℝ × ℂ) (hp : ‖p.2‖ < (T i).radius) : v (T i p) = ![1, 0, 0] :=
    hP.isFlatBelow.field_eq i p hp
  have hv0 (t : ℝ) : v (T i (t, 0)) = ![1, 0, 0] := hv _ (by simpa using (T i).radius_pos)
  have hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v) :=
    isInvariantStructure_leftMul hP.isReebFrame
  obtain ⟨ρ, H, -, hT, -⟩ := hP.exists_isContactTube i
  obtain ⟨κ, hκ, h1⟩ := h.isTubeEnd.exists_norm_add_le (ι := Unit) (i := ())
    (τ := fun _ => (T i).period) (Ψ := fun _ => T i) (ρ := fun _ => ρ) (H := fun _ => H) hα hn hJ
    R.isLocalAddition C.isFramedCurve (fun _ => (T i).period_pos) (fun _ => hT)
    (fun i j hij => (hij rfl).elim)
    (fun t => (T i).apply_mfderiv_of_leftMul_eq _ (hv0 t) (R.structure_eq i t)) h.mem_punctures hX
    (R.structure_eq i) 0 (half_pos hε)
  have h2 : Ends.normalTerm (tubeStructure (leftMul (P.isLocalFrameOn 0) v) (T i)) =
      fun t => R.flow i (1, t) := funext fun t => ContinuousLinearMap.ext fun z => by
    rw [(T i).normalTerm_leftMul _ hv, R.flow_one]
  filter_upwards [h1, h.tendsto_fieldJet.eventually (Metric.ball_mem_nhds 0 hκ)] with z hz hzκ q
  have h3 := hz _ hX (κ / 2) ⟨half_pos hκ, half_lt_self hκ⟩ 0 le_rfl (.inl rfl) _
    (mem_ball_zero_iff.1 hzκ) q.1 q.2
  rw [h2, mul_zero, zero_mul, zero_add] at h3
  have h4 := norm_fst_le q
  have h5 := norm_snd_le q
  exact h3.trans (by nlinarith)

/-- **The complex structure of the normal planes** is standard in the limit at an end. -/
theorem HasTubeEnd.tendsto_graphTurn :
    Tendsto (graphTurn α J (leftMul (P.isLocalFrameOn 0) v) R.addition C.curve C.frame C.field
      C.function) (𝓝[≠] p) (𝓝 (I • .id ℝ ℂ)) := by
  have hv0 (t : ℝ) : v (T i (t, 0)) = ![1, 0, 0] :=
    hP.isFlatBelow.field_eq i _ (by simpa using (T i).radius_pos)
  obtain ⟨ρ, H, -, hT, -⟩ := hP.exists_isContactTube i
  exact tendsto_graphTurn_of_normalStructure (h.isTubeEnd.tendsto_normalStructure hα hn hJ
    R.isLocalAddition C.isFramedCurve hT (T i).period_pos
    (fun t => (T i).apply_mfderiv_of_leftMul_eq _ (hv0 t) (R.structure_eq i t)) h.mem_punctures
    (isInvariantStructure_leftMul hP.isReebFrame) (R.structure_eq i)
    ((continuous_fst.tendsto _).comp h.tendsto_fieldJet)) h.tendsto_fieldJet

/-- **The part of the linearised equation that is not complex linear**, at an end. -/
theorem HasTubeEnd.eventually_norm_graphPart_sub_le (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝[≠] p, ∀ w : ℂ,
      let A := framedLoop (m * (T i).period) θ u (fun t => R.flow i (1, t))
        (endCoordinate C.curve p (C.side p) z).im
      ‖endTurn C.curve p (C.side p) (C.turn p) z *
          graphPart α J (leftMul (P.isLocalFrameOn 0) v) R.addition C.curve C.frame C.field
            C.function δ z w -
        (1 / 2 * (A w + I * A (I * w)) + δ * (m * (T i).period) * w)‖ ≤ ε * ‖w‖ := by
  have hv0 (t : ℝ) : v (T i (t, 0)) = ![1, 0, 0] :=
    hP.isFlatBelow.field_eq i _ (by simpa using (T i).radius_pos)
  obtain ⟨ρ, H, -, hT, -⟩ := hP.exists_isContactTube i
  have hΨJ (t : ℝ) := (T i).apply_mfderiv_of_leftMul_eq _ (hv0 t) (R.structure_eq i t)
  have hu := (h.isTubeEnd.contDiff_frame hα hn hJ C.isFramedCurve hT (T i).period_pos hΨJ
    h.mem_punctures).1
  have hB : Continuous (framedLoop (m * (T i).period) θ u fun t => R.flow i (1, t)) := by
    have h1 := (R.contDiff_flow i).continuous
    have h2 := hu.continuous
    have h3 := hu.continuous_deriv (by simp)
    unfold framedLoop
    fun_prop
  exact h.isTubeEnd.eventually_norm_graphPart_sub_le hα hn hJ R.isLocalAddition C.isFramedCurve hT
    (T i).period_pos hΨJ h.mem_punctures (isInvariantStructure_leftMul hP.isReebFrame)
    (R.structure_eq i) C.contMDiffOn h.tendsto_fieldJet C.hasComplexPlanes hB
    (fun ε hε => h.eventually_norm_add_le hP hα hn hJ hε) δ hε

end SeibergWitten.VortexSurface
