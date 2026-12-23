/-
The line bundle of the first part of a spinor in flat coordinates near an elliptic orbit.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatBox

/-!
# The line bundle over a flat tube

In the flat coordinates of a linear tube the line bundle of the first part of a spinor has a
constant section of length one. It is glued by a rotation of the fibres.

## Main results

* `SeibergWitten.VortexPosition.norm_lineCoordinate_flatBox`: the length of sections.
* `SeibergWitten.VortexPosition.lineCoordinate_flatBox_add_period`,
  `SeibergWitten.VortexPosition.lineConnection_flatBox_add_period`: the rotation.
-/

open Complex EmbeddedContact Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface (imQ_mul_orbitSpinor norm_orbitSpinor orbitSpinor)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {T : LinearTube e} {ν : ℝ}

/-- Moves in time, in flat coordinates. -/
theorem flatBox_add_ofReal (T : LinearTube e) (ν a : ℝ) (c x : ℂ) :
    T.flatBox ν (c + a, x) = raise a (T.flatBox ν (c, x)) := by
  simp [LinearTube.flatBox, raise]

/-- The length of the section in flat coordinates. -/
theorem norm_lineCoordinate_flatBox (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hT : T.IsAdapted he u v b) (z : ℝ → MonopoleFloer.Field Y)
    {c : ℂ × ℂ} (hc : ‖c.2‖ < T.radius) :
    ‖lineCoordinate he u v z (T.flatBox ν) (fun _ => orbitSpinor 1) c‖ =
      ‖alphaPath he u v z (T.flatBox ν c).1 (T.flatBox ν c).2‖ := by
  have h1 := (LinearTube.norm_exp_mul_snd ν c).trans_lt hc
  refine norm_lineCoordinate hn hv1 ⟨by simp [norm_orbitSpinor], ?_⟩
  rw [LinearTube.flatBox, hT.field_eq (_, _) h1, hT.direction_eq (_, _) h1]
  exact imQ_mul_orbitSpinor 1

/-- The fibres of the line bundle over the tube are glued by a rotation. -/
theorem lineCoordinate_flatBox_add_period (z : ℝ → MonopoleFloer.Field Y) (q : ℍ[ℝ]) {c x : ℂ}
    (hx : ‖x‖ < T.radius) :
    lineCoordinate he u v z (T.flatBox ν) (fun _ => q) (c + T.period * I, x) =
      lineCoordinate he u v z (T.flatBox ν) (fun _ => q)
        (c, exp ((ν * T.period : ℝ) * I) * x) := by
  have h1 := T.flatBox_add_zsmul ν 1 c hx
  rw [Int.cast_one, one_mul, one_mul] at h1
  simp only [lineCoordinate, h1]

/-- The fibres of the line bundle over the tube are glued by a rotation. -/
theorem lineConnection_flatBox_add_period (a : ℝ → Y → Fin 3 → ℝ) (q : ℍ[ℝ]) {c x : ℂ}
    (hx : ‖x‖ < T.radius) (y : ℂ) :
    lineConnection he u a (T.flatBox ν) (fun _ => q) (c + T.period * I, x) (0, y) =
      lineConnection he u a (T.flatBox ν) (fun _ => q) (c, exp ((ν * T.period : ℝ) * I) * x)
        (0, exp ((ν * T.period : ℝ) * I) * y) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ, θ = exp ((ν * T.period : ℝ) * I) := ⟨_, rfl⟩
  have hθ1 : ‖θ‖ = 1 := by rw [hθ, norm_exp_ofReal_mul_I]
  rw [← hθ]
  have h0 : {c : ℂ × ℂ | ‖c.2‖ < T.radius} ∈ 𝓝 (c, x) :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hx
  have hF (c : ℂ × ℂ) (hc : ‖c.2‖ < T.radius) : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1
      (T.flatBox ν) c := ((T.contMDiffOn_flatBox ν).contMDiffAt
        ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hc)).of_le (by simp)
  have h1 : (fun c : ℂ × ℂ => T.flatBox ν (c.1 + T.period * I, c.2)) =ᶠ[𝓝 (c, x)]
      fun c => T.flatBox ν (c.1, θ * c.2) := by
    filter_upwards [h0] with c hc
    have h2 := T.flatBox_add_zsmul ν 1 c.1 hc
    rwa [Int.cast_one, one_mul, one_mul, ← hθ] at h2
  have hd1 : HasFDerivAt (fun c : ℂ × ℂ => (c.1 + T.period * I, c.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) (c, x) :=
    (hasFDerivAt_fst.add_const _).prodMk hasFDerivAt_snd
  have hd2 : HasFDerivAt (fun c : ℂ × ℂ => (c.1, θ * c.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (θ • ContinuousLinearMap.snd ℝ ℂ ℂ)) (c, x) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul θ)
  have h2 := lineConnection_congr (he := he) (u := u) (a := a) h1 (q := fun _ => q) .rfl
  rw [lineConnection_comp (q := fun _ => q) (hF _ hx) hd1.differentiableAt
    (differentiableAt_const q), lineConnection_comp (q := fun _ => q) (hF _ (by
      rwa [norm_mul, hθ1, one_mul])) hd2.differentiableAt (differentiableAt_const q), hd1.fderiv,
    hd2.fderiv] at h2
  simpa using congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L (0, y)) h2

/-- A trajectory moved in time, in flat coordinates. -/
theorem lineCoordinate_flatBox_comp_add (z : ℝ → MonopoleFloer.Field Y) (a : ℝ) (q : ℍ[ℝ])
    (c x : ℂ) : lineCoordinate he u v (fun t => z (t + a)) (T.flatBox ν) (fun _ => q) (c, x) =
      lineCoordinate he u v z (T.flatBox ν) (fun _ => q) (c + a, x) := by
  simp [lineCoordinate, LinearTube.flatBox, alphaPath]

end SeibergWitten.VortexPosition
