/-
The frames of the strips of a cut of a crossing at their ends.
-/
import Canon.Lemmas.Skein.FrameSign.Chart
import Canon.Lemmas.Skein.FrameSign.CrossingCutManifold

/-!
# The frames of the strips of a cut at their ends

The two strips of a cut of a crossing seen through a chart `φ : ℝ³ → M`
(`Skein.KauffmanSphere.IsCrossingCutM`) leave the box of the chart and come back to it as flat
strips along the axes of the plane.  For a parallelization of `M`, the frame of such a strip at
its beginning and at its end is therefore the frame of a flat band through the centre of a face
of the box, travelling outwards at the beginning and inwards at the end
(`Skein.KauffmanSphere.IsCrossingCutM.bandFrame_start`,
`Skein.KauffmanSphere.IsCrossingCutM.bandFrame_finish`).

The general statement is `Skein.FrameSign.bandFrame_eq_chartFrame_planeDir`: a band which, near
a point of the strip, is seen through the chart as a flat strip of the plane, travelling in the
direction of angle `θ` with its left side on the left, has at this point the frame of the flat
band of direction `θ`, that is, the frame in the chart of the horizontal unit vectors at the
angles `θ` and `θ + π / 2`.
-/

open scoped Manifold ContDiff Topology
open Matrix Set FundamentalGroup

noncomputable section

namespace Skein

namespace FrameSign

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M}

/-- The frame of a band at a point only depends on the band near the point. -/
theorem bandFrame_congr_of_eventuallyEq {β β' : ℝ × ℝ → M} {q : ℝ × ℝ} (h : β =ᶠ[𝓝 q] β') :
    bandFrame J τ β q = bandFrame J τ β' q := by
  have key : ∀ w : ℝ × ℝ, (⟨β q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β q w⟩ : TangentBundle J M) =
      ⟨β' q, mfderiv 𝓘(ℝ, ℝ × ℝ) J β' q w⟩ := by
    intro w
    rw [h.mfderiv_eq, h.self_of_nhds]
  rw [bandFrame, bandFrame, key, key]

/-- The horizontal direction of angle `θ + π` is the opposite of the direction of angle `θ`. -/
theorem planeDir_add_pi (θ : ℝ) : planeDir (θ + Real.pi) = -planeDir θ := by
  ext i
  fin_cases i <;> simp [planeDir, Real.cos_add_pi, Real.sin_add_pi]

/-- The four axes of the plane are the directions of the multiples of a quarter turn. -/
theorem axis_eq (d : Fin 4) :
    axis d = (Real.cos ((d : ℕ) * (Real.pi / 2)), Real.sin ((d : ℕ) * (Real.pi / 2))) := by
  have h2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have h3 : (3 : ℝ) * (Real.pi / 2) = Real.pi + Real.pi / 2 := by ring
  fin_cases d
  · simp [axis]
  · simp [axis]
  · simp [axis, h2]
  · simp [axis, h3, Real.cos_add, Real.sin_add]

/-- A flat strip along an axis of the plane, in terms of the horizontal directions. -/
theorem flatEnd_axis (d : Fin 4) (r t : ℝ) :
    flatEnd (axis d) r t = r • planeDir ((d : ℕ) * (Real.pi / 2)) +
      (t / 4) • planeDir ((d : ℕ) * (Real.pi / 2) + Real.pi / 2) := by
  rw [axis_eq]
  ext i
  fin_cases i
  · simp [flatEnd, planeDir, Real.cos_add_pi_div_two]
    ring
  · simp [flatEnd, planeDir, Real.sin_add_pi_div_two]
  · simp [flatEnd, planeDir]

variable [IsManifold J ∞ M]

/-- **The frame of a flat band seen through a chart.**  If, near the point `q₀` of the strip,
the band `β` is seen through the chart `φ` as the flat strip of the horizontal plane through
`p₀` whose lengthwise direction has the angle `θ` and whose crosswise direction has the angle
`θ + π / 2`, then the frame of `β` at `q₀` is the frame of the flat band through `p₀` of
direction `θ`. -/
theorem bandFrame_eq_chartFrame_planeDir (hτ : IsParallelization J τ) {β : ℝ × ℝ → M} {q₀ : ℝ × ℝ}
    {p₀ : E3} {θ r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hφ : MDifferentiableAt 𝓘(ℝ, E3) J φ p₀)
    (h : ∀ᶠ q in 𝓝 q₀, β q = φ (p₀ + (r * (q.1 - q₀.1)) • planeDir θ +
      (s * (q.2 - q₀.2)) • planeDir (θ + Real.pi / 2))) :
    bandFrame J τ β q₀ = chartFrame J τ φ p₀ (planeDir θ) (planeDir (θ + Real.pi / 2)) := by
  let S : ℝ × ℝ → E3 := fun q => p₀ + (r * (q.1 - q₀.1)) • planeDir θ +
    (s * (q.2 - q₀.2)) • planeDir (θ + Real.pi / 2)
  have hS0 : S q₀ = p₀ := by simp [S]
  have hS : HasFDerivAt S
      ((r • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (planeDir θ) +
        (s • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (planeDir (θ + Real.pi / 2))) q₀ := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => r * (q.1 - q₀.1))
        (r • ContinuousLinearMap.fst ℝ ℝ ℝ) q₀ :=
      (hasFDerivAt_fst.sub_const _).const_mul r
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => s * (q.2 - q₀.2))
        (s • ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ :=
      (hasFDerivAt_snd.sub_const _).const_mul s
    exact ((h1.smul_const (planeDir θ)).const_add p₀).add
      (h2.smul_const (planeDir (θ + Real.pi / 2)))
  have e1 : fderiv ℝ S q₀ (1, 0) = r • planeDir θ := by
    rw [hS.fderiv]
    simp
  have e2 : fderiv ℝ S q₀ (0, 1) = s • planeDir (θ + Real.pi / 2) := by
    rw [hS.fderiv]
    simp
  have h3 : bandFrame J τ β q₀ = bandFrame J τ (fun q => φ (S q)) q₀ :=
    bandFrame_congr_of_eventuallyEq h
  rw [h3, bandFrame_chart_comp (by rw [hS0]; exact hφ) hS.differentiableAt, e1, e2, hS0,
    chartFrame, chartFrame, hτ.chartVec_smul, hτ.chartVec_smul]
  have h4 := flagFrame_smul_add (chartVec J τ φ p₀ (planeDir θ))
    (chartVec J τ φ p₀ (planeDir (θ + Real.pi / 2))) hr 0 hs
  rw [zero_smul, zero_add] at h4
  exact h4

end FrameSign

namespace KauffmanSphere

open FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M} {m : ℕ}
  {bZ : Fin m → ℝ × ℝ → M} {Λ : Fin 2 → ℝ × ℝ → M} {len lS lE : Fin 2 → ℝ}
  {dS dE : Fin 2 → Fin 4}

/-- **The frame of a strip of a cut at its beginning**: the frame of the flat band through the
centre of the face of the box on which the strip begins, travelling outwards. -/
theorem IsCrossingCutM.bandFrame_start (h : IsCrossingCutM J φ bZ Λ len lS lE dS dE)
    (hτ : IsParallelization J τ) (k : Fin 2)
    (hφ : MDifferentiableAt 𝓘(ℝ, E3) J φ (flatEnd (axis (dS k)) (5 / 2) 0)) :
    bandFrame J τ (Λ k) (0, 0) =
      chartFrame J τ φ (flatEnd (axis (dS k)) (5 / 2) 0)
        (planeDir (((dS k : ℕ) : ℝ) * (Real.pi / 2)))
        (planeDir (((dS k : ℕ) : ℝ) * (Real.pi / 2) + Real.pi / 2)) := by
  have hl := h.lS_pos k
  refine bandFrame_eq_chartFrame_planeDir hτ (r := 1 / lS k) (s := 1 / 4) (by positivity)
    (by norm_num) hφ ?_
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), |q.1| < lS k / 2 ∧ |q.2| < 1 := by
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => |q.1|) (0, 0) := by fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (0, 0) := by fun_prop
    exact (hc1.eventually_lt continuousAt_const (by simpa using half_pos hl)).and
      (hc2.eventually_lt continuousAt_const (by simp))
  filter_upwards [h1] with q hq
  have h2 := h.start k q.1 q.2 hq.1.le hq.2.le
  rw [show Λ k q = Λ k (q.1, q.2) from rfl, h2, flatEnd_axis, flatEnd_axis]
  congr 1
  module

/-- **The frame of a strip of a cut at its end**: the frame of the flat band through the centre
of the face of the box on which the strip ends, travelling inwards. -/
theorem IsCrossingCutM.bandFrame_finish (h : IsCrossingCutM J φ bZ Λ len lS lE dS dE)
    (hτ : IsParallelization J τ) (k : Fin 2)
    (hφ : MDifferentiableAt 𝓘(ℝ, E3) J φ (flatEnd (axis (dE k)) (5 / 2) 0)) :
    bandFrame J τ (Λ k) (len k, 0) =
      chartFrame J τ φ (flatEnd (axis (dE k)) (5 / 2) 0)
        (planeDir ((((dE k : ℕ) : ℝ) + 2) * (Real.pi / 2)))
        (planeDir ((((dE k : ℕ) : ℝ) + 2) * (Real.pi / 2) + Real.pi / 2)) := by
  have hl := h.lE_pos k
  have hθ : (((dE k : ℕ) : ℝ) + 2) * (Real.pi / 2) =
      ((dE k : ℕ) : ℝ) * (Real.pi / 2) + Real.pi := by ring
  rw [hθ]
  refine bandFrame_eq_chartFrame_planeDir hτ (r := 1 / lE k) (s := 1 / 4) (by positivity)
    (by norm_num) hφ ?_
  have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (len k, 0), |len k - q.1| < lE k / 2 ∧ |q.2| < 1 := by
    have hc1 : ContinuousAt (fun q : ℝ × ℝ => |len k - q.1|) (len k, 0) := by fun_prop
    have hc2 : ContinuousAt (fun q : ℝ × ℝ => |q.2|) (len k, 0) := by fun_prop
    exact (hc1.eventually_lt continuousAt_const (by simpa using half_pos hl)).and
      (hc2.eventually_lt continuousAt_const (by simp))
  filter_upwards [h1] with q hq
  have h2 := h.finish k (len k - q.1) q.2 hq.1.le hq.2.le
  rw [sub_sub_cancel] at h2
  have h3 : ((dE k : ℕ) : ℝ) * (Real.pi / 2) + Real.pi + Real.pi / 2 =
      ((dE k : ℕ) : ℝ) * (Real.pi / 2) + Real.pi / 2 + Real.pi := by ring
  rw [show Λ k q = Λ k (q.1, q.2) from rfl, h2, flatEnd_axis, flatEnd_axis, h3,
    planeDir_add_pi, planeDir_add_pi]
  congr 1
  module

end KauffmanSphere

end Skein
