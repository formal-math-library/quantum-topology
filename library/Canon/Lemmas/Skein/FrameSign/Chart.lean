/-
The vectors and frames that a parallelization gives along a map of three-space into a manifold.
-/
import Canon.Lemmas.Skein.FrameSign.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frames in a coordinate chart of a parallelized manifold

Let `τ` be a parallelization of a manifold `M` and `φ` a map of `ℝ³` into `M`, for instance a
coordinate ball.  A vector `u` of `ℝ³` at a point `p` of `ℝ³` is carried by the differential of
`φ` and by `τ` to a vector of `ℝ³`, `Skein.FrameSign.chartVec J τ φ p u`, and a pair of vectors at
`p` to a frame, `Skein.FrameSign.chartFrame J τ φ p u v`.  The frames of a band `φ ∘ S` are the
frames of the partial derivatives of `S`.

## Main definitions and results

* `Skein.FrameSign.chartVec`, `Skein.FrameSign.chartFrame`: the vector and the frame that `τ`
  gives to a vector and to a pair of vectors of `ℝ³` carried by `φ`.
* `Skein.FrameSign.planeDir θ`: the horizontal unit vector of `ℝ³` at the angle `θ`.
* `Skein.FrameSign.IsParallelization.continuousOn_chartFrame`: the frame depends continuously
  on the point and on the pair, where the differential is injective and the pair independent.
* `Skein.FrameSign.bandFrame_chart_comp`: the frame of the band `φ ∘ S`.
* `Skein.FrameSign.IsParallelization.seg_chartFrame_planeDir`: the frame of a pair of
  horizontal directions at a fixed angle from each other, turning once around at a fixed point,
  has sign `-1`.
-/

open scoped Manifold ContDiff
open Matrix Set Real

noncomputable section

namespace Skein.FrameSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (τ : TangentBundle J M → Fin 3 → ℝ) (φ : EuclideanSpace ℝ (Fin 3) → M)

/-- The vector of `ℝ³` that the map `τ` on the tangent bundle of `M` gives to the vector `u` of
`ℝ³` at the point `p`, carried into `M` by the differential of `φ`. -/
def chartVec (p u : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  τ ⟨φ p, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p u⟩

/-- The frame of the pair of vectors of `ℝ³` that `τ` gives to the vectors `u` and `v` of `ℝ³` at
the point `p`, carried into `M` by the differential of `φ`. -/
def chartFrame (p u v : EuclideanSpace ℝ (Fin 3)) : Frame :=
  flagFrame (chartVec J τ φ p u) (chartVec J τ φ p v)

/-- The horizontal unit vector of `ℝ³` at the angle `θ`. -/
def planeDir (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos θ, sin θ, 0]

/-- The horizontal unit vector at the angle `θ` in terms of those at the angles `0` and
`π / 2`. -/
theorem planeDir_eq (θ : ℝ) : planeDir θ = cos θ • planeDir 0 + sin θ • planeDir (π / 2) := by
  ext i
  fin_cases i <;> simp [planeDir]

/-- The horizontal unit vector has period `2π` in the angle. -/
theorem planeDir_add_two_pi (θ : ℝ) : planeDir (θ + 2 * π) = planeDir θ := by
  simp [planeDir]

/-- The horizontal unit vector depends continuously on the angle. -/
theorem continuous_planeDir : Continuous planeDir := by
  unfold planeDir
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_cos
  · exact continuous_sin
  · exact continuous_const

/-- Two horizontal unit vectors at an angle `α` with `sin α ≠ 0` from each other stay independent
when the second is moved towards the vertical unit vector. -/
theorem linearIndependent_planeDir_add {α : ℝ} (hα : sin α ≠ 0) (θ c : ℝ) :
    LinearIndependent ℝ ![planeDir θ,
      (1 - c) • planeDir (θ + α) + c • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a * cos θ + b * ((1 - c) * cos (θ + α)) = 0 := by
    simpa [planeDir] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hab
  have h1 : a * sin θ + b * ((1 - c) * sin (θ + α)) = 0 := by
    simpa [planeDir] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hab
  have h2 : b * c = 0 := by
    simpa [planeDir] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hab
  have hsc := sin_sq_add_cos_sq θ
  rw [cos_add] at h0
  rw [sin_add] at h1
  have hb : b * (1 - c) = 0 := by
    have h : b * (1 - c) * sin α * (sin θ ^ 2 + cos θ ^ 2) = 0 := by
      linear_combination cos θ * h1 - sin θ * h0
    rw [hsc, mul_one] at h
    exact (mul_eq_zero.1 h).resolve_right hα
  have hb0 : b = 0 := by linarith
  have ha : a * (sin θ ^ 2 + cos θ ^ 2) = 0 := by
    rw [hb0] at h0 h1
    linear_combination cos θ * h0 + sin θ * h1
  rw [hsc, mul_one] at ha
  exact ⟨ha, hb0⟩

/-- The horizontal unit vectors at the angles `0` and `π / 2` and the vertical unit vector are
independent. -/
theorem linearIndependent_planeDir_basis :
    LinearIndependent ℝ ![planeDir 0, planeDir (π / 2),
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h0 : g 0 = 0 := by
    simpa [planeDir] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hg
  have h1 : g 1 = 0 := by
    simpa [planeDir] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hg
  have h2 : g 2 = 0 := by
    simpa [planeDir] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hg
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

variable {J τ φ} [IsManifold J ∞ M]

/-- The vector that a parallelization gives to a vector of `ℝ³` at a point, carried by `φ`, is
linear in the vector. -/
theorem IsParallelization.isLinearMap_chartVec (hτ : IsParallelization J τ)
    (φ : EuclideanSpace ℝ (Fin 3) → M) (p : EuclideanSpace ℝ (Fin 3)) :
    IsLinearMap ℝ (chartVec J τ φ p) where
  map_add u v := (congrArg (fun z => τ ⟨φ p, z⟩)
    ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p).map_add u v)).trans (hτ.map_add _ _ _)
  map_smul c u := (congrArg (fun z => τ ⟨φ p, z⟩)
    ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p).map_smul c u)).trans (hτ.map_smul _ _ _)

/-- The vector that a parallelization gives to a sum of vectors of `ℝ³` at a point. -/
theorem IsParallelization.chartVec_add (hτ : IsParallelization J τ)
    (φ : EuclideanSpace ℝ (Fin 3) → M) (p u v : EuclideanSpace ℝ (Fin 3)) :
    chartVec J τ φ p (u + v) = chartVec J τ φ p u + chartVec J τ φ p v :=
  (hτ.isLinearMap_chartVec φ p).map_add u v

/-- The vector that a parallelization gives to a multiple of a vector of `ℝ³` at a point. -/
theorem IsParallelization.chartVec_smul (hτ : IsParallelization J τ)
    (φ : EuclideanSpace ℝ (Fin 3) → M) (p : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : chartVec J τ φ p (c • u) = c • chartVec J τ φ p u :=
  (hτ.isLinearMap_chartVec φ p).map_smul c u

/-- For a smooth map `φ`, the vector that a parallelization gives to a vector of `ℝ³` at a point
depends continuously on the point and the vector. -/
theorem IsParallelization.continuous_chartVec (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ) :
    Continuous fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      chartVec J τ φ q.1 q.2 :=
  hτ.continuous.comp (continuous_tangent hφ)

/-- Where the differential of `φ` is injective, a vector of `ℝ³` to which a parallelization gives
the vector `0` is `0`. -/
theorem IsParallelization.eq_zero_of_chartVec_eq_zero (hτ : IsParallelization J τ)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    {u : EuclideanSpace ℝ (Fin 3)} (h : chartVec J τ φ p u = 0) : u = 0 := by
  have h2 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p u = 0 := hτ.injective _ _ h
  exact hp (h2.trans (map_zero (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p)).symm)

/-- Where the differential of `φ` is injective, a parallelization gives independent vectors to
independent vectors of `ℝ³`. -/
theorem IsParallelization.linearIndependent_chartVec (hτ : IsParallelization J τ)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p)) {ι : Type*}
    {v : ι → EuclideanSpace ℝ (Fin 3)} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ fun i => chartVec J τ φ p (v i) := by
  have hker : LinearMap.ker ((hτ.isLinearMap_chartVec φ p).mk' _) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    exact hτ.eq_zero_of_chartVec_eq_zero hp hu
  exact hv.map' _ hker

/-- Where the differential of `φ` is injective, the vectors that a parallelization gives to two
independent vectors of `ℝ³` have a nonzero cross product. -/
theorem IsParallelization.cross_chartVec_ne_zero (hτ : IsParallelization J τ)
    {p : EuclideanSpace ℝ (Fin 3)}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p))
    {u v : EuclideanSpace ℝ (Fin 3)} (huv : LinearIndependent ℝ ![u, v]) :
    chartVec J τ φ p u ⨯₃ chartVec J τ φ p v ≠ 0 := by
  rw [crossProduct_ne_zero_iff_linearIndependent]
  have h1 := hτ.linearIndependent_chartVec hp huv
  have h2 : ![chartVec J τ φ p u, chartVec J τ φ p v] =
      fun i => chartVec J τ φ p (![u, v] i) := by
    funext i
    fin_cases i <;> rfl
  rw [h2]
  exact h1

/-- The frame that a parallelization gives to a pair of vectors of `ℝ³` at a point, carried by a
smooth map `φ`, is continuous on every set on which the point and the two vectors depend
continuously on a parameter, the differential of `φ` at the point is injective, and the two
vectors are independent. -/
theorem IsParallelization.continuousOn_chartFrame (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ) {X : Type*} [TopologicalSpace X]
    {p u v : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} (hp : ContinuousOn p s)
    (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hinj : ∀ x ∈ s, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (p x)))
    (hind : ∀ x ∈ s, LinearIndependent ℝ ![u x, v x]) :
    ContinuousOn (fun x => chartFrame J τ φ (p x) (u x) (v x)) s := by
  have hc := hτ.continuous_chartVec hφ
  have h1 : ContinuousOn (fun x => chartVec J τ φ (p x) (u x)) s :=
    hc.comp_continuousOn (hp.prodMk hu)
  have h2 : ContinuousOn (fun x => chartVec J τ φ (p x) (v x)) s :=
    hc.comp_continuousOn (hp.prodMk hv)
  exact continuousOn_flagFrame_comp h1 h2 fun x hx =>
    hτ.cross_chartVec_ne_zero (hinj x hx) (hind x hx)

omit [IsManifold J ∞ M] in
/-- **The frame of a band in a chart.**  The frame at `q` of the band `φ ∘ S`, for a band `S` in
`ℝ³`, is the frame of the two partial derivatives of `S` at `q`, carried by `φ`. -/
theorem bandFrame_chart_comp {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ × ℝ}
    (hφ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ (S q))
    (hS : DifferentiableAt ℝ S q) :
    bandFrame J τ (fun q => φ (S q)) q =
      chartFrame J τ φ (S q) (fderiv ℝ S q (1, 0)) (fderiv ℝ S q (0, 1)) := by
  have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (I'' := J) q
    (f := S) (g := φ) hφ hS.mdifferentiableAt
  have h5 : (fun q : ℝ × ℝ => φ (S q)) = φ ∘ S := rfl
  unfold bandFrame chartFrame chartVec
  rw [h5, h4, mfderiv_eq_fderiv]
  rfl

/-- **A turn of a planar frame in a chart.**  Let `φ` be a smooth map of `ℝ³` into a parallelized
manifold whose differential at `p` is injective.  The frames at `p` of the pairs of horizontal
unit vectors at the angles `θ` and `θ + α`, with `sin α ≠ 0`, have sign `-1` along every full
turn of `θ`: moving the second vector to the vertical unit vector deforms them to the frames of
a vector turning in a plane transverse to a fixed one. -/
theorem IsParallelization.seg_chartFrame_planeDir (hτ : IsParallelization J τ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J ∞ φ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J φ p)) {α : ℝ}
    (hα : sin α ≠ 0) (θ₀ : ℝ) :
    seg (fun θ => chartFrame J τ φ p (planeDir θ) (planeDir (θ + α))) θ₀ (θ₀ + 2 * π) = -1 := by
  set e₃ : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1] with he₃
  have hG : ContinuousOn
      (fun q : ℝ × ℝ => chartFrame J τ φ p (planeDir q.1)
        ((1 - q.2) • planeDir (q.1 + α) + q.2 • e₃))
      (uIcc θ₀ (θ₀ + 2 * π) ×ˢ uIcc (0 : ℝ) 1) := by
    have h1 : Continuous fun q : ℝ × ℝ => planeDir q.1 := continuous_planeDir.comp continuous_fst
    have h2 : Continuous fun q : ℝ × ℝ => planeDir (q.1 + α) :=
      continuous_planeDir.comp (continuous_fst.add continuous_const)
    have h3 : Continuous fun q : ℝ × ℝ => (1 - q.2) • planeDir (q.1 + α) + q.2 • e₃ :=
      ((continuous_const.sub continuous_snd).smul h2).add (continuous_snd.smul continuous_const)
    exact hτ.continuousOn_chartFrame hφ continuousOn_const h1.continuousOn h3.continuousOn
      (fun _ _ => hp) fun q _ => linearIndependent_planeDir_add hα q.1 q.2
  have hab : ∀ c ∈ uIcc (0 : ℝ) 1,
      chartFrame J τ φ p (planeDir θ₀) ((1 - c) • planeDir (θ₀ + α) + c • e₃) =
        chartFrame J τ φ p (planeDir (θ₀ + 2 * π))
          ((1 - c) • planeDir (θ₀ + 2 * π + α) + c • e₃) := by
    intro c _
    have e : θ₀ + 2 * π + α = θ₀ + α + 2 * π := by ring
    rw [e, planeDir_add_two_pi, planeDir_add_two_pi]
  have h := FundamentalGroup.segValue_eq_of_homotopy_loop (φ := spin) (η := spider)
    (G := fun q : ℝ × ℝ => chartFrame J τ φ p (planeDir q.1)
      ((1 - q.2) • planeDir (q.1 + α) + q.2 • e₃)) hG hab
  have h0 : (fun θ : ℝ => chartFrame J τ φ p (planeDir θ)
      ((1 - (0 : ℝ)) • planeDir (θ + α) + (0 : ℝ) • e₃)) =
      fun θ => chartFrame J τ φ p (planeDir θ) (planeDir (θ + α)) := by
    funext θ
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have h1 : (fun θ : ℝ => chartFrame J τ φ p (planeDir θ)
      ((1 - (1 : ℝ)) • planeDir (θ + α) + (1 : ℝ) • e₃)) =
      fun θ => flagFrame (cos θ • chartVec J τ φ p (planeDir 0) +
        sin θ • chartVec J τ φ p (planeDir (π / 2))) (chartVec J τ φ p e₃) := by
    funext θ
    rw [sub_self, zero_smul, one_smul, zero_add, chartFrame, planeDir_eq θ, hτ.chartVec_add,
      hτ.chartVec_smul, hτ.chartVec_smul]
  have hind : LinearIndependent ℝ ![chartVec J τ φ p (planeDir 0),
      chartVec J τ φ p (planeDir (π / 2)), chartVec J τ φ p e₃] := by
    have h4 := hτ.linearIndependent_chartVec hp linearIndependent_planeDir_basis
    have h5 : ![chartVec J τ φ p (planeDir 0), chartVec J τ φ p (planeDir (π / 2)),
        chartVec J τ φ p e₃] =
        fun i => chartVec J τ φ p (![planeDir 0, planeDir (π / 2), e₃] i) := by
      funext i
      fin_cases i <;> rfl
    rw [h5]
    exact h4
  rw [h0, h1] at h
  rw [seg, h]
  exact seg_flagFrame_turn hind θ₀

end Skein.FrameSign
