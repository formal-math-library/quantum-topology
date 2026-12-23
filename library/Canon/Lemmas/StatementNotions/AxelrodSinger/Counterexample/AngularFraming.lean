/-
The angular form of a metric does not depend on the orthonormal framing.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.AngularVertical
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.BoundaryValueFace

/-!
# The angular form does not depend on the framing

On the vectors tangent to the face the angular forms of two positive orthonormal framings of one
metric agree: their difference vanishes as soon as one vector is vertical and is closed, so it does
not depend on the direction, and it changes its sign with the direction.

## Main results

* `StatementNotions.AxelrodSinger.angularForm_eq_of_isOrthonormalFraming`: the forms on the face.
* `StatementNotions.AxelrodSinger.angularForm_field_eq`: their pullbacks by a vector field.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Filter Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {τ τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {c : M}

/-- The connection vector of a frame read in the chart at `x₀`. -/
def chartConnection {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : M)
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (frameConnectionVector he ((extChartAt (𝓡 3) x₀).symm z)).comp
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z) ((extChartAt (𝓡 3) x₀).symm z))

/-- On a vertical vector the angular forms of two orthonormal framings agree. -/
private theorem angularForm_vertical_eq (h : IsOrthonormalFraming g o τ)
    (h' : IsOrthonormalFraming g o τ') {q : PolarSpace} (hq : q.1 ∈ (extChartAt (𝓡 3) c).target)
    (hu : q.2.2 ≠ 0) (a b : PolarSpace) (hb : b.1 = 0) :
    angularForm (fun q => Manifold.framedDirection c τ (q.1, q.2.2))
        (polarConnection h.smooth c) q ![a, b] =
      angularForm (fun q => Manifold.framedDirection c τ' (q.1, q.2.2))
        (polarConnection h'.smooth c) q ![a, b] := by
  obtain ⟨Ω, Γ, hskew, hsym, hrel, -⟩ := FormCoeff.exists_connection
    (((Manifold.contDiffOn_positiveFrameInChart (g := g) (o := o) c).contDiffAt
      ((isOpen_extChartAt_target c).mem_nhds hq)).differentiableAt (by simp))
    (Manifold.isInvertible_positiveFrameInChart (g := g) (o := o) hq)
  simp only [Parametrix.stdBasis_three] at hskew
  rw [h.angularForm_vertical hq hu hskew hsym hrel a b hb,
    h'.angularForm_vertical hq hu hskew hsym hrel a b hb]

/-- **The angular form does not depend on the orthonormal framing**, on the vectors tangent to the
face. -/
theorem angularForm_eq_of_isOrthonormalFraming (h : IsOrthonormalFraming g o τ)
    (h' : IsOrthonormalFraming g o τ') {q : PolarSpace} (hq : q.1 ∈ (extChartAt (𝓡 3) c).target)
    (h0 : q.2.1 = 0) (hu : q.2.2 ≠ 0) {a b : PolarSpace} (ha : a.2.1 = 0) (hb : b.2.1 = 0) :
    angularForm (fun q => Manifold.framedDirection c τ (q.1, q.2.2))
        (polarConnection h.smooth c) q ![a, b] =
      angularForm (fun q => Manifold.framedDirection c τ' (q.1, q.2.2))
        (polarConnection h'.smooth c) q ![a, b] := by
  obtain ⟨y, t, u⟩ := q
  obtain rfl : t = 0 := h0
  set ang := angularForm (fun q : PolarSpace => Manifold.framedDirection c τ (q.1, q.2.2))
    (polarConnection h.smooth c) with hang
  set ang' := angularForm (fun q : PolarSpace => Manifold.framedDirection c τ' (q.1, q.2.2))
    (polarConnection h'.smooth c) with hang'
  have hface : ∀ q ∈ chartPairDomain c univ, q.2.1 = 0 → ∀ a b : PolarSpace,
      a.2.1 = 0 → b.2.1 = 0 → b.1 = 0 → (-ang') q ![a, b] = -(1 * ang q ![a, b]) := by
    intro q hq _ a b _ _ hb
    rw [one_mul, angularForm_vertical_eq h h' hq.1 hq.2.2.2.2 a b hb]
    rfl
  have hsmooth : ContDiffOn ℝ ∞ (-ang') (chartPairDomain c univ) := fun q hq =>
    (contDiffAt_angularForm (contDiffAt_polarDirection h'.smooth c hq.1)
      (contDiffAt_polarConnection h'.smooth c hq.1)
      (polarDirection_ne_zero c hq.1 hq.2.2.2.2)).neg.contDiffWithinAt
  have hclosed : ∀ q ∈ chartPairDomain c univ, 0 < q.2.1 → _root_.extDeriv (-ang') q = 0 := by
    intro q hq _
    rw [← neg_one_smul ℝ ang', extDeriv_smul, extDeriv_angularForm
      (contDiffAt_polarDirection h'.smooth c hq.1) (contDiffAt_polarConnection h'.smooth c hq.1)
      (polarDirection_ne_zero c hq.1 hq.2.2.2.2), smul_zero]
  have hzero : ∀ v w : E₃, horizontalPart h.smooth c 1 (-ang') y u ![v, w] = 0 := by
    intro v w
    have h1 := congrArg (fun η : E₃ [⋀^Fin 2]→L[ℝ] ℝ => η ![v, w])
      (horizontalPart_eq h.smooth hface isOpen_univ hsmooth hclosed hq (mem_univ _) hu
        (neg_ne_zero.2 hu))
    have h2 := angularForm_polar_reflect h.smooth c (q := (y, 0, u)) hq hu (v, 0, 0) (w, 0, 0)
    have h3 := angularForm_polar_reflect h'.smooth c (q := (y, 0, u)) hq hu (v, 0, 0) (w, 0, 0)
    simp only [neg_zero] at h2 h3
    simp only [horizontalPart_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply] at h1 ⊢
    rw [h2, h3] at h1
    linarith
  have h1 := face_apply h.smooth hface (mem_chartPairDomain_face hq (mem_univ _) hu) rfl ha hb
  rw [hzero] at h1
  simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply] at h1
  linarith

/-- The angular form of a framing along a vector field is the pullback of the form on the face. -/
private theorem angularForm_field (h : IsLocalFrameOn (𝓡 3) E₃ ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ) {X : E₃ → E₃} {z : E₃}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) (hX : ContDiffAt ℝ ∞ X z) (h0 : X z ≠ 0) (v w : E₃) :
    angularForm (fun z => Manifold.framedDirection c τ (z, X z)) (chartConnection h c) z ![v, w] =
      angularForm (fun q : PolarSpace => Manifold.framedDirection c τ (q.1, q.2.2))
        (polarConnection h c) (z, 0, X z) ![(v, 0, fderiv ℝ X z v), (w, 0, fderiv ℝ X z w)] := by
  set S : E₃ → PolarSpace := fun z => (z, 0, X z) with hS
  have hSs : ContDiffAt ℝ ∞ S z := contDiffAt_id.prodMk (contDiffAt_const.prodMk hX)
  have hSd : ∀ y, DifferentiableAt ℝ X y → ∀ v, fderiv ℝ S y v = (v, 0, fderiv ℝ X y v) := by
    intro y hy v
    rw [show fderiv ℝ S y = _ from ((hasFDerivAt_id y).prodMk
      ((hasFDerivAt_const (0 : ℝ) y).prodMk hy.hasFDerivAt)).fderiv]
    rfl
  have hev : (fun y => (polarConnection h c (S y)).comp (fderiv ℝ S y)) =ᶠ[𝓝 z]
      chartConnection h c := by
    filter_upwards [(hX.of_le (m := 1) (by simp)).eventually (by simp)] with y hy
    refine ContinuousLinearMap.ext fun v => ?_
    show polarConnection h c (S y) (fderiv ℝ S y v) = _
    rw [hSd y (hy.differentiableAt (by simp))]
    rfl
  have hcomp := angularForm_comp hSs (contDiffAt_polarDirection h c (q := S z) hz)
    (contDiffAt_polarConnection h c (q := S z) hz)
    (polarDirection_ne_zero c (q := S z) hz h0)
  rw [← angularForm_congr (Filter.EventuallyEq.refl _ _) hev]
  refine (congrArg (fun η : E₃ [⋀^Fin 2]→L[ℝ] ℝ => η ![v, w]) hcomp).trans ?_
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i
  · exact hSd z (hX.differentiableAt (by simp)) v
  · exact hSd z (hX.differentiableAt (by simp)) w

/-- **The angular form along a vector field does not depend on the orthonormal framing.** -/
theorem angularForm_field_eq (h : IsOrthonormalFraming g o τ) (h' : IsOrthonormalFraming g o τ')
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) c).target) (hX : ContDiffAt ℝ ∞ X z) (h0 : X z ≠ 0)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    angularForm (fun z => Manifold.framedDirection c τ (z, X z)) (chartConnection h.smooth c)
        z ![v, w] =
      angularForm (fun z => Manifold.framedDirection c τ' (z, X z)) (chartConnection h'.smooth c)
        z ![v, w] := by
  rw [angularForm_field h.smooth hz hX h0, angularForm_field h'.smooth hz hX h0]
  exact angularForm_eq_of_isOrthonormalFraming h h' hz rfl h0 rfl rfl

end StatementNotions.AxelrodSinger

end
