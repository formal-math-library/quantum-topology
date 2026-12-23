/-
The values of a polar kernel along an isotopy that starts along a field of a frame.
-/
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.MovingPair
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.RelatedFrame

/-!
# A polar kernel along an isotopy

Let `π : N → M` be a local isometry, let `ε` be an orthonormal framing of `N` and let `Y t` be a
family of maps of `N` that leaves the identity along the field with constant coordinates `u` in
`ε`.  On the pairs `(π y, π (Y t y))` a polar kernel of `M` extends smoothly to `t = 0`, and there
only the differential of the component of the connection of `ε` along `u` is left of the angular
form.

## Main results

* `StatementNotions.AxelrodSinger.exists_isotopy_value`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Filter Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The component of the connection of a frame along a direction, a one-form. -/
def directionForm {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : EuclideanSpace ℝ (Fin 3)) (y : N) : TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
    ((innerSL ℝ (‖u‖⁻¹ • u)).comp (frameConnectionVector he y))

/-- The angular form of a framing along a field with constant coordinates. -/
theorem angularForm_const {ε : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hε : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => ε p (EuclideanSpace.single i 1)) univ) (x : N)
    (u v w : EuclideanSpace ℝ (Fin 3)) :
    angularForm (fun z => Manifold.framedDirection x ε (z, framingInChart ε x z u))
        (chartConnection hε x) (extChartAt (𝓡 3) x x) ![v, w] =
      Manifold3.KKT.anomalyConstant *
        Manifold.extDeriv (𝓡 3) (directionForm hε u) x ![v, w] := by
  have hu : (fun z => Manifold.framedDirection x ε (z, framingInChart ε x z u))
      =ᶠ[𝓝 (extChartAt (𝓡 3) x x)] fun _ => u := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)] with z hz
    obtain ⟨hi, hinv⟩ := inverse_framingInChart (τ := ε) hz
    show framingInverse ε x z (framingInChart ε x z u) = u
    rw [← hinv, hi.inverse_apply_self]
  have hform : Manifold.formInChartB (𝓡 3) x (directionForm hε u) =
      angularPrimitive (fun _ => u) (chartConnection hε x) := by
    funext z
    ext a
    rfl
  have hd : Manifold.extDeriv (𝓡 3) (directionForm hε u) x ![v, w] =
      _root_.extDeriv (angularPrimitive (fun _ => u) (chartConnection hε x))
        (extChartAt (𝓡 3) x x) ![v, w] := by
    show extDerivWithin (Manifold.formInChartB (𝓡 3) x (directionForm hε u)) (range (𝓡 3))
      (extChartAt (𝓡 3) x x) ![v, w] = _
    rw [hform, ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  rw [angularForm_congr hu (Filter.EventuallyEq.refl _ _), angularForm_eq, hd]
  show (Manifold.solidAngleForm u).compContinuousLinearMap (fderiv ℝ (fun _ => u) _) ![v, w] +
    Manifold3.KKT.anomalyConstant * _ = _
  rw [fderiv_fun_const, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (congrArg (· + _) ?_).trans (zero_add _)
  exact (Manifold.solidAngleForm u).map_coord_zero 0 rfl

/-- The derivative of a map read in the chart at `x₀`. -/
private theorem hasFDerivAt_extChartAt_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → M} {x₀ : M} {z : V} (hfz : f z ∈ (extChartAt (𝓡 3) x₀).source)
    {f' : V →L[ℝ] TangentSpace (𝓡 3) (f z)} (hf : HasMFDerivAt 𝓘(ℝ, V) (𝓡 3) f z f') :
    HasFDerivAt (fun z => extChartAt (𝓡 3) x₀ (f z))
      ((tangentCoordChange (𝓡 3) (f z) x₀ (f z)).comp (show V →L[ℝ] E₃ from f')) z := by
  have hc : f z ∈ (chartAt E₃ x₀).source := by rwa [extChartAt_source] at hfz
  have h1 := (mdifferentiableAt_extChartAt (I := 𝓡 3) hc).hasMFDerivAt
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hc] at h1
  exact (h1.comp z hf).hasFDerivAt

/-- The derivative of the inverse of a chart. -/
private theorem hasMFDerivAt_extChartAt_symm {x : N} {z : E₃}
    (hz : z ∈ (extChartAt (𝓡 3) x).target) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm z
      (tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm z)
        ((extChartAt (𝓡 3) x).symm z)) := by
  have hp : (extChartAt (𝓡 3) x).symm z ∈ (chartAt E₃ x).source := by
    have := (extChartAt (𝓡 3) x).map_target hz
    rwa [extChartAt_source] at this
  have e := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3) hp
  rw [(extChartAt (𝓡 3) x).right_inv hz, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at e
  have hd := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hz
  rw [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at hd
  exact e ▸ hd.hasMFDerivAt

section Chart

variable {f : ℝ × N → M} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ f) {x : N} {x₀ : M}
  {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hq : q.2 ∈ (extChartAt (𝓡 3) x).target)
  (hfq : f (q.1, (extChartAt (𝓡 3) x).symm q.2) ∈ (extChartAt (𝓡 3) x₀).source)

/-- A family of maps in the charts at `x` and `x₀`. -/
def chartFamily (f : ℝ × N → M) (x : N) (x₀ : M) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  extChartAt (𝓡 3) x₀ (f (q.1, (extChartAt (𝓡 3) x).symm q.2))

include hf hq hfq in
/-- The family is smooth in the charts. -/
theorem contDiffAt_chartFamily : ContDiffAt ℝ ∞ (chartFamily f x x₀) q := by
  have hfq' : f (q.1, (extChartAt (𝓡 3) x).symm q.2) ∈ (chartAt E₃ x₀).source := by
    rwa [extChartAt_source] at hfq
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E₃) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℝ × E₃ => (q.1, (extChartAt (𝓡 3) x).symm q.2)) q :=
    contDiffAt_fst.contMDiffAt.prodMk
      (((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds hq)).comp q contDiffAt_snd.contMDiffAt)
  exact contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' hfq').comp q ((hf _).comp q h1))

include hf hq hfq in
/-- The derivative of the family in the directions of the manifold. -/
theorem fderiv_chartFamily_space (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (chartFamily f x x₀) q (0, v) =
      tangentCoordChange (𝓡 3) (f (q.1, (extChartAt (𝓡 3) x).symm q.2)) x₀
        (f (q.1, (extChartAt (𝓡 3) x).symm q.2))
        (mfderiv (𝓡 3) (𝓡 3) (fun y => f (q.1, y)) ((extChartAt (𝓡 3) x).symm q.2)
          (tangentCoordChange (𝓡 3) x ((extChartAt (𝓡 3) x).symm q.2)
            ((extChartAt (𝓡 3) x).symm q.2) v)) := by
  have h1 : HasFDerivAt (fun z => chartFamily f x x₀ (q.1, z))
      ((fderiv ℝ (chartFamily f x x₀) q).comp (ContinuousLinearMap.inr ℝ ℝ E₃)) q.2 :=
    HasFDerivAt.comp (g := chartFamily f x x₀) (f := fun z : E₃ => (q.1, z)) q.2
      ((contDiffAt_chartFamily hf hq hfq).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right q.1 q.2)
  have h2 : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y => f (q.1, y)) ((extChartAt (𝓡 3) x).symm q.2) :=
    ((hf _).comp _ (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
  have h3 := hasFDerivAt_extChartAt_comp (x₀ := x₀)
    (f := fun z => f (q.1, (extChartAt (𝓡 3) x).symm z)) hfq
    (h2.hasMFDerivAt.comp q.2 (hasMFDerivAt_extChartAt_symm hq))
  exact DFunLike.congr_fun (h1.unique h3) v

include hf hq hfq in
/-- The speed of the family. -/
theorem fderiv_chartFamily_time :
    fderiv ℝ (chartFamily f x x₀) q (1, 0) =
      tangentCoordChange (𝓡 3) (f (q.1, (extChartAt (𝓡 3) x).symm q.2)) x₀
        (f (q.1, (extChartAt (𝓡 3) x).symm q.2))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (t, (extChartAt (𝓡 3) x).symm q.2)) q.1 (1 : ℝ)) := by
  have h1 : HasFDerivAt (fun t => chartFamily f x x₀ (t, q.2))
      ((fderiv ℝ (chartFamily f x x₀) q).comp (ContinuousLinearMap.inl ℝ ℝ E₃)) q.1 :=
    HasFDerivAt.comp (g := chartFamily f x x₀) (f := fun t : ℝ => (t, q.2)) q.1
      ((contDiffAt_chartFamily hf hq hfq).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_left q.1 q.2)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (t, (extChartAt (𝓡 3) x).symm q.2)) q.1 :=
    ((hf _).comp _ (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have h3 := hasFDerivAt_extChartAt_comp (x₀ := x₀)
    (f := fun t => f (t, (extChartAt (𝓡 3) x).symm q.2)) hfq h2.hasMFDerivAt
  exact DFunLike.congr_fun (h1.unique h3) 1

end Chart

/-- Tangent vectors carried to a chart and back. -/
private theorem tangentCoordChange_tangentCoordChange {x₀ p : M}
    (hp : p ∈ (extChartAt (𝓡 3) x₀).source) (v : TangentSpace (𝓡 3) p) :
    tangentCoordChange (𝓡 3) x₀ p p (tangentCoordChange (𝓡 3) p x₀ p v) = v :=
  (tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hp⟩, mem_extChartAt_source p⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source p))

/-- The connection vector of a frame along the start of a family is that of the related frame. -/
private theorem chartConnection_chartFamily {f : ℝ × N → M}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ f) {π : N → M} (hf0 : ∀ y, f (0, y) = π y)
    (hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π) (hinv : ∀ y, (mfderiv (𝓡 3) (𝓡 3) π y).IsInvertible)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {e' : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (h : ∀ i y, mfderiv (𝓡 3) (𝓡 3) π y (e' i y) = e i (π y)) {x : N} {x₀ : M} {z : E₃}
    (hz : z ∈ (extChartAt (𝓡 3) x).target)
    (hfz : f (0, (extChartAt (𝓡 3) x).symm z) ∈ (extChartAt (𝓡 3) x₀).source) :
    (chartConnection he x₀ (chartFamily f x x₀ (0, z))).comp
        (fderiv ℝ (fun z => chartFamily f x x₀ (0, z)) z) = chartConnection he' x z := by
  obtain rfl : (fun y => f (0, y)) = π := funext hf0
  set F := chartFamily f x x₀ with hF
  set y := (extChartAt (𝓡 3) x).symm z with hy
  have hp : (extChartAt (𝓡 3) x₀).symm (F (0, z)) = f (0, y) :=
    (extChartAt (𝓡 3) x₀).left_inv hfz
  refine ContinuousLinearMap.ext fun a => ?_
  have h5 : fderiv ℝ (fun z => F (0, z)) z a = fderiv ℝ F (0, z) (0, a) := by
    have h6 : HasFDerivAt (fun z => F (0, z))
        ((fderiv ℝ F (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ E₃)) z :=
      HasFDerivAt.comp (g := F) (f := fun z : E₃ => ((0 : ℝ), z)) z
        ((contDiffAt_chartFamily hf (q := (0, z)) hz hfz).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_right 0 z)
    rw [h6.fderiv]
    rfl
  show frameConnectionVector he ((extChartAt (𝓡 3) x₀).symm (F (0, z)))
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm (F (0, z)))
      ((extChartAt (𝓡 3) x₀).symm (F (0, z))) (fderiv ℝ (fun z => F (0, z)) z a)) =
    frameConnectionVector he' y (tangentCoordChange (𝓡 3) x y y a)
  rw [h5]
  refine (congrArg (fun m : M => frameConnectionVector he m
    (tangentCoordChange (𝓡 3) x₀ m m (fderiv ℝ F (0, z) (0, a)))) hp).trans ?_
  beta_reduce
  rw [fderiv_chartFamily_space hf (q := (0, z)) hz hfz a]
  refine (congrArg (frameConnectionVector he (f (0, y)))
    (tangentCoordChange_tangentCoordChange hfz _)).trans ?_
  exact (frameConnectionVector_related hπ hinv he he' h y _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- **A polar kernel along an isotopy.**  On the pairs `(π y, f (t, y))` a polar kernel extends
smoothly to `t = 0`, where it is the diagonal part less the inner product times the differential
of the component of the connection along the speed. -/
theorem exists_isotopy_value (hτ : IsOrthonormalFraming g o τ)
    (hL : IsPolarKernel Θ B τ hτ.smooth L ρ) {π : N → M} (hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π)
    (hinv : ∀ y, (mfderiv (𝓡 3) (𝓡 3) π y).IsInvertible)
    {ε : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hε : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => ε p (EuclideanSpace.single i 1)) univ)
    {R : N → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ∀ y, 0 < LinearMap.det ((R y).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))
    (hrel : ∀ y a, mfderiv (𝓡 3) (𝓡 3) π y (ε y a) = τ (π y) (R y a))
    {f : ℝ × N → M} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ f) (hf0 : ∀ y, f (0, y) = π y)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0)
    (hfu : ∀ y, (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (t, y)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      (mfderiv (𝓡 3) (𝓡 3) π y (ε y u) : EuclideanSpace ℝ (Fin 3)))
    {U : Set M} {s : M → P.E} (hs : IsParallelSection Θ U s) {x : N} (hxU : π x ∈ U) (ξ ζ : E)
    (v w : TangentSpace (𝓡 3) x) :
    ∃ h : ℝ → ℝ, ContDiffAt ℝ ∞ h 0 ∧
      (∀ᶠ t in 𝓝[>] 0, L (s (π x)) (s (f (t, x)))
        ![((mfderiv (𝓡 3) (𝓡 3) π x v, mfderiv (𝓡 3) (𝓡 3) (fun y => f (t, y)) x v) : E₃ × E₃),
          ((mfderiv (𝓡 3) (𝓡 3) π x w, mfderiv (𝓡 3) (𝓡 3) (fun y => f (t, y)) x w) : E₃ × E₃)]
          ξ ζ = h t) ∧
      h 0 = ρ (s (π x)) ![(mfderiv (𝓡 3) (𝓡 3) π x v : E₃), (mfderiv (𝓡 3) (𝓡 3) π x w : E₃)]
          ξ ζ -
        B ξ ζ * (Manifold3.KKT.anomalyConstant *
          Manifold.extDeriv (𝓡 3) (directionForm hε u) x ![v, w]) := by
  obtain ⟨g', o', τ', hτ', hε', hrel'⟩ := exists_isOrthonormalFraming_related hπ hinv hτ hε hR hrel
  have hf0' : (fun y => f (0, y)) = π := funext hf0
  set z₀ : E₃ := extChartAt (𝓡 3) x x with hz₀
  set F := chartFamily f x (π x) with hF
  have hx : (extChartAt (𝓡 3) x).symm z₀ = x := extChartAt_to_inv x
  have hdom : ∀ᶠ q in 𝓝 ((0 : ℝ), z₀), q.2 ∈ (extChartAt (𝓡 3) x).target ∧
      f (q.1, (extChartAt (𝓡 3) x).symm q.2) ∈ (extChartAt (𝓡 3) (π x)).source := by
    have h1 : ContinuousAt (fun q : ℝ × E₃ => f (q.1, (extChartAt (𝓡 3) x).symm q.2))
        ((0 : ℝ), z₀) :=
      hf.continuous.continuousAt.comp (continuousAt_fst.prodMk
        (ContinuousAt.comp (g := (extChartAt (𝓡 3) x).symm) (f := fun q : ℝ × E₃ => q.2)
          (x := ((0 : ℝ), z₀)) (continuousAt_extChartAt_symm x) continuousAt_snd))
    refine (continuousAt_snd.eventually ((isOpen_extChartAt_target x).mem_nhds
      (mem_extChartAt_target x))).and (h1.eventually ((isOpen_extChartAt_source (π x)).mem_nhds ?_))
    show f (0, (extChartAt (𝓡 3) x).symm z₀) ∈ _
    rw [hx, hf0]
    exact mem_extChartAt_source (π x)
  have hg : ∀ᶠ q in 𝓝 ((0 : ℝ), z₀), ContDiffAt ℝ ∞ F q :=
    hdom.mono fun q hq => contDiffAt_chartFamily hf hq.1 hq.2
  have hF0 : F (0, z₀) = extChartAt (𝓡 3) (π x) (π x) := by
    show extChartAt (𝓡 3) (π x) (f (0, (extChartAt (𝓡 3) x).symm z₀)) = _
    rw [hx, hf0]
  have hspeed : ∀ z, z ∈ (extChartAt (𝓡 3) x).target →
      π ((extChartAt (𝓡 3) x).symm z) ∈ (extChartAt (𝓡 3) (π x)).source →
      fderiv ℝ F (0, z) (1, 0) = tangentCoordChange (𝓡 3) (π ((extChartAt (𝓡 3) x).symm z)) (π x)
        (π ((extChartAt (𝓡 3) x).symm z)) (mfderiv (𝓡 3) (𝓡 3) π ((extChartAt (𝓡 3) x).symm z)
          (ε ((extChartAt (𝓡 3) x).symm z) u)) := by
    intro z hz hz'
    refine (fderiv_chartFamily_time hf (q := (0, z)) hz (by rw [hf0]; exact hz')).trans ?_
    show tangentCoordChange (𝓡 3) (f (0, (extChartAt (𝓡 3) x).symm z)) (π x)
      (f (0, (extChartAt (𝓡 3) x).symm z)) _ = _
    rw [hfu, hf0]
  have hspace : ∀ t : ℝ, f (t, x) ∈ (extChartAt (𝓡 3) (π x)).source → ∀ a : E₃,
      movingVector (π x) F z₀ a t = mfderiv (𝓡 3) (𝓡 3) (fun y => f (t, y)) x a := by
    intro t ht a
    have ht' : f (t, (extChartAt (𝓡 3) x).symm z₀) ∈ (extChartAt (𝓡 3) (π x)).source := by
      rwa [hx]
    have hp : (extChartAt (𝓡 3) (π x)).symm (F (t, z₀)) = f (t, (extChartAt (𝓡 3) x).symm z₀) :=
      (extChartAt (𝓡 3) (π x)).left_inv ht'
    have hy : ∀ y : N, y = x → (mfderiv (𝓡 3) (𝓡 3) (fun y => f (t, y)) y
        (tangentCoordChange (𝓡 3) x y y a) : E₃) =
          mfderiv (𝓡 3) (𝓡 3) (fun y => f (t, y)) x a := by
      rintro y rfl
      exact congrArg _ (tangentCoordChange_self (mem_extChartAt_source y))
    refine (congrArg (fun m : M => (tangentCoordChange (𝓡 3) (π x) m m
      (fderiv ℝ F (t, z₀) (0, a)) : E₃)) hp).trans ?_
    beta_reduce
    rw [fderiv_chartFamily_space hf (q := (t, z₀)) (mem_extChartAt_target x) ht' a]
    exact (tangentCoordChange_tangentCoordChange ht' _).trans (hy _ hx)
  have hπx : π ((extChartAt (𝓡 3) x).symm z₀) ∈ (extChartAt (𝓡 3) (π x)).source := by
    rw [hx]
    exact mem_extChartAt_source (π x)
  have hne : fderiv ℝ F (0, z₀) (1, 0) ≠ 0 := by
    intro h0
    rw [hspeed z₀ (mem_extChartAt_target x) hπx] at h0
    have h1 := (tangentCoordChange_tangentCoordChange hπx _).symm.trans
      ((congrArg _ h0).trans (map_zero _))
    obtain ⟨A, hA⟩ := hinv ((extChartAt (𝓡 3) x).symm z₀)
    rw [← hA] at h1
    exact hu ((LinearEquiv.map_eq_zero_iff _).1 ((A.map_eq_zero_iff).1 h1))
  obtain ⟨h, h1, h2, h3⟩ := exists_moving_value hL hs (π x) hg
    (by rw [hF0]; exact mem_extChartAt_target (π x))
    (by rw [hF0, extChartAt_to_inv]; exact hxU) hne ξ ζ v w
  have hback : ∀ t : ℝ, f (t, x) ∈ (extChartAt (𝓡 3) (π x)).source →
      (extChartAt (𝓡 3) (π x)).symm (F (t, z₀)) = f (t, x) := fun t ht =>
    ((extChartAt (𝓡 3) (π x)).left_inv (by
      show f (t, (extChartAt (𝓡 3) x).symm z₀) ∈ _
      rwa [hx])).trans (congrArg (fun y => f (t, y)) hx)
  have hsrc0 : f (0, x) ∈ (extChartAt (𝓡 3) (π x)).source := by
    rw [hf0]
    exact mem_extChartAt_source (π x)
  have hstart : ∀ a : E₃, movingVector (π x) F z₀ a 0 = mfderiv (𝓡 3) (𝓡 3) π x a := fun a => by
    rw [hspace 0 hsrc0 a]
    exact congrArg (fun φ : N → M => (mfderiv (𝓡 3) (𝓡 3) φ x a : E₃)) hf0'
  have hback0 : (extChartAt (𝓡 3) (π x)).symm (F (0, z₀)) = π x := (hback 0 hsrc0).trans (hf0 x)
  refine ⟨h, h1.self_of_nhds, ?_, ?_⟩
  · have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), f (t, x) ∈ (extChartAt (𝓡 3) (π x)).source :=
      (hf.continuous.comp (by fun_prop : Continuous fun t : ℝ => (t, x))).continuousAt.eventually
        ((isOpen_extChartAt_source (π x)).mem_nhds hsrc0)
    filter_upwards [h2, nhdsWithin_le_nhds hsrc] with t ht hts
    rw [← ht, hback0, hback t hts]
    refine congrArg (fun V => L (s (π x)) (s (f (t, x))) V ξ ζ) (funext fun j => ?_)
    fin_cases j
    · exact Prod.ext (hstart v).symm (hspace t hts v).symm
    · exact Prod.ext (hstart w).symm (hspace t hts w).symm
  · have hX : ContDiffAt ℝ ∞ (fun z => framingInChart ε x z u) z₀ :=
      (contDiffAt_framingInChart hε (mem_extChartAt_target x)).clm_apply contDiffAt_const
    have hX0 : framingInChart ε x z₀ u ≠ 0 := fun h0 => by
      obtain ⟨hi, -⟩ := inverse_framingInChart (τ := ε) (mem_extChartAt_target (I := 𝓡 3) x)
      have h4 := hi.inverse_apply_self u
      rw [h0, map_zero] at h4
      exact hu h4.symm
    have hang := (angularForm_field_eq hτ' hε' (mem_extChartAt_target x) hX hX0 v w).trans
      (angularForm_const hε x u v w)
    have hcongr : angularForm
          (fun z => Manifold.framedDirection (π x) τ (F (0, z), fderiv ℝ F (0, z) (1, 0)))
          (fun z => (chartConnection hτ.smooth (π x) (F (0, z))).comp
            (fderiv ℝ (fun z => F (0, z)) z)) z₀ =
        angularForm (fun z => Manifold.framedDirection x τ' (z, framingInChart ε x z u))
          (chartConnection hτ'.smooth x) z₀ := by
      have hline : Tendsto (fun z : E₃ => ((0 : ℝ), z)) (𝓝 z₀) (𝓝 ((0 : ℝ), z₀)) :=
        (by fun_prop : Continuous fun z : E₃ => ((0 : ℝ), z)).tendsto _
      have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ (extChartAt (𝓡 3) x).target ∧
          f (0, (extChartAt (𝓡 3) x).symm z) ∈ (extChartAt (𝓡 3) (π x)).source :=
        hline.eventually hdom
      refine angularForm_congr ?_ ?_
      · filter_upwards [hnear] with z hz
        have hz' : π ((extChartAt (𝓡 3) x).symm z) ∈ (extChartAt (𝓡 3) (π x)).source :=
          hf0 ((extChartAt (𝓡 3) x).symm z) ▸ hz.2
        set y := (extChartAt (𝓡 3) x).symm z with hy
        have hp : (extChartAt (𝓡 3) (π x)).symm (F (0, z)) = π y :=
          ((extChartAt (𝓡 3) (π x)).left_inv hz.2).trans (hf0 y)
        have h5 : ε y u = τ' y (R y u) := by
          obtain ⟨A, hA⟩ := hinv y
          refine A.injective ?_
          have h6 := (hrel y u).trans (hrel' y (R y u)).symm
          rw [← hA] at h6
          exact h6
        have h7 : (τ' y).symm (ε y u) = R y u := (LinearEquiv.symm_apply_eq _).2 h5
        refine (congrArg (fun m : M => ((τ m).symm (tangentCoordChange (𝓡 3) (π x) m m
          (fderiv ℝ F (0, z) (1, 0))) : E₃)) hp).trans ?_
        beta_reduce
        rw [hspeed z hz.1 hz']
        refine (congrArg (τ (π y)).symm ((tangentCoordChange_tangentCoordChange hz' _).trans
          (hrel y u))).trans (((τ (π y)).symm_apply_apply _).trans (h7.symm.trans ?_))
        exact congrArg (τ' y).symm (tangentCoordChange_tangentCoordChange
          ((extChartAt (𝓡 3) x).map_target hz.1) _).symm
      · filter_upwards [hnear] with z hz
        exact chartConnection_chartFamily hf hf0 hπ hinv hτ.smooth hτ'.smooth
          (fun i y => hrel' y (EuclideanSpace.single i 1)) hz.1 hz.2
    rw [h3, hback0, hcongr]
    refine congrArg₂ (· - ·) ?_ (congrArg (B ξ ζ * ·) hang)
    refine congrArg (fun V => ρ (s (π x)) V ξ ζ) (funext fun j => ?_)
    fin_cases j
    · exact hstart v
    · exact hstart w

end StatementNotions.AxelrodSinger

end
