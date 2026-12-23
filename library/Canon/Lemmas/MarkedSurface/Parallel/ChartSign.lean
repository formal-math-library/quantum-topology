/-
The sign of a topological chart of an oriented surface.
-/
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.Topology.PlanarChartSign
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# The sign of a chart of an oriented surface

A chart of a surface with values in the plane `ℂ`, merely topological, has a sign at each point
of its domain with respect to an orientation of the surface: the local sign
(`Complex.localSign`) of the chart read in the preferred smooth chart at the point, times the
sign of the orientation there.

## Main definitions and results

* `OpenPartialHomeomorph.localSign_comp_symm`: the chain rule for the local signs of the changes
  between three charts with values in the plane.
* `Manifold.planarChartOf I A x`: the preferred chart at `x`, restricted to the interior points
  of its domain and read in `ℂ` through a linear identification `A` of the model vector space
  with `ℂ`.
* `Manifold.mem_planarChartOf_source_of_mem_source`: a point in the domain of a chart with
  values in the plane is an interior point (invariance of domain).
* `Manifold.localSign_planarChartOf_mul_det_pos`: the local sign of the change between two of
  these charts is the sign of the determinant of the change of coordinates of the tangent
  bundle.
* `MarkedSurface.exists_chartSign`: the signs of the charts of an oriented surface: they are
  `1` or `-1`, locally constant, and the local sign of the change between two charts is the
  product of their signs.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace OpenPartialHomeomorph

variable {X : Type*} [TopologicalSpace X] {Φ Ψ Ψ' : OpenPartialHomeomorph X ℂ} {x : X}

/-- **The chain rule for changes of planar charts.**  At a point of the domains of three charts
with values in the plane, the local sign of the change from the first to the third is the
product of the local signs of the changes from the first to the second and from the second to
the third. -/
theorem localSign_comp_symm (hx : x ∈ Φ.source) (hx' : x ∈ Ψ.source) (hx'' : x ∈ Ψ'.source) :
    Complex.localSign (Ψ' ∘ Φ.symm) (Φ x) =
      Complex.localSign (Ψ' ∘ Ψ.symm) (Ψ x) * Complex.localSign (Ψ ∘ Φ.symm) (Φ x) :=
  localSign_planarRead_codomain (f := id) continuous_id Function.injective_id hx hx' hx''

/-- The change from a chart with values in the plane to itself has local sign `1`. -/
theorem localSign_comp_symm_self (hx : x ∈ Φ.source) :
    Complex.localSign (Φ ∘ Φ.symm) (Φ x) = 1 := by
  have h : (Φ ∘ Φ.symm) =ᶠ[𝓝 (Φ x)] id := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hx)] with z hz
    exact Φ.right_inv hz
  rw [Complex.localSign_congr h, Complex.localSign, if_pos (isOrientationPreservingAt_id _)]

/-- The changes between two charts with values in the plane, in the two directions, have the
same local sign. -/
theorem localSign_comp_symm_comm (hx : x ∈ Φ.source) (hx' : x ∈ Ψ.source) :
    Complex.localSign (Ψ ∘ Φ.symm) (Φ x) = Complex.localSign (Φ ∘ Ψ.symm) (Ψ x) := by
  have h := localSign_comp_symm (Ψ' := Φ) hx hx' hx
  rw [localSign_comp_symm_self hx] at h
  rcases Complex.localSign_eq_one_or (Ψ ∘ Φ.symm) (Φ x) with h1 | h1 <;>
    rcases Complex.localSign_eq_one_or (Φ ∘ Ψ.symm) (Ψ x) with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> norm_num at h

end OpenPartialHomeomorph

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The preferred chart at the point `x` of a surface, restricted to the points of its domain
that it maps into the interior of its range, and read in `ℂ` through a linear identification
`A` of the model vector space with `ℂ`. -/
def planarChartOf (A : E ≃L[ℝ] ℂ) (x : M) : OpenPartialHomeomorph M ℂ where
  toFun y := A (extChartAt I x y)
  invFun z := (extChartAt I x).symm (A.symm z)
  source := (extChartAt I x).source ∩ extChartAt I x ⁻¹' interior (extChartAt I x).target
  target := A.symm ⁻¹' interior (extChartAt I x).target
  map_source' y hy := by
    show A.symm (A (extChartAt I x y)) ∈ interior (extChartAt I x).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hy.2
  map_target' z hz := by
    have hz' : A.symm z ∈ (extChartAt I x).target := interior_subset hz
    refine ⟨(extChartAt I x).map_target hz', ?_⟩
    show extChartAt I x ((extChartAt I x).symm (A.symm z)) ∈ interior (extChartAt I x).target
    rw [(extChartAt I x).right_inv hz']
    exact hz
  left_inv' y hy := by
    show (extChartAt I x).symm (A.symm (A (extChartAt I x y))) = y
    rw [ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv hy.1]
  right_inv' z hz := by
    show A (extChartAt I x ((extChartAt I x).symm (A.symm z))) = z
    rw [(extChartAt I x).right_inv (interior_subset hz), ContinuousLinearEquiv.apply_symm_apply]
  open_source := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
    isOpen_interior
  open_target := isOpen_interior.preimage A.symm.continuous
  continuousOn_toFun := A.continuous.comp_continuousOn
    ((continuousOn_extChartAt x).mono inter_subset_left)
  continuousOn_invFun := (continuousOn_extChartAt_symm x).comp
    A.symm.continuous.continuousOn fun _ hz => interior_subset hz

/-- The chart `Manifold.planarChartOf I A x` is the preferred chart at `x` followed by `A`. -/
theorem planarChartOf_apply (A : E ≃L[ℝ] ℂ) (x y : M) :
    planarChartOf I A x y = A (extChartAt I x y) := rfl

variable {I}

/-- **Points of planar charts are interior points.**  On a manifold modelled on a space of
dimension two, a point in the domain of a chart with values in the plane is mapped by every
preferred chart around it into the interior of the range of that chart: the preferred chart read
in the given one is an injective continuous map of an open set of the plane, and its image is
open by invariance of domain. -/
theorem mem_planarChartOf_source_of_mem_source (hE : Module.finrank ℝ E = 2) (A : E ≃L[ℝ] ℂ)
    (e : OpenPartialHomeomorph M ℂ) {x y : M} (hy : y ∈ e.source)
    (hyx : y ∈ (chartAt H x).source) : y ∈ (planarChartOf I A x).source := by
  have hyx' : y ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  refine ⟨hyx', ?_⟩
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' (extChartAt I x).source) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_extChartAt_source x)
  have hc : ContinuousOn (fun z => extChartAt I x (e.symm z))
      (e.target ∩ e.symm ⁻¹' (extChartAt I x).source) :=
    (continuousOn_extChartAt x).comp (e.continuousOn_symm.mono inter_subset_left)
      fun _ hz => hz.2
  have hi : InjOn (fun z => extChartAt I x (e.symm z))
      (e.target ∩ e.symm ⁻¹' (extChartAt I x).source) := fun z₁ hz₁ z₂ hz₂ h =>
    e.symm.injOn hz₁.1 hz₂.1 ((extChartAt I x).injOn hz₁.2 hz₂.2 h)
  have hopen := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    Complex.finrank_real_complex hE hV hc hi
  have hsub : (fun z => extChartAt I x (e.symm z)) ''
      (e.target ∩ e.symm ⁻¹' (extChartAt I x).source) ⊆ (extChartAt I x).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (extChartAt I x).map_source hz.2
  refine interior_maximal hsub hopen ⟨e y, ⟨e.map_source hy, ?_⟩, ?_⟩
  · show e.symm (e y) ∈ (extChartAt I x).source
    rwa [e.left_inv hy]
  · show extChartAt I x (e.symm (e y)) = extChartAt I x y
    rw [e.left_inv hy]

/-- **The Jacobian of a change of planar charts.**  On a `C¹` manifold the local sign of the
change from the planar chart at `x` to the planar chart at `x₀` is, at each point `y` of both
domains, the sign of the determinant of the change of coordinates of the tangent bundle. -/
theorem localSign_planarChartOf_mul_det_pos [IsManifold I 1 M] (A : E ≃L[ℝ] ℂ) {x x₀ y : M}
    (hy : y ∈ (planarChartOf I A x).source) (hy₀ : y ∈ (planarChartOf I A x₀).source) :
    0 < Complex.localSign (planarChartOf I A x₀ ∘ (planarChartOf I A x).symm)
      (planarChartOf I A x y) * (tangentCoordChange I x x₀ y).det := by
  have hyc : y ∈ (chartAt H x).source := by
    have := hy.1
    rwa [extChartAt_source] at this
  have hyc₀ : y ∈ (chartAt H x₀).source := by
    have := hy₀.1
    rwa [extChartAt_source] at this
  have hzint : extChartAt I x y ∈ interior (range I) :=
    interior_mono (extChartAt_target_subset_range x) hy.2
  -- the change of coordinates is differentiable at the point
  have hT : HasFDerivAt (extChartAt I x₀ ∘ (extChartAt I x).symm) (tangentCoordChange I x x₀ y)
      (extChartAt I x y) :=
    (hasFDerivWithinAt_tangentCoordChange (I := I) (x := x) (y := x₀) (z := y)
      (by simp only [extChartAt_source]; exact ⟨hyc, hyc₀⟩)).hasFDerivAt
      (mem_interior_iff_mem_nhds.1 hzint)
  have h2 : A.symm (planarChartOf I A x y) = extChartAt I x y := by
    rw [planarChartOf_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hT' : HasFDerivAt (extChartAt I x₀ ∘ (extChartAt I x).symm)
      (tangentCoordChange I x x₀ y) (A.symm (planarChartOf I A x y)) := by
    rw [h2]
    exact hT
  have hg : HasFDerivAt (planarChartOf I A x₀ ∘ (planarChartOf I A x).symm)
      ((A : E →L[ℝ] ℂ).comp ((tangentCoordChange I x x₀ y).comp (A.symm : ℂ →L[ℝ] E)))
      (planarChartOf I A x y) :=
    (A : E →L[ℝ] ℂ).hasFDerivAt.comp (planarChartOf I A x y)
      (hT'.comp (planarChartOf I A x y) (A.symm : ℂ →L[ℝ] E).hasFDerivAt)
  have hdet : ((A : E →L[ℝ] ℂ).comp ((tangentCoordChange I x x₀ y).comp
      (A.symm : ℂ →L[ℝ] E))).det = (tangentCoordChange I x x₀ y).det :=
    LinearMap.det_conj ((tangentCoordChange I x x₀ y : E →L[ℝ] E) : E →ₗ[ℝ] E) A.toLinearEquiv
  have hne : (tangentCoordChange I x x₀ y).det ≠ 0 :=
    right_ne_zero_of_mul_eq_one (det_tangentCoordChange_mul_det hyc hyc₀)
  -- the change of charts is continuous near the point
  have hmem : planarChartOf I A x y ∈
      ((planarChartOf I A x).symm.trans (planarChartOf I A x₀)).source :=
    ⟨(planarChartOf I A x).map_source hy, by
      show (planarChartOf I A x).symm (planarChartOf I A x y) ∈ (planarChartOf I A x₀).source
      rwa [(planarChartOf I A x).left_inv hy]⟩
  have hc : ∀ᶠ w in 𝓝 (planarChartOf I A x y),
      ContinuousAt (planarChartOf I A x₀ ∘ (planarChartOf I A x).symm) w := by
    filter_upwards [((planarChartOf I A x).symm.trans
      (planarChartOf I A x₀)).open_source.mem_nhds hmem] with w hw
    exact ((planarChartOf I A x).symm.trans (planarChartOf I A x₀)).continuousAt hw
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [Complex.localSign_eq_neg_one_of_hasFDerivAt hg (by rwa [hdet])]
    linarith
  · rw [Complex.localSign_eq_one_of_hasFDerivAt hg hc (by rwa [hdet])]
    linarith

end Manifold

namespace MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I 1 S]

/-- **The signs of the charts of an oriented surface.**  An orientation of a surface gives every
topological chart with values in `ℂ` a sign at each point of its domain, `1` or `-1` and locally
constant, such that the local sign of the change between two charts is the product of their
signs.  The sign of `e` at `p` is the local sign of `e` read in the preferred smooth chart at
`p`, times the sign of the orientation at `p`. -/
theorem exists_chartSign (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2) :
    ∃ ε : OpenPartialHomeomorph S ℂ → S → ℝ,
      (∀ e p, p ∈ e.source → ε e p = 1 ∨ ε e p = -1) ∧
      (∀ e e' p, p ∈ e.source → p ∈ e'.source →
        Complex.localSign (fun w => e' (e.symm w)) (e p) = ε e' p * ε e p) ∧
      ∀ e p, p ∈ e.source → ∀ᶠ q in 𝓝 p, ε e q = ε e p := by
  have hfd : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  let A : E ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans Complex.finrank_real_complex.symm)
  let ω : Orientation ℝ E (Fin (Module.finrank ℝ E)) := (Module.finBasis ℝ E).orientation
  -- the planar chart at each point, and the sign of the orientation
  let P : S → OpenPartialHomeomorph S ℂ := fun p => Manifold.planarChartOf I A p
  let s : S → ℝ := fun p => o.sign ω p
  have hP : ∀ (e : OpenPartialHomeomorph S ℂ) (x y : S), y ∈ e.source →
      y ∈ (chartAt H x).source → y ∈ (P x).source := fun e x y hy hyx =>
    Manifold.mem_planarChartOf_source_of_mem_source hE A e hy hyx
  have hs : ∀ p, s p = 1 ∨ s p = -1 := fun p => by
    by_cases h : @Eq (Orientation ℝ E (Fin (Module.finrank ℝ E))) (o.toFun p) ω
    · exact Or.inl (Manifold.Orientation.sign_of_eq h)
    · exact Or.inr (Manifold.Orientation.sign_of_ne h)
  have hss : ∀ p, s p * s p = 1 := fun p => by
    rcases hs p with h | h <;> rw [h] <;> norm_num
  refine ⟨fun e p => s p * Complex.localSign (e ∘ (P p).symm) (P p p), fun e p _ => ?_,
    fun e e' p hp hp' => ?_, fun e p hp => ?_⟩
  · show s p * Complex.localSign (e ∘ (P p).symm) (P p p) = 1 ∨
      s p * Complex.localSign (e ∘ (P p).symm) (P p p) = -1
    rcases hs p with h | h <;>
      rcases Complex.localSign_eq_one_or (e ∘ (P p).symm) (P p p) with h' | h' <;>
      rw [h, h'] <;> norm_num
  · have hpp : p ∈ (P p).source := hP e p p hp (mem_chart_source H p)
    show Complex.localSign (e' ∘ e.symm) (e p) =
      s p * Complex.localSign (e' ∘ (P p).symm) (P p p) *
        (s p * Complex.localSign (e ∘ (P p).symm) (P p p))
    rw [OpenPartialHomeomorph.localSign_comp_symm hp hpp hp',
      OpenPartialHomeomorph.localSign_comp_symm_comm hp hpp]
    linear_combination (-(Complex.localSign (e' ∘ (P p).symm) (P p p) *
      Complex.localSign (e ∘ (P p).symm) (P p p))) * hss p
  · have hpp : p ∈ (P p).source := hP e p p hp (mem_chart_source H p)
    -- the chart read in the planar chart at `p` has a locally constant sign
    have hmem : P p p ∈ ((P p).symm.trans e).source :=
      ⟨(P p).map_source hpp, by
        show (P p).symm (P p p) ∈ e.source
        rwa [(P p).left_inv hpp]⟩
    have hconst : ∀ᶠ q in 𝓝 p, Complex.localSign (e ∘ (P p).symm) (P p q) =
        Complex.localSign (e ∘ (P p).symm) (P p p) :=
      ((P p).continuousAt hpp).eventually (Complex.eventually_localSign_eq
        ((P p).symm.trans e).open_source ((P p).symm.trans e).continuousOn
        ((P p).symm.trans e).injOn hmem)
    filter_upwards [hconst, o.eventually_sign_mul_det_pos ω p, e.open_source.mem_nhds hp,
      (chartAt H p).open_source.mem_nhds (mem_chart_source H p)] with q hq hdet hqe hqp
    have hqq : q ∈ (P q).source := hP e q q hqe (mem_chart_source H q)
    have hqp' : q ∈ (P p).source := hP e p q hqe hqp
    have hjac := Manifold.localSign_planarChartOf_mul_det_pos A hqq hqp'
    -- the sign of the change of planar charts is the product of the signs of the orientation
    have hchange : Complex.localSign (P p ∘ (P q).symm) (P q q) = s q * s p := by
      have hdet' : 0 < s q * s p * (tangentCoordChange I q p q).det := hdet
      have hjac' : 0 < Complex.localSign (P p ∘ (P q).symm) (P q q) *
          (tangentCoordChange I q p q).det := hjac
      rcases Complex.localSign_eq_one_or (P p ∘ (P q).symm) (P q q) with h | h <;>
        rcases hs q with h1 | h1 <;> rcases hs p with h2 | h2 <;>
        rw [h] at hjac' ⊢ <;> rw [h1, h2] at hdet' ⊢ <;> norm_num at hdet' hjac' ⊢ <;>
        linarith
    show s q * Complex.localSign (e ∘ (P q).symm) (P q q) =
      s p * Complex.localSign (e ∘ (P p).symm) (P p p)
    rw [OpenPartialHomeomorph.localSign_comp_symm hqq hqp' hqe, hchange, hq]
    linear_combination s p * Complex.localSign (e ∘ (P p).symm) (P p p) * hss q

end MarkedSurface
