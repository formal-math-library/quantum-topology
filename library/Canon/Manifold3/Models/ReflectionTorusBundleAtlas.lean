/-
The torus bundle of the reflection has no orientable differentiable atlas.
-/
import Canon.Manifold3.Models.TorusBundles
import Canon.Lemmas.Manifold.Orientation.FlowCoordinates
import Canon.Lemmas.Topology.MappingTorus.Flow

/-!
# The torus bundle of the reflection is not orientable, for any atlas

The torus bundle of the reflection (`Manifold3.ReflectionTorusBundle`, the product of the Klein
bottle and the circle) is not orientable for its standard smooth structure
(`Manifold3.ReflectionTorusBundle.not_isOrientable`).  Here the same is proved for **every**
`C¹` atlas of this space over the half-space of dimension three: the space itself is not an
orientable 3-manifold.

The proof uses the translation flow `[(x, s)] ↦ [(x, s + t)]` of the mapping torus.  Its time-one
map fixes the class of `((1, 1), 0)` and is the reflection `((u, v), s) ↦ ((u, -v), s)` in the
coordinates `((u, v), s) ↦ [((e^{iu}, e^{iv}), s)]`, while the maps of a flow on an oriented
manifold have local degree one (`Manifold.not_isOrientable_of_flow_of_isLocalHomeomorph`).

## Main results

* `Manifold3.ReflectionTorusBundle.flow`, `Manifold3.ReflectionTorusBundle.coordMap`: the
  translation flow and the coordinates.
* `Manifold3.ReflectionTorusBundle.flow_one_coordMap`: the time-one map is a reflection in the
  coordinates.
* `Manifold3.ReflectionTorusBundle.not_isOrientable_of_chartedSpace`: no `C¹` atlas over the
  half-space is orientable.
* `Manifold3.ReflectionTorusBundle.torusProj`, `Manifold3.ReflectionTorusBundle.torusProj_eq_iff`:
  the bundle as the quotient of `S¹ × S¹ × ℝ` by the identifications
  `(a, b, t) ∼ (a, b⁻¹, t + 1)`.
* `Manifold3.ReflectionTorusBundle.nonempty_homeomorph_of_isQuotientMap`: every space presented
  as this quotient is homeomorphic to the bundle.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Topology

noncomputable section

namespace Manifold3

namespace ReflectionTorusBundle

/-- The translation flow of the torus bundle of the reflection: the time `t` map sends the class
of `(x, s)` to the class of `(x, s + t)`. -/
def flow (t : ℝ) : ReflectionTorusBundle → ReflectionTorusBundle :=
  isPresentation_proj.flow t

/-- The time `t` map of the translation flow sends the class of `(x, s)` to the class of
`(x, s + t)`. -/
theorem flow_proj (t : ℝ) (p : TorusOverHalfSpace × ℝ) : flow t (proj p) = proj (p.1, p.2 + t) :=
  isPresentation_proj.flow_apply t p

/-- The translation flow is continuous in the time and the point together. -/
theorem continuous_flow : Continuous fun p : ℝ × ReflectionTorusBundle => flow p.1 p.2 :=
  isPresentation_proj.continuous_flow

/-- The time zero map of the translation flow is the identity. -/
theorem flow_zero (y : ReflectionTorusBundle) : flow 0 y = y :=
  isPresentation_proj.flow_zero y

/-- The translation flow is an action of the real line. -/
theorem flow_add (s t : ℝ) (y : ReflectionTorusBundle) : flow (s + t) y = flow s (flow t y) :=
  isPresentation_proj.flow_add s t y

/-- The coordinates `((u, v), s) ↦ [(e^{iu}, e^{iv}), s]` of the torus bundle of the
reflection. -/
def coordMap (q : (ℝ × ℝ) × ℝ) : ReflectionTorusBundle :=
  proj (TorusOverHalfSpace.mk (Circle.exp q.1.1) (Circle.exp q.1.2), q.2)

/-- The coordinates of the torus bundle of the reflection are a local homeomorphism. -/
theorem isLocalHomeomorph_coordMap : IsLocalHomeomorph coordMap := by
  have h1 : IsLocalHomeomorph fun q : (ℝ × ℝ) × ℝ =>
      ((Circle.exp q.1.1, Circle.exp q.1.2), q.2) := by
    intro q
    obtain ⟨e, he, hfe⟩ := isLocalHomeomorph_circleExp q.1.1
    obtain ⟨e', he', hfe'⟩ := isLocalHomeomorph_circleExp q.1.2
    refine ⟨(e.prod e').prod (OpenPartialHomeomorph.refl ℝ), ⟨⟨he, he'⟩, mem_univ _⟩, ?_⟩
    funext x
    change ((Circle.exp x.1.1, Circle.exp x.1.2), x.2) = ((e x.1.1, e' x.1.2), x.2)
    rw [congrFun hfe x.1.1, congrFun hfe' x.1.2]
  have h2 : IsLocalHomeomorph fun p : (Circle × Circle) × ℝ =>
      (TorusOverHalfSpace.ofProd p.1, p.2) :=
    (TorusOverHalfSpace.ofProd.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isLocalHomeomorph
  exact (isPresentation_proj.isLocalHomeomorph.comp h2).comp h1

/-- The reflection `((u, v), s) ↦ ((u, -v), s)` of the coordinate space. -/
def coordReflection : ((ℝ × ℝ) × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  ((ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)).prodMap
    (ContinuousLinearMap.id ℝ ℝ)

/-- The reflection of the coordinate space sends `((u, v), s)` to `((u, -v), s)`. -/
theorem coordReflection_apply (q : (ℝ × ℝ) × ℝ) :
    coordReflection q = ((q.1.1, -q.1.2), q.2) := rfl

/-- The reflection of the coordinate space has determinant `-1`. -/
theorem det_coordReflection : coordReflection.det = -1 := by
  rw [ContinuousLinearMap.det, coordReflection, ContinuousLinearMap.coe_prodMap,
    ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap, LinearMap.det_prodMap]
  simp

/-- **The time one map of the translation flow is a reflection in the coordinates.** -/
theorem flow_one_coordMap (q : (ℝ × ℝ) × ℝ) :
    flow 1 (coordMap q) = coordMap (coordReflection q) := by
  have hx : TorusOverHalfSpace.reflection.toHomeomorph
      (TorusOverHalfSpace.mk (Circle.exp q.1.1) (Circle.exp (-q.1.2))) =
      TorusOverHalfSpace.mk (Circle.exp q.1.1) (Circle.exp q.1.2) := by
    change TorusOverHalfSpace.reflection (TorusOverHalfSpace.mk _ _) = _
    rw [TorusOverHalfSpace.reflection_mk, Circle.exp_neg, inv_inv]
  rw [coordMap, ← hx]
  exact isPresentation_proj.flow_one_apply _ _

/-- Every point of the torus bundle of the reflection has a neighbourhood homeomorphic to an
open subset of `ℝ³`. -/
theorem exists_openPartialHomeomorph_mem_source (x : ReflectionTorusBundle) :
    ∃ e : OpenPartialHomeomorph ReflectionTorusBundle (EuclideanSpace ℝ (Fin 3)), x ∈ e.source :=
  (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) x).1
    (boundarylessManifold.isInteriorPoint' x)

/-- **The torus bundle of the reflection is not an orientable manifold, whatever the atlas.**
For every atlas over the half-space of dimension three which makes the space a `C¹` manifold,
this manifold is not orientable. -/
theorem not_isOrientable_of_chartedSpace
    (cs : ChartedSpace (EuclideanHalfSpace 3) ReflectionTorusBundle)
    (hm : @IsManifold ℝ _ (EuclideanSpace ℝ (Fin 3)) _ _ (EuclideanHalfSpace 3) _ (𝓡∂ 3) 1
      ReflectionTorusBundle _ cs) :
    ¬ @IsOrientableB (EuclideanSpace ℝ (Fin 3)) _ _ (EuclideanHalfSpace 3) _ (𝓡∂ 3)
      ReflectionTorusBundle _ cs hm _ :=
  @not_isOrientable_of_flow_of_isLocalHomeomorph (EuclideanSpace ℝ (Fin 3)) _ _ _
    (EuclideanHalfSpace 3) _ (𝓡∂ 3) ReflectionTorusBundle _ cs hm
    exists_openPartialHomeomorph_mem_source flow continuous_flow flow_zero flow_add
    ((ℝ × ℝ) × ℝ) _ _ _ (by simp) coordMap isLocalHomeomorph_coordMap coordReflection
    (by rw [det_coordReflection]; norm_num) flow_one_coordMap

/-! ### The bundle as a quotient of `S¹ × S¹ × ℝ` -/

/-- The powers of the reflection of the torus: the even ones are the identity and the odd ones
are the reflection `mk a b ↦ mk a b⁻¹`. -/
theorem reflection_zpow_mk (n : ℤ) (a b : Circle) :
    (TorusOverHalfSpace.reflection.toHomeomorph ^ n) (TorusOverHalfSpace.mk a b) =
      TorusOverHalfSpace.mk a (if Even n then b else b⁻¹) := by
  have h1 : ∀ x : TorusOverHalfSpace, TorusOverHalfSpace.reflection.toHomeomorph x =
      TorusOverHalfSpace.reflection x := fun x => rfl
  have hsq : TorusOverHalfSpace.reflection.toHomeomorph *
      TorusOverHalfSpace.reflection.toHomeomorph = 1 := by
    ext x
    obtain ⟨⟨a, b⟩, rfl⟩ := TorusOverHalfSpace.ofProd.surjective x
    change TorusOverHalfSpace.reflection
      (TorusOverHalfSpace.reflection (TorusOverHalfSpace.mk a b)) = TorusOverHalfSpace.mk a b
    rw [TorusOverHalfSpace.reflection_mk, TorusOverHalfSpace.reflection_mk, inv_inv]
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have he : Even (2 * k) := even_two_mul k
    rw [if_pos he, zpow_mul, zpow_two, hsq, one_zpow]
    rfl
  · have ho : ¬ Even (2 * k + 1) := by
      rw [Int.not_even_iff_odd]
      exact odd_two_mul_add_one k
    rw [if_neg ho, zpow_add, zpow_mul, zpow_two, hsq, one_zpow, one_mul, zpow_one, h1,
      TorusOverHalfSpace.reflection_mk]

/-- The quotient map from `S¹ × S¹ × ℝ` onto the torus bundle of the reflection: the point
`((a, b), t)` goes to the class of `(mk a b, t)`. -/
def torusProj (p : (Circle × Circle) × ℝ) : ReflectionTorusBundle :=
  proj (TorusOverHalfSpace.mk p.1.1 p.1.2, p.2)

/-- The map from `S¹ × S¹ × ℝ` onto the torus bundle of the reflection is a quotient map. -/
theorem isQuotientMap_torusProj : IsQuotientMap torusProj :=
  isPresentation_proj.isQuotientMap.comp
    (TorusOverHalfSpace.ofProd.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).isQuotientMap

/-- Two points of `S¹ × S¹ × ℝ` have the same image in the torus bundle of the reflection exactly
when a power of `(a, b, t) ↦ (a, b⁻¹, t + 1)` carries the first to the second. -/
theorem torusProj_eq_iff {p p' : (Circle × Circle) × ℝ} :
    torusProj p = torusProj p' ↔
      ∃ n : ℤ, p' = ((p.1.1, if Even n then p.1.2 else p.1.2⁻¹), p.2 + n) := by
  rw [torusProj, torusProj, proj_eq_proj_iff]
  refine exists_congr fun n => ?_
  rw [reflection_zpow_mk]
  constructor
  · intro h
    have h1 : TorusOverHalfSpace.mk p'.1.1 p'.1.2 =
        TorusOverHalfSpace.mk p.1.1 (if Even n then p.1.2 else p.1.2⁻¹) := congrArg Prod.fst h
    have h2 : p'.2 = p.2 + n := congrArg Prod.snd h
    have h3 := TorusOverHalfSpace.ofProd.injective h1
    exact Prod.ext (Prod.ext (congrArg Prod.fst h3) (congrArg Prod.snd h3)) h2
  · intro h
    rw [h]

/-- A space presented as the quotient of `S¹ × S¹ × ℝ` by the identifications
`(a, b, t) ∼ (a, b⁻¹, t + 1)` is homeomorphic to the torus bundle of the reflection. -/
theorem nonempty_homeomorph_of_isQuotientMap {X : Type*} [TopologicalSpace X]
    {q : (Circle × Circle) × ℝ → X} (hq : IsQuotientMap q)
    (hq' : ∀ p p' : (Circle × Circle) × ℝ, q p = q p' ↔
      ∃ n : ℤ, p' = ((p.1.1, if Even n then p.1.2 else p.1.2⁻¹), p.2 + n)) :
    Nonempty (X ≃ₜ ReflectionTorusBundle) := by
  have hker : Setoid.ker q = Setoid.ker torusProj := by
    ext p p'
    rw [Setoid.ker_def, Setoid.ker_def, hq', torusProj_eq_iff]
  have e1 : Quotient (Setoid.ker q) ≃ₜ X :=
    IsQuotientMap.homeomorph (f := ⟨q, hq.continuous⟩) hq
  have e2 : Quotient (Setoid.ker torusProj) ≃ₜ ReflectionTorusBundle :=
    IsQuotientMap.homeomorph (f := ⟨torusProj, isQuotientMap_torusProj.continuous⟩)
      isQuotientMap_torusProj
  rw [← hker] at e2
  exact ⟨e1.symm.trans e2⟩

end ReflectionTorusBundle

end Manifold3
