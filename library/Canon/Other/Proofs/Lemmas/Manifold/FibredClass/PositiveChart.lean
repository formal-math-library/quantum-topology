import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.PlaneDegree
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Puncture

/-!
# Charts positive for a set of charts

A chart of a surface is positive for a set of charts if the changes to them preserve orientation.
Up to a reflection a chart that meets compatible charts in a connected set is positive for them,
and positive charts for compatible charts covering a dense set form an oriented atlas.

## Main results

* `Canon.isPositiveFor_or_reflection`
* `Canon.isOrientableManifold_of_isPositiveFor`
-/

noncomputable section

open Metric Filter Topology Set

namespace Canon

variable {M : Type*} [TopologicalSpace M]
  {A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))}
  {a a' e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))} {x : M}

/-- A chart followed by the reflection of the plane. -/
def reflectedChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) :
    OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)) :=
  e.trans (coordReflection 2).toHomeomorph.toOpenPartialHomeomorph

@[simp]
theorem reflectedChart_source : (reflectedChart e).source = e.source := by simp [reflectedChart]

theorem reflectedChart_apply : reflectedChart e x = coordReflection 2 (e x) := rfl

/-- The changes from `e` to the charts of `A` preserve orientation. -/
def IsPositiveFor (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))))
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ A, ∀ x ∈ e.source ∩ a.source, IsOrientationPreservingAt (a ∘ e.symm) (e x)

/-- Preserving orientation of a change of charts passes to the composite with a further one. -/
theorem isOrientationPreservingAt_change (hxe : x ∈ e.source) (hxa : x ∈ a.source)
    (hxa' : x ∈ a'.source) (h : IsOrientationPreservingAt (a ∘ e.symm) (e x))
    (h' : IsOrientationPreservingAt (a' ∘ a.symm) (a x)) :
    IsOrientationPreservingAt (a' ∘ e.symm) (e x) := by
  have h1 : e x ∈ (e.symm.trans a).source := ⟨e.map_source hxe, by simpa [e.left_inv hxe]⟩
  have h2 : e x ∈ ((e.symm.trans a).trans (a.symm.trans a')).source := ⟨h1,
    by simp [e.left_inv hxe, a.map_source hxa], by simpa [e.left_inv hxe, a.left_inv hxa]⟩
  have := isOrientationPreservingAt_trans (f := e.symm.trans a) (g := a.symm.trans a') h2 h
    (by simpa [e.left_inv hxe] using h')
  refine HasLocalClass.congr this ?_
  filter_upwards [(e.symm.trans a).open_source.mem_nhds h1] with y hy
  exact congrArg a' (a.left_inv hy.2)

/-- A change of charts that preserves orientation has an inverse that does. -/
theorem isOrientationPreservingAt_change_symm (hxe : x ∈ e.source) (hxa : x ∈ a.source)
    (h : IsOrientationPreservingAt (a ∘ e.symm) (e x)) :
    IsOrientationPreservingAt (e ∘ a.symm) (a x) := by
  have := isOrientationPreservingAt_symm (g := e.symm.trans a)
    (show e x ∈ (e.symm.trans a).source from ⟨e.map_source hxe, by simpa [e.left_inv hxe]⟩) h
  simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, e.left_inv hxe] using this

/-- A change of charts and the same followed by a reflection do not both preserve orientation. -/
theorem not_isOrientationPreservingAt_reflectedChart (hxe : x ∈ e.source) (hxa : x ∈ a.source)
    (h : IsOrientationPreservingAt (a ∘ e.symm) (e x)) :
    ¬IsOrientationPreservingAt (reflectedChart a ∘ e.symm) (e x) :=
  not_isOrientationPreservingAt_reflection (g := e.symm.trans a)
    ⟨e.map_source hxe, by simpa [e.left_inv hxe]⟩ h

/-- A change of charts preserves orientation or does so followed by a reflection. -/
theorem isOrientationPreservingAt_or_reflectedChart (hxe : x ∈ e.source) (hxa : x ∈ a.source) :
    IsOrientationPreservingAt (a ∘ e.symm) (e x) ∨
      IsOrientationPreservingAt (reflectedChart a ∘ e.symm) (e x) :=
  isOrientationPreservingAt_or_reflection (g := e.symm.trans a)
    ⟨e.map_source hxe, by simpa [e.left_inv hxe]⟩

/-- The changes to a chart from a chart and from its reflection do not both preserve
orientation. -/
theorem not_isOrientationPreservingAt_reflectedChart_symm (hxe : x ∈ e.source) (hxa : x ∈ a.source)
    (h : IsOrientationPreservingAt (a ∘ e.symm) (e x)) :
    ¬IsOrientationPreservingAt (a ∘ (reflectedChart e).symm) (reflectedChart e x) := fun h' ↦ by
  have hxe' : x ∈ (reflectedChart e).source := by simpa
  have := isOrientationPreservingAt_change hxe hxa hxe' h
    (isOrientationPreservingAt_change_symm hxe' hxa h')
  exact det_coordReflection.not_gt ((isOrientationPreservingAt_linear_iff _ (e x)).1
    (HasLocalClass.congr this ((e.open_target.eventually_mem (e.map_source hxe)).mono fun y hy ↦
      by simp [reflectedChart_apply, e.right_inv hy])))

/-- If the change from a chart does not preserve orientation, that from its reflection does. -/
theorem isOrientationPreservingAt_of_not (hxe : x ∈ e.source) (hxa : x ∈ a.source)
    (h : ¬IsOrientationPreservingAt (a ∘ e.symm) (e x)) :
    IsOrientationPreservingAt (a ∘ (reflectedChart e).symm) (reflectedChart e x) :=
  (isOrientationPreservingAt_or_reflectedChart (by simpa) hxa).resolve_right
    (not_isOrientationPreservingAt_reflectedChart_symm (a := reflectedChart a) hxe (by simpa)
      ((isOrientationPreservingAt_or_reflectedChart hxe hxa).resolve_left h))

variable (hA : ∀ a ∈ A, IsPositiveFor A a)
include hA

/-- A chart that meets compatible charts in a connected set is positive for them or its reflection
is. -/
theorem isPositiveFor_or_reflection
    (hs : IsPreconnected (e '' (e.source ∩ ⋃ a ∈ A, a.source))) :
    IsPositiveFor A e ∨ IsPositiveFor A (reflectedChart e) := by
  let Q : EuclideanSpace ℝ (Fin 2) → Prop := fun y ↦
    ∃ a ∈ A, e.symm y ∈ a.source ∧ IsOrientationPreservingAt (a ∘ e.symm) y
  have hQ : ∀ z ∈ e.source, ∀ a ∈ A, z ∈ a.source →
      (Q (e z) ↔ IsOrientationPreservingAt (a ∘ e.symm) (e z)) := fun z hz a ha hza ↦ by
    refine ⟨fun ⟨b, hb, hzb, h⟩ ↦ ?_, fun h ↦ ⟨a, ha, by rwa [e.left_inv hz], h⟩⟩
    rw [e.left_inv hz] at hzb
    exact isOrientationPreservingAt_change hz hzb hza h (hA b hb a ha z ⟨hzb, hza⟩)
  have hconst : ∀ y ∈ e '' (e.source ∩ ⋃ a ∈ A, a.source),
      ∀ y' ∈ e '' (e.source ∩ ⋃ a ∈ A, a.source), Q y ↔ Q y' := fun y hy y' hy' ↦ by
    refine hs.induction₂ (fun u v ↦ Q u ↔ Q v) (fun u hu ↦ ?_)
      (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) hy hy'
    obtain ⟨z, ⟨hz, hzA⟩, rfl⟩ := hu
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hzA
    have hu : e z ∈ (e.symm.trans a).source := ⟨e.map_source hz, by simpa [e.left_inv hz]⟩
    obtain ⟨R, hR, hsub⟩ :=
      Metric.nhds_basis_ball.mem_iff.1 ((e.symm.trans a).open_source.mem_nhds hu)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)] with w hw
    have hw' := hsub hw
    rw [hQ z hz a ha hza, ← e.right_inv hw'.1, hQ _ (e.map_target hw'.1) a ha hw'.2,
      e.right_inv hw'.1]
    exact isOrientationPreservingAt_iff_of_isPreconnected (g := e.symm.trans a)
      (convex_ball (e z) R).isPreconnected hsub (mem_ball_self hR) hw
  by_cases h : ∃ z ∈ e.source, ∃ a ∈ A, z ∈ a.source ∧ ¬Q (e z)
  · obtain ⟨z₀, hz₀, a₀, ha₀, hza₀, h₀⟩ := h
    refine Or.inr fun a ha z hz ↦ ?_
    rw [reflectedChart_source] at hz
    exact isOrientationPreservingAt_of_not hz.1 hz.2 fun h' ↦ h₀ <|
      (hconst _ ⟨z₀, ⟨hz₀, mem_biUnion ha₀ hza₀⟩, rfl⟩ _ ⟨z, ⟨hz.1, mem_biUnion ha hz.2⟩, rfl⟩).2
        ((hQ z hz.1 a ha hz.2).2 h')
  · push Not at h
    exact Or.inl fun a ha z hz ↦ (hQ z hz.1 a ha hz.2).1 (h z hz.1 a ha hz.2)

omit hA in
/-- The change between two positive charts preserves orientation at a point of the charts. -/
theorem IsPositiveFor.change (he : IsPositiveFor A e) (he' : IsPositiveFor A e')
    (hxe : x ∈ e.source) (hxe' : x ∈ e'.source) (hxA : x ∈ closure (⋃ a ∈ A, a.source)) :
    IsOrientationPreservingAt (e' ∘ e.symm) (e x) := by
  have hu : e x ∈ (e.symm.trans e').source := ⟨e.map_source hxe, by simpa [e.left_inv hxe]⟩
  obtain ⟨R, hR, hsub⟩ :=
    Metric.nhds_basis_ball.mem_iff.1 ((e.symm.trans e').open_source.mem_nhds hu)
  obtain ⟨z, ⟨hz, hzR⟩, hzA⟩ := mem_closure_iff.1 hxA _ (e.isOpen_inter_preimage isOpen_ball)
    ⟨hxe, show e x ∈ ball (e x) R from mem_ball_self hR⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hzA
  have hz' : z ∈ e'.source := by simpa [e.left_inv hz] using (hsub hzR).2
  exact (isOrientationPreservingAt_iff_of_isPreconnected (g := e.symm.trans e')
    (convex_ball (e x) R).isPreconnected hsub (mem_ball_self hR) hzR).2
    (isOrientationPreservingAt_change (e := e) (a := a) (a' := e') hz hza hz' (he a ha z ⟨hz, hza⟩)
      (isOrientationPreservingAt_change_symm hz' hza (he' a ha z ⟨hz', hza⟩)))

omit hA in
/-- Positive charts for compatible charts covering a dense set form an oriented atlas. -/
theorem isOrientableManifold_of_isPositiveFor [T2Space M] [SecondCountableTopology M]
    (hdense : Dense (⋃ a ∈ A, a.source))
    (hcov : ∀ x, ∃ e, x ∈ e.source ∧ IsPositiveFor A e) : IsOrientableManifold 2 M := by
  refine ⟨isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    (eq_univ_of_forall fun x ↦ ?_), {e | IsPositiveFor A e}, fun x _ ↦ ?_,
    fun e he e' he' x hx ↦ ?_⟩
  · obtain ⟨e, he, -⟩ := hcov x
    exact ⟨e, he⟩
  · obtain ⟨e, he, he'⟩ := hcov x
    exact ⟨e, he', he⟩
  · exact he.change he' hx.1 hx.2 (hdense x)

end Canon

end
