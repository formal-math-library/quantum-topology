/-
Positively oriented maps of the ideal triangle, recognised by their differentials.
-/
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.LocalDegree

/-!
# Recognising positively oriented face maps

* `Manifold.Orientation.PreservesAt.of_comp_left`: if a composite and its outer map both preserve
  orientation, then so does the inner map.
* `MarkedSurface.isPositiveFaceMap_of_preservesAt`: a map of the ideal triangle is positively
  oriented as soon as, around each point of the open triangle, it agrees in planar coordinates
  with a map whose differential there preserves orientation.
-/

open Set Surface Module
open scoped Manifold Topology

noncomputable section

namespace Manifold

variable
  {V₁ : Type*} [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] {K₁ : Type*} [TopologicalSpace K₁]
  {J₁ : ModelWithCorners ℝ V₁ K₁} {X₁ : Type*}
  [TopologicalSpace X₁] [ChartedSpace K₁ X₁]
  [IsManifold J₁ 1 X₁]

variable
  {V₂ : Type*} [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] {K₂ : Type*} [TopologicalSpace K₂]
  {J₂ : ModelWithCorners ℝ V₂ K₂} {X₂ : Type*}
  [TopologicalSpace X₂] [ChartedSpace K₂ X₂]
  [IsManifold J₂ 1 X₂]

variable
  {V₃ : Type*} [NormedAddCommGroup V₃]
  [NormedSpace ℝ V₃] {K₃ : Type*} [TopologicalSpace K₃]
  {J₃ : ModelWithCorners ℝ V₃ K₃} {X₃ : Type*}
  [TopologicalSpace X₃] [ChartedSpace K₃ X₃]
  [IsManifold J₃ 1 X₃]

/-- Let `p` be differentiable at `a` and `ψ` at `p a`. If `ψ` preserves orientation at `p a` and
the composite `ψ ∘ p` does so at `a`, then `p` preserves orientation at `a` as well. -/
theorem Orientation.PreservesAt.of_comp_left
    {ω₁ : Orientation J₁ X₁} {ω₂ : Orientation J₂ X₂} {ω₃ : Orientation J₃ X₃}
    {p : X₁ → X₂} {ψ : X₂ → X₃} {a : X₁}
    (hq : ω₂.PreservesAt ω₃ ψ (p a))
    (hqp : ω₁.PreservesAt ω₃ (ψ ∘ p) a)
    (hqd : MDifferentiableAt J₂ J₃ ψ (p a))
    (hpd : MDifferentiableAt J₁ J₂ p a) :
    ω₁.PreservesAt ω₂ p a := by
  obtain ⟨Q, hQ, hQω⟩ := hq
  obtain ⟨R, hR, hRω⟩ := hqp
  -- the chain rule, in terms of the two linear equivalences
  have key (w : TangentSpace J₁ a) : R w = Q (mfderiv J₁ J₂ p a w) := by
    rw [hR, mfderiv_comp a hqd hpd]
    exact (hQ (mfderiv J₁ J₂ p a w)).symm
  have hRQ : (R.trans Q.symm).trans Q = R :=
    LinearEquiv.ext fun w => Q.apply_symm_apply (R w)
  refine ⟨R.trans Q.symm, ?deriv, ?orient⟩
  case deriv =>
    intro w
    change Q.symm (R w) = _
    rw [key, LinearEquiv.symm_apply_apply]
  case orient =>
    -- both sides have the same image under `Q`, which acts injectively on orientations
    have hsplit := Orientation.PreservesAt.reindex_map_trans
      (R.trans Q.symm) Q (R.trans Q.symm).finrank_eq
      Q.finrank_eq R.finrank_eq (ω₁.toFun a)
    rw [hRQ] at hsplit
    have himage := hQω.trans (hRω.symm.trans hsplit)
    have hback :=
      (_root_.Orientation.map _ Q).injective <|
        (_root_.Orientation.reindex ℝ _ (finCongr Q.finrank_eq)).injective himage
    exact hback.symm

end Manifold

namespace MarkedSurface

variable
  {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) 1 F]

/-- Suppose that around each point of the open triangle a map of the ideal triangle coincides, in
planar coordinates, with a map whose differential at that point preserves orientation. Then the
map of the ideal triangle is positively oriented. -/
theorem isPositiveFaceMap_of_preservesAt
    (ω : Manifold.Orientation (𝓡∂ 2) F) {τ : idealTriangle → F}
    (hloc : ∀ (u : EuclideanSpace ℝ (Fin 2)) (_hu : planeToTriangle u ∈ idealTriangle),
      (∀ j, 0 < planeToTriangle u j) → ∃ k : EuclideanSpace ℝ (Fin 2) → F,
        MDifferentiableAt (𝓡 2) (𝓡∂ 2) k u ∧ (∀ᶠ w in 𝓝 u, ContinuousAt k w) ∧
          (Manifold.Orientation.euclidean 2).PreservesAt ω k u ∧
          ∀ᶠ w in 𝓝 u, ∀ hw : planeToTriangle w ∈ idealTriangle, k w = τ ⟨_, hw⟩) :
    IsPositiveFaceMap ω τ := by
  intro u hu hpos
  obtain ⟨k, hkd, hkc, ⟨T, hT, hTω⟩, hkτ⟩ := hloc u hu hpos
  have hku : k u = τ ⟨_, hu⟩ := hkτ.self_of_nhds hu
  -- `k` read in the chart at `k u`, together with its differential
  let Ψ (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
    extChartAt (𝓡∂ 2) (k u) (k w)
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := T
  let dk :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡∂ 2) k u
  have hΨ : HasFDerivAt Ψ dk u := by
    refine hasFDerivWithinAt_univ.1 ?_
    have hd := hkd.hasMFDerivAt.2
    simp only [Function.comp_def, id, range_id, modelWithCornersSelf_coe,
      writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe] at hd
    exact hd
  -- undoing the differential leaves a map with identity derivative
  have hLdk : (L.symm.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).comp dk =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    apply ContinuousLinearMap.ext
    intro w
    change L.symm (dk w) = w
    exact L.symm_apply_eq.2 (hT w).symm
  have hid : HasFDerivAt (fun w => L.symm (Ψ w))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) u := by
    rw [← hLdk]
    exact (L.symm.toContinuousLinearEquiv.hasFDerivAt (x := Ψ u)).comp u hΨ
  have hcont : ∀ᶠ w in 𝓝 u, ContinuousAt (fun w => L.symm (Ψ w)) w := by
    have hchart : ∀ᶠ w in 𝓝 u, k w ∈ (extChartAt (𝓡∂ 2) (k u)).source :=
      hkd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _))
    filter_upwards [hchart, hkc] with w hws hwc
    have hΨw : ContinuousAt Ψ w := (continuousAt_extChartAt' hws).comp hwc
    exact L.symm.toContinuousLinearEquiv.continuous.continuousAt.comp hΨw
  refine ⟨L, fun w => L.symm (Ψ w), ?_, ?_,
    isOrientationPreservingAt_of_hasFDerivAt_id hid hcont⟩
  · rw [← hku]
    exact hTω
  · filter_upwards [hkτ] with w hw hw'
    simp only [Ψ, hw hw', hku]

end MarkedSurface
