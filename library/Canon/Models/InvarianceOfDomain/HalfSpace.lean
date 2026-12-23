import Canon.Models.InvarianceOfDomain.Header
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section

open Set

namespace InvarianceOfDomain

section HalfSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero continuous linear functional takes the value `1`. -/
theorem halfSpace_exists_apply_eq_one {ℓ : E →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) : ∃ v : E, ℓ v = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
    by_contra h
    exact hℓ (ContinuousLinearMap.ext fun x => not_not.1 fun hx => h ⟨x, hx⟩)
  exact ⟨(ℓ x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩

/-- An open set inside the closed half-space `{μ ≥ 0}` lies in the open half-space `{μ > 0}`. -/
theorem halfSpace_pos_of_isOpen_subset [CompleteSpace E] {μ : E →L[ℝ] ℝ} (hμ : μ ≠ 0)
    {O : Set E} (hO : IsOpen O) (hOμ : O ⊆ {y | 0 ≤ μ y}) {y : E} (hy : y ∈ O) : 0 < μ y := by
  obtain ⟨w, hw⟩ := halfSpace_exists_apply_eq_one hμ
  have hs : Function.Surjective μ := fun c =>
    ⟨c • w, by rw [map_smul, hw, smul_eq_mul, mul_one]⟩
  have h1 : μ '' O ⊆ interior (Ici 0) :=
    interior_maximal (image_subset_iff.2 hOμ) (μ.isOpenMap hs O hO)
  rw [interior_Ici] at h1
  exact h1 (mem_image_of_mem μ hy)

/-- The reflection `σ x = x - 2 ℓ(x) v` in the hyperplane `{ℓ = 0}` along `v`. -/
def halfSpaceReflect (ℓ : E →L[ℝ] ℝ) (v : E) (x : E) : E := x - (2 * ℓ x) • v

/-- The reflection is continuous. -/
theorem continuous_halfSpaceReflect (ℓ : E →L[ℝ] ℝ) (v : E) :
    Continuous (halfSpaceReflect ℓ v) :=
  continuous_id.sub ((continuous_const.mul ℓ.continuous).smul continuous_const)

/-- The reflection changes the sign of `ℓ` when `ℓ v = 1`. -/
theorem apply_halfSpaceReflect {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) (x : E) :
    ℓ (halfSpaceReflect ℓ v x) = -ℓ x := by
  rw [halfSpaceReflect, map_sub, map_smul, hv, smul_eq_mul, mul_one]
  ring

/-- The reflection fixes the hyperplane `{ℓ = 0}`. -/
theorem halfSpaceReflect_of_eq_zero {ℓ : E →L[ℝ] ℝ} (v : E) {x : E} (hx : ℓ x = 0) :
    halfSpaceReflect ℓ v x = x := by
  rw [halfSpaceReflect, hx, mul_zero, zero_smul, sub_zero]

/-- The reflection is an involution when `ℓ v = 1`. -/
theorem halfSpaceReflect_halfSpaceReflect {ℓ : E →L[ℝ] ℝ} {v : E} (hv : ℓ v = 1) (x : E) :
    halfSpaceReflect ℓ v (halfSpaceReflect ℓ v x) = x := by
  rw [halfSpaceReflect, apply_halfSpaceReflect hv, halfSpaceReflect, mul_neg, neg_smul,
    sub_neg_eq_add, sub_add_cancel]

end HalfSpace

/-- Boundary invariance for half-spaces, from invariance of domain (Hatcher, Theorem 2B.3): a map
continuous and injective on `U ∩ {ℓ ≥ 0}` into `{μ ≥ 0}` sends `{ℓ > 0}` into `{μ > 0}`; if it also
sends `{ℓ = 0}` into `{μ = 0}`, its image is relatively open in `{μ ≥ 0}`. -/
theorem halfSpaceInterior_of_invarianceOfDomainIn (n : ℕ) (hI : InvarianceOfDomainIn n) :
    HalfSpaceInterior n := by
  intro E F _ _ _ _ _ _ hE hF ℓ μ U f hℓ hμ hU hc hi hm
  have hsub : U ∩ {x | 0 < ℓ x} ⊆ U ∩ {x | 0 ≤ ℓ x} :=
    inter_subset_inter_right U fun x (hx : 0 < ℓ x) => hx.le
  have hO : IsOpen (f '' (U ∩ {x | 0 < ℓ x})) :=
    hI E F hE hF _ f (hU.inter (isOpen_lt continuous_const ℓ.continuous)) (hc.mono hsub)
      (hi.mono hsub)
  have hpos : ∀ x ∈ U, 0 < ℓ x → 0 < μ (f x) := fun x hxU hx =>
    halfSpace_pos_of_isOpen_subset hμ hO ((image_mono hsub).trans (mapsTo_iff_image_subset.1 hm))
      (mem_image_of_mem f ⟨hxU, hx⟩)
  refine ⟨hpos, fun hb => ?_⟩
  obtain ⟨v, hv⟩ := halfSpace_exists_apply_eq_one hℓ
  obtain ⟨w, hw⟩ := halfSpace_exists_apply_eq_one hμ
  classical
  set σ := halfSpaceReflect ℓ v with hσ
  set τ := halfSpaceReflect μ w with hτ
  set W := U ∩ σ ⁻¹' U with hWdef
  set g : E → F := fun x => if 0 ≤ ℓ x then f x else τ (f (σ x)) with hg
  have hσc : Continuous σ := continuous_halfSpaceReflect ℓ v
  have hW : IsOpen W := hU.inter (hU.preimage hσc)
  have hσW : ∀ x ∈ W, ℓ x ≤ 0 → σ x ∈ U ∩ {x | 0 ≤ ℓ x} := fun x hx hx0 =>
    ⟨hx.2, by show 0 ≤ ℓ (σ x); rw [apply_halfSpaceReflect hv]; linarith⟩
  have hgf : ∀ x, 0 ≤ ℓ x → g x = f x := fun _ hx0 => if_pos hx0
  have hgn : ∀ x, ¬ 0 ≤ ℓ x → g x = τ (f (σ x)) := fun _ hx0 => if_neg hx0
  have hneg : ∀ x ∈ W, ¬ 0 ≤ ℓ x → μ (g x) < 0 := by
    intro x hx hx0
    have h1 : 0 < ℓ (σ x) := by rw [apply_halfSpaceReflect hv]; linarith [not_le.1 hx0]
    have h2 := hpos (σ x) hx.2 h1
    rw [hgn x hx0, hτ, apply_halfSpaceReflect hw]
    linarith
  have hgc : ContinuousOn g W := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro x ⟨hxW, hxf⟩
      have h0 : 0 = ℓ x := frontier_le_subset_eq continuous_const ℓ.continuous hxf
      have h1 : μ (f x) = 0 := hb ⟨hxW.1, h0.symm⟩
      rw [hσ, halfSpaceReflect_of_eq_zero v h0.symm, hτ, halfSpaceReflect_of_eq_zero w h1]
    · rw [(isClosed_le continuous_const ℓ.continuous).closure_eq]
      exact hc.mono (inter_subset_inter_left _ inter_subset_left)
    · have hcl : closure {x | ¬ 0 ≤ ℓ x} ⊆ {x | ℓ x ≤ 0} :=
        closure_minimal (fun x hx => le_of_lt (not_le.1 hx))
          (isClosed_le ℓ.continuous continuous_const)
      refine (continuous_halfSpaceReflect μ w).comp_continuousOn
        (hc.comp hσc.continuousOn fun x hx => hσW x hx.1 (hcl hx.2))
  have hgi : InjOn g W := by
    intro x hx y hy hxy
    by_cases hx0 : 0 ≤ ℓ x <;> by_cases hy0 : 0 ≤ ℓ y
    · rw [hgf x hx0, hgf y hy0] at hxy
      exact hi ⟨hx.1, hx0⟩ ⟨hy.1, hy0⟩ hxy
    · have h1 := hneg y hy hy0
      rw [← hxy, hgf x hx0] at h1
      exact absurd (hm ⟨hx.1, hx0⟩) (not_le.2 h1)
    · have h1 := hneg x hx hx0
      rw [hxy, hgf y hy0] at h1
      exact absurd (hm ⟨hy.1, hy0⟩) (not_le.2 h1)
    · have hx1 := hσW x hx (le_of_lt (not_le.1 hx0))
      have hy1 := hσW y hy (le_of_lt (not_le.1 hy0))
      rw [hgn x hx0, hgn y hy0] at hxy
      have h2 := congrArg τ hxy
      rw [hτ, halfSpaceReflect_halfSpaceReflect hw, halfSpaceReflect_halfSpaceReflect hw] at h2
      have h3 := congrArg σ (hi hx1 hy1 h2)
      rwa [hσ, halfSpaceReflect_halfSpaceReflect hv, halfSpaceReflect_halfSpaceReflect hv] at h3
  refine ⟨f '' (U ∩ {x | 0 < ℓ x}) ∪ g '' W, hO.union (hI E F hE hF W g hW hgc hgi), ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hxU, hx0⟩, rfl⟩
    refine ⟨?_, hm ⟨hxU, hx0⟩⟩
    rcases (show 0 ≤ ℓ x from hx0).lt_or_eq with h | h
    · exact Or.inl ⟨x, ⟨hxU, h⟩, rfl⟩
    · have h1 : x ∈ σ ⁻¹' U := by
        rw [mem_preimage, hσ, halfSpaceReflect_of_eq_zero v h.symm]
        exact hxU
      exact Or.inr ⟨x, ⟨hxU, h1⟩, hgf x hx0⟩
  · rintro ⟨⟨x, ⟨hxU, hx⟩, rfl⟩ | ⟨x, hxW, rfl⟩, hy⟩
    · exact ⟨x, ⟨hxU, (show 0 < ℓ x from hx).le⟩, rfl⟩
    · by_cases hx0 : 0 ≤ ℓ x
      · exact ⟨x, ⟨hxW.1, hx0⟩, (hgf x hx0).symm⟩
      · exact absurd hy (not_le.2 (hneg x hxW hx0))

section Manifold

open scoped Manifold

/-- Boundary invariance in charts: for two charts `e`, `e'` around `x` of a space modelled on the
half-space `ℍⁿ`, if `e` sends `x` to the open half-space `{y₀ > 0}`, so does `e'`. -/
theorem halfSpace_pos_chart_of_pos_chart_of_invarianceOfDomainIn {n : ℕ} [NeZero n]
    (hI : InvarianceOfDomainIn n)
    {M : Type*} [TopologicalSpace M] (e e' : OpenPartialHomeomorph M (EuclideanHalfSpace n))
    {x : M} (hx : x ∈ e.source) (hx' : x ∈ e'.source) (h : 0 < (e x).val 0) :
    0 < (e' x).val 0 := by
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 (e.isOpen_inter_preimage_symm e'.open_source)
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hℓ : ℓ ≠ 0 := fun h0 => by
    have h1 := congrArg (fun φ => φ (WithLp.toLp 2 fun _ => (1 : ℝ))) h0
    exact one_ne_zero (α := ℝ) h1
  have hsym : ∀ y, 0 ≤ ℓ y → ((𝓡∂ n).symm y).val = y := fun y hy =>
    (𝓡∂ n).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hy)
  have hS : ∀ y ∈ t ∩ {y | 0 ≤ ℓ y},
      (𝓡∂ n).symm y ∈ e.target ∩ e.symm ⁻¹' e'.source := by
    rintro y ⟨hyt, hy0⟩
    rw [← hts, mem_preimage, hsym y hy0]
    exact hyt
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => (e' (e.symm ((𝓡∂ n).symm y))).val
  have hc : ContinuousOn f (t ∩ {y | 0 ≤ ℓ y}) :=
    continuous_subtype_val.comp_continuousOn (e'.continuousOn.comp
      (e.continuousOn_symm.comp (𝓡∂ n).continuous_symm.continuousOn fun y hy => (hS y hy).1)
      fun y hy => (hS y hy).2)
  have hi : InjOn f (t ∩ {y | 0 ≤ ℓ y}) := by
    intro y₁ h₁ y₂ h₂ h₁₂
    have h₃ := e'.injOn (hS y₁ h₁).2 (hS y₂ h₂).2 (Subtype.val_injective h₁₂)
    have h₄ := e.symm.injOn (hS y₁ h₁).1 (hS y₂ h₂).1 h₃
    rw [← hsym y₁ h₁.2, ← hsym y₂ h₂.2, h₄]
  have hm : MapsTo f (t ∩ {y | 0 ≤ ℓ y}) {y | 0 ≤ ℓ y} := fun y _ => (e' _).2
  have hxt : (e x).val ∈ t := by
    show e x ∈ Subtype.val ⁻¹' t
    rw [hts]
    refine ⟨e.map_source hx, ?_⟩
    rw [mem_preimage, e.left_inv hx]
    exact hx'
  have hpos := (halfSpaceInterior_of_invarianceOfDomainIn n hI _ _ finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin ℓ ℓ t f hℓ hℓ ht hc hi hm).1 _ hxt h
  have hfx : f (e x).val = (e' x).val := by
    show (e' (e.symm ((𝓡∂ n).symm ((𝓡∂ n) (e x))))).val = _
    rw [(𝓡∂ n).left_inv, e.left_inv hx]
  rw [hfx] at hpos
  exact hpos

/-- Boundary invariance for topological manifolds modelled on `ℍⁿ`: `x` is an interior point
(`ModelWithCorners.IsInteriorPoint`, read in the preferred chart) iff some, equivalently any, chart
`e` around `x` sends it to the open half-space `{y₀ > 0}`. No smoothness is assumed. -/
theorem isInteriorPoint_iff_of_mem_source_of_invarianceOfDomainIn {n : ℕ} [NeZero n]
    (hI : InvarianceOfDomainIn n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M} (hx : x ∈ e.source) :
    (𝓡∂ n).IsInteriorPoint x ↔ 0 < (e x).val 0 := by
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace,
    extChartAt_coe]
  exact ⟨halfSpace_pos_chart_of_pos_chart_of_invarianceOfDomainIn hI _ e (mem_chart_source _ x) hx,
    halfSpace_pos_chart_of_pos_chart_of_invarianceOfDomainIn hI e _ hx (mem_chart_source _ x)⟩

/-- Boundary invariance for topological manifolds modelled on `ℍⁿ`: `x` is a boundary point
(`ModelWithCorners.IsBoundaryPoint`) iff some, equivalently any, chart `e` around `x` sends it to
the wall `{y₀ = 0}`. No smoothness is assumed. -/
theorem isBoundaryPoint_iff_of_mem_source_of_invarianceOfDomainIn {n : ℕ} [NeZero n]
    (hI : InvarianceOfDomainIn n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {x : M} (hx : x ∈ e.source) :
    (𝓡∂ n).IsBoundaryPoint x ↔ (e x).val 0 = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_of_mem_source_of_invarianceOfDomainIn hI e hx, not_lt]
  exact ⟨fun h0 => le_antisymm h0 (e x).2, fun h0 => h0.le⟩

/-- The interior of a topological manifold modelled on `ℍⁿ` is open (Mathlib proves this for `C¹`
manifolds only, `ModelWithCorners.isOpen_interior`). -/
theorem isOpen_interior_halfSpace_of_invarianceOfDomainIn {n : ℕ} [NeZero n]
    (hI : InvarianceOfDomainIn n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] :
    IsOpen ((𝓡∂ n).interior M) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  set c := chartAt (EuclideanHalfSpace n) x
  have hx₀ : x ∈ c.source := mem_chart_source (EuclideanHalfSpace n) x
  refine ⟨c.source ∩ c ⁻¹' {z : EuclideanHalfSpace n | 0 < z.val 0}, ?_, ?_, ?_⟩
  · rintro y ⟨hy, hy0⟩
    exact (isInteriorPoint_iff_of_mem_source_of_invarianceOfDomainIn hI _ hy).2 hy0
  · exact c.isOpen_inter_preimage (isOpen_lt continuous_const
      ((EuclideanSpace.proj (0 : Fin n)).continuous.comp continuous_subtype_val))
  · exact ⟨hx₀, (isInteriorPoint_iff_of_mem_source_of_invarianceOfDomainIn hI _ hx₀).1 hx⟩

/-- The boundary of a topological manifold modelled on `ℍⁿ` is closed (Mathlib proves this for
`C¹` manifolds only, `ModelWithCorners.isClosed_boundary`). -/
theorem isClosed_boundary_halfSpace_of_invarianceOfDomainIn {n : ℕ} [NeZero n]
    (hI : InvarianceOfDomainIn n)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] :
    IsClosed ((𝓡∂ n).boundary M) := by
  rw [← ModelWithCorners.compl_interior]
  exact (isOpen_interior_halfSpace_of_invarianceOfDomainIn hI).isClosed_compl

end Manifold

end InvarianceOfDomain
