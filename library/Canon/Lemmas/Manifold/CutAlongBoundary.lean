/-
The boundary of a manifold and of the manifold cut along a hypersurface.
-/
import Canon.Lemmas.Manifold.CutAlongGluing
import Canon.Lemmas.Manifold.LocalCohomology.BoundaryPullback

/-!
# Tangential conditions under cutting

Away from the two copies of the hypersurface the gluing map of a cut sends boundary to boundary
and tangent vectors of the boundary onto tangent vectors of the boundary.  So a form is
tangentially zero on a part of the boundary exactly when its pull-back is on the preimage.

## Main results

* `Manifold.IsCutAlong.pullback_mem_tangentialZero`
* `Manifold.IsCutAlong.mem_tangentialZero_of_pullback`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.IsCutAlong

open LocalCohomology

variable {k : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin k)) Y]
  [IsManifold (𝓡 k) ∞ Y] [CompactSpace Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  [IsManifold (𝓡∂ (k + 1)) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (k + 1)) M']
  [IsManifold (𝓡∂ (k + 1)) ∞ M'] [T2Space M']
  {e : Y → M} {π : M' → M} {jp jm : Y → M'} {q : ℕ} {R : Set M}

omit [IsManifold (𝓡 k) ∞ Y] [IsManifold (𝓡∂ (k + 1)) ∞ M] [IsManifold (𝓡∂ (k + 1)) ∞ M'] [T2Space M'] [CompactSpace Y] in
/-- The points over the boundary are not on the copies of the hypersurface. -/
theorem notMem_copies (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm) {x : M'}
    (hx : π x ∈ (𝓡∂ (k + 1)).boundary M) : x ∉ range jp ∪ range jm := by
  obtain ⟨-, ⟨-, -, -, heint⟩, -, -, -, -, ⟨-, -, hpre, -⟩, -⟩ := h
  exact fun hc => ((𝓡∂ (k + 1)).isInteriorPoint_iff_not_isBoundaryPoint (π x)).1
    (heint ((Set.ext_iff.1 hpre x).2 hc)) hx

omit [IsManifold (𝓡 k) ∞ Y] in
/-- Over the boundary the differential of the gluing map preserves tangency to the boundary. -/
theorem mfderiv_apply_zero (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm) {x : M'}
    (hx : π x ∈ (𝓡∂ (k + 1)).boundary M) {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : v 0 = 0) :
    (show EuclideanSpace ℝ (Fin (k + 1)) from mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π x v) 0 = 0 := by
  have hxc := h.notMem_copies hx
  obtain ⟨-, -, ⟨hjp, -, -⟩, ⟨hjm, -, -⟩, -, ⟨hπ, -, -, -⟩, -, hbd⟩ := h
  refine mfderiv_apply_zero_of_eventually_boundary ((hπ x).mdifferentiableAt (by simp))
    (show x ∈ (𝓡∂ (k + 1)).boundary M' from hbd ▸ Or.inl hx) ?_ hv
  have hcl : IsClosed (range jp ∪ range jm) := (isCompact_range hjp.continuous).isClosed.union
    (isCompact_range hjm.continuous).isClosed
  filter_upwards [hcl.isOpen_compl.mem_nhds hxc] with y hy hyb
  exact ((Set.ext_iff.1 hbd y).1 hyb).resolve_right hy

omit [IsManifold (𝓡 k) ∞ Y] in
/-- A form tangentially zero on a part of the boundary pulls back to one tangentially zero over
it. -/
theorem pullback_mem_tangentialZero (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hRb : R ⊆ (𝓡∂ (k + 1)).boundary M)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {x : M'}
    (hη : η (π x) ∈ tangentialZero R q (π x)) :
    pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π η x ∈ tangentialZero (π ⁻¹' R) q x := by
  intro hx v hv
  refine (pullback_apply (I := 𝓡∂ (k + 1)) (I' := 𝓡∂ (k + 1)) π η x v).trans ?_
  exact hη hx _ fun i => h.mfderiv_apply_zero (hRb hx) (hv i)

omit [IsManifold (𝓡 k) ∞ Y] in
/-- A form whose pull-back is tangentially zero over a part of the boundary is tangentially zero
on it. -/
theorem mem_tangentialZero_of_pullback (h : IsCutAlong (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) (𝓡 k) e π jp jm)
    (hRb : R ⊆ (𝓡∂ (k + 1)).boundary M)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {x : M'}
    (hη : pullback (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π η x ∈ tangentialZero (π ⁻¹' R) q x) :
    η (π x) ∈ tangentialZero R q (π x) := by
  intro hx v hv
  set L : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    mfderiv (𝓡∂ (k + 1)) (𝓡∂ (k + 1)) π x
  have hbij : Bijective L := h.2.2.2.2.2.1.2.2.2 x
  -- the wall is mapped onto the wall
  have hL : ∀ w, w 0 = 0 → (L w) 0 = 0 := fun w hw => h.mfderiv_apply_zero (hRb hx) hw
  have hi : Injective ((wallProjection k).toLinearMap ∘ₗ L.toLinearMap ∘ₗ
      (wallInclusion k).toLinearMap) := fun a b hab => by
    have h1 : L (wallInclusion k a) = L (wallInclusion k b) := by
      rw [← wallInclusion_wallProjection (hL _ (wallInclusion_apply_zero a)),
        ← wallInclusion_wallProjection (hL _ (wallInclusion_apply_zero b))]
      exact congrArg _ hab
    simpa [wallProjection_wallInclusion] using congrArg (wallProjection k) (hbij.1 h1)
  choose w hw using fun i => LinearMap.injective_iff_surjective.1 hi (wallProjection k (v i))
  have hLw : ∀ i, L (wallInclusion k (w i)) = v i := fun i => by
    rw [← wallInclusion_wallProjection (hL _ (wallInclusion_apply_zero (w i))),
      ← wallInclusion_wallProjection (hv i)]
    exact congrArg _ (hw i)
  have h1 := hη hx (fun i => wallInclusion k (w i)) fun i => wallInclusion_apply_zero (w i)
  refine (congrArg (η (π x)) (funext hLw)).symm.trans ?_
  exact (pullback_apply (I := 𝓡∂ (k + 1)) (I' := 𝓡∂ (k + 1)) π η x _).symm.trans h1

end Manifold.IsCutAlong
