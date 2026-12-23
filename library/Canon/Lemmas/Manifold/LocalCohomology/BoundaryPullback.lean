/-
Restriction of forms to the boundary and forms vanishing tangentially on it.
-/
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.LocalCohomology.CollarNormalForm
import Canon.Manifold.RelativeDeRham

/-!
# Restrictions to the boundary

For an immersion `j` of a manifold without boundary into the boundary of a manifold of one more
dimension the differential maps onto the vectors tangent to the boundary.  So the pull-back of a
form along `j` vanishes at a point exactly when the form vanishes on those vectors, and the forms
with Dirichlet conditions on a part of the boundary are the forms tangentially zero on it.

## Main results

* `Manifold.LocalCohomology.pullback_eq_zero_iff`
* `Manifold.LocalCohomology.mem_relativeForms_iff`
* `Manifold.LocalCohomology.mem_relativeExactForms_iff`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.LocalCohomology

variable {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
  {j : N → M} {q : ℕ}

/-- The differential of an immersion into the boundary reaches every vector tangent to it. -/
theorem exists_mfderiv_eq_of_apply_zero {y : N} (hj : MDifferentiableAt (𝓡 k) (𝓡∂ (k + 1)) j y)
    (hb : (𝓡∂ (k + 1)).IsBoundaryPoint (j y))
    (hinj : Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y))
    {u : EuclideanSpace ℝ (Fin (k + 1))} (hu : u 0 = 0) :
    ∃ w, mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y w = u := by
  set L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y
  have hL : ∀ w, (L w) 0 = 0 := fun w =>
    mfderiv_apply_zero_eq_zero hj BoundarylessManifold.isInteriorPoint hb w
  have hLP : ∀ w, wallInclusion k (wallProjection k (L w)) = L w := fun w =>
    wallInclusion_wallProjection (hL w)
  have hi : Injective ((wallProjection k).toLinearMap ∘ₗ L.toLinearMap) := fun a b hab =>
    hinj (show L a = L b by rw [← hLP a, ← hLP b]; exact congrArg _ hab)
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hi (wallProjection k u)
  refine ⟨w, show L w = u from ?_⟩
  rw [← hLP w, ← wallInclusion_wallProjection hu]
  exact congrArg _ hw

/-- The pull-back of a form to the boundary vanishes at a point exactly when the form vanishes on
the vectors tangent to the boundary. -/
theorem pullback_eq_zero_iff {y : N} (hj : MDifferentiableAt (𝓡 k) (𝓡∂ (k + 1)) j y)
    (hb : (𝓡∂ (k + 1)).IsBoundaryPoint (j y))
    (hinj : Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y))
    (η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    pullback (𝓡 k) (𝓡∂ (k + 1)) j η y = 0 ↔
      ∀ v : Fin q → EuclideanSpace ℝ (Fin (k + 1)), (∀ i, v i 0 = 0) → η (j y) v = 0 := by
  refine ⟨fun h v hv => ?_, fun h => ?_⟩
  · choose w hw using fun i => exists_mfderiv_eq_of_apply_zero hj hb hinj (hv i)
    have h1 := DFunLike.congr_fun h w
    rw [pullback_apply] at h1
    exact (congrArg (η (j y)) (funext hw)).symm.trans h1
  · ext v
    rw [pullback_apply]
    exact h _ fun i => mfderiv_apply_zero_eq_zero hj BoundarylessManifold.isInteriorPoint hb (v i)

variable [IsManifold (𝓡∂ (k + 1)) ∞ M]

/-- A map which sends the boundary near a point to the boundary maps the vectors tangent to the
boundary there to vectors tangent to the boundary. -/
theorem mfderiv_apply_zero_of_eventually_boundary {d : ℕ} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M'] [IsManifold (𝓡∂ (d + 1)) ∞ M'] {f : M → M'}
    {x : M} (hf : MDifferentiableAt (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f x)
    (hx : x ∈ (𝓡∂ (k + 1)).boundary M)
    (hmap : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ (k + 1)).boundary M → f y ∈ (𝓡∂ (d + 1)).boundary M')
    {v : EuclideanSpace ℝ (Fin (k + 1))} (hv : v 0 = 0) :
    (show EuclideanSpace ℝ (Fin (d + 1)) from mfderiv (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f x v) 0 = 0 := by
  set e := extChartAt (𝓡∂ (k + 1)) x
  set g := writtenInExtChartAt (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) x f
  set L : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    mfderiv (𝓡∂ (k + 1)) (𝓡∂ (d + 1)) f x
  have hg : HasFDerivWithinAt g L (range (𝓡∂ (k + 1))) (e x) := hf.hasMFDerivAt.2
  have hz0 : (e x) 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_extChartAt_source x)).1 hx
  have hrange : ∀ t : ℝ, e x + t • v ∈ range (𝓡∂ (k + 1)) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) ≤ (e x + t • v) 0
    simp [hz0, hv]
  have htend : Tendsto (fun t : ℝ => e.symm (e x + t • v)) (𝓝 0) (𝓝 x) := by
    have h0 : Tendsto (fun t : ℝ => e x + t • v) (𝓝 0) (𝓝 (e x)) := by
      simpa using ((continuous_id.smul continuous_const).const_add (e x)).tendsto
        (f := fun t : ℝ => e x + t • v) 0
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ (k + 1)) x).tendsto.comp h0
    rwa [extChartAt_to_inv] at this
  have hsrc : ∀ᶠ y in 𝓝 x, f y ∈ (extChartAt (𝓡∂ (d + 1)) (f x)).source :=
    hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  have hev : (fun t : ℝ => (g (e x + t • v)) 0) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [eventually_symm_mem (R := (𝓡∂ (k + 1)).boundary M) subset_rfl
        (fun _ _ => Eventually.of_forall fun _ h => h) hx hv,
      htend.eventually hmap, htend.eventually hsrc] with t ht hb hs
    exact (isBoundaryPoint_iff_extChartAt_apply_zero hs).1 (hb ht.2)
  have hline : HasDerivAt (fun t : ℝ => e x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e x)
  have hcomp : HasDerivAt (fun t : ℝ => g (e x + t • v)) (L v) 0 :=
    hg.comp_hasDerivAt_of_eq (0 : ℝ) hline (Eventually.of_forall hrange) (by simp)
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d + 1))).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hcomp
  exact hproj.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

/-- An immersion into the boundary: a form with Dirichlet conditions on a part of the source is
one that is tangentially zero on its image. -/
theorem mem_relativeForms_iff (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j)
    (hb : range j ⊆ (𝓡∂ (k + 1)).boundary M)
    (hinj : ∀ y, Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y)) (s : Set N)
    {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ} :
    η ∈ relativeForms (𝓡∂ (k + 1)) M (𝓡 k) j s q ↔
      η ∈ smoothFormsOn (tangentialZero (j '' s)) univ q := by
  have hiff := fun y => pullback_eq_zero_iff ((hj y).mdifferentiableAt (by simp))
    (hb (mem_range_self y)) (hinj y) η
  refine ⟨fun h x _ => ⟨h.1.contDiffWithinAt x, ?_⟩, fun h => ⟨?_, fun y hy => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hiff y).1 (h.2 y hy)
  · exact isSmoothForm_of_forall_contDiffWithinAt fun x => (h x trivial).1
  · exact (hiff y).2 ((h (j y) trivial).2 (mem_image_of_mem j hy))

/-- An immersion into the boundary: the relative exact forms are the coboundaries of the forms
tangentially zero on the image. -/
theorem mem_relativeExactForms_iff (hj : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞ j)
    (hb : range j ⊆ (𝓡∂ (k + 1)).boundary M)
    (hinj : ∀ y, Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) j y)) (s : Set N) :
    ∀ {q : ℕ} {η : (x : M) → TangentSpace (𝓡∂ (k + 1)) x [⋀^Fin q]→L[ℝ] ℝ},
      η ∈ relativeExactForms (𝓡∂ (k + 1)) M (𝓡 k) j s q ↔
        η ∈ coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero (j '' s)) univ q
  | 0, η => ⟨fun h x _ => congrFun ((Submodule.mem_bot ℝ).1 h) x,
      fun h => (Submodule.mem_bot ℝ).2 (funext fun x => h x trivial)⟩
  | q + 1, η => by
    constructor
    · rintro ⟨⟨α, hα⟩, rfl⟩
      exact ⟨α, (mem_relativeForms_iff hj hb hinj s).1 hα, fun x _ => rfl⟩
    · rintro ⟨α, hα, hd⟩
      exact ⟨⟨α, (mem_relativeForms_iff hj hb hinj s).2 hα⟩, funext fun x => hd x trivial⟩

end Manifold.LocalCohomology
