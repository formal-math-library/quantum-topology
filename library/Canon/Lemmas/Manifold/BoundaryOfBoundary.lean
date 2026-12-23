/-
The boundary of a manifold with boundary has no boundary.
-/
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# The boundary of the boundary

A manifold which parametrises the boundary of a manifold with boundary has no boundary itself: the
inverse of the parametrisation, read in charts, is differentiable on the bounding hyperplane with
surjective differential, so its values are interior points.

## Main statement

* `Manifold.HalfSpace.isInteriorPoint_of_range_eq_boundary`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **The boundary has no boundary.** -/
theorem isInteriorPoint_of_range_eq_boundary {j : M → W} (hj : Topology.IsEmbedding j) {x : M}
    (hd : MDifferentiableAt I (𝓡∂ n) j x) (hi : Injective (mfderiv I (𝓡∂ n) j x))
    (hr : range j = (𝓡∂ n).boundary W) : I.IsInteriorPoint x := by
  have : Nonempty M := ⟨x⟩
  set φ := extChartAt I x with hφ
  set ψ := extChartAt (𝓡∂ n) (j x) with hψ
  let D : E →L[ℝ] EuclideanSpace ℝ (Fin n) := mfderiv I (𝓡∂ n) j x
  have hF : HasFDerivWithinAt (ψ ∘ j ∘ φ.symm) D (range I) (φ x) := hd.hasMFDerivAt.2
  have hsymm : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
    simpa [hφ, extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x).tendsto
  have hbd (m : M) : (𝓡∂ n).IsBoundaryPoint (j m) := hr.le (mem_range_self m)
  -- the parametrisation goes to the bounding hyperplane
  have h0 : ∀ᶠ z in 𝓝 (φ x), (ψ (j (φ.symm z))) 0 = 0 := by
    filter_upwards [(hd.continuousAt.tendsto.comp hsymm).eventually
      (extChartAt_source_mem_nhds (I := 𝓡∂ n) (j x))] with z hz
    exact (isBoundaryPoint_iff_extChartAt_apply_zero
      (by rwa [← extChartAt_source (I := 𝓡∂ n)])).1 (hbd _)
  have hD (e : E) : (D e) 0 = 0 := by
    have h1 : HasFDerivWithinAt (fun z => (ψ (j (φ.symm z))) 0)
        ((EuclideanSpace.proj (0 : Fin n)).comp D : E →L[ℝ] ℝ) (range I) (φ x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.comp_hasFDerivWithinAt _ hF
    have h2 : HasFDerivWithinAt (fun z => (ψ (j (φ.symm z))) 0) (0 : E →L[ℝ] ℝ) (range I) (φ x) :=
      (hasFDerivWithinAt_const (0 : ℝ) _ _).congr_of_eventuallyEq
        (h0.filter_mono nhdsWithin_le_nhds) h0.self_of_nhds
    exact DFunLike.congr_fun ((I.uniqueDiffOn _ (mem_range_self _)).eq h1 h2) e
  -- the inverse of the parametrisation
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.id ℝ _ -
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).smulRight (EuclideanSpace.single 0 1)
  have hP (v : EuclideanSpace ℝ (Fin n)) : (P v) 0 = 0 := by simp [P]
  have hPv {v : EuclideanSpace ℝ (Fin n)} (hv : v 0 = 0) : P v = v := by simp [P, hv]
  set a := ψ (j x) with ha
  have ha0 : a 0 = 0 := by simpa [hφ, extChartAt_to_inv] using h0.self_of_nhds
  have hPa : Tendsto P (𝓝 a) (𝓝[range (𝓡∂ n)] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun v => ?_⟩
    · simpa [hPv ha0] using P.continuous.tendsto a
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact (hP v).ge
  have hpt : ∀ᶠ v in 𝓝 a, P v ∈ ψ.target :=
    hPa.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ n) (j x))
  have hback : ∀ᶠ v in 𝓝 a, j (invFun j (ψ.symm (P v))) = ψ.symm (P v) := by
    filter_upwards [hpt] with v hv
    refine invFun_eq (hr.ge ?_)
    refine (isBoundaryPoint_iff_extChartAt_apply_zero (x := j x) ?_).2 ?_
    · rw [← extChartAt_source (I := 𝓡∂ n)]
      exact ψ.map_target hv
    · exact (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w 0) (ψ.right_inv hv)).trans (hP v)
  have hk : Tendsto (fun v => invFun j (ψ.symm (P v))) (𝓝 a) (𝓝 x) := by
    refine hj.isInducing.tendsto_nhds_iff.2 (Tendsto.congr' (hback.mono fun v hv => hv.symm) ?_)
    have h1 : Tendsto ψ.symm (𝓝 a) (𝓝 (j x)) := by
      have h := (continuousAt_extChartAt_symm (I := 𝓡∂ n) (j x)).tendsto
      rwa [extChartAt_to_inv] at h
    exact h1.comp (hPa.mono_right nhdsWithin_le_nhds)
  let g : EuclideanSpace ℝ (Fin n) → E := fun v => φ (invFun j (ψ.symm (P v)))
  have hga : g a = φ x := by
    simp only [g, hPv ha0]
    rw [ha, hψ, extChartAt_to_inv, leftInverse_invFun hj.injective]
  obtain ⟨S, hS⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  have hS' (e : E) : S (D e) = e := DFunLike.congr_fun hS e
  have hg : HasFDerivAt g ((LinearMap.toContinuousLinearMap S).comp P) a := by
    refine hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.of_comp_of_leftInverse (t := range I)
      (f := ψ ∘ j ∘ φ.symm) (f' := D) (h := P) ?_ (hga ▸ hF) P.hasFDerivAt.hasFDerivWithinAt ?_ hS'
      (mem_univ a))
    · rw [nhdsWithin_univ, hga]
      refine tendsto_nhdsWithin_iff.2
        ⟨(continuousAt_extChartAt (I := I) x).tendsto.comp hk, Eventually.of_forall fun v => ?_⟩
      exact mem_range_self _
    · rw [nhdsWithin_univ]
      filter_upwards [hpt, hback, hk.eventually (extChartAt_source_mem_nhds (I := I) x)]
        with v h1 h2 h3
      show ψ (j (φ.symm (φ _))) = _
      rw [φ.left_inv h3, h2, ψ.right_inv h1]
  have h := hg.differentiableAt.mem_interior_convex_of_surjective_fderiv univ_mem I.convex_range
    I.isClosed_range I.nonempty_interior (fun v _ => mem_range_self _) fun e => ⟨D e, by
      rw [hg.fderiv]
      exact (congrArg S (hPv (hD e))).trans (hS' e)⟩
  rwa [hga] at h

end Manifold.HalfSpace
