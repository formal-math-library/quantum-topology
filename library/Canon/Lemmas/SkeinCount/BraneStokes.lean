/-
Stokes' theorem for the chain of a brane.
-/
import Canon.Geometry.SkeinCount.Brane
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.Integral.BoundaryStokes
import Canon.Lemmas.Manifold.Integral.SumBoundary

/-!
# The boundary of the chain of a brane

The four-chain of a brane has boundary `2L`.

## Main results

* `SkeinsOnBranes.BraneFamily.integral_boundary`: an integral over the boundary of the chain is one
  over two copies of the Lagrangian.
* `SkeinsOnBranes.BraneFamily.integral_extDeriv_chain`: Stokes' theorem, `∫_C dη = 2 ∫_L η`.
-/

open Set
open scoped Manifold ContDiff

namespace SkeinsOnBranes.BraneFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {σ : P → SymplecticForm 𝓘(ℝ, E) X}

/-- Both copies of `L` in the boundary of the chain have the orientation of `L`. -/
theorem boundaryOrientation_eq (B : BraneFamily σ IM M) (m : M ⊕ M) :
    B.boundaryOrientation.toFun m = (B.orientation.sum B.orientation).toFun m := by
  have h := (Manifold.Orientation.preserves_sum_iff B.orientation B.orientation
    B.boundaryOrientation id).2 ⟨B.preserves_inl, B.preserves_inr⟩
  obtain ⟨A, hA, e⟩ := h m
  obtain rfl : A = LinearEquiv.refl ℝ F := LinearEquiv.ext fun v => (hA v).trans
    (DFunLike.congr_fun (mfderiv_id (I := IM) (x := m)) v)
  exact e.symm.trans (Manifold.Orientation.reindex_finCongr_map_refl (E := F) _ _)

/-- An integral over the boundary of the chain is one over two copies of `L`. -/
theorem integral_boundary [T2Space M] [CompactSpace M] [MeasurableSpace F] [BorelSpace F]
    (B : BraneFamily σ IM M) {k : ℕ} {α : (m : M ⊕ M) → TangentSpace IM m [⋀^Fin k]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts IM α) : Manifold.integral IM B.boundaryOrientation α =
      Manifold.integral IM B.orientation (Manifold.pullback IM IM Sum.inl α) +
        Manifold.integral IM B.orientation (Manifold.pullback IM IM Sum.inr α) := by
  rw [← Manifold.integral_sum_pullback B.orientation B.orientation hα]
  unfold Manifold.integral
  simp only [boundaryOrientation_eq]

/-- **The boundary of the chain is `2L`.**  For compact `L` and `C` the integral of `dη` over the
chain is twice that of `η` over `L`. -/
theorem integral_extDeriv_chain [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (B : BraneFamily σ (𝓡 3) M) [CompactSpace B.Chain] (s : P)
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm 𝓘(ℝ, E) η) :
    Manifold.integral (𝓡∂ 4) B.chainOrientation (fun w => (B.chainWeight w : ℝ) •
        Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (Manifold.extDeriv 𝓘(ℝ, E) η) w) =
      2 * Manifold.integral (𝓡 3) B.orientation
        (Manifold.pullback (𝓡 3) 𝓘(ℝ, E) (B.map s) η) := by
  have hc : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E) ∞ (B.chainMap s) :=
    B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)
  have hw (w : B.Chain) : ∀ᶠ w' in nhds w, B.chainWeight w' = B.chainWeight w :=
    B.chainWeight.isLocallyConstant.eventually_eq w
  have hz : Manifold.IsSmoothForm (𝓡∂ 4) fun w => (B.chainWeight w : ℝ) •
      Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) η w :=
    Manifold.IsSmoothForm.bilinear_comp (ContinuousLinearMap.lsmul ℝ ℝ) (fun w =>
      contMDiffAt_const.congr_of_eventuallyEq ((hw w).mono fun w' h => congrArg _ h))
      (hη.pullback hc)
  let _ : ChartedSpace (EuclideanHalfSpace (3 + 1)) B.Chain := B.chainCharts
  have _ : IsManifold (𝓡∂ (3 + 1)) ∞ B.Chain := B.chainManifold
  have h := Manifold.Orientation.IsBoundary.integral_extDeriv_eq (k := 3) B.isBoundary
    B.contMDiff_boundaryParam hz
  have hd (w : B.Chain) : Manifold.extDeriv (𝓡∂ 4) (fun w => (B.chainWeight w : ℝ) •
      Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) η w) w = (B.chainWeight w : ℝ) •
        Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (Manifold.extDeriv 𝓘(ℝ, E) η) w := by
    rw [← Manifold.extDeriv_pullback hη hc]
    refine (Manifold.extDeriv_congr_of_eventuallyEq ((hw w).mono fun w' h => congrArg
      (fun n : ℤ => (n : ℝ) • Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) η w') h)).trans ?_
    exact congrFun (Manifold.extDeriv_smul _ _) w
  have hb (f : M → M ⊕ M) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfm : ∀ m, Sum.elim id id (f m) = m) :
      Manifold.pullback (𝓡 3) (𝓡 3) f (Manifold.pullback (𝓡 3) (𝓡∂ 4) B.boundaryParam fun w =>
        (B.chainWeight w : ℝ) • Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) η w) =
      Manifold.pullback (𝓡 3) 𝓘(ℝ, E) (B.map s) η := by
    have hbd := B.contMDiff_boundaryParam.mdifferentiable (by simp)
    have he : B.map s = B.chainMap s ∘ B.boundaryParam ∘ f := funext fun m =>
      ((B.chainMap_boundaryParam s (f m)).trans (congrArg (B.map s) (hfm m))).symm
    funext m
    rw [he, Manifold.pullback_pullback_apply (hf.mdifferentiable (by simp) m) (hbd (f m)),
      ← Manifold.pullback_pullback_apply ((hbd (f m)).comp m (hf.mdifferentiable (by simp) m))
        (hc.mdifferentiable (by simp) _)]
    ext v
    rw [Manifold.pullback_apply, Manifold.pullback_apply]
    exact (congrArg (fun n : ℤ => (n : ℝ) * _) (B.chainWeight_boundaryParam (f m))).trans
      (by rw [Int.cast_one, one_mul]; rfl)
  have hs := (hz.pullback B.contMDiff_boundaryParam).continuousInCharts
  refine (congrArg (Manifold.integral (𝓡∂ 4) B.chainOrientation) (funext hd).symm).trans
    (h.trans ((B.integral_boundary hs).trans ?_))
  rw [hb _ ContMDiff.inl fun _ => rfl, hb _ ContMDiff.inr fun _ => rfl, two_mul]

end SkeinsOnBranes.BraneFamily
