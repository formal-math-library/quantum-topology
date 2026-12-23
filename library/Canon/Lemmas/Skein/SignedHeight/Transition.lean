/-
The change of fibre charts along a fibre.
-/
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Manifold.ModelSpaceOrientation
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The change of fibre charts along a fibre

Let `(e, ψ)` and `(e', ψ')` be two fibre charts of a map `p : M → F` from an oriented
three-manifold to a surface (`Skein.Fibred.IsFibreChart`).  Over a common point of their base
charts both charts parametrise the interior of the fibre by the height, and the change of charts
`ψ'⁻¹ ∘ ψ` sends a point `(v, z)` to `(e' (e⁻¹ v), g (v, z))`.  Since both charts preserve
orientation, the height `g (v, z)` increases with `z` when the change of base charts
`e' ∘ e⁻¹` preserves the orientation of the plane at `v`, and decreases when it reverses it.

## Main results

* `Skein.SignedHeight.det_eq_det_mul_of_shadowL_comp`: the determinant of a linear map of `ℝ³`
  which covers a linear map of the plane.
* `Skein.SignedHeight.exists_hasDerivAt_transition`: the derivative of the height of the second
  chart along a fibre of the first has the sign of the Jacobian determinant of the change of
  base charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SignedHeight

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-- The height of the point of `ℝ³` over the point `v` of the plane at the height `z` is `z`. -/
theorem planeLift_add_heightLift_apply_two (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    (planeLift v + heightLift z) 2 = z := by
  simp [planeLift, heightLift, ContinuousLinearMap.toSpanSingleton_apply]

/-- The shadow of the point of `ℝ³` over the point `v` of the plane at the height `z` is `v`. -/
theorem shadowL_planeLift_add_heightLift (v : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    Reidemeister.shadowL (planeLift v + heightLift z) = v :=
  shadow_planeLift_add_heightLift v z

/-- A point of `ℝ³` is the point over its shadow at its height. -/
theorem planeLift_shadowL_add_heightLift (q : EuclideanSpace ℝ (Fin 3)) :
    planeLift (Reidemeister.shadowL q) + heightLift (q 2) = q :=
  planeLift_add_heightLift q

/-- **The determinant of a linear map over a linear map of the plane.**  If the linear map `A`
of `ℝ³` sends vertical lines to vertical lines, so that it covers a linear map `B` of the plane,
then its determinant is the determinant of `B` times the factor by which `A` stretches the
vertical direction. -/
theorem det_eq_det_mul_of_shadowL_comp
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hAB : ∀ x, Reidemeister.shadowL (A x) = B (Reidemeister.shadowL x)) :
    LinearMap.det (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      LinearMap.det (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) *
        A (heightLift 1) 2 := by
  have key : ∀ (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 2),
      A x (Fin.castSucc i) = B (Reidemeister.shadowL x) i := by
    intro x i
    rw [← hAB x]
    fin_cases i <;> simp
  have hs0 : Reidemeister.shadowL (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hs1 : Reidemeister.shadowL (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hs2 : Reidemeister.shadowL (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    ext i; fin_cases i <;> simp
  have hh : heightLift 1 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_three, Matrix.det_fin_two, hh]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe]
  have a00 := key (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0
  have a10 := key (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1
  have a01 := key (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0
  have a11 := key (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1
  have a02 := key (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0
  have a12 := key (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1
  rw [hs0] at a00 a10
  rw [hs1] at a01 a11
  rw [hs2, map_zero] at a02 a12
  simp only [Fin.castSucc_zero, Fin.castSucc_one, PiLp.zero_apply] at a00 a10 a01 a11 a02 a12
  rw [a00, a10, a01, a11, a02, a12]
  ring

/-- **The change of fibre charts along a fibre.**  Let `q₀` be a point of a fibre chart
`(e, ψ)` whose image lies over the domain of the base chart of a second fibre chart `(e', ψ')`.
Then the change of base charts `e' ∘ e⁻¹` is differentiable at the shadow of `q₀`, the height of
the second chart is differentiable along the vertical line through `q₀`, and the Jacobian
determinant of the change of base charts times the derivative of the height is positive: both
charts preserve orientation. -/
theorem exists_hasDerivAt_transition (h : IsFibreChart o p e ψ) (h' : IsFibreChart o p e' ψ')
    (q₀ : EuclideanSpace ℝ (Fin 3)) (hq₀ : p (ψ q₀) ∈ e'.source) :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      HasFDerivAt (fun v => e' (e.symm v)) L (Reidemeister.shadowL q₀) ∧
      HasDerivAt (fun z : ℝ => fibreInv ψ' (ψ (q₀ + heightLift z)) 2) c 0 ∧
      0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) * c := by
  have hx : I.IsInteriorPoint (ψ q₀) := h.isInteriorPoint q₀
  have hxe : p (ψ q₀) ∈ e.source := h.proj_mem_source q₀
  have hxr' : ψ q₀ ∈ range ψ' := h'.mem_range _ hx hq₀
  obtain ⟨L, hL, -⟩ := h.exists_hasFDerivAt_symm_comp h' hx hxe hq₀
  rw [h.chart_proj] at hL
  -- the change of fibre charts
  set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q => fibreInv ψ' (ψ q)
    with hT
  have hTsm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ T q₀ :=
    (h'.contMDiffAt_fibreInv hxr').comp q₀ h.contMDiff.contMDiffAt
  have hTd : DifferentiableAt ℝ T q₀ :=
    (contMDiffAt_iff_contDiffAt.1 hTsm).differentiableAt (by simp)
  have hev : ∀ᶠ q in 𝓝 q₀, ψ q ∈ range ψ' :=
    h.contMDiff.continuous.continuousAt.preimage_mem_nhds (h'.isOpen_range.mem_nhds hxr')
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ T q₀ with hA
  -- the shadow of the change of charts is the change of base charts
  have hsh : (fun q => Reidemeister.shadowL (T q)) =ᶠ[𝓝 q₀]
      fun q => e' (e.symm (Reidemeister.shadowL q)) := by
    filter_upwards [hev] with q hq
    rw [hT, ← h'.chart_proj_fibreInv hq, h.proj]
    rfl
  have hAB : ∀ x, Reidemeister.shadowL (A x) = L (Reidemeister.shadowL x) := by
    have h1 : HasFDerivAt (fun q => Reidemeister.shadowL (T q)) (Reidemeister.shadowL.comp A) q₀ :=
      Reidemeister.shadowL.hasFDerivAt.comp q₀ hTd.hasFDerivAt
    have h2 : HasFDerivAt (fun q => e' (e.symm (Reidemeister.shadowL q)))
        (L.comp Reidemeister.shadowL) q₀ :=
      hL.comp q₀ Reidemeister.shadowL.hasFDerivAt
    have h3 := (h1.congr_of_eventuallyEq hsh.symm).unique h2
    intro x
    exact congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) => B x) h3
  -- the change of charts preserves the orientation of `ℝ³`
  have hψT : ψ =ᶠ[𝓝 q₀] ψ' ∘ T := by
    filter_upwards [hev] with q hq
    exact (h'.apply_fibreInv hq).symm
  have hpres : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      T q₀ :=
    Manifold.Orientation.PreservesAt.of_comp_left (h'.preserves (T q₀))
      ((h.preserves q₀).congr_of_eventuallyEq hψT)
      (h'.contMDiff.mdifferentiable (by simp) (T q₀)) hTd.mdifferentiableAt
  have hdet : 0 < LinearMap.det
      (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
    rcases (Manifold.exists_linearEquiv_mfderiv_map_eq_iff T q₀ _ _).1 hpres with h1 | h1
    · exact h1.1
    · exact absurd h1.2 (Module.Ray.ne_neg_self _)
  refine ⟨L, A (heightLift 1) 2, hL, ?_, ?_⟩
  · have h1 : HasDerivAt (fun z : ℝ => q₀ + heightLift z) (heightLift 1) 0 := by
      have := (heightLift.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
      simpa using this.const_add q₀
    have h2 : HasFDerivAt T A (q₀ + heightLift 0) := by
      rw [map_zero, add_zero]
      exact hTd.hasFDerivAt
    have h3 : HasDerivAt (T ∘ fun z : ℝ => q₀ + heightLift z) (A (heightLift 1)) 0 :=
      h2.comp_hasDerivAt (0 : ℝ) h1
    exact (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  · rw [← det_eq_det_mul_of_shadowL_comp A L hAB]
    exact hdet

/-- The height of the second chart along the fibre of the first over the point `v` of the plane,
as a function of the height of the first: at every height it is differentiable, and the Jacobian
determinant of the change of base charts at `v` times its derivative is positive. -/
theorem exists_hasDerivAt_transition_line (h : IsFibreChart o p e ψ)
    (h' : IsFibreChart o p e' ψ') {v : EuclideanSpace ℝ (Fin 2)} (hv : e.symm v ∈ e'.source)
    (z : ℝ) :
    ∃ c : ℝ, HasDerivAt (fun z : ℝ => fibreInv ψ' (ψ (planeLift v + heightLift z)) 2) c z ∧
      0 < (fderiv ℝ (fun v => e' (e.symm v)) v).det * c := by
  have hq₀ : p (ψ (planeLift v + heightLift z)) ∈ e'.source := by
    rw [h.proj, shadow_planeLift_add_heightLift]
    exact hv
  obtain ⟨L, c, hL, hc, hpos⟩ := exists_hasDerivAt_transition h h' _ hq₀
  rw [shadowL_planeLift_add_heightLift] at hL
  refine ⟨c, ?_, ?_⟩
  · have h2 : HasDerivAt (fun w : ℝ => fibreInv ψ' (ψ (planeLift v + heightLift z +
        heightLift w)) 2) c (z - z) := by
      rw [sub_self]
      exact hc
    have h3 := h2.comp_sub_const z z
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only
    rw [add_assoc, ← map_add, add_sub_cancel]
  · rw [hL.fderiv]
    exact hpos

end Skein.SignedHeight
