/-
The fibre metric of a Hermitian bundle in the coordinates of a patch.
-/
import Canon.Geometry.Manifold.DifferentialOperator.FormalAdjoint
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm
import Canon.Lemmas.Manifold.EllipticPatch.Volume
import Canon.Lemmas.Manifold.SobolevSection.Pairing

/-!
# The fibre metric in a patch

In a patch and a trivialisation the sections of a Hermitian bundle are read in
`EuclideanSpace 𝕜 (Fin r)` by the basis of the model fibre.  The fibre metric becomes a smooth
family of invertible operators, and the `L²` product of sections supported in the patch is the
integral of `ρ ⟪H u, v⟫` for the readings `u`, `v` and the density `ρ`.

## Main definitions

* `EllipticPatch.innerCoord`: the coordinates of a fibre in a Euclidean space.
* `EllipticPatch.Patch.vread`: a section read in these coordinates.
* `EllipticPatch.Patch.gram`: the operator of the fibre metric.

## Main results

* `EllipticPatch.Patch.contDiffOn_gram`, `EllipticPatch.Patch.isUnit_gram`.
* `EllipticPatch.Patch.sectionInner_eq`: the `L²` product in the patch.
-/

open Bundle MeasureTheory Manifold Filter Module
open scoped Manifold ContDiff InnerProductSpace Topology

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]

variable (𝕜 F) in
/-- The coordinates of a fibre in the Euclidean space over `𝕜`. -/
def innerCoord : F ≃L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) :=
  ((finBasis 𝕜 F).equivFun.trans
    (WithLp.linearEquiv 2 𝕜 (Fin (finrank 𝕜 F) → 𝕜)).symm).toContinuousLinearEquiv

omit [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
/-- A coordinate is a coefficient in the basis. -/
theorem innerCoord_apply (v : F) (j : Fin (finrank 𝕜 F)) :
    innerCoord 𝕜 F v j = (finBasis 𝕜 F).repr v j := rfl

variable (P : Patch n M) (e : Trivialization F (π F V))

variable (𝕜) in
/-- A section read in the patch in Euclidean coordinates, zero outside the image. -/
def Patch.vread (s : ∀ x, V x) : (Fin n → ℝ) → EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) :=
  fun y => innerCoord 𝕜 F (P.read e s y)

variable (𝕜) in
/-- The vectors of the frame of the trivialisation over the patch. -/
def Patch.frame (j : Fin (finrank 𝕜 F)) (y : Fin n → ℝ) : V (P.chart.symm y) :=
  e.symm (P.chart.symm y) (finBasis 𝕜 F j)

variable (𝕜) in
/-- The operator of the fibre metric in the coordinates of the patch. -/
def Patch.gram (y : Fin n → ℝ) :
    EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) →L[𝕜] EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) :=
  ∑ i, ∑ j, ⟪P.frame 𝕜 e j y, P.frame 𝕜 e i y⟫_𝕜 •
    (EuclideanSpace.proj i : EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)) →L[𝕜] 𝕜).smulRight
      (EuclideanSpace.single j (1 : 𝕜))

variable {P e} [MemTrivializationAtlas e] (he : P.chart.source ⊆ e.baseSet)

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [MemTrivializationAtlas e] in
/-- A coordinate of the operator of the fibre metric. -/
theorem Patch.gram_apply (y : Fin n → ℝ) (u : EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)))
    (k : Fin (finrank 𝕜 F)) :
    P.gram 𝕜 e y u k = ∑ i, u i * ⟪P.frame 𝕜 e k y, P.frame 𝕜 e i y⟫_𝕜 := by
  simp [Patch.gram, Pi.single_apply, mul_comm]

include he in
omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
/-- The operator gives the products of the fibres. -/
theorem Patch.inner_gram {y : Fin n → ℝ} (hy : y ∈ P.chart.target)
    (u v : EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))) :
    ⟪P.gram 𝕜 e y u, v⟫_𝕜 = ⟪e.symm (P.chart.symm y) ((innerCoord 𝕜 F).symm u),
      e.symm (P.chart.symm y) ((innerCoord 𝕜 F).symm v)⟫_𝕜 := by
  have hx := he (P.chart.map_target hy)
  have hexp : ∀ w : EuclideanSpace 𝕜 (Fin (finrank 𝕜 F)),
      e.symm (P.chart.symm y) ((innerCoord 𝕜 F).symm w) = ∑ i, w i • P.frame 𝕜 e i y := fun w => by
    have h : (innerCoord 𝕜 F).symm w = ∑ i, w i • finBasis 𝕜 F i :=
      (finBasis 𝕜 F).equivFun_symm_apply _
    rw [h]
    simp only [← e.symmₗ_apply (R := 𝕜) hx, map_sum, map_smul, Patch.frame]
  rw [hexp, hexp, PiLp.inner_apply]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, P.gram_apply,
    RCLike.inner_apply, map_sum, map_mul, inner_conj_symm, Finset.mul_sum]

include he in
omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] in
/-- The operator of the fibre metric is invertible on the image. -/
theorem Patch.isUnit_gram {y : Fin n → ℝ} (hy : y ∈ P.chart.target) :
    IsUnit (P.gram 𝕜 e y) := by
  have hx := he (P.chart.map_target hy)
  have hinj : Function.Injective (P.gram 𝕜 e y) := (injective_iff_map_eq_zero _).2 fun u hu => by
    have h := P.inner_gram he hy u u
    rw [hu, inner_zero_left] at h
    have h0 := inner_self_eq_zero.1 h.symm
    rw [← e.symmₗ_apply (R := 𝕜) hx] at h0
    have h1 := congrArg (fun w => (e ⟨P.chart.symm y, w⟩).2) h0
    simp only [e.symmₗ_apply (R := 𝕜) hx, e.apply_mk_symm hx, (e.linear 𝕜 hx).map_zero] at h1
    simpa using h1
  have hbij : Function.Bijective (P.gram 𝕜 e y) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (P.gram 𝕜 e y).toLinearMap)).1 hinj⟩
  exact ⟨(ContinuousLinearEquiv.unitsEquiv 𝕜 _).symm
    (LinearEquiv.ofBijective (P.gram 𝕜 e y).toLinearMap hbij).toContinuousLinearEquiv, rfl⟩

variable [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V] [T2Space M]

include he in
/-- The operator of the fibre metric is smooth on the image. -/
theorem Patch.contDiffOn_gram : ContDiffOn ℝ ∞ (P.gram 𝕜 e) P.chart.target := by
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  refine ContDiffOn.smul (𝕜' := 𝕜) ?_ contDiffOn_const
  intro y hy
  obtain ⟨ψ, hψ, hc, hs, h1⟩ := exists_patchCutoff P hy
  let S : Fin (finrank 𝕜 F) → contMDiffSections (𝓡 n) 𝕜 F V := fun k =>
    cutSection P e he hψ hc hs (fun _ => finBasis 𝕜 F k) contDiffOn_const
  have hsm : ContDiffOn ℝ ∞ (fun z => ⟪(S j).1 (P.chart.symm z), (S i).1 (P.chart.symm z)⟫_𝕜)
      P.chart.target :=
    contMDiffOn_iff_contDiffOn.1
      ((IsSmoothHermitianBundle.contMDiff_inner (S j) (S i)).comp_contMDiffOn P.contMDiffOn_symm)
  refine (hsm.contDiffAt (P.chart.open_target.mem_nhds hy)).contDiffWithinAt.congr_of_eventuallyEq
    ?_ ?_
  all_goals
    have hval : ∀ z ∈ P.chart.target, ψ z = 1 → ∀ k,
        (S k).1 (P.chart.symm z) = P.frame 𝕜 e k z := fun z hz h k => by
      show P.unread e (fun w => ψ w • finBasis 𝕜 F k) (P.chart.symm z) = _
      rw [P.unread_of_mem _ (P.chart.map_target hz), P.chart.right_inv hz, h, one_smul]
      rfl
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds h1] with z hz h
    rw [hval z hz h, hval z hz h]
  · rw [hval y hy h1.self_of_nhds, hval y hy h1.self_of_nhds]

variable [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

include he in
omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- The `L²` product of two sections, one of which is zero outside the patch, as an integral in
the coordinates of the patch. -/
theorem Patch.sectionInner_eq (s t : contMDiffSections (𝓡 n) 𝕜 F V)
    (h : ∀ x, x ∉ P.chart.source → s.1 x = 0 ∨ t.1 x = 0) :
    sectionInner g s t = ∫ y, P.density g y •
      ⟪P.gram 𝕜 e y (P.vread 𝕜 e s.1 y), P.vread 𝕜 e t.1 y⟫_𝕜 := by
  rw [sectionInner, P.integral_eq g (continuous_inner_section s t).aestronglyMeasurable fun x hx =>
    not_not.1 fun hx' => hx (by rcases h x hx' with h | h <;> simp [h]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := P.chart.target) (μ := volume)
      (f := fun y => P.density g y • ⟪P.gram 𝕜 e y (P.vread 𝕜 e s.1 y), P.vread 𝕜 e t.1 y⟫_𝕜)
      fun y hy => by simp [Patch.vread, Patch.read, Set.indicator_of_notMem hy]]
  refine setIntegral_congr_fun P.chart.open_target.measurableSet fun y hy => ?_
  have hx := P.chart.map_target hy
  simp only [P.inner_gram he hy, Patch.vread, ContinuousLinearEquiv.symm_apply_apply,
    P.read_of_mem _ hy, e.symm_apply_apply_mk (he hx)]

end EllipticPatch
