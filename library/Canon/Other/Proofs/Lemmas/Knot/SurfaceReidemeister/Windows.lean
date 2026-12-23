import Canon.Other.Proofs.Knot.Surface.MarkedMoves
import Canon.Other.Proofs.Lemmas.Manifold.Open.Immersion
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Windows in a surface

A window is an open embedding of the plane whose inverse is smooth on its image, and every
interior point of a surface is the centre of windows with arbitrarily small images.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {φ : ℝ × ℝ → F}

namespace IsSurfaceWindow

omit [IsManifold I ∞ F] in
/-- The differential of a window is bijective. -/
lemma bijective_mfderiv (hφ : IsSurfaceWindow I φ) (hE : Module.finrank ℝ E = 2) (z : ℝ × ℝ) :
    Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z) := by
  let L : ℝ × ℝ →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z).toLinearMap
  have hinj : Injective L := (hφ.2.2 z).2
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [hE, Module.finrank_prod, Module.finrank_self]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

omit [IsManifold I ∞ F] in
/-- A window is an open embedding. -/
lemma isOpenEmbedding (hφ : IsSurfaceWindow I φ) (hE : Module.finrank ℝ E = 2) :
    Topology.IsOpenEmbedding φ :=
  .of_continuous_injective_isOpenMap hφ.1.continuous hφ.2.1
    (isOpenMap_of_bijective_mfderiv (hφ.1.of_le (by exact_mod_cast le_top))
      (hφ.bijective_mfderiv hE))

omit [IsManifold I ∞ F] in
/-- The image of a window is open. -/
lemma isOpen_range (hφ : IsSurfaceWindow I φ) (hE : Module.finrank ℝ E = 2) :
    IsOpen (range φ) :=
  (hφ.isOpenEmbedding hE).isOpen_range

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The coordinates of a window undo it. -/
lemma invFun_apply (hφ : IsSurfaceWindow I φ) (z : ℝ × ℝ) : invFun φ (φ z) = z :=
  leftInverse_invFun hφ.2.1 z

omit [TopologicalSpace F] in
/-- A window undoes its coordinates on its image. -/
lemma apply_invFun {x : F} (hx : x ∈ range φ) : φ (invFun φ x) = x :=
  invFun_eq hx

omit [IsManifold I ∞ F] in
/-- The coordinates of a window are smooth at every point of its image. -/
lemma contMDiffAt_invFun (hφ : IsSurfaceWindow I φ) (hE : Module.finrank ℝ E = 2) {x : F}
    (hx : x ∈ range φ) : ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (invFun φ) x := by
  obtain ⟨z, rfl⟩ := hx
  set e := extChartAt I (φ z)
  have hh : ContDiffAt ℝ ∞ (e ∘ φ) z :=
    ((contMDiffAt_extChartAt (x := φ z)).comp z hφ.1.contMDiffAt).contDiffAt
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I φ z = fderiv ℝ (e ∘ φ) z := by
    rw [(hφ.1.mdifferentiable (by simp) z).mfderiv]
    simp [writtenInExtChartAt, e]
    rfl
  let L : (ℝ × ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ φ) z).toLinearMap
      (by have h := hφ.bijective_mfderiv hE z; rw [hd] at h; exact h)).toContinuousLinearEquiv
  have hL : HasFDerivAt (e ∘ φ) (L : ℝ × ℝ →L[ℝ] E) z :=
    (hh.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hh.hasStrictFDerivAt' hL hn
  refine ((hh.to_localInverse hL hn).contMDiffAt.comp (φ z)
    (contMDiffAt_extChartAt (x := φ z))).congr_of_eventuallyEq ?_
  rw [EventuallyEq, ← (hφ.isOpenEmbedding hE).map_nhds_eq z, eventually_map]
  filter_upwards [hs.eventually_left_inverse] with w hw
  rw [hφ.invFun_apply]
  exact hw.symm

omit [IsManifold I ∞ F] in
/-- The coordinates of a window are smooth on its image. -/
lemma contMDiffOn_invFun (hφ : IsSurfaceWindow I φ) (hE : Module.finrank ℝ E = 2) :
    ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ (invFun φ) (range φ) :=
  fun _ hx => (hφ.contMDiffAt_invFun hE hx).contMDiffWithinAt

end IsSurfaceWindow

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- An open embedding of the plane with a smooth inverse on its image, whose points are interior,
is a window. -/
lemma isSurfaceWindow_of_leftInverse (hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ φ) {g : F → ℝ × ℝ}
    (hleft : LeftInverse g φ) (hg : ∀ z, MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) g (φ z))
    (hint : ∀ z, I.IsInteriorPoint (φ z)) : IsSurfaceWindow I φ := by
  refine ⟨hsmooth, hleft.injective, fun z => ⟨hint z, ?_⟩⟩
  have h := mfderiv_comp z (hg z) (hsmooth.mdifferentiable (by simp) z)
  rw [hleft.id, mfderiv_id] at h
  intro u v huv
  exact (DFunLike.congr_fun h u).trans
    ((congrArg (mfderiv I 𝓘(ℝ, ℝ × ℝ) g (φ z)) huv).trans (DFunLike.congr_fun h v).symm)

/-- Every interior point of a surface is the centre of a window with image in a given
neighbourhood. -/
theorem exists_isSurfaceWindow (hE : Module.finrank ℝ E = 2) {x : F} (hx : I.IsInteriorPoint x)
    {U : Set F} (hU : U ∈ 𝓝 x) :
    ∃ φ : ℝ × ℝ → F, IsSurfaceWindow I φ ∧ φ 0 = x ∧ range φ ⊆ U := by
  let M : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, finrank_euclideanSpace_fin])
  let N : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self])
  set e := extChartAt I x
  have hV : interior e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) := by
    have ht : interior e.target ∈ 𝓝 (e x) :=
      isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hx)
    have hs : ContinuousAt e.symm (e x) :=
      (continuousOn_extChartAt_symm x).continuousAt (mem_of_superset ht interior_subset)
    exact inter_mem ht (hs.preimage_mem_nhds (by rwa [extChartAt_to_inv x]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (M.continuous.continuousAt.preimage_mem_nhds (by rwa [M.apply_symm_apply] :
      interior e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (M (M.symm (e x)))))
  let β := OpenPartialHomeomorph.univBall (M.symm (e x)) r
  have hβs : β.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hβt : β.target = Metric.ball (M.symm (e x)) r :=
    OpenPartialHomeomorph.univBall_target _ hr
  have hmem : ∀ z, M (β (N z)) ∈ interior e.target ∩ e.symm ⁻¹' U := fun z =>
    hball (hβt ▸ β.map_source (hβs ▸ mem_univ _))
  refine ⟨fun z => e.symm (M (β (N z))), isSurfaceWindow_of_leftInverse ?_
    (g := fun y => N.symm (β.symm (M.symm (e y)))) (fun z => ?_) (fun z => ?_) (fun z => ?_),
    ?_, range_subset_iff.2 fun z => (hmem z).2⟩
  · have hc : ContDiff ℝ ∞ fun z => M (β (N z)) :=
      M.contDiff.comp (OpenPartialHomeomorph.contDiff_univBall.comp N.contDiff)
    intro z
    exact ((contMDiffOn_extChartAt_symm x).contMDiffAt
      (mem_interior_iff_mem_nhds.1 (hmem z).1)).comp z hc.contMDiff.contMDiffAt
  · show N.symm (β.symm (M.symm (e (e.symm (M (β (N z))))))) = z
    rw [e.right_inv (interior_subset (hmem z).1), M.symm_apply_apply,
      β.left_inv (hβs ▸ mem_univ _), N.symm_apply_apply]
  · set y := e.symm (M (β (N z)))
    have hy : y ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact e.map_target (interior_subset (hmem z).1)
    have hey : M.symm (e y) ∈ Metric.ball (M.symm (e x)) r := by
      rw [e.right_inv (interior_subset (hmem z).1), M.symm_apply_apply, ← hβt]
      exact β.map_source (hβs ▸ mem_univ _)
    have hβd : ContDiffAt ℝ ∞ (fun v => N.symm (β.symm (M.symm v))) (e y) :=
      N.symm.contDiff.contDiffAt.comp _
        ((OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
          (Metric.isOpen_ball.mem_nhds hey)).comp _ M.symm.contDiff.contDiffAt)
    exact (hβd.contMDiffAt.comp y (contMDiffAt_extChartAt' hy)).mdifferentiableAt (by simp)
  · have hsrc : e.symm (M (β (N z))) ∈ (chartAt H x).source := by
      rw [← extChartAt_source I]
      exact e.map_target (interior_subset (hmem z).1)
    rw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H x) hsrc]
    show e (e.symm _) ∈ interior e.target
    rw [e.right_inv (interior_subset (hmem z).1)]
    exact (hmem z).1
  · show e.symm (M (β (N 0))) = x
    rw [map_zero, OpenPartialHomeomorph.univBall_apply_zero, M.apply_symm_apply,
      extChartAt_to_inv x]

end Canon
