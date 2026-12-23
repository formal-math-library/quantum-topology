import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Injective immersions of manifolds with boundary in equal dimension

A smooth injective map of an open subset of a manifold with boundary into another of the same
dimension, with bijective differentials and taking boundary points to boundary points, is a
diffeomorphism onto an open set. A map of class `C¹` with injective differential at a point is
injective near it, at boundary points and corners too.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A continuously differentiable map with injective differential at a point is injective near the
point, also if the point is on the boundary or at a corner. -/
theorem exists_injOn_nhds_of_injective_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {f : M → N} {x : M}
    (hf : ContMDiffAt I J 1 f x) (hinj : Injective (mfderiv I J f x)) :
    ∃ U ∈ 𝓝 x, InjOn f U := by
  set e := extChartAt I x with he
  set e' := extChartAt J (f x) with he'
  set h := e' ∘ f ∘ e.symm with hh_def
  have hh : ContDiffWithinAt ℝ 1 h (range I) (e x) := (contMDiffAt_iff.1 hf).2
  have hd : mfderiv I J f x = fderivWithin ℝ h (range I) (e x) := by
    rw [(hf.mdifferentiableAt one_ne_zero).mfderiv]; rfl
  obtain ⟨u, hu, hu'⟩ := hh.contDiffOn le_rfl (by simp)
  have hxI : e x ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  rw [insert_eq_of_mem hxI] at hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhdsWithin_iff.1 hu
  set s := Metric.ball (e x) ε ∩ range I
  have hs : Convex ℝ s := (convex_ball _ _).inter I.convex_range
  have hsu : UniqueDiffOn ℝ s := by
    rw [show s = range I ∩ Metric.ball (e x) ε from inter_comm _ _]
    exact I.uniqueDiffOn.inter Metric.isOpen_ball
  have hxs : e x ∈ s := ⟨Metric.mem_ball_self hε, hxI⟩
  have hhs : ContDiffOn ℝ 1 h s := hu'.2.mono hεu
  have hAi : Injective (fderivWithin ℝ h s (e x)) := by
    rw [show s = range I ∩ Metric.ball (e x) ε from inter_comm _ _,
      fderivWithin_inter (Metric.ball_mem_nhds _ hε), ← hd]
    exact hinj
  set A := fderivWithin ℝ h s (e x)
  obtain ⟨K, hK, hAK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hAi)
  set C : ℝ := ((K : ℝ)⁻¹) / 2
  have hK0 : (0 : ℝ) < K := NNReal.coe_pos.2 hK
  have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1
    (hhs.continuousOn_fderivWithin hsu le_rfl (e x) hxs) C hC
  set t := Metric.ball (e x) δ ∩ s
  have ht : t ∈ 𝓝[range I] (e x) := inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hδ))
    (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hε)) self_mem_nhdsWithin)
  have hti : InjOn h t := by
    intro y hy z hz hyz
    have key := ((convex_ball (e x) δ).inter hs).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := h) (f' := fderivWithin ℝ h s) (φ := A) (C := C)
      (fun w hw => ((hhs.differentiableOn one_ne_zero w hw.2).hasFDerivWithinAt).mono
        inter_subset_right)
      (fun w hw => by
        have := hclose hw.2 (Metric.mem_ball.1 hw.1)
        rw [dist_eq_norm] at this
        exact this.le) hy hz
    rw [hyz, sub_self, zero_sub, norm_neg] at key
    have hlow := hAK.le_mul_dist (z - y) 0
    simp only [map_zero, dist_zero_right, ContinuousLinearMap.coe_coe] at hlow
    have : ‖z - y‖ ≤ 2⁻¹ * ‖z - y‖ := by
      calc ‖z - y‖ ≤ K * ‖A (z - y)‖ := hlow
        _ ≤ K * (C * ‖z - y‖) := by gcongr
        _ = 2⁻¹ * ‖z - y‖ := by simp only [C]; field_simp
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (z - y)]))).symm
  refine ⟨e ⁻¹' t ∩ (e.source ∩ f ⁻¹' e'.source), inter_mem ?_ (inter_mem
    (extChartAt_source_mem_nhds x) (hf.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds _))), fun a ha b hb hab => e.injOn ha.2.1 hb.2.1
        (hti ha.1 hb.1 ?_)⟩
  · rw [← nhdsWithin_univ x]
    exact ((continuousAt_extChartAt x).continuousWithinAt.tendsto_nhdsWithin
      (t := range I) fun y _ => mem_range_self (f := I) (chartAt H x y)).eventually ht
  · simp only [h, comp_apply, e.left_inv ha.2.1, e.left_inv hb.2.1, hab]

variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [T2Space M] [SecondCountableTopology M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N] [T2Space N] [SecondCountableTopology N]

omit [IsManifold (𝓡∂ n) ∞ M] [IsManifold (𝓡∂ n) ∞ N] in
/-- An injective continuous map of an open set which takes boundary points to boundary points has
an open image. -/
theorem isOpen_image_of_boundary {f : M → N} {U : Set M} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U)
    (hb : ∀ x ∈ U, (𝓡∂ n).IsBoundaryPoint x → (𝓡∂ n).IsBoundaryPoint (f x)) :
    IsOpen (f '' U) := by
  have hX : IsTopologicalManifoldWithBoundary n U :=
    (isTopologicalManifoldWithBoundary_of_chartedSpace (M := M)).of_isOpenEmbedding
      hU.isOpenEmbedding_subtypeVal
  have h := isOpenMap_of_injective_boundary hX
    (isTopologicalManifoldWithBoundary_of_chartedSpace (M := N))
    (continuousOn_iff_continuous_domRestrict.1 hf) hinj.injective fun x hx => by
      rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal,
        manifoldBoundary_eq_boundary] at hx
      rw [manifoldBoundary_eq_boundary]
      exact hb x x.2 hx
  rw [image_eq_range]
  exact h.isOpen_range

/-- A smooth injective map of an open set with bijective differentials which takes boundary points
to boundary points is a diffeomorphism onto an open set. -/
theorem exists_partialDiffeomorph_of_injOn [Nonempty M] {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡∂ n) (𝓡∂ n) ∞ f U) (hinj : InjOn f U)
    (hbij : ∀ x ∈ U, Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hb : ∀ x ∈ U, (𝓡∂ n).IsBoundaryPoint x → (𝓡∂ n).IsBoundaryPoint (f x)) :
    ∃ Φ : PartialDiffeomorph (𝓡∂ n) (𝓡∂ n) M N ∞,
      Φ.source = U ∧ Φ.target = f '' U ∧ ⇑Φ = f := by
  have hopen : IsOpen (f '' U) := isOpen_image_of_boundary hU hf.continuousOn hinj hb
  have hcont : ContinuousOn (invFunOn f U) (f '' U) := by
    rw [continuousOn_open_iff hopen]
    intro V hV
    rw [show f '' U ∩ invFunOn f U ⁻¹' V = f '' (U ∩ V) from ?_]
    · exact isOpen_image_of_boundary (hU.inter hV) (hf.continuousOn.mono inter_subset_left)
        (hinj.mono inter_subset_left) fun x hx => hb x hx.1
    · ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxV⟩, rfl⟩
        exact ⟨mem_image_of_mem f hx, by rwa [mem_preimage, hinj.leftInvOn_invFunOn hx]⟩
  exact ⟨{
    toFun := f
    invFun := invFunOn f U
    source := U
    target := f '' U
    map_source' := fun x hx => mem_image_of_mem f hx
    map_target' := fun y hy => invFunOn_mem hy
    left_inv' := fun x hx => hinj.leftInvOn_invFunOn hx
    right_inv' := fun y hy => invFunOn_eq hy
    open_source := hU
    open_target := hopen
    contMDiffOn_toFun := hf
    contMDiffOn_invFun := contMDiffOn_of_rightInvOn hU hopen hf hcont
      (fun y hy => invFunOn_mem hy) (fun y hy => invFunOn_eq hy)
      fun y hy => hbij _ (invFunOn_mem hy) }, rfl, rfl, rfl⟩

end Canon
