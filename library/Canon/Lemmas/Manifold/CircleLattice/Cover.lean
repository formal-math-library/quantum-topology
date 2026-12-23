/-
Covers of closed manifolds on which closed one-forms have primitives.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ChartBallPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Covers with primitives

A compact manifold has finitely many connected open sets `U i` inside open sets `V i` such that
closed one-forms have primitives on every `V i` and a set `U j` that meets `U i` lies in `V i`.
So the primitives on two such sets differ on `U j` by one constant.

## Main results

* `CircleLattice.exists_primitiveCover`: the cover.
* `CircleLattice.exists_eq_const_of_mvfderiv_eq`: two primitives on a connected open set differ by
  a constant.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff Uniformity SetRel

namespace CircleLattice

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- On a chart ball a closed one-form is the differential of a smooth function. -/
theorem exists_primitive_chartBall {x₀ : M} {c : E} {ρ : ℝ}
    (hρ : ball c ρ ⊆ (extChartAt I x₀).target)
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : Manifold.IsSmoothForm I θ)
    (hd : Manifold.extDeriv I θ = 0) :
    ∃ f : M → ℝ, (∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ,
        ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) ∧
      ∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ,
        ∀ v, mvfderiv I f x v = θ x ![v] := by
  obtain ⟨σ, hσ, hσd⟩ := Gauge.exists_real_primitive_on_chartBall hρ (σ := θ)
    (fun x _ => hθ.contDiffWithinAt x) (fun x _ => congrFun hd x)
  let f : M → ℝ := fun x => σ x ![]
  have hσf : σ = fun x =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x) := by
    funext x
    ext v
    exact congrArg (σ x) (funext fun i => i.elim0)
  have hf : ∀ x ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' ball c ρ,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x := fun x hx => by
    have h := hσ x hx
    rw [hσf, Manifold.formInChart_constOfIsEmpty] at h
    rw [contMDiffAt_iff]
    refine ⟨?_, ?_⟩
    · have h1 := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.contDiff
        (n := ∞)).comp_contDiffWithinAt h
      have h2 : ContinuousWithinAt (fun z => f ((extChartAt I x).symm z)) (range I)
          (extChartAt I x x) := by
        simpa [Function.comp_def] using h1.continuousWithinAt
      have h3 := (h2.continuousAt (mem_of_superset
        ((Manifold.isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x))
        (extChartAt_target_subset_range x))).comp (continuousAt_extChartAt (I := I) x)
      refine h3.congr ?_
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      simp only [Function.comp_apply, (extChartAt I x).left_inv hy]
    · have h1 := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.contDiff
        (n := ∞)).comp_contDiffWithinAt h
      simpa [Function.comp_def, chartAt_self_eq] using h1
  refine ⟨f, hf, fun x hx v => ?_⟩
  rw [← hσd x hx, hσf]
  exact (Manifold.extDeriv_constOfIsEmpty_apply f x ((hf x hx).mdifferentiableAt (by simp)) v).symm

omit [FiniteDimensional ℝ E] in
/-- Two smooth functions with the same differential on a preconnected open set differ there by a
constant. -/
theorem exists_eq_const_of_mvfderiv_eq {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    {f g : M → ℝ} (hf : ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hg : ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (h : ∀ x ∈ U, mvfderiv I f x = mvfderiv I g x) :
    ∃ c, ∀ x ∈ U, f x - g x = c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp⟩
  refine ⟨f x₀ - g x₀, fun x hx => ?_⟩
  have : PreconnectedSpace U := Subtype.preconnectedSpace hc
  have key : IsLocallyConstant fun x : U => f x - g x := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun y => ?_
    set φ := extChartAt I (y : M) with hφ
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
      (show φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ y) from Filter.inter_mem
        ((Manifold.isOpen_extChartAt_target_of_boundaryless _).mem_nhds (mem_extChartAt_target _))
        ((continuousAt_extChartAt_symm _).preimage_mem_nhds
          (by rw [extChartAt_to_inv]; exact hU.mem_nhds y.2)))
    have hk : ∀ z ∈ ball (φ y) ρ,
        HasFDerivAt (fun z => f (φ.symm z) - g (φ.symm z)) (0 : E →L[ℝ] ℝ) z := fun z hz => by
      have hs : MDifferentiableAt 𝓘(ℝ, E) I φ.symm z :=
        (((contMDiffOn_extChartAt_symm (n := ∞) (y : M)).contMDiffAt
          ((Manifold.isOpen_extChartAt_target_of_boundaryless _).mem_nhds (hball hz).1))).mdifferentiableAt (by simp)
      have h1 := (((hf _ (hball hz).2).hasMFDerivAt.sub (hg _ (hball hz).2).hasMFDerivAt).comp z
        hs.hasMFDerivAt)
      refine hasMFDerivAt_iff_hasFDerivAt.1 (h1.congr_mfderiv ?_)
      ext w
      exact sub_eq_zero.2 (congrArg (fun L : TangentSpace I (φ.symm z) →L[ℝ] ℝ =>
        L (mfderiv 𝓘(ℝ, E) I φ.symm z w)) (h _ (hball hz).2))
    have hy : φ.source ∩ φ ⁻¹' ball (φ y) ρ ∈ 𝓝 (y : M) :=
      (isOpen_extChartAt_preimage' _ isOpen_ball).mem_nhds
        ⟨mem_extChartAt_source _, mem_ball_self hρ⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hy] with x hx
    have hc := (convex_ball (φ y) ρ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun z => f (φ.symm z) - g (φ.symm z))
      (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_ball hz, (hk z hz).fderiv]) hx.2 (mem_ball_self hρ)
    rwa [hφ, (extChartAt I (y : M)).left_inv hx.1, extChartAt_to_inv] at hc
  exact key.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₀, hx₀⟩

omit [FiniteDimensional ℝ E] in
include I in
/-- A manifold without boundary is locally connected. -/
theorem locallyConnectedSpace_of_boundaryless : LocallyConnectedSpace M := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.2 fun x U hU => ?_
  set φ := extChartAt I x
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (show φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) from Filter.inter_mem
      ((Manifold.isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x))
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv])))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) ρ, fun y hy => ?_,
    isOpen_extChartAt_preimage' x isOpen_ball, ⟨mem_extChartAt_source x, mem_ball_self hρ⟩, ?_⟩
  · simpa [φ.left_inv hy.1] using (hball hy.2).2
  · rw [← φ.symm_image_eq_source_inter_preimage fun z hz => (hball hz).1]
    exact ((convex_ball (φ x) ρ).isConnected ⟨φ x, mem_ball_self hρ⟩).image φ.symm
      ((continuousOn_extChartAt_symm x).mono fun z hz => (hball hz).1)

/-- Connected open sets `U i` inside open sets `V i` on which closed one-forms have primitives,
covering the manifold, a set `U j` that meets `U i` lying in `V i`. -/
theorem exists_primitiveCover [T2Space M] [CompactSpace M] :
    ∃ (n : ℕ) (U V : Fin n → Set M), (∀ i, IsOpen (U i)) ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, IsPreconnected (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, U i ⊆ V i) ∧
      (∀ i j, (U i ∩ U j).Nonempty → U j ⊆ V i) ∧
      ∀ i (θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ), Manifold.IsSmoothForm I θ →
        Manifold.extDeriv I θ = 0 →
          ∃ f : M → ℝ, (∀ x ∈ V i, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) ∧
            ∀ x ∈ V i, ∀ v, mvfderiv I f x v = θ x ![v] := by
  classical
  have hball : ∀ x : M, ∃ r > 0, ball (extChartAt I x x) r ⊆ (extChartAt I x).target := fun x =>
    Metric.isOpen_iff.1 (Manifold.isOpen_extChartAt_target_of_boundaryless x) _ (mem_extChartAt_target x)
  choose r hr hsub using hball
  let B : M → Set M := fun x =>
    (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball (extChartAt I x x) (r x)
  have hBo : ∀ x, IsOpen (B x) := fun x =>
    isOpen_extChartAt_preimage' x isOpen_ball
  have : LocallyConnectedSpace M := locallyConnectedSpace_of_boundaryless (I := I)
  let _ : UniformSpace M := uniformSpaceOfCompactR1
  obtain ⟨W, hW, hWB⟩ := lebesgue_number_lemma (U := B) isCompact_univ hBo fun x _ =>
    mem_iUnion.2 ⟨x, mem_extChartAt_source x, mem_ball_self (hr x)⟩
  choose b hb using fun x : M => hWB x (mem_univ x)
  obtain ⟨W₁, hW₁, hsymm₁, hW₁W⟩ := comp_symm_mem_uniformity_sets hW
  obtain ⟨W₂, hW₂, hsymm₂, hW₂W⟩ := comp_symm_mem_uniformity_sets hW₁
  let U : M → Set M := fun x => connectedComponentIn (interior (UniformSpace.ball x W₂)) x
  have hxI : ∀ x, x ∈ interior (UniformSpace.ball x W₂) := fun x =>
    mem_interior_iff_mem_nhds.2 (UniformSpace.ball_mem_nhds x hW₂)
  have hUo : ∀ x, IsOpen (U x) := fun x => isOpen_interior.connectedComponentIn
  have hUW : ∀ x, U x ⊆ UniformSpace.ball x W₂ := fun x =>
    (connectedComponentIn_subset _ _).trans interior_subset
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ =>
    mem_iUnion.2 ⟨x, mem_connectedComponentIn (hxI x)⟩
  have hnear : ∀ a c y z, y ∈ U a → y ∈ U c → z ∈ U c → z ∈ B (b a) := fun a c y z ha hc hz => by
    refine hb a (hW₁W (SetRel.prodMk_mem_comp (b := y) ?_ ?_))
    · exact (subset_comp_self_of_mem_uniformity hW₂).trans hW₂W (hUW a ha)
    · exact hW₂W (SetRel.prodMk_mem_comp (SetRel.symm W₂ (hUW c hc)) (hUW c hz))
  refine ⟨t.card, fun i => U (t.equivFin.symm i), fun i => B (b (t.equivFin.symm i)),
    fun i => hUo _, fun i => hBo _, fun i => isPreconnected_connectedComponentIn, fun x => ?_,
    fun i x hx => ?_, ?_, fun i θ hθ hd => exists_primitive_chartBall (hsub _) hθ hd⟩
  · obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact ⟨t.equivFin ⟨a, hat⟩, by simpa using hxa⟩
  · exact hnear _ _ x x hx hx hx
  · rintro i j ⟨y, hyi, hyj⟩ z hz
    exact hnear _ _ y z hyi hyj hz

end CircleLattice
