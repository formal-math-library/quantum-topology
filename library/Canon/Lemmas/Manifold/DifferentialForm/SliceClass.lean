/-
The de Rham class of the slices of a closed form on a product, and of their averages.
-/
import Canon.Lemmas.Manifold.DifferentialForm.SliceIntegral
import Canon.Lemmas.Manifold.NullHomotopy
import Canon.Manifold.DeRhamMap
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The class of the slices of a closed form

Let `σ` be a closed form on `M × N`, where `N` is a connected closed manifold.  All the slices
`σ|_{M × {y}}` are cohomologous, and so the integral of the slices for a measure on `N` is
cohomologous to a multiple of each of them.

## Main results

* `Manifold.exists_contraction_near`: the identity of a manifold is homotopic to a map which is
  constant near a point.
* `Manifold.slice_sub_slice_mem_exactForms`: two slices.
* `Manifold.sliceIntegral_sub_mem_exactForms`: the integral of the slices.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u v

section Contraction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

/-- **A manifold is contracted near a point** by a homotopy that starts with the identity. -/
theorem exists_contraction_near (c : N) : ∃ φ : N × ℝ → N, ContMDiff (J.prod 𝓘(ℝ)) J ∞ φ ∧
    (∀ y, φ (y, 0) = y) ∧ ∀ᶠ y in 𝓝 c, φ (y, 1) = c := by
  classical
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction J c) := inferInstance
  set e := extChartAt J c
  let r (p : N × ℝ) : ℝ := 1 - Real.smoothTransition p.2 * f p.1
  let ψ (p : N × ℝ) : F := e c + r p • (e p.1 - e c)
  have hr (p : N × ℝ) : r p ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _) f.nonneg f.le_one),
      sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _) f.nonneg)⟩
  have hψ0 (p : N × ℝ) (h : f p.1 = 0) : ψ p = e p.1 := by simp [ψ, r, h]
  have hψ (p : N × ℝ) (hp : p.1 ∈ e.source) : ψ p ∈ e.target := by
    by_cases h : f p.1 = 0
    · exact hψ0 p h ▸ e.map_source hp
    · have h1 : p.1 ∈ Function.support f := h
      rw [f.support_eq_inter_preimage] at h1
      have h2 : ψ p ∈ Metric.ball (e c) f.rOut := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr p).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hr p).2).trans_lt (mem_ball_iff_norm.1 h1.2)
      exact f.ball_subset ⟨h2, by simp [J.range_eq_univ]⟩
  have he (y : N) (hy : y ∈ e.source) : e.symm (e y) = y := e.left_inv hy
  have hs : IsOpen e.source := isOpen_extChartAt_source c
  refine ⟨fun p => if p.1 ∈ e.source then e.symm (ψ p) else p.1, fun p => ?_, fun y => ?_, ?_⟩
  · by_cases hp : p.1 ∈ e.source
    · have h1 : ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ ψ p := by
        have h2 : ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (fun p : N × ℝ => e p.1) p :=
          (contMDiffAt_extChartAt' ((extChartAt_source J c) ▸ hp)).comp p contMDiffAt_fst
        have h3 : ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ r p :=
          contMDiffAt_const.sub
            ((Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp p contMDiffAt_snd).mul
              (f.contMDiffAt.comp p contMDiffAt_fst))
        exact contMDiffAt_const.add (h3.smul (h2.sub contMDiffAt_const))
      have h2 : ContMDiffAt 𝓘(ℝ, F) J ∞ e.symm (ψ p) :=
        (contMDiffOn_extChartAt_symm c).contMDiffAt
          ((isOpen_extChartAt_target c).mem_nhds (hψ p hp))
      refine (h2.comp p h1).congr_of_eventuallyEq ?_
      filter_upwards [(hs.preimage continuous_fst).mem_nhds hp] with q hq using if_pos hq
    · refine contMDiffAt_fst.congr_of_eventuallyEq ?_
      have h1 : p.1 ∉ tsupport f := fun h => hp (f.tsupport_subset_extChartAt_source h)
      filter_upwards [((isClosed_tsupport f).isOpen_compl.preimage continuous_fst).mem_nhds h1]
        with q hq
      have h2 : f q.1 = 0 := image_eq_zero_of_notMem_tsupport hq
      by_cases h3 : q.1 ∈ e.source
      · rw [if_pos h3, hψ0 q h2, he _ h3]
      · exact if_neg h3
  · by_cases hy : y ∈ e.source
    · have h1 : ψ (y, 0) = e y := by simp [ψ, r]
      exact (if_pos hy).trans (h1 ▸ he y hy)
    · exact if_neg hy
  · filter_upwards [f.eventuallyEq_one, hs.mem_nhds (mem_extChartAt_source c)] with y h1 h2
    have h3 : ψ (y, 1) = e c := by simp [ψ, r, h1]
    exact (if_pos h2).trans (h3 ▸ he c (mem_extChartAt_source c))

end Contraction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k : ℕ} {σ : (p : M × N) → TangentSpace (I.prod J) p [⋀^Fin k]→L[ℝ] ℝ}

/-- Near a point `c` the slices of a closed form are those of an exact form and the slice at
`c`. -/
theorem exists_mem_exactForms_slice [T2Space N] (hσ : IsSmoothForm (I.prod J) σ)
    (hd : extDeriv (I.prod J) σ = 0) (c : N) :
    ∃ τ ∈ exactForms (I.prod J) (M × N) k, IsSmoothForm (I.prod J) τ ∧ ∀ᶠ y in 𝓝 c,
      pullback I (I.prod J) (fun x : M => (x, y)) τ =
        pullback I (I.prod J) (fun x : M => (x, y)) σ -
          pullback I (I.prod J) (fun x : M => (x, c)) σ := by
  obtain ⟨φ, hφ, h0, h1⟩ := exists_contraction_near (J := J) c
  let h (p : (M × N) × ℝ) : M × N := (p.1.1, φ (p.1.2, p.2))
  have hh : ContMDiff ((I.prod J).prod 𝓘(ℝ)) (I.prod J) ∞ h :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      (hφ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd))
  let g (p : M × N) : M × N := h (p, 1)
  have hg : ContMDiff (I.prod J) (I.prod J) ∞ g := hh.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨_, pullback_sub_mem_exactForms_of_homotopy (f := id) (g := g) (a := 1) (b := 0) hh
    (fun p => Prod.ext rfl (h0 p.2)) (fun _ => rfl) hσ hd, ?_, ?_⟩
  · exact (hσ.pullback contMDiff_id).sub (hσ.pullback hg)
  filter_upwards [h1] with y hy
  have hs : ContMDiff I (I.prod J) ∞ fun x : M => (x, y) := contMDiff_id.prodMk contMDiff_const
  have h2 : (g ∘ fun x : M => (x, y)) = fun x => (x, c) := funext fun x => Prod.ext rfl hy
  rw [pullback_id, ← h2, pullback_comp (hg.mdifferentiable (by simp)) (hs.mdifferentiable (by simp))]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [J.Boundaryless] [IsManifold J ∞ N] in
private theorem contMDiff_slice_left (y : N) : ContMDiff I (I.prod J) ∞ fun x : M => (x, y) :=
  contMDiff_id.prodMk contMDiff_const

/-- **All slices of a closed form are cohomologous.** -/
theorem slice_sub_slice_mem_exactForms [T2Space N] [PreconnectedSpace N]
    (hσ : IsSmoothForm (I.prod J) σ) (hd : extDeriv (I.prod J) σ = 0) (y c : N) :
    pullback I (I.prod J) (fun x : M => (x, y)) σ - pullback I (I.prod J) (fun x : M => (x, c)) σ ∈
      exactForms I M k := by
  let R (y c : N) : Prop := pullback I (I.prod J) (fun x : M => (x, y)) σ -
    pullback I (I.prod J) (fun x : M => (x, c)) σ ∈ exactForms I M k
  have hR : Std.Symm R := ⟨fun a b h => by
    have h1 := Submodule.neg_mem _ h
    rwa [neg_sub] at h1⟩
  refine PreconnectedSpace.induction₂ R (fun c => ?_) ⟨fun a b c h h' => ?_⟩ y c
  swap
  · have h1 := Submodule.add_mem _ h h'
    rwa [sub_add_sub_cancel] at h1
  obtain ⟨τ, hτ, -, h⟩ := exists_mem_exactForms_slice hσ hd c
  filter_upwards [h] with y hy
  refine symm (r := R) ?_
  show _ - _ ∈ _
  rw [← hy]
  exact pullback_mem_exactForms ⟨_, contMDiff_slice_left y⟩ hτ

variable [CompactSpace N] [MeasurableSpace N] [OpensMeasurableSpace N] {μ : Measure N}
  [IsFiniteMeasure μ] {w : N → ℝ}

omit [FiniteDimensional ℝ F] [J.Boundaryless] in
/-- The integral of the slices of an exact form is exact. -/
theorem sliceIntegral_mem_exactForms (hσ : σ ∈ exactForms (I.prod J) (M × N) k)
    (hw : Continuous w) : sliceIntegral I J μ w σ ∈ exactForms I M k := by
  cases k with
  | zero =>
    obtain rfl : σ = 0 := hσ
    refine (Submodule.mem_bot ℝ).2 (funext fun x => ?_)
    ext v
    exact (sliceIntegral_apply isSmoothForm_zero hw x v).trans (by simp [pullback_zero])
  | succ k =>
    obtain ⟨ζ, rfl⟩ := hσ
    exact ⟨⟨_, isSmoothForm_sliceIntegral ζ.2 hw⟩, extDeriv_sliceIntegral ζ.2 ζ.2.extDeriv hw⟩

/-- **The integral of the slices of a closed form** is cohomologous to a multiple of each slice. -/
theorem sliceIntegral_sub_mem_exactForms [T2Space N] [PreconnectedSpace N]
    (hσ : IsSmoothForm (I.prod J) σ) (hd : extDeriv (I.prod J) σ = 0) (hw : Continuous w) (c : N) :
    sliceIntegral I J μ w σ - (∫ y, w y ∂μ) • pullback I (I.prod J) (fun x : M => (x, c)) σ ∈
      exactForms I M k := by
  choose τ hτ hτ' hU using exists_mem_exactForms_slice (I := I) (M := M) hσ hd
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover
    (fun b => interior {y | pullback I (I.prod J) (fun x : M => (x, y)) (τ b) =
      pullback I (I.prod J) (fun x : M => (x, y)) σ -
        pullback I (I.prod J) (fun x : M => (x, b)) σ}) fun b _ => interior_mem_nhds.2 (hU b)
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun b : t => interior {y | pullback I (I.prod J) (fun x : M => (x, y)) (τ b) =
      pullback I (I.prod J) (fun x : M => (x, y)) σ -
        pullback I (I.prod J) (fun x : M => (x, (b : N))) σ}) (fun _ => isOpen_interior)
    (ht.trans (iUnion₂_subset fun b hb => subset_iUnion_of_subset ⟨b, hb⟩ Subset.rfl))
  have hw' (b : t) : Continuous fun y => w y * f b y := hw.mul (f b).continuous
  have hs (u : N → ℝ) (hu : Continuous u) (x : M) (v : Fin k → TangentSpace I x) :
      Integrable (fun y => u y • pullback I (I.prod J) (fun x : M => (x, y)) σ x v) μ :=
    (hu.smul ((ContinuousAlternatingMap.apply ℝ E ℝ (show Fin k → E from v)).continuous.comp
      (continuous_slice hσ x))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf1 (y : N) : ∑ b, f b y = 1 :=
    (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (mem_univ y))
  have h1 (b : t) : sliceIntegral I J μ (fun y => w y * f b y) (τ b) =
      sliceIntegral I J μ (fun y => w y * f b y) σ -
        (∫ y, w y * f b y ∂μ) • pullback I (I.prod J) (fun x : M => (x, (b : N))) σ := by
    funext x
    ext v
    refine (sliceIntegral_apply (hτ' b) (hw' b) x v).trans ?_
    have h := sliceIntegral_apply (μ := μ) hσ (hw' b) x v
    refine Eq.trans ?_ (congrArg (· - (∫ y, w y * f b y ∂μ) •
      pullback I (I.prod J) (fun x : M => (x, (b : N))) σ x v) h).symm
    rw [← integral_smul_const, ← integral_sub (hs _ (hw' b) x v)]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : f b y = 0
      · simp [hy]
      · have h2 := interior_subset (hf b (subset_tsupport _ hy))
        show _ • pullback I (I.prod J) (fun x : M => (x, y)) (τ b) x v = _
        rw [show pullback I (I.prod J) (fun x : M => (x, y)) (τ b) = _ from h2]
        exact smul_sub _ _ _
    · exact ((hw' b).smul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have h2 : sliceIntegral I J μ w σ = ∑ b : t, sliceIntegral I J μ (fun y => w y * f b y) σ := by
    funext x
    ext v
    refine (sliceIntegral_apply hσ hw x v).trans (Eq.trans ?_ (map_sum (AddMonoidHom.mk'
      (fun Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ => Ω x v) fun _ _ => rfl) _ _).symm)
    refine Eq.trans ?_ (Finset.sum_congr rfl fun b _ => (sliceIntegral_apply hσ (hw' b) x v).symm)
    rw [← integral_finsetSum _ fun b _ => hs _ (hw' b) x v]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← Finset.sum_smul, ← Finset.mul_sum, hf1, mul_one]
  have h3 : ∫ y, w y ∂μ = ∑ b : t, ∫ y, w y * f b y ∂μ := by
    rw [← integral_finsetSum _ fun b _ => (hw' b).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
    simp only [← Finset.mul_sum, hf1, mul_one]
  rw [h2, h3, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun b _ => ?_
  have h4 := Submodule.add_mem _ (sliceIntegral_mem_exactForms (μ := μ) (hτ b) (hw' b))
    (Submodule.smul_mem _ (∫ y, w y * f b y ∂μ) (slice_sub_slice_mem_exactForms (I := I) (M := M)
      hσ hd (b : N) c))
  rwa [h1, smul_sub, sub_add_sub_cancel] at h4

end Manifold
