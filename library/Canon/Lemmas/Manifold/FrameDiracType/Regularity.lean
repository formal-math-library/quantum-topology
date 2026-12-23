/-
Weak solutions of frame systems of Dirac type are of class `L²_1` on compact sets.
-/
import Mathlib.Algebra.Order.Chebyshev
import Canon.Lemmas.Analysis.DiracSystem.Friedrichs
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Manifold.FrameDiracType.FromChart
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Regularity for systems of Dirac type in a frame

Let `σ i` be skew operators on an inner product space `F` with `σ i σ j + σ j σ i = -2 δ i j`.
On a manifold with frame `e` the system `φ ↦ ∑ i, σ i (e i φ)` is of Dirac type in every
chart.  So if square integrable `h` and `k` satisfy `∫ ⟪h, ∑ i, σ i (e i φ)⟫ = ∫ ⟪k, φ⟫` for all
compactly supported smooth `φ`, then the lemma of Friedrichs gives `h` square integrable weak
derivatives in the charts, hence along the frame after a cut-off with compact support.

## Main results

* `Manifold.FrameDiracType.exists_isWeakFrameDeriv_cutoff`: the local step.
* `Manifold.FrameDiracType.exists_isWeakFrameDeriv_smul_of_weakSolution`: regularity on compact
  sets.
* `Manifold.FrameDiracType.exists_isWeakFrameDeriv_of_weakSolution`: the case of a closed
  manifold.
-/

open Set Module MeasureTheory Filter Topology Function Metric
open Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace Manifold.FrameDiracType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] [DecidableEq ι] in
/-- The pairing of skew operators contracted with coefficients against a composite. -/
theorem inner_sum_smul_skew {σ : ι → F →L[ℝ] F} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (c : ι → ℝ) (p q : F) : ⟪(∑ i, c i • σ i) p, q⟫ = -⟪p, (∑ i, c i • σ i) q⟫ := by
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, hskew, ← Finset.sum_neg_distrib, mul_neg]

omit [FiniteDimensional ℝ F] in
/-- The Clifford relation for contracted operators. -/
theorem sum_smul_comp_add_comp {σ : ι → F →L[ℝ] F}
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (c d : ι → ℝ) :
    (∑ i, c i • σ i) ∘L (∑ i, d i • σ i) + (∑ i, d i • σ i) ∘L (∑ i, c i • σ i) =
      (-2 * ∑ i, c i * d i) • ContinuousLinearMap.id ℝ F := by
  ext p
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    _root_.smul_apply, map_sum, map_smul, Finset.smul_sum, smul_smul, ContinuousLinearMap.id_apply]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [mul_comm (d i) (c i), ← smul_add, hcl, if_pos rfl, smul_smul]
    congr 1
    ring
  · intro j _ hji
    rw [mul_comm (c j) (d i), ← smul_add, hcl, if_neg hji, zero_smul, smul_zero]
  · simp

/-- **Local regularity.**  The cut off components of a weak solution of a system of Dirac type in
a frame have square integrable weak derivatives along the frame. -/
theorem exists_isWeakFrameDeriv_cutoff [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ (chartAt H x₀).source) {σ : ι → F →L[ℝ] F}
    (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {h k : M → F} (hh : MemLp h 2 (frameVolume e)) (hk : MemLp k 2 (frameVolume e))
    (hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪h x, ∑ i, σ i (frameDeriv e i φ x)⟫ ∂frameVolume e =
        ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) (i : ι) (q : F) :
    ∃ G : M → ℝ, MemLp G 2 (frameVolume e) ∧
      IsWeakFrameDeriv he i (fun x => χ x * ⟪q, h x⟫) G := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  set b := finBasis ℝ E with hb
  set μ := b.addHaar
  set T := (extChartAt I x₀).target
  have hTo : IsOpen T := isOpen_extChartAt_target_of_boundaryless x₀
  have hTm : MeasurableSet T := hTo.measurableSet
  set S := tsupport χ
  have hS : IsCompact S := hχc.isCompact
  have hsub' : S ⊆ (extChartAt I x₀).source := by rwa [extChartAt_source]
  set K := extChartAt I x₀ '' S
  have hK : IsCompact K := hS.image_of_continuousOn ((continuousOn_extChartAt x₀).mono hsub')
  have hKT : K ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I x₀).map_source (hsub' hx)
  obtain ⟨θ, hθ, hθc, hθT, -, W₀, hW₀, hKW, hθW⟩ := DiracSystem.exists_cutoff hK hTo hKT
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open (hW₀.inter hTo) fun y hy =>
    ⟨hKW hy, hKT hy⟩
  set X : ι → E → E := fun j => chartVectorField (E := E) (e j) x₀
  have hX : ∀ j, ContDiffOn ℝ ∞ (X j) T := fun j =>
    contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he j) x₀
  set c : Fin (finrank ℝ E) → ι → E → ℝ := fun l j y => b.coord l (X j y)
  have hc : ∀ l j, ContDiffOn ℝ ∞ (c l j) T := fun l j =>
    (LinearMap.toContinuousLinearMap (b.coord l)).contDiff.comp_contDiffOn (hX j)
  set a₀ : Fin (finrank ℝ E) → E → F →L[ℝ] F := fun l y => ∑ j, c l j y • σ j
  have ha₀ : ∀ l, ContDiffOn ℝ ∞ (a₀ l) T := fun l =>
    ContDiffOn.sum fun j _ => (hc l j).smul contDiffOn_const
  set a : Fin (finrank ℝ E) → E → F →L[ℝ] F := fun l y => θ y • a₀ l y
  have ha : ∀ l, ContDiff ℝ ∞ (a l) := fun l =>
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT (ha₀ l)
  have haskew : ∀ l y p r, ⟪a l y p, r⟫ = -⟪p, a l y r⟫ := fun l y p r => by
    simp only [a, a₀, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
      inner_sum_smul_skew hskew, mul_neg]
  set B : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → F →L[ℝ] F :=
    fun l m y => -(a l y ∘L a m y)
  set Gm : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ :=
    fun l m y => θ y * (θ y • ∑ j, c l j y * c m j y)
  have hGm : ∀ l m, ContDiff ℝ 1 (Gm l m) := fun l m =>
    (hθ.mul (DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT
      (ContDiffOn.sum fun j _ => (hc l j).mul (hc m j)))).of_le (by simp)
  have hBG : ∀ l m y, B l m y + B m l y = (2 * Gm l m y) • ContinuousLinearMap.id ℝ F := by
    intro l m y
    have hcp := sum_smul_comp_add_comp hcl (fun j => c l j y) fun j => c m j y
    simp only [B, a, a₀, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
      ← smul_add, hcp, ← neg_smul, Gm, smul_eq_mul]
    congr 1
    ring
  -- ellipticity
  choose d hd hdv using fun m => exists_coordinates he x₀ (b m)
  obtain ⟨D, hD⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
    (f := fun y => fun m j => d m j y)
    (continuousOn_pi.2 fun m => continuousOn_pi.2 fun j =>
      (hd m j).continuousOn.mono fun y hy => (hδW hy).2)
  set cst : ℝ := 1 / (Fintype.card (Fin (finrank ℝ E)) * Fintype.card ι * D ^ 2 + 1) with hcst
  have hcpos : 0 < cst := by positivity
  have hpos : ∀ y ∈ cthickening δ K, ∀ p : Fin (finrank ℝ E) → F,
      cst * ∑ l, ‖p l‖ ^ 2 ≤ ∑ l, ∑ m, Gm l m y * ⟪p l, p m⟫ := by
    intro y hy p
    obtain ⟨hyW, hyT⟩ := hδW hy
    set r : ι → F := fun j => ∑ l, c l j y • p l
    have hrhs : ∑ l, ∑ m, Gm l m y * ⟪p l, p m⟫ = ∑ j, ‖r j‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, r, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, Gm, hθW y hyW, one_mul, one_smul, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := ι))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm (s := Finset.univ (α := ι))]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by
        linear_combination (c l j y * c m j y) * real_inner_comm (p m) (p l)
    have hp : ∀ m, p m = ∑ j, d m j y • r j := fun m => by
      have h1 : ∀ l, ∑ j, d m j y * c l j y = if m = l then 1 else 0 := fun l => by
        have h2 := congrArg (b.coord l) (hdv m y hyT)
        simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self,
          Finsupp.single_apply] at h2
        simpa only [c, X, Basis.coord_apply] using h2
      simp only [r, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have hD' : ∀ m j, |d m j y| ≤ D := fun m j =>
      ((norm_le_pi_norm (fun j => d m j y) j).trans
        (norm_le_pi_norm (fun m j => d m j y) m)).trans (hD y hy)
    have hb' : ∀ m, ‖p m‖ ^ 2 ≤ Fintype.card ι * D ^ 2 * ∑ j, ‖r j‖ ^ 2 := fun m => by
      have h1 : ‖p m‖ ≤ ∑ j, |D| * ‖r j‖ := by
        rw [hp m]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hD' m j).trans (le_abs_self D)) (norm_nonneg _)
      rw [← Finset.mul_sum] at h1
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
      rw [mul_pow, sq_abs, mul_comm (Fintype.card ι : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖r j‖))
        (sq_nonneg D)
    have hsum : ∑ l, ‖p l‖ ^ 2 ≤
        (Fintype.card (Fin (finrank ℝ E)) * Fintype.card ι * D ^ 2 + 1) * ∑ j, ‖r j‖ ^ 2 := by
      refine (Finset.sum_le_sum fun l _ => hb' l).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    rw [hrhs, hcst, one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    linarith [hsum]
  -- the equation of the cut off solution
  have hdχ : ∀ j, Continuous (frameDeriv e j χ) := fun j =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous hχ (by simp)
  set f₀ : M → F := fun x => χ x • h x
  set k₀ : M → F := fun x => χ x • k x + ∑ j, frameDeriv e j χ x • σ j (h x)
  have hf₀ : ∀ x ∉ S, f₀ x = 0 := fun x hx => by
    simp [f₀, image_eq_zero_of_notMem_tsupport hx]
  have hk₀ : ∀ x ∉ S, k₀ x = 0 := fun x hx => by
    simp [k₀, image_eq_zero_of_notMem_tsupport hx, frameDeriv_eq_zero_of_notMem_tsupport e _ hx]
  have hsm : ∀ {φ : M → ℝ} {u : M → F}, Continuous φ → HasCompactSupport φ →
      MemLp u 2 (frameVolume e) → MemLp (fun x => φ x • u x) 2 (frameVolume e) :=
    fun {φ u} hφ hφc hu => by
    obtain ⟨R, hR⟩ := hφc.exists_bound_of_continuous hφ
    exact hu.of_le_mul (c := R) (hφ.aestronglyMeasurable.smul hu.1) (ae_of_all _ fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hR x) (norm_nonneg _))
  have hf₀2 : MemLp f₀ 2 (frameVolume e) := hsm hχ.continuous hχc hh
  have hk₀2 : MemLp k₀ 2 (frameVolume e) :=
    (hsm hχ.continuous hχc hk).add (memLp_finsetSum _ fun j _ => hsm (hdχ j) (hasCompactSupport_frameDeriv e j hχc) ((σ j).comp_memLp' hh))
  have hext : ∀ {u : M → F}, (∀ x ∉ S, u x = 0) → MemLp u 2 (frameVolume e) →
      MemLp (chartExtend I x₀ u) 2 μ := fun {u} hu0 hu => by
    obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := F) he x₀ hS hχs (p := 2)
      ENNReal.ofNat_ne_top
    obtain ⟨hm, hn, -⟩ := hC u hu.1 hu0
    exact ⟨hm, hn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu.eLpNorm_lt_top)⟩
  set W := chartExtend I x₀ f₀
  set Kc := chartExtend I x₀ k₀
  have hW2 : MemLp W 2 μ := hext hf₀ hf₀2
  have hW0 : ∀ y ∉ K, W y = 0 := fun y hy => chartExtend_eq_zero x₀ hf₀ hy
  set ρ : E → ℝ := fun y => (chartDensity e x₀ y).toReal
  have hρ : ContDiffOn ℝ ∞ ρ T := contDiffOn_toReal_chartDensity he x₀
  have hρ0 : ∀ y ∈ T, ρ y ≠ 0 := fun y hy => (toReal_chartDensity_pos he x₀ hy).ne'
  set η : Fin (finrank ℝ E) → E → ℝ := fun l y => θ y • (fderiv ℝ ρ y (b l) / ρ y)
  have hη : ∀ l, ContDiff ℝ ∞ (η l) := fun l =>
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT
      (((hρ.fderiv_of_isOpen hTo le_rfl).clm_apply contDiffOn_const).div hρ hρ0)
  set f : E → F := fun y =>
    Kc y - ∑ l, ((η l y • a l y) (W y) + fderiv ℝ (a l) y (b l) (W y))
  have hcl2 : ∀ {A : E → F →L[ℝ] F}, Continuous A → MemLp (fun y => A y (W y)) 2 μ := fun hA =>
    DiracSystem.memLp_clm_apply hK hA hW2 hW0
  have hf2 : MemLp f 2 μ :=
    (hext hk₀ hk₀2).sub (memLp_finsetSum _ fun l _ =>
      (hcl2 ((hη l).continuous.smul (ha l).continuous)).add
        (hcl2 (DiracSystem.contDiff_fderiv_apply (ha l) (b l)).continuous))
  have himage : DiracSystem.IsWeakImage μ (fun l => b l) a W f := by
    intro ψ hψ hψc
    set g : E → F := fun y => θ y • ((ρ y)⁻¹ • ψ y)
    have hg : ContDiff ℝ ∞ g :=
      DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT ((hρ.inv hρ0).smul hψ.contDiffOn)
    set o := stdOrthonormalBasis ℝ F
    have hgo : ∀ n, ContDiff ℝ ∞ fun y => ⟪o n, g y⟫ := fun n => contDiff_const.inner ℝ hg
    have hgs : ∀ n, tsupport (fun y => ⟪o n, g y⟫) ⊆ T := fun n =>
      (closure_minimal (fun y hy => by
        by_contra hy'
        exact hy (by simp [g, image_eq_zero_of_notMem_tsupport hy'])) (isClosed_tsupport θ)).trans hθT
    choose w hw hwc hws hwg using fun n => exists_test_function x₀ (hgo n)
      (hθc.mono fun y hy => by
        contrapose! hy
        simp [g, Function.notMem_support.1 hy]) (hgs n)
    set wv : M → F := fun x => ∑ n, w n x • o n
    have hwv : ContMDiff I 𝓘(ℝ, F) ∞ wv :=
      ContMDiff.sum fun n _ => (hw n).smul contMDiff_const
    have hwvT : ∀ y ∈ T, wv ((extChartAt I x₀).symm y) = g y := fun y hy => by
      simp only [wv, hwg _ y hy]
      exact o.sum_repr' (g y)
    have hdwv : ∀ j, ∀ y ∈ T, frameDeriv e j wv ((extChartAt I x₀).symm y) =
        ∑ l, c l j y • fderiv ℝ g y (b l) := by
      intro j y hy
      have hev : wv ∘ (extChartAt I x₀).symm =ᶠ[𝓝 y] g := by
        filter_upwards [hTo.mem_nhds hy] with z hz using hwvT z hz
      calc frameDeriv e j wv ((extChartAt I x₀).symm y)
          = fderiv ℝ (wv ∘ (extChartAt I x₀).symm) y (X j y) :=
            (fderiv_comp_extChartAt_symm_chartVectorField (e j) x₀ hy
              (hwv.mdifferentiableAt (by simp))).symm
        _ = fderiv ℝ g y (∑ l, c l j y • b l) := by
            rw [hev.fderiv_eq]
            exact congrArg _ (b.sum_repr (X j y)).symm
        _ = _ := by simp [map_sum]
    have hdc : ∀ j, Continuous (frameDeriv e j wv) := fun j =>
      continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous hwv (by simp)
    have hwvc : HasCompactSupport wv :=
      HasCompactSupport.intro (isCompact_iUnion fun n => (hwc n).isCompact) fun x hx =>
        Finset.sum_eq_zero fun n _ => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion_of_mem n h), zero_smul]
    have hint : ∀ {u : M → F} {φ : M → F}, MemLp u 2 (frameVolume e) → Continuous φ →
        HasCompactSupport φ →
        Integrable (fun x => ⟪u x, φ x⟫) (frameVolume e) := fun {u φ} hu hφ hφc =>
      (hu.norm.integrable_mul ((hφ.norm).memLp_of_hasCompactSupport (p := 2)
        hφc.norm)).mono' (hu.1.inner hφ.aestronglyMeasurable)
        (ae_of_all _ fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) (u x) (φ x))
    have hPc : Continuous fun x => ∑ j, σ j (frameDeriv e j wv x) :=
      continuous_finsetSum _ fun j _ => (σ j).continuous.comp (hdc j)
    have hPcs : HasCompactSupport fun x => ∑ j, σ j (frameDeriv e j wv x) :=
      HasCompactSupport.intro hwvc fun x hx => by
        simp [frameDeriv_eq_zero_of_notMem_tsupport e _ hx]
    have hdh : MemLp (fun x => ∑ j, frameDeriv e j χ x • σ j (h x)) 2 (frameVolume e) :=
      memLp_finsetSum _ fun j _ => hsm (hdχ j) (hasCompactSupport_frameDeriv e j hχc) ((σ j).comp_memLp' hh)
    -- the weak equation of the cut off solution
    have heq : ∫ x, ⟪f₀ x, ∑ j, σ j (frameDeriv e j wv x)⟫ ∂frameVolume e =
        ∫ x, ⟪k₀ x, wv x⟫ ∂frameVolume e := by
      have h1 := hweak (fun x => χ x • wv x) (hχ.smul hwv) hχc.smul_right
      have hleft : (fun x => ⟪h x, ∑ j, σ j (frameDeriv e j (fun z => χ z • wv z) x)⟫) =
          fun x => ⟪f₀ x, ∑ j, σ j (frameDeriv e j wv x)⟫ -
            ⟪∑ j, frameDeriv e j χ x • σ j (h x), wv x⟫ := by
        funext x
        simp only [frameDeriv_fun_smul e _ (hχ.mdifferentiableAt (by simp))
          (hwv.mdifferentiableAt (by simp)), map_add, map_smul, Finset.sum_add_distrib,
          ← Finset.smul_sum, inner_add_right, real_inner_smul_right, inner_sum, sum_inner,
          real_inner_smul_left, hskew, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, f₀,
          Finset.mul_sum]
      rw [hleft, integral_sub (hint hf₀2 hPc hPcs) (hint hdh hwv.continuous hwvc)] at h1
      simp only [k₀, inner_add_left]
      rw [integral_add (hint (hsm hχ.continuous hχc hk) hwv.continuous hwvc) (hint hdh hwv.continuous hwvc)]
      have h2 : ∫ x, ⟪χ x • k x, wv x⟫ ∂frameVolume e =
          ∫ x, ⟪k x, χ x • wv x⟫ ∂frameVolume e := by
        simp only [real_inner_smul_left, real_inner_smul_right]
      rw [h2]
      linarith
    have hsrc : ∀ {u : M → F}, (∀ x ∉ S, u x = 0) → ∀ φ : M → F,
        ∀ x ∉ (chartAt H x₀).source, ⟪u x, φ x⟫ = 0 := fun {u} hu φ x hx => by
      simp [hu x fun h' => hx (hχs h')]
    rw [(integral_eq_integral_chart he x₀ (hint hf₀2 hPc hPcs) (hsrc hf₀ _)).2,
      (integral_eq_integral_chart he x₀ (hint hk₀2 hwv.continuous hwvc) (hsrc hk₀ _)).2] at heq
    have hL : ∫ y in T, ρ y • ⟪f₀ ((extChartAt I x₀).symm y),
          ∑ j, σ j (frameDeriv e j wv ((extChartAt I x₀).symm y))⟫ ∂μ =
        ∑ l, ∫ y, (-⟪fderiv ℝ ψ y (b l), a l y (W y)⟫ + ⟪ψ y, (η l y • a l y) (W y)⟫) ∂μ := by
      rw [← integral_finsetSum _ fun l _ => ?_]
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun y hy => ?_)
      · refine setIntegral_congr_fun hTm fun y hy => ?_
        have hWy : f₀ ((extChartAt I x₀).symm y) = W y := (chartExtend_apply x₀ f₀ hy).symm
        simp only [hWy, hdwv _ y hy, map_sum, map_smul]
        rw [Finset.sum_comm, inner_sum, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hyK : y ∈ K
        · have hev : g =ᶠ[𝓝 y] fun z => (ρ z)⁻¹ • ψ z := by
            filter_upwards [hW₀.mem_nhds (hKW hyK)] with z hz
            simp [g, hθW z hz]
          have hρd : DifferentiableAt ℝ ρ y :=
            (hρ.contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
          have hdg : fderiv ℝ g y (b l) = (ρ y)⁻¹ • fderiv ℝ ψ y (b l) -
              ((ρ y ^ 2)⁻¹ * fderiv ℝ ρ y (b l)) • ψ y := by
            have hinv : fderiv ℝ (fun z => (ρ z)⁻¹) y = (-(ρ y ^ 2)⁻¹) • fderiv ℝ ρ y :=
              ((hasDerivAt_inv (hρ0 y hy)).comp_hasFDerivAt y hρd.hasFDerivAt).fderiv
            rw [hev.fderiv_eq, fderiv_fun_smul (hρd.fun_inv (hρ0 y hy))
              ((hψ.differentiable (by simp)) y), hinv]
            simp [sub_eq_add_neg]
          have hal : ∀ p, ∑ j, c l j y • σ j p = a l y p := fun p => by
            simp [a, a₀, hθW y (hKW hyK)]
          rw [hal, hdg, map_sub, map_smul, map_smul, inner_sub_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_comm (a l y (fderiv ℝ ψ y (b l))) (W y),
            haskew l y (fderiv ℝ ψ y (b l)), real_inner_comm (a l y (ψ y)) (W y),
            haskew l y (ψ y), _root_.smul_apply, real_inner_smul_right]
          simp only [η, a, hθW y (hKW hyK), one_smul, _root_.smul_apply, real_inner_smul_right]
          field_simp [hρ0 y hy]
          ring
        · simp [hW0 y hyK]
      · refine Finset.sum_eq_zero fun l _ => ?_
        simp [hW0 y fun h' => hy (hKT h')]
      · exact ((DiracSystem.integrable_inner_test (DiracSystem.contDiff_fderiv_apply hψ (b l)).continuous
          (hψc.fderiv_apply (𝕜 := ℝ) (b l)) (hcl2 (ha l).continuous)).neg).add
          (DiracSystem.integrable_inner_test hψ.continuous hψc
            (hcl2 ((hη l).continuous.smul (ha l).continuous)))
    have hR : ∫ y in T, ρ y • ⟪k₀ ((extChartAt I x₀).symm y), wv ((extChartAt I x₀).symm y)⟫ ∂μ =
        ∫ y, ⟪ψ y, Kc y⟫ ∂μ := by
      refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun y hy => ?_)
      · refine setIntegral_congr_fun hTm fun y hy => ?_
        have hKy : k₀ ((extChartAt I x₀).symm y) = Kc y := (chartExtend_apply x₀ k₀ hy).symm
        simp only [hKy, hwvT y hy, g, smul_eq_mul]
        by_cases hyK : y ∈ K
        · rw [hθW y (hKW hyK), one_smul, real_inner_smul_right, ← mul_assoc,
            mul_inv_cancel₀ (hρ0 y hy), one_mul, real_inner_comm]
        · simp [Kc, chartExtend_eq_zero x₀ hk₀ hyK]
      · simp [Kc, show chartExtend I x₀ k₀ y = 0 from indicator_of_notMem hy _]
    rw [hL, hR] at heq
    have hint' : ∀ {A : E → F →L[ℝ] F}, Continuous A →
        Integrable (fun y => ⟪ψ y, A y (W y)⟫) μ := fun hA =>
      DiracSystem.integrable_inner_test hψ.continuous hψc (hcl2 hA)
    have hA1 : ∀ l, Integrable (fun y => ⟪ψ y, (η l y • a l y) (W y)⟫) μ := fun l =>
      hint' ((hη l).continuous.smul (ha l).continuous)
    have hA2 : ∀ l, Integrable (fun y => ⟪ψ y, fderiv ℝ (a l) y (b l) (W y)⟫) μ := fun l =>
      hint' (DiracSystem.contDiff_fderiv_apply (ha l) (b l)).continuous
    have hA0 : ∀ l, Integrable (fun y => ⟪fderiv ℝ ψ y (b l), a l y (W y)⟫) μ := fun l =>
      DiracSystem.integrable_inner_test (DiracSystem.contDiff_fderiv_apply hψ (b l)).continuous
        (hψc.fderiv_apply (𝕜 := ℝ) (b l)) (hcl2 (ha l).continuous)
    simp only [f, inner_sub_right, inner_sum, inner_add_right]
    rw [integral_sub (DiracSystem.integrable_inner_test hψ.continuous hψc (hext hk₀ hk₀2))
      (integrable_finsetSum _ fun l _ => (hA1 l).fun_add (hA2 l)),
      integral_finsetSum _ fun l _ => (hA1 l).fun_add (hA2 l), ← heq, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_add (hA1 l) (hA2 l), integral_add (hA0 l) (hA2 l),
      integral_add (hA0 l).fun_neg (hA1 l), integral_neg]
    ring
  obtain ⟨-, hderiv⟩ := himage.memSobolevOn_one hK hδ hcpos ha (B := B) (G := Gm)
    (fun l m y p r => by
      simp only [B, _root_.neg_apply, ContinuousLinearMap.comp_apply, inner_neg_right]
      exact haskew l y p _)
    (fun l m => (((ha l).clm_comp (ha m)).neg).of_le (by simp)) hGm hBG hpos hW2 hW0 hf2
  refine exists_isWeakFrameDeriv_of_chart he x₀ hS hχs
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) ?_ (fun l => ?_) i
  · have hq : MemLp (fun x => ⟪q, f₀ x⟫) 2 (frameVolume e) :=
      (innerSL ℝ q).comp_memLp' hf₀2
    refine hq.ae_eq (ae_of_all _ fun x => ?_)
    simp [f₀, real_inner_smul_right]
  · obtain ⟨g, hgd, hg2⟩ := hderiv l
    refine ⟨fun y => ⟪q, g y⟫, (innerSL ℝ q).comp_memLp' hg2.1, fun ψ hψ hψc => ?_⟩
    have h1 := hgd (fun y => ψ y • q) (hψ.smul contDiff_const) hψc.smul_right
    have hW' : ∀ y, chartExtend I x₀ (fun x => χ x * ⟪q, h x⟫) y = ⟪q, W y⟫ := fun y => by
      by_cases hy : y ∈ T
      · simp only [W, chartExtend_apply x₀ _ hy, f₀, real_inner_smul_right]
      · rw [show chartExtend I x₀ (fun x => χ x * ⟪q, h x⟫) y = 0 from indicator_of_notMem hy _,
          show W y = 0 from indicator_of_notMem hy _, inner_zero_right]
    have hd' : ∀ y, fderiv ℝ (fun z => ψ z • q) y (b l) = fderiv ℝ ψ y (b l) • q := fun y => by
      rw [fderiv_smul_const ((hψ.differentiable (by simp)) y)]
      rfl
    simp only [hd', real_inner_smul_left] at h1
    simpa only [hW'] using h1

/-- **Regularity on compact sets.**  A square integrable weak solution of a system of Dirac type
in a frame, tested on compactly supported smooth functions, has, times a smooth function with
compact support, square integrable weak derivatives along the frame. -/
theorem exists_isWeakFrameDeriv_smul_of_weakSolution [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {σ : ι → F →L[ℝ] F}
    (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {h k : M → F} (hh : MemLp h 2 (frameVolume e)) (hk : MemLp k 2 (frameVolume e))
    (hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ → HasCompactSupport φ →
      ∫ x, ⟪h x, ∑ i, σ i (frameDeriv e i φ x)⟫ ∂frameVolume e =
        ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hθc : HasCompactSupport θ) (i : ι) :
    ∃ G : M → F, MemLp G 2 (frameVolume e) ∧ IsWeakFrameDeriv he i (fun x => θ x • h x) G := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source_of_isClosed
    (I := I) (M := M) isClosed_univ
  have hfin : {c | (support (ρ c) ∩ tsupport θ).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_inter_compact hθc
  have hone : ∀ x, ∑ c ∈ hfin.toFinset, ρ c x * θ x = θ x := fun x => by
    by_cases hx : x ∈ tsupport θ
    · rw [← Finset.sum_mul, ← finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun c hc => by
        simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact ⟨x, hc, hx⟩, ρ.sum_eq_one (mem_univ x), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  set o := stdOrthonormalBasis ℝ F
  choose G hG2 hGd using fun (c : (univ : Set M)) n => exists_isWeakFrameDeriv_cutoff he (c : M)
    ((ρ c).contMDiff.mul hθ) hθc.mul_left (tsupport_mul_subset_left.trans (hρ c)) hskew hcl hh hk
    hweak i (o n)
  refine ⟨fun x => ∑ n, ∑ c ∈ hfin.toFinset, G c n x • o n, ?_, ?_⟩
  · refine memLp_finsetSum _ fun n _ => memLp_finsetSum _ fun c _ => ?_
    exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (o n)).comp_memLp' (hG2 c n)
  · have hterm : ∀ n, IsWeakFrameDeriv he i (fun x => ∑ c ∈ hfin.toFinset,
        (ρ c x * θ x * ⟪o n, h x⟫) • o n) (fun x => ∑ c ∈ hfin.toFinset, G c n x • o n) := fun n =>
      isWeakFrameDeriv_finsetSum _ fun c _ =>
        (hGd c n).clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (o n))
    refine (isWeakFrameDeriv_finsetSum Finset.univ fun n _ => hterm n).congr
      (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => rfl)
    simp only [← Finset.sum_smul, ← Finset.sum_mul]
    simp only [Finset.sum_mul, hone x, mul_smul, ← Finset.smul_sum]
    rw [o.sum_repr' (h x)]

/-- **Regularity.**  On a closed manifold a square integrable weak solution of a system of Dirac
type in a frame has square integrable weak derivatives along the frame. -/
theorem exists_isWeakFrameDeriv_of_weakSolution [T2Space M] [CompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {σ : ι → F →L[ℝ] F}
    (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {h k : M → F} (hh : MemLp h 2 (frameVolume e)) (hk : MemLp k 2 (frameVolume e))
    (hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ →
      ∫ x, ⟪h x, ∑ i, σ i (frameDeriv e i φ x)⟫ ∂frameVolume e =
        ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) (i : ι) :
    ∃ G : M → F, MemLp G 2 (frameVolume e) ∧ IsWeakFrameDeriv he i h G := by
  simpa only [one_smul] using exists_isWeakFrameDeriv_smul_of_weakSolution he hskew hcl hh hk
    (fun φ hφ _ => hweak φ hφ) (θ := fun _ => 1) contMDiff_const
    (HasCompactSupport.of_compactSpace _) i

end Manifold.FrameDiracType
