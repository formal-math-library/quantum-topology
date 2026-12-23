/-
Weak solutions of frame systems of Dirac type with smooth coefficients are smooth.
-/
import Canon.Lemmas.Analysis.DiracSystem.Inhomogeneous
import Canon.Lemmas.Manifold.FrameDiracType.Regularity

/-!
# Smoothness for systems of Dirac type in a frame

Let `σ i` be skew operators with the Clifford relations and `Z` a smooth field of operators.  If a
square integrable `h` satisfies `∫ ⟪h, ∑ i, σ i (e i φ)⟫ + ⟪Z h, φ⟫ = ∫ ⟪k, φ⟫` for all smooth
`φ` of compact support, with `k` smooth, then `h` is equal almost everywhere to a smooth field: in
every chart it is a weak solution of an elliptic system with smooth coefficients and smooth right
hand side.  The manifold need not be compact, only sigma-compact for the second statement.

## Main results

* `Manifold.FrameDiracType.exists_contDiffOn_ae_eq_chartExtend`: the statement in a chart.
* `Manifold.FrameDiracType.exists_contMDiff_ae_eq_of_weakSolution`: smoothness.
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

/-- **Smoothness in a chart.**  On an open set with compact closure inside the domain of a
chart, the reading of a weak solution agrees almost everywhere with a smooth map. -/
theorem exists_contDiffOn_ae_eq_chartExtend [T2Space M]
    (he : IsLocalFrameOn I E ∞ e univ) (x₀ : M) {U : Set E} (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUT : closure U ⊆ (extChartAt I x₀).target)
    {σ : ι → F →L[ℝ] F} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {Z : M → F →L[ℝ] F} (hZ : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ Z)
    {h k : M → F} (hh : MemLp h 2 (frameVolume e)) (hk : ContMDiff I 𝓘(ℝ, F) ∞ k)
    (hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ → HasCompactSupport φ →
      ∫ x, (⟪h x, ∑ i, σ i (frameDeriv e i φ x)⟫ + ⟪Z x (h x), φ x⟫) ∂frameVolume e =
        ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u U ∧
      chartExtend I x₀ (((extChartAt I x₀).symm '' closure U).indicator h)
        =ᵐ[(finBasis ℝ E).addHaar.restrict U] u := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  set b := finBasis ℝ E with hb
  set μ := b.addHaar
  set T := (extChartAt I x₀).target
  have hTo : IsOpen T := isOpen_extChartAt_target_of_boundaryless x₀
  have hTm : MeasurableSet T := hTo.measurableSet
  set K := closure U
  set S := (extChartAt I x₀).symm '' K
  have hS : IsCompact S :=
    hUc.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hUT)
  have hS' : S ⊆ (chartAt H x₀).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source I]
    exact (extChartAt I x₀).map_target (hUT hy)
  obtain ⟨θ, hθ, hθc, hθT, -, W₀, hW₀, hKW, hθW⟩ := DiracSystem.exists_cutoff hUc hTo hUT
  set hs : M → F := S.indicator h
  have hs0 : ∀ x ∉ S, hs x = 0 := fun x hx => indicator_of_notMem hx _
  have hs2 : MemLp hs 2 (frameVolume e) := hh.indicator hS.isClosed.measurableSet
  set W := chartExtend I x₀ hs
  have hWK : ∀ y ∈ K, W y = h ((extChartAt I x₀).symm y) := fun y hy => by
    simp only [W, chartExtend_apply x₀ hs (hUT hy), hs]
    exact indicator_of_mem (mem_image_of_mem _ hy) _
  have hW0 : ∀ y ∉ K, W y = 0 := fun y hy => chartExtend_eq_zero x₀ hs0 fun ⟨x, hx, hxy⟩ => by
    obtain ⟨z, hz, rfl⟩ := hx
    exact hy (by rwa [← hxy, (extChartAt I x₀).right_inv (hUT hz)])
  have hW2 : MemLp W 2 μ := by
    obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := F) he x₀ hS hS' (p := 2)
      ENNReal.ofNat_ne_top
    obtain ⟨hm, hn, -⟩ := hC hs hs2.1 hs0
    exact ⟨hm, hn.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hs2.eLpNorm_lt_top)⟩
  -- the coefficients
  set X : ι → E → E := fun j => chartVectorField (E := E) (e j) x₀
  set c : Fin (finrank ℝ E) → ι → E → ℝ := fun l j y => b.coord l (X j y)
  have hc : ∀ l j, ContDiffOn ℝ ∞ (c l j) T := fun l j =>
    (LinearMap.toContinuousLinearMap (b.coord l)).contDiff.comp_contDiffOn
      (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he j) x₀)
  set a₀ : Fin (finrank ℝ E) → E → F →L[ℝ] F := fun l y => ∑ j, c l j y • σ j
  have ha₀ : ∀ l, ContDiffOn ℝ ∞ (a₀ l) T := fun l =>
    ContDiffOn.sum fun j _ => (hc l j).smul contDiffOn_const
  set a : Fin (finrank ℝ E) → E → F →L[ℝ] F := fun l y => θ y • a₀ l y
  have ha : ∀ l, ContDiff ℝ ∞ (a l) := fun l =>
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT (ha₀ l)
  have haskew : ∀ l y p r, ⟪a l y p, r⟫ = -⟪p, a l y r⟫ := fun l y p r => by
    simp only [a, a₀, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
      inner_sum_smul_skew hskew, mul_neg]
  set G : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℝ :=
    fun l m y => θ y * (θ y • ∑ j, c l j y * c m j y)
  have hG : ∀ l m, ContDiff ℝ ∞ (G l m) := fun l m =>
    hθ.mul (DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT
      (ContDiffOn.sum fun j _ => (hc l j).mul (hc m j)))
  have hsym : ∀ l m, ∀ y ∈ U, ∀ p q : F,
      ⟪a l y p, a m y q⟫ + ⟪a m y p, a l y q⟫ = 2 * G l m y * ⟪p, q⟫ := by
    intro l m y _ p q
    have hcp : a₀ m y (a₀ l y p) + a₀ l y (a₀ m y p) =
        (-2 * ∑ j, c m j y * c l j y) • p := by
      simpa [a₀] using congrArg (fun A : F →L[ℝ] F => A p)
        (sum_smul_comp_add_comp hcl (fun j => c m j y) fun j => c l j y)
    have h1 : ⟪a l y p, a m y q⟫ = -⟪a m y (a l y p), q⟫ := by
      rw [haskew m y (a l y p) q, neg_neg]
    have h2 : ⟪a m y p, a l y q⟫ = -⟪a l y (a m y p), q⟫ := by
      rw [haskew l y (a m y p) q, neg_neg]
    rw [h1, h2, ← neg_add, ← inner_add_left]
    simp only [a, _root_.smul_apply, map_smul, smul_smul, ← smul_add, hcp, real_inner_smul_left,
      G, smul_eq_mul, mul_comm (c l _ y)]
    ring
  choose d hd hdv using fun m => exists_coordinates he x₀ (b m)
  have hpos : ∀ y ∈ U, ∀ p : Fin (finrank ℝ E) → F, p ≠ 0 →
      0 < ∑ l, ∑ m, G l m y * ⟪p l, p m⟫ := by
    intro y hy p hp
    have hyT : y ∈ T := hUT (subset_closure hy)
    set r : ι → F := fun j => ∑ l, c l j y • p l
    have hrhs : ∑ l, ∑ m, G l m y * ⟪p l, p m⟫ = ∑ j, ‖r j‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, r, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right, G, hθW y (hKW (subset_closure hy)), one_mul, one_smul,
        Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ (α := ι))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm (s := Finset.univ (α := ι))]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by
        linear_combination (c l j y * c m j y) * real_inner_comm (p m) (p l)
    rw [hrhs]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h0 => hp ?_
    have hr : ∀ j, r j = 0 := fun j => by
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖r j‖).1 h0.symm j
        (Finset.mem_univ j)
    funext m
    have h1 : ∀ l, ∑ j, d m j y * c l j y = if m = l then 1 else 0 := fun l => by
      have h2 := congrArg (b.coord l) (hdv m y hyT)
      simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply] at h2
      simpa only [c, X, Basis.coord_apply] using h2
    calc p m = ∑ l, (∑ j, d m j y * c l j y) • p l := by simp [h1]
      _ = ∑ j, d m j y • r j := by
          simp only [r, Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = 0 := by simp [hr]
  set ρ : E → ℝ := fun y => (chartDensity e x₀ y).toReal
  have hρ : ContDiffOn ℝ ∞ ρ T := contDiffOn_toReal_chartDensity he x₀
  have hρ0 : ∀ y ∈ T, ρ y ≠ 0 := fun y hy => (toReal_chartDensity_pos he x₀ hy).ne'
  set η : Fin (finrank ℝ E) → E → ℝ := fun l y => θ y • (fderiv ℝ ρ y (b l) / ρ y)
  have hη : ∀ l, ContDiff ℝ ∞ (η l) := fun l =>
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT
      (((hρ.fderiv_of_isOpen hTo le_rfl).clm_apply contDiffOn_const).div hρ hρ0)
  set Zc : E → F →L[ℝ] F := fun y => θ y • Z ((extChartAt I x₀).symm y)
  have hZc : ContDiff ℝ ∞ Zc := DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT
    (hZ.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀)).contDiffOn
  set bc : E → F →L[ℝ] F := fun y =>
    ∑ l, (η l y • a l y + fderiv ℝ (a l) y (b l)) + Zc y
  have hbc : ContDiff ℝ ∞ bc :=
    (ContDiff.sum fun l _ => ((hη l).smul (ha l)).add
      (DiracSystem.contDiff_fderiv_apply (ha l) (b l))).add hZc
  have hf : ContDiffOn ℝ ∞ (fun y => k ((extChartAt I x₀).symm y)) U :=
    ((hk.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀)).contDiffOn).mono
      (subset_closure.trans hUT)
  refine DiracSystem.exists_contDiffOn_ae_eq_of_weak_eq b hU hUc (fun l => (ha l).contDiffOn)
    (fun l m => (hG l m).contDiffOn) hsym hpos hbc.contDiffOn hf hW2 fun ψ hψ hψc hψU => ?_
  -- the test field on the manifold
  have hψT : tsupport ψ ⊆ T := hψU.trans (subset_closure.trans hUT)
  have hψK : tsupport ψ ⊆ K := hψU.trans subset_closure
  set g : E → F := fun y => θ y • ((ρ y)⁻¹ • ψ y)
  have hg : ContDiff ℝ ∞ g :=
    DiracSystem.contDiff_smul_of_contDiffOn hTo hθ hθT ((hρ.inv hρ0).smul hψ.contDiffOn)
  set o := stdOrthonormalBasis ℝ F
  have hgs : ∀ n, tsupport (fun y => ⟪o n, g y⟫) ⊆ T := fun n =>
    (closure_minimal (fun y hy => by
      by_contra hy'
      exact hy (by simp [g, image_eq_zero_of_notMem_tsupport hy'])) (isClosed_tsupport θ)).trans hθT
  choose w hw hwc hws hwg using fun n => exists_test_function x₀
    (h := fun y => ⟪o n, g y⟫) (contDiff_const.inner ℝ hg)
    (hθc.mono fun y hy => by
      contrapose! hy
      simp [g, Function.notMem_support.1 hy]) (hgs n)
  set wv : M → F := fun x => ∑ n, w n x • o n
  have hwv : ContMDiff I 𝓘(ℝ, F) ∞ wv :=
    ContMDiff.sum fun n _ => (hw n).smul contMDiff_const
  have hwvc : HasCompactSupport wv :=
    HasCompactSupport.intro (isCompact_iUnion fun n => (hwc n).isCompact) fun x hx => by
      simp only [mem_iUnion, not_exists] at hx
      simp [wv, fun n => image_eq_zero_of_notMem_tsupport (hx n)]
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
  have hwv0 : ∀ x ∉ (chartAt H x₀).source, wv =ᶠ[𝓝 x] 0 := by
    intro x hx
    have hn : ∀ n, ∀ᶠ z in 𝓝 x, w n z = 0 := fun n => by
      filter_upwards [(isClosed_tsupport (w n)).isOpen_compl.mem_nhds fun h' =>
        hx (extChartAt_source (I := I) x₀ ▸ hws n h')] with z hz
        using image_eq_zero_of_notMem_tsupport hz
    filter_upwards [eventually_all.2 hn] with z hz
    simp [wv, hz]
  have hdwv0 : ∀ j, ∀ x ∉ (chartAt H x₀).source, frameDeriv e j wv x = 0 := by
    intro j x hx
    change mfderiv I 𝓘(ℝ, F) wv x (e j x) = 0
    rw [(hwv0 x hx).mfderiv_eq]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] F => L (e j x))
      (mfderiv_const (I := I) (I' := 𝓘(ℝ, F)) (x := x) (c := (0 : F)))
  have hdc : ∀ j, Continuous (frameDeriv e j wv) := fun j =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous hwv (by simp)
  have hint : ∀ {v φ : M → F}, MemLp v 2 (frameVolume e) → Continuous φ → HasCompactSupport φ →
      Integrable (fun x => ⟪v x, φ x⟫) (frameVolume e) := fun {v φ} hv hφ hφc =>
    (hv.norm.integrable_mul ((hφ.norm).memLp_of_hasCompactSupport (p := 2) hφc.norm)).mono'
      (hv.1.inner hφ.aestronglyMeasurable)
      (ae_of_all _ fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) (v x) (φ x))
  have hZint : Integrable (fun x => ⟪Z x (h x), wv x⟫) (frameVolume e) :=
    (hh.norm.integrable_mul ((hZ.continuous.norm.mul hwv.continuous.norm).memLp_of_hasCompactSupport
      (p := 2) hwvc.norm.mul_left)).mono'
      (((ContinuousLinearMap.id ℝ (F →L[ℝ] F)).aestronglyMeasurable_comp₂
        hZ.continuous.aestronglyMeasurable hh.1).inner hwv.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        refine (norm_inner_le_norm (𝕜 := ℝ) (Z x (h x)) (wv x)).trans ?_
        simp only [Pi.mul_apply]
        calc ‖Z x (h x)‖ * ‖wv x‖ ≤ ‖Z x‖ * ‖h x‖ * ‖wv x‖ :=
              mul_le_mul_of_nonneg_right ((Z x).le_opNorm _) (norm_nonneg _)
          _ = ‖h x‖ * (‖Z x‖ * ‖wv x‖) := by ring)
  have hPc : Continuous fun x => ∑ j, σ j (frameDeriv e j wv x) :=
    continuous_finsetSum _ fun j _ => (σ j).continuous.comp (hdc j)
  have hPcc : HasCompactSupport fun x => ∑ j, σ j (frameDeriv e j wv x) :=
    HasCompactSupport.intro hwvc.isCompact fun x hx => by
      have hd0 : ∀ j, frameDeriv e j wv x = 0 := fun j => by
        change mfderiv I 𝓘(ℝ, F) wv x (e j x) = 0
        rw [(notMem_tsupport_iff_eventuallyEq.1 hx).mfderiv_eq]
        exact congrArg (fun L : TangentSpace I x →L[ℝ] F => L (e j x))
          (mfderiv_const (I := I) (I' := 𝓘(ℝ, F)) (x := x) (c := (0 : F)))
      simp [hd0]
  have heq := hweak wv hwv hwvc
  rw [(integral_eq_integral_chart (V := ℝ) he x₀ ((hint hh hPc hPcc).fun_add hZint)
      fun x hx => by simp [hdwv0 _ x hx, (hwv0 x hx).self_of_nhds]).2,
    (integral_eq_integral_chart (V := ℝ) he x₀
      ((hk.continuous.inner hwv.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hwvc.isCompact fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx]))
      fun x hx => by simp [(hwv0 x hx).self_of_nhds]).2] at heq
  have hval : ∀ y ∈ tsupport ψ, θ y = 1 ∧ ρ y ≠ 0 ∧ g y = (ρ y)⁻¹ • ψ y := fun y hy =>
    ⟨hθW y (hKW (hψK hy)), hρ0 y (hψT hy), by simp [g, hθW y (hKW (hψK hy))]⟩
  have hg0 : ∀ y ∉ tsupport ψ, g =ᶠ[𝓝 y] 0 := fun y hy => by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
    simp [g, image_eq_zero_of_notMem_tsupport hz]
  have hL : ∫ y in T, ρ y • (⟪h ((extChartAt I x₀).symm y),
        ∑ j, σ j (frameDeriv e j wv ((extChartAt I x₀).symm y))⟫ +
        ⟪Z ((extChartAt I x₀).symm y) (h ((extChartAt I x₀).symm y)),
          wv ((extChartAt I x₀).symm y)⟫) ∂μ =
      ∫ y, (∑ l, (-⟪fderiv ℝ ψ y (b l), a l y (W y)⟫ + ⟪ψ y, (η l y • a l y) (W y)⟫) +
        ⟪ψ y, Zc y (W y)⟫) ∂μ := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun y hy => ?_)
    · refine setIntegral_congr_fun hTm fun y hy => ?_
      simp only [hdwv _ y hy, hwvT y hy, map_sum, map_smul, smul_eq_mul]
      by_cases hyψ : y ∈ tsupport ψ
      · obtain ⟨hθ1, hρy, hgy⟩ := hval y hyψ
        rw [Finset.sum_comm, inner_sum, mul_add, Finset.mul_sum, ← hWK y (hψK hyψ)]
        congr 1
        · refine Finset.sum_congr rfl fun l _ => ?_
          have hev : g =ᶠ[𝓝 y] fun z => (ρ z)⁻¹ • ψ z := by
            filter_upwards [hW₀.mem_nhds (hKW (hψK hyψ))] with z hz
            simp [g, hθW z hz]
          have hρd : DifferentiableAt ℝ ρ y :=
            (hρ.contDiffAt (hTo.mem_nhds hy)).differentiableAt (by simp)
          have hdg : fderiv ℝ g y (b l) = (ρ y)⁻¹ • fderiv ℝ ψ y (b l) -
              ((ρ y ^ 2)⁻¹ * fderiv ℝ ρ y (b l)) • ψ y := by
            have hinv : fderiv ℝ (fun z => (ρ z)⁻¹) y = (-(ρ y ^ 2)⁻¹) • fderiv ℝ ρ y :=
              ((hasDerivAt_inv hρy).comp_hasFDerivAt y hρd.hasFDerivAt).fderiv
            rw [hev.fderiv_eq, fderiv_fun_smul (hρd.fun_inv hρy)
              ((hψ.differentiable (by simp)) y), hinv]
            simp [sub_eq_add_neg]
          have hal : ∀ p, ∑ j, c l j y • σ j p = a l y p := fun p => by
            simp [a, a₀, hθ1]
          rw [hal, hdg, map_sub, map_smul, map_smul, inner_sub_right, real_inner_smul_right,
            real_inner_smul_right, real_inner_comm (a l y (fderiv ℝ ψ y (b l))) (W y),
            haskew l y (fderiv ℝ ψ y (b l)), real_inner_comm (a l y (ψ y)) (W y),
            haskew l y (ψ y), _root_.smul_apply, real_inner_smul_right]
          simp only [η, a, hθ1, one_smul, _root_.smul_apply, real_inner_smul_right]
          field_simp
          ring
        · rw [hgy, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hρy, one_mul,
            real_inner_comm]
          simp [Zc, hθ1]
      · have hψ' : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
          hyψ (tsupport_fderiv_subset ℝ h')
        simp [(hg0 y hyψ).fderiv_eq, (hg0 y hyψ).self_of_nhds, hψ',
          image_eq_zero_of_notMem_tsupport hyψ]
    · have hyψ : y ∉ tsupport ψ := fun h' => hy (hψT h')
      have hψ' : fderiv ℝ ψ y = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        hyψ (tsupport_fderiv_subset ℝ h')
      simp [hψ', image_eq_zero_of_notMem_tsupport hyψ]
  have hR : ∫ y in T, ρ y • ⟪k ((extChartAt I x₀).symm y), wv ((extChartAt I x₀).symm y)⟫ ∂μ =
      ∫ y, ⟪ψ y, k ((extChartAt I x₀).symm y)⟫ ∂μ := by
    refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := T) fun y hy => ?_)
    · refine setIntegral_congr_fun hTm fun y hy => ?_
      simp only [hwvT y hy, smul_eq_mul]
      by_cases hyψ : y ∈ tsupport ψ
      · obtain ⟨-, hρy, hgy⟩ := hval y hyψ
        rw [hgy, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hρy, one_mul,
          real_inner_comm]
      · simp [(hg0 y hyψ).self_of_nhds, image_eq_zero_of_notMem_tsupport hyψ]
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hy (hψT h')]
  rw [hL, hR] at heq
  have hcl2 : ∀ {A : E → F →L[ℝ] F}, Continuous A → MemLp (fun y => A y (W y)) 2 μ := fun hA =>
    DiracSystem.memLp_clm_apply hUc hA hW2 hW0
  have hA : ∀ {A : E → F →L[ℝ] F}, Continuous A →
      Integrable (fun y => ⟪ψ y, A y (W y)⟫) μ := fun hA =>
    DiracSystem.integrable_inner_test hψ.continuous hψc (hcl2 hA)
  have hA1 : ∀ l, Integrable (fun y => ⟪ψ y, (η l y • a l y) (W y)⟫) μ := fun l =>
    hA ((hη l).continuous.smul (ha l).continuous)
  have hA2 : ∀ l, Integrable (fun y => ⟪ψ y, fderiv ℝ (a l) y (b l) (W y)⟫) μ := fun l =>
    hA (DiracSystem.contDiff_fderiv_apply (ha l) (b l)).continuous
  have hA0 : ∀ l, Integrable (fun y => ⟪fderiv ℝ ψ y (b l), a l y (W y)⟫) μ := fun l =>
    DiracSystem.integrable_inner_test (DiracSystem.contDiff_fderiv_apply hψ (b l)).continuous
      (hψc.fderiv_apply (𝕜 := ℝ) (b l)) (hcl2 (ha l).continuous)
  rw [← heq]
  simp only [bc, _root_.add_apply, FunLike.coe_sum, Finset.sum_apply, inner_add_right, inner_sum]
  rw [integral_add (integrable_finsetSum _ fun l _ => (hA1 l).fun_add (hA2 l)) (hA hZc.continuous),
    integral_add (integrable_finsetSum _ fun l _ => (hA0 l).fun_neg.fun_add (hA1 l))
      (hA hZc.continuous),
    integral_finsetSum _ fun l _ => (hA1 l).fun_add (hA2 l),
    integral_finsetSum _ fun l _ => (hA0 l).fun_neg.fun_add (hA1 l),
    ← add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun l _ => ?_)
  rw [integral_add (hA0 l) (hA2 l), integral_add (hA1 l) (hA2 l),
    integral_add (hA0 l).fun_neg (hA1 l), integral_neg]
  ring

/-- **Smoothness.**  On a sigma-compact manifold without boundary a square integrable weak solution
of a system of Dirac type in a frame, against test fields of compact support, with smooth
coefficients and smooth right hand side, is almost everywhere equal to a smooth field. -/
theorem exists_contMDiff_ae_eq_of_weakSolution [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) {σ : ι → F →L[ℝ] F}
    (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {Z : M → F →L[ℝ] F} (hZ : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ Z)
    {h k : M → F} (hh : MemLp h 2 (frameVolume e)) (hk : ContMDiff I 𝓘(ℝ, F) ∞ k)
    (hweak : ∀ φ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ φ → HasCompactSupport φ →
      ∫ x, (⟪h x, ∑ i, σ i (frameDeriv e i φ x)⟫ + ⟪Z x (h x), φ x⟫) ∂frameVolume e =
        ∫ x, ⟪k x, φ x⟫ ∂frameVolume e) :
    ∃ h₀ : M → F, ContMDiff I 𝓘(ℝ, F) ∞ h₀ ∧ h =ᵐ[frameVolume e] h₀ := by
  classical
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := (finBasis ℝ E).addHaar
  -- good neighbourhoods
  have hnb : ∀ x : M, ∃ U : Set E, IsOpen U ∧ IsCompact (closure U) ∧
      closure U ⊆ (extChartAt I x).target ∧ extChartAt I x x ∈ U := by
    intro x
    obtain ⟨L, hL, hxL, hLT⟩ := exists_compact_subset
      (isOpen_extChartAt_target_of_boundaryless (I := I) x) (mem_extChartAt_target x)
    exact ⟨interior L, isOpen_interior,
      hL.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hL.isClosed),
      (closure_minimal interior_subset hL.isClosed).trans hLT, hxL⟩
  choose U hUo hUc hUT hxU using hnb
  choose u hu hue using fun x => exists_contDiffOn_ae_eq_chartExtend he x (hUo x) (hUc x) (hUT x)
    hskew hcl hZ hh hk hweak
  set V : M → Set M := fun x => (extChartAt I x).source ∩ extChartAt I x ⁻¹' U x
  have hVo : ∀ x, IsOpen (V x) := fun x =>
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) (hUo x)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ V hVo
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x, hxU x⟩
  have hcount : {c | (support (ρ c)).Nonempty}.Countable := by
    have hlf := ρ.locallyFinite.comp_injective
      (Subtype.val_injective (p := fun c => (support (ρ c)).Nonempty))
    have := Set.countable_univ_iff.1 (hlf.countable_univ fun c => c.2)
    exact this.to_set
  set q : M → M → F := fun c x => ρ c x • u c (extChartAt I c x)
  have hq : ∀ c, ContMDiff I 𝓘(ℝ, F) ∞ (q c) := by
    intro c x
    by_cases hx : x ∈ tsupport (ρ c)
    · obtain ⟨hxs, hxU'⟩ := hρ c hx
      have hs : x ∈ (chartAt H c).source := by rwa [extChartAt_source] at hxs
      exact (ρ c).contMDiff.contMDiffAt.smul
        (((hu c).contDiffAt ((hUo c).mem_nhds hxU')).comp_contMDiffAt
          (contMDiffAt_extChartAt' hs))
    · refine (contMDiff_const (c := (0 : F))).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with z hz
      simp [q, image_eq_zero_of_notMem_tsupport hz]
  have hlocal : ∀ c, ∀ᵐ x ∂frameVolume e, ρ c x • h x = q c x := by
    intro c
    set S := tsupport (ρ c)
    have hS : IsCompact S := ((hUc c).image_of_continuousOn
      ((continuousOn_extChartAt_symm c).mono (hUT c))).of_isClosed_subset (isClosed_tsupport _)
      fun x hx => ⟨_, subset_closure (hρ c hx).2, (extChartAt I c).left_inv (hρ c hx).1⟩
    have hSs : S ⊆ (chartAt H c).source := fun x hx => by
      simpa [extChartAt_source] using (hρ c hx).1
    set d : M → F := fun x => ρ c x • h x - q c x
    have hd0 : ∀ x ∉ S, d x = 0 := fun x hx => by
      simp [d, q, image_eq_zero_of_notMem_tsupport hx]
    have hdm : AEStronglyMeasurable d (frameVolume e) :=
      ((ρ c).contMDiff.continuous.aestronglyMeasurable.smul hh.1).sub
        (hq c).continuous.aestronglyMeasurable
    obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := F) he c hS hSs (p := 2)
      ENNReal.ofNat_ne_top
    obtain ⟨-, -, hle⟩ := hC d hdm hd0
    have hz : chartExtend I c d =ᵐ[μ] 0 := by
      have h1 := (ae_restrict_iff' (hUo c).measurableSet).1 (hue c)
      filter_upwards [h1] with y hy
      by_cases hyS : y ∈ extChartAt I c '' S
      · obtain ⟨x, hx, rfl⟩ := hyS
        obtain ⟨hxs, hxU'⟩ := hρ c hx
        have hxU'' : extChartAt I c x ∈ U c := hxU'
        have hT : extChartAt I c x ∈ (extChartAt I c).target := (extChartAt I c).map_source hxs
        have hy' := hy hxU''
        rw [chartExtend_apply c _ hT] at hy' ⊢
        rw [(extChartAt I c).left_inv hxs] at hy' ⊢
        have hxS : x ∈ (extChartAt I c).symm '' closure (U c) :=
          ⟨_, subset_closure hxU'', (extChartAt I c).left_inv hxs⟩
        rw [indicator_of_mem hxS] at hy'
        simp [d, q, hy']
      · exact chartExtend_eq_zero c hd0 hyS
    rw [eLpNorm_congr_ae hz, eLpNorm_zero, mul_zero, nonpos_iff_eq_zero,
      eLpNorm_eq_zero_iff hdm (two_ne_zero)] at hle
    filter_upwards [hle] with x hx using sub_eq_zero.1 hx
  refine ⟨fun x => ∑ᶠ c, q c x, ρ.contMDiff_finsum_smul fun c x hx => ?_, ?_⟩
  · obtain ⟨hxs, hxU'⟩ := hρ c hx
    exact ((hu c).contDiffAt ((hUo c).mem_nhds hxU')).comp_contMDiffAt
      (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hxs))
  filter_upwards [(eventually_countable_ball hcount).2 fun c _ => hlocal c] with x hx
  have h1 : ∀ c, ρ c x • h x = q c x := fun c => by
    by_cases hc : (support (ρ c)).Nonempty
    · exact hx c hc
    · simp [q, Function.notMem_support.1 fun h' => hc ⟨x, h'⟩]
  rw [← finsum_congr h1, ← finsum_smul, ρ.sum_eq_one (mem_univ x), one_smul]

end Manifold.FrameDiracType

end
