/-
Sections of a spinor line bundle over a closed three-manifold can be made transverse.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscField
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowVortex
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Transverse sections of spinor line bundles

A section of the spinor line bundle `v x = x n` over a closed three-manifold whose zeros in a closed
set `K` are transverse can be changed outside `K` so that all its zeros are transverse: we add a
multiple of the projection of a fixed spinor, and by Sard's theorem almost all spinors will do.

## Main results

* `SeibergWitten.VortexSurface.exists_transverse_eqOn`
* `SeibergWitten.VortexSurface.exists_transverse_extension`: sections off a closed set extend.
-/

open Function Manifold MeasureTheory Module MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section Sard

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Sard's theorem** for fixed points of affine maps which depend on parameters. -/
private theorem ae_eq_zero_of_inner [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : Measure F)
    [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {P : E → F →L[ℝ] F} (hP : ContDiffOn ℝ ∞ P U) : ∀ᵐ a ∂μ, ∀ z ∈ U, f z + P z a = a → ∀ w : F,
      (∀ k, ⟪P z k, w⟫ = 0) → (∀ h, ⟪fderiv ℝ (fun z => f z + P z a) z h, w⟫ = 0) → w = 0 := by
  have hG : ContDiffOn ℝ ∞ (fun p : E × F => f p.1 + P p.1 p.2) (U ×ˢ univ) :=
    (hf.comp contDiff_fst.contDiffOn fun p hp => hp.1).add
      ((hP.comp contDiff_fst.contDiffOn fun p hp => hp.1).clm_apply contDiff_snd.contDiffOn)
  have h0 := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ
    (r := finrank ℝ E + 1) (by omega) (by rw [finrank_prod]; omega) (hU.prod isOpen_univ)
      (hG.of_le (by exact_mod_cast le_top))
  filter_upwards [compl_mem_ae_iff.2 h0] with a ha z hz h w hw hw'
  have h1 : Surjective (fderiv ℝ (fun p : E × F => f p.1 + P p.1 p.2) (z, a)) :=
    not_not.1 fun h1 => ha ⟨(z, a), ⟨⟨hz, mem_univ _⟩, h1⟩, h⟩
  obtain ⟨⟨k, l⟩, hk⟩ := h1 w
  have h2 := ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((hP.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h4 := (HasFDerivAt.comp (g := f) (f := Prod.fst) (z, a) h2 hasFDerivAt_fst).add
    ((HasFDerivAt.comp (g := P) (f := Prod.fst) (z, a) h3 hasFDerivAt_fst).clm_apply
      hasFDerivAt_snd)
  have h5 := h2.add (h3.clm_apply (hasFDerivAt_const a z))
  have h6 := hw' k
  have h7 : fderiv ℝ (fun z => f z + P z a) z = _ := h5.fderiv
  have h8 : fderiv ℝ (fun p : E × F => f p.1 + P p.1 p.2) (z, a) = _ := h4.fderiv
  rw [h7] at h6
  rw [h8] at hk
  have h9 : fderiv ℝ f z k + (P z l + fderiv ℝ P z k a) = w := hk
  have h10 : ⟪fderiv ℝ f z k + (P z 0 + fderiv ℝ P z k a), w⟫ = 0 := h6
  rw [map_zero, zero_add, inner_add_left] at h10
  refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
  conv_lhs => rw [← h9, inner_add_left, inner_add_left, h9, hw, zero_add, h10]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivative of a multiple of a function at a zero of the function. -/
private theorem frameDeriv_of_eq_zero {c : Y → ℝ} {f g : Y → F} {y : Y} {a : F}
    (hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) c y) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) g y)
    (h : g y = 0) (hf : ∀ᶠ z in 𝓝 y, f z = a + c z • g z) (i : Fin 3) :
    frameDeriv e i f y = c y • frameDeriv e i g y := by
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] F => L (e i y))
    (Filter.EventuallyEq.mfderiv_eq hf)).trans ((frameDeriv_fun_add e i (f := fun _ => a)
      (g := fun z => c z • g z) mdifferentiableAt_const (hc.smul hg)).trans ?_)
  rw [frameDeriv_fun_const, zero_add, frameDeriv_fun_smul e i hc hg, h, smul_zero, add_zero]

/-- Where a function vanishes, multiples of its square have no derivatives. -/
private theorem frameDeriv_add_sq_smul {c : Y → ℝ} {f g : Y → F} {y : Y}
    (hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) c y) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) f y)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) g y) (h : c y = 0) (i : Fin 3) :
    frameDeriv e i (fun y => f y + c y ^ 2 • g y) y = frameDeriv e i f y := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) (fun y => c y • g y) y := hc.smul hg
  have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) (fun y => c y • c y • g y) y := hc.smul h1
  simp only [sq, mul_smul]
  rw [frameDeriv_fun_add e i hf h2, frameDeriv_fun_smul e i hc h1, h, zero_smul, zero_smul,
    smul_zero, add_zero, add_zero]

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- The derivatives in a chart are orthogonal to a vector if those along the frame are so. -/
private theorem inner_fderiv_eq_zero {g : Y → F} {y x : Y}
    (hy : y ∈ (extChartAt (𝓡 3) x).source) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) g y) {w : F}
    (h : ∀ i, ⟪frameDeriv e i g y, w⟫ = 0) (k : EuclideanSpace ℝ (Fin 3)) :
    ⟪fderiv ℝ (g ∘ (extChartAt (𝓡 3) x).symm) (extChartAt (𝓡 3) x y) k, w⟫ = 0 := by
  have hz := (extChartAt (𝓡 3) x).map_source hy
  have hl := (extChartAt (𝓡 3) x).left_inv hy
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, F) g
      ((extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x y)) := by rwa [hl]
  have h2 := mfderiv_comp (extChartAt (𝓡 3) x y) h1
    (((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hz)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h2
  have h3 {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] F} {b : Fin 3 → EuclideanSpace ℝ (Fin 3)}
      {v : EuclideanSpace ℝ (Fin 3)} (hv : ∃ c : Fin 3 → ℝ, v = ∑ i, c i • b i)
      (h : ∀ i, ⟪L (b i), w⟫ = 0) : ⟪L v, w⟫ = 0 := by
    obtain ⟨c, rfl⟩ := hv
    rw [map_sum, sum_inner]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, real_inner_smul_left, h, mul_zero]
  rw [h2]
  rw [← hl] at h
  exact h3 (L := mfderiv (𝓡 3) 𝓘(ℝ, F) g _) (v := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
    (extChartAt (𝓡 3) x).symm _ k) ⟨_, he.coeff_sum_eq (fun _ => _) (mem_univ _)⟩ h

variable [FiniteDimensional ℝ F] [CompactSpace Y]

/-- **Sard's theorem** for fixed points of affine maps which depend on a point of a manifold. -/
private theorem exists_eq_zero_of_inner {O : Set Y} (hO : IsOpen O) {f : Y → F}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, F) ∞ f O) {P : Y → F →L[ℝ] F}
    (hP : ContMDiffOn (𝓡 3) 𝓘(ℝ, F →L[ℝ] F) ∞ P O) :
    ∃ a, ∀ y ∈ O, f y + P y a = a → ∀ w : F, (∀ k, ⟪P y k, w⟫ = 0) →
      (∀ i, ⟪frameDeriv e i (fun y => f y + P y a) y, w⟫ = 0) → w = 0 := by
  borelize F
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x : Y => (chartAt _ x).source)
    fun x => chart_source_mem_nhds (EuclideanSpace ℝ (Fin 3)) x
  have h0 (x : Y) := ae_eq_zero_of_inner (Measure.addHaar (G := F))
    (f := f ∘ (extChartAt (𝓡 3) x).symm) (P := P ∘ (extChartAt (𝓡 3) x).symm)
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO)
    (contMDiffOn_iff_contDiffOn.1 (hf.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
      fun z hz => hz.2))
    (contMDiffOn_iff_contDiffOn.1 (hP.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left)
      fun z hz => hz.2))
  obtain ⟨a, ha⟩ := ((ae_ball_iff s.countable_toSet).2 fun x _ => h0 x).exists
  refine ⟨a, fun y hy hya w hw hw' => ?_⟩
  have hxs : y ∈ ⋃ x ∈ s, (chartAt (EuclideanSpace ℝ (Fin 3)) x).source := hs ▸ mem_univ y
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hxs
  have hx' : y ∈ (extChartAt (𝓡 3) x).source := by rwa [extChartAt_source]
  have hz := (extChartAt (𝓡 3) x).map_source hx'
  have hl := (extChartAt (𝓡 3) x).left_inv hx'
  refine ha x hx (extChartAt (𝓡 3) x y) ⟨hz, by rwa [mem_preimage, hl]⟩ ?_ w ?_ fun h => ?_
  · simpa only [comp_apply, hl] using hya
  · simpa only [comp_apply, hl] using hw
  · exact inner_fderiv_eq_zero he hx' (((hf.contMDiffAt (hO.mem_nhds hy)).add
      ((hP.contMDiffAt (hO.mem_nhds hy)).clm_apply contMDiffAt_const)).mdifferentiableAt (by simp))
        hw' h

/-- **Sections of a bundle** which is given by projections can be made transverse. -/
private theorem exists_transverse {c : Y → ℝ} (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c) {x : Y → F}
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ x) {A : Y → F →L[ℝ] F}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, F →L[ℝ] F) ∞ A) :
    ∃ a, ∀ y, c y ≠ 0 → x y + c y • A y a = 0 → ∀ w : F, (∀ k, ⟪A y k, w⟫ = ⟪k, w⟫) →
      (∀ i, ⟪frameDeriv e i (fun y => x y + c y • A y a) y, w⟫ = 0) → w = 0 := by
  have hO : IsOpen {y | c y ≠ 0} := isOpen_ne_fun hc.continuous continuous_const
  have hi (y : Y) (hy : c y ≠ 0) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => -(c y)⁻¹) y :=
    ((hc y).inv₀ hy).neg
  obtain ⟨a, ha⟩ := exists_eq_zero_of_inner he hO (f := fun y => -(c y)⁻¹ • x y)
    (fun y hy => ((hi y hy).smul (hx y)).contMDiffWithinAt)
    (P := fun y => .id ℝ _ - A y) (contMDiff_const.sub hA).contMDiffOn
  have h1 (y : Y) (hy : c y ≠ 0) : -(c y)⁻¹ • x y + (ContinuousLinearMap.id ℝ F - A y) a =
      a + -(c y)⁻¹ • (x y + c y • A y a) := by
    rw [smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hy, sub_apply, ContinuousLinearMap.id_apply]
    module
  refine ⟨a, fun y hy hy' w hw hw' => ha y hy ?_ w (fun k => ?_) fun i => ?_⟩
  · rw [h1 y hy, hy', smul_zero, add_zero]
  · rw [sub_apply, inner_sub_left, hw]
    exact sub_self _
  · rw [frameDeriv_of_eq_zero (g := fun y => x y + c y • A y a)
      ((hi y hy).mdifferentiableAt (by simp))
      ((hx.add (hc.smul (hA.clm_apply contMDiff_const))).mdifferentiableAt (by simp)) hy'
        (Filter.mem_of_superset (hO.mem_nhds hy) h1), real_inner_smul_left, hw', mul_zero]

end Sard

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hn

omit [T2Space Y] [CompactSpace Y] in
/-- The projections to the line bundle are smooth. -/
private theorem contMDiff_projection {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun y => alphaMap (v y) (direction he u y) := by
  refine fun y => contMDiffAt_clm_of_apply fun w => ?_
  have h3 : ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] => (1 / 2 : ℝ) • (w - q.1 * w * q.2) :=
    (contDiff_const.sub ((contDiff_fst.mul contDiff_const).mul contDiff_snd)).const_smul _
  exact (h3.comp_contMDiff ((imQCLM.contMDiff.comp hv).prodMk_space (imQCLM.contMDiff.comp hn))) y

include hn1

/-- **Static sections can be made transverse** off a closed set on which they are. -/
theorem exists_transverse_eqOn {v : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {K O : Set Y} (hK : IsClosed K) {x : Y → ℍ[ℝ]}
    (hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x)
    (hxv : ∀ y, imQ (v y) * x y = x y * imQ (direction he u y))
    (h : ∀ y ∈ K ∩ O, x y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => x) 0 y w = 0 → w = 0) :
    ∃ x' : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x' ∧
      (∀ y, imQ (v y) * x' y = x' y * imQ (direction he u y)) ∧ (∀ y ∈ K, x' y = x y) ∧
      ∀ y ∈ O, x' y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
        normalVector e (fun _ => x') 0 y w = 0 → w = 0 := by
  obtain ⟨ψ, hψK, hψ, -⟩ := hK.isOpen_compl.exists_contMDiff_support_eq (𝓡 3) (n := ⊤)
  have hψ0 (y : Y) (hy : y ∈ K) : ψ y = 0 := notMem_support.1 (hψK ▸ not_not.2 hy)
  have hA := contMDiff_projection hn hv
  obtain ⟨a, ha⟩ := exists_transverse he (hψ.pow 2) hx hA
  refine ⟨fun y => x y + ψ y ^ 2 • alphaPart (v y) (direction he u y) a,
    hx.add ((hψ.pow 2).smul (hA.clm_apply contMDiff_const)), fun y => ?_, fun y hy => ?_,
      fun y hyO hy w hw hw0 => ?_⟩
  · rw [mul_add, add_mul, hxv, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart (hv1 y) (hn1 y)]
  · show x y + ψ y ^ 2 • _ = x y
    rw [hψ0 y hy, zero_pow two_ne_zero, zero_smul, add_zero]
  · by_cases hyK : y ∈ K
    · have h1 (i : Fin 3) := frameDeriv_add_sq_smul (e := e) (hψ.mdifferentiableAt (by simp))
        (hx.mdifferentiableAt (by simp))
        ((hA.clm_apply (contMDiff_const (c := a))).mdifferentiableAt (by simp)) (hψ0 y hyK) i
      simp only [alphaMap_apply] at h1
      have h2 : x y + ψ y ^ 2 • alphaPart (v y) (direction he u y) a = 0 := hy
      rw [hψ0 y hyK, zero_pow two_ne_zero, zero_smul, add_zero] at h2
      refine h y ⟨hyK, hyO⟩ h2 w hw (.trans ?_ hw0)
      simp only [normalVector, Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero, deriv_const,
        pathDeriv_unit_succ, h1]
    · refine ha y (pow_ne_zero 2 (mem_support.1 (hψK ▸ hyK))) hy w (fun k => ?_) fun i => ?_
      · exact inner_alphaPart_left (hv1 y) (hn1 y) hw k
      · have h1 := inner_pathDeriv_eq_inner_normalVector (e := e)
          (fun _ y => x y + ψ y ^ 2 • alphaPart (v y) (direction he u y) a) 0 y (unit i.succ) w
        rw [hw0, inner_zero_left, pathDeriv_unit_succ] at h1
        exact h1

/-- **Sections off a closed set** extend to the manifold, and the new zeros are transverse. -/
theorem exists_transverse_extension {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {V₀ V₁ : Set Y}
    (hV₀ : IsClosed V₀) (hV₀₁ : V₀ ⊆ interior V₁) {s : Y → ℍ[ℝ]}
    (hs : ∀ y ∉ V₀, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
      imQ (v y) * s y = s y * imQ (direction he u y))
    (hs0 : ∀ y ∈ V₁ \ V₀, s y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
      normalVector e (fun _ => s) 0 y w = 0 → w = 0) :
    ∃ x : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x ∧
      (∀ y, imQ (v y) * x y = x y * imQ (direction he u y)) ∧ (∀ y ∉ interior V₁, x y = s y) ∧
      ∀ y ∈ V₁, x y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
        normalVector e (fun _ => x) 0 y w = 0 → w = 0 := by
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤) hV₀
    isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hV₀₁)
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  have h1 (y : Y) (hy : y ∉ interior V₁) : (fun y => χ y • s y) =ᶠ[𝓝 y] s :=
    (hχ1 y hy).mono fun z hz => by simp only [hz, one_smul]
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => χ y • s y := fun y => by
    by_cases hy : y ∈ V₀
    · exact (contMDiffAt_const (c := 0)).congr_of_eventuallyEq
        ((hχ0 y hy).mono fun z hz => by simp only [hz, zero_smul])
    · exact (χ.contMDiff y).smul (hs y hy).1
  have h3 (y : Y) : imQ (v y) * (χ y • s y) = χ y • s y * imQ (direction he u y) := by
    by_cases hy : y ∈ V₀
    · simp only [(hχ0 y hy).self_of_nhds, zero_smul, mul_zero, zero_mul]
    · rw [mul_smul_comm, smul_mul_assoc, (hs y hy).2]
  obtain ⟨x, hx, hxv, hxs, hx0⟩ := exists_transverse_eqOn hn hn1 hv hv1 (K := (interior V₁)ᶜ)
    isOpen_interior.isClosed_compl (O := V₁) h2 h3 fun y hy hy0 w hw hw0 =>
      hs0 y ⟨hy.2, fun h => hy.1 (hV₀₁ h)⟩ ((h1 y hy.1).eq_of_nhds.symm.trans hy0) w hw (.trans (by
        have h4 (i : Fin 3) := frameDeriv_eq_of_eventuallyEq (e := e) (h1 y hy.1) i
        simp only [normalVector, Fin.sum_univ_succ (n := 3), pathDeriv_unit_zero, deriv_const,
          pathDeriv_unit_succ, h4]) hw0)
  exact ⟨x, hx, hxv, fun y hy => (hxs y hy).trans (h1 y hy).eq_of_nhds, hx0⟩

end SeibergWitten.VortexSurface
