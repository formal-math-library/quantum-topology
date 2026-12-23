/-
Products on a holomorphic curve in coordinates.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.DualChart
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Logic.Destructure

/-!
# Products in a chart of a curve

In coordinates on a part of a holomorphic curve the normal fields and the conormal spinors are
functions on the plane. We find the functions and the spinors that have given products with them.

## Main result

* `SeibergWitten.VortexSurface.IsSurfaceChart.exists_isDualChart`
-/

open private IsSurfaceChart.contMDiffOn from
  Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
open AngularForm (adjointCLM adjointCLM_apply gramMap contDiff_gramMap immersive leftInv
  leftInv_apply_self mem_immersive_of_injective)
open Complex Filter Manifold MeasureTheory Set
open SeibergWitten.DiscSurface SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The vector in the range of a linear map with given products with the values of this map. -/
private theorem inner_apply_inverse {A : ℂ →L[ℝ] ℍ[ℝ]} (hA : A ∈ immersive) (g b : ℂ) :
    ⟪A (Ring.inverse (gramMap A) g), A b⟫ = ⟪g, b⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← adjointCLM_apply]
  exact congrArg (⟪·, b⟫) (DFunLike.congr_fun (Ring.mul_inverse_cancel (gramMap A) hA) g)

private theorem norm_apply_inverse_le {A : ℂ →L[ℝ] ℍ[ℝ]} (hA : A ∈ immersive) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ b, ‖b‖ ≤ K * ‖A b‖) (g : ℂ) : ‖A (Ring.inverse (gramMap A) g)‖ ≤ K * ‖g‖ := by
  set x := Ring.inverse (gramMap A) g
  have h1 : ‖A x‖ ^ 2 ≤ ‖g‖ * (K * ‖A x‖) := by
    rw [← real_inner_self_eq_norm_sq, inner_apply_inverse hA]
    exact (real_inner_le_norm g x).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg g))
  rcases (norm_nonneg (A x)).eq_or_lt with h2 | h2
  · rw [← h2]
    positivity
  · nlinarith

/-- Functions on the plane with given products with the values of a family of linear maps. -/
private theorem exists_isPlaneTest_inner {U : Set ℂ} (hU : IsOpen U) {L : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    (hL : ContDiffOn ℝ ∞ L U) {K : ℝ} (hLK : ∀ z ∈ U, ∀ b, ‖b‖ ≤ K ^ 2 * ‖L z b‖) {a : ℂ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (ha1 : ∀ z ∈ U, 1 ≤ K ^ 2 * a z) {g : ℂ → ℂ} (hg : IsPlaneTest U g) :
    ∃ c, IsPlaneTest U c ∧ tsupport c ⊆ tsupport g ∧ ∀ z ∈ U,
      (∀ b, ⟪L z (c z), L z b⟫ * a z = ⟪g z, b⟫) ∧ ‖L z (c z)‖ ^ 2 * a z ≤ K ^ 6 * ‖g z‖ ^ 2 := by
  have hLi (z : ℂ) (hz : z ∈ U) : L z ∈ immersive :=
    mem_immersive_of_injective ((injective_iff_map_eq_zero _).2 fun b hb => by
      have h1 := hLK z hz b
      rwa [hb, norm_zero, mul_zero, norm_le_zero_iff] at h1)
  have ha0 (z : ℂ) (hz : z ∈ U) : 0 < a z :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (ha1 z hz)) (sq_nonneg K)
  set c : ℂ → ℂ := fun z => (a z)⁻¹ • Ring.inverse (gramMap (L z)) (g z) with hc
  have hcg (z : ℂ) (hz : g z = 0) : c z = 0 := by simp only [hc, hz, map_zero, smul_zero]
  have hct : tsupport c ⊆ tsupport g :=
    closure_mono fun z hz hgz => hz (hcg z hgz)
  have hcs : ContDiff ℝ ∞ c := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · have hz' := hU.mem_nhds hz
      have h1 : ContDiffAt ℝ ∞ (Ring.inverse : (ℂ →L[ℝ] ℂ) → ℂ →L[ℝ] ℂ) (gramMap (L z)) :=
        contDiffAt_clm_ringInverse ℝ (hLi z hz).unit
      have h2 : ContDiffAt ℝ ∞ (fun z => Ring.inverse (gramMap (L z))) z :=
        h1.comp z (f := fun z => gramMap (L z))
          (contDiff_gramMap.contDiffAt.comp z (hL.contDiffAt hz'))
      exact ((ha.contDiffAt hz').inv (ha0 z hz).ne').smul (h2.clm_apply hg.contDiff.contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        ((isClosed_tsupport g).isOpen_compl.mem_nhds fun h1 => hz (hg.tsupport_subset h1))
          fun x hx => hcg x (image_eq_zero_of_notMem_tsupport hx))
  refine ⟨c, ⟨hcs, hg.hasCompactSupport.mono' (subset_closure.trans hct),
    hct.trans hg.tsupport_subset⟩, hct, fun z hz => ⟨fun b => ?_, ?_⟩⟩
  · simp only [hc, map_smul, real_inner_smul_left]
    rw [inner_apply_inverse (hLi z hz), mul_right_comm, inv_mul_cancel₀ (ha0 z hz).ne', one_mul]
  · have h1 := norm_apply_inverse_le (hLi z hz) (sq_nonneg K) (hLK z hz) (g z)
    have h2 : (a z)⁻¹ ≤ K ^ 2 := (inv_le_iff_one_le_mul₀ (ha0 z hz)).2 (ha1 z hz)
    have h3 : ‖L z (c z)‖ ^ 2 * a z =
        (a z)⁻¹ * ‖L z (Ring.inverse (gramMap (L z)) (g z))‖ ^ 2 := by
      simp only [hc, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ha0 z hz).le)]
      have := (ha0 z hz).ne'
      field_simp
    rw [h3]
    exact (mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _)
      (sq_nonneg K)).trans_eq (by ring)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

section

variable {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
  {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η)

include hη

/-- Normal fields have smooth coordinates. -/
private theorem exists_coordinates (hC : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
      ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (hK : 0 ≤ K) (hU : IsOpen U) (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U)
    (hFΩ : ∀ z ∈ U, F z ∈ interior Ω) (hk : ContDiffOn ℝ ∞ k U) (hki : ∀ z ∈ U, k z ∈ immersive)
    (hηk : ∀ z ∈ U, ∃ b, k z b = η (F z).1 (F z).2) (hηΩ : closure
      ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ Function.support fun p : ℝ × Y => η p.1 p.2) ⊆ Ω) :
    ∃ f : ℂ → ℂ, ContDiffOn ℝ ∞ f U ∧ (∀ z ∈ U, η (F z).1 (F z).2 = k z (f z)) ∧
      ∀ Q ⊆ U, IsCompact Q →
        ∫ z in Q, ‖f z‖ ^ 2 ≤ K * curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℂ, f = fun z => leftInv (k z) (η (F z).1 (F z).2) := ⟨_, rfl⟩
  have hfs : ContDiffOn ℝ ∞ f U := hf ▸ (AngularForm.contDiffOn_leftInv.comp hk hki).clm_apply
    (contMDiffOn_iff_contDiffOn.1 (hη.1.comp_contMDiffOn hF))
  have hfk (z : ℂ) (hz : z ∈ U) : η (F z).1 (F z).2 = k z (f z) := by
    obtain ⟨b, hb⟩ := hηk z hz
    simp only [hf, ← hb, leftInv_apply_self (hki z hz)]
  refine ⟨f, hfs, hfk, fun Q hQU hQ => ?_⟩
  obtain ⟨Q', hQ', hQQ', hQ'U⟩ := exists_compact_between hQ hU hQU
  obtain ⟨χ, hχ1, hχ0, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ) (n := ⊤)
    hQ.isClosed hQQ'
  obtain ⟨c, hc'⟩ : ∃ c : ℂ → ℂ, c = fun z => χ z • f z := ⟨_, rfl⟩
  have hc0 (z : ℂ) (hz : z ∉ Q') : c z = 0 := by simp only [hc', hχ0 z hz, zero_smul]
  have hct : tsupport c ⊆ Q' :=
    closure_minimal (Function.support_subset_iff'.2 hc0) hQ'.isClosed
  have hc1 : IsPlaneTest U c := by
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, .intro hQ' hc0, hct.trans hQ'U⟩
    by_cases hz : z ∈ U
    · exact hc' ▸ χ.contMDiff.contDiff.contDiffAt.smul (hfs.contDiffAt (hU.mem_nhds hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hQ'.isClosed.isOpen_compl.mem_nhds fun h1 => hz (hQ'U h1)) hc0)
  obtain ⟨η', _, h1, -, -, -, h3, h4, -⟩ := hC.exists_field c hc1
  have h5 (t : ℝ) (y : Y) (h5 : σ t y = 0) (h6 : η' t y ≠ 0) : (t, y) ∈ F '' tsupport c :=
    by_contra fun h7 => h6 (h4 t y h5 h7).1
  have h6 := (hC.curveIntegral_le η' h1.1.continuous (tsupport c) hc1.hasCompactSupport
    hc1.tsupport_subset h5 c (.inl fun z hz => (h3 z hz).1)).2
  have h7 : ∫ z in Q, ‖f z‖ ^ 2 ≤ ∫ z in U, ‖c z‖ ^ 2 := by
    have h7 : ∫ z in Q, ‖f z‖ ^ 2 = ∫ z in Q, ‖c z‖ ^ 2 :=
      setIntegral_congr_fun hQ.measurableSet fun z hz => by
        simp only [hc', hχ1.self_of_nhdsSet z hz, one_smul]
    have h8 : Integrable fun z => ‖c z‖ ^ 2 :=
      (hc1.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (hc1.hasCompactSupport.mono fun z hz h0 => hz (by simp [h0]))
    rw [h7]
    exact setIntegral_mono_set h8.integrableOn (ae_of_all _ fun z => sq_nonneg _)
      hQU.eventuallyLE
  refine h7.trans (h6.trans (mul_le_mul_of_nonneg_left ?_ hK))
  have h8 (x : ℝ → Y → ℍ[ℝ]) : (Function.support fun p : ℝ × Y => ‖x p.1 p.2‖ ^ 2) ⊆
      Function.support fun p : ℝ × Y => x p.1 p.2 :=
    fun p hp h0 => hp (by simp [show x p.1 p.2 = 0 from h0])
  refine curveIntegral_le hn hn1 hv hvl hv1 hσ hd hc
    ⟨h1.1.continuous.norm.pow 2, h1.2.1.mono (h8 η'), ?_⟩
    ⟨hη.1.continuous.norm.pow 2, hη.2.1.mono (h8 η),
      (closure_mono (inter_subset_inter_right _ (h8 η))).trans hηΩ⟩ fun t y h9 => ?_
  · refine (closure_minimal (t := F '' tsupport c) (fun p hp => h5 _ _ hp.1 (h8 η' hp.2))
      ?_).trans ?_
    · exact (IsCompact.image_of_continuousOn hc1.hasCompactSupport
        (hF.continuousOn.mono hc1.tsupport_subset)).isClosed
    · rintro _ ⟨z, hz, rfl⟩
      exact interior_subset (hFΩ z (hc1.tsupport_subset hz))
  · by_cases h10 : (t, y) ∈ F '' tsupport c
    · obtain ⟨z, hz, hzt⟩ := h10
      obtain ⟨rfl, rfl⟩ : t = (F z).1 ∧ y = (F z).2 :=
        ⟨(congrArg Prod.fst hzt).symm, (congrArg Prod.snd hzt).symm⟩
      have hzU := hc1.tsupport_subset hz
      have h10 : η' (F z).1 (F z).2 = χ z • η (F z).1 (F z).2 := by
        rw [(h3 z hzU).1, hfk z hzU, ← map_smul, hc']
      rw [h10, norm_smul, Real.norm_of_nonneg (hχ z).1]
      exact pow_le_pow_left₀ (mul_nonneg (hχ z).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hχ z).2) 2
    · simp only [(h4 t y h9 h10).1, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The products of a spinor with normal fields are those of a function. -/
private theorem exists_function (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U) (hFi : InjOn F U)
    (h0 : ∀ z ∈ U, σ (F z).1 (F z).2 = 0) (hk : ContDiffOn ℝ ∞ k U) {a : ℂ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (haK : ∀ z ∈ U, 0 ≤ a z ∧ a z * ‖k z‖ ^ 2 ≤ K) {Q : Set ℂ}
    (hQ : IsCompact Q) (hQU : Q ⊆ U) (h : ∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ F '' Q) :
    ∃ g, IsPlaneTest U g ∧ (∀ z ∈ U, ∀ b, ⟪η (F z).1 (F z).2, k z b⟫ * a z = ⟪g z, b⟫) ∧
      ∫ z, ‖g z‖ ^ 2 ≤ K * ∫ z in Q, ‖η (F z).1 (F z).2‖ ^ 2 * a z := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = U.indicator fun z =>
    a z • adjointCLM (k z) (η (F z).1 (F z).2) := ⟨_, rfl⟩
  have hgU (z : ℂ) (hz : z ∈ U) : g z = a z • adjointCLM (k z) (η (F z).1 (F z).2) := by
    rw [hg, indicator_of_mem hz]
  have hg0 (z : ℂ) (hz : z ∉ Q) : g z = 0 := by
    by_cases hzU : z ∈ U
    · have h1 : η (F z).1 (F z).2 = 0 := by
        by_contra h2
        obtain ⟨x, hx, hxz⟩ := h _ _ (h0 z hzU) h2
        exact hz (hFi (hQU hx) hzU hxz ▸ hx)
      rw [hgU z hzU, h1, map_zero, smul_zero]
    · rw [hg, indicator_of_notMem hzU]
  have hηs : ContDiffOn ℝ ∞ (fun z => η (F z).1 (F z).2) U :=
    contMDiffOn_iff_contDiffOn.1 (hη.1.comp_contMDiffOn hF)
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ U
    · have h1 : ContDiffOn ℝ ∞ (fun z => a z • adjointCLM (k z) (η (F z).1 (F z).2)) U :=
        ha.smul (((adjointCLM (E := ℂ) (V := ℍ[ℝ])).contDiff.comp_contDiffOn hk).clm_apply hηs)
      exact (h1.contDiffAt (hU.mem_nhds hz)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.mem_nhds hz) hgU)
    · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (hQ.isClosed.isOpen_compl.mem_nhds fun h1 => hz (hQU h1)) hg0)
  refine ⟨g, ⟨hgs, .intro hQ hg0, (closure_minimal (Function.support_subset_iff'.2 hg0)
    hQ.isClosed).trans hQU⟩, fun z hz b => ?_, ?_⟩
  · rw [hgU z hz, real_inner_smul_left, adjointCLM_apply, ContinuousLinearMap.adjoint_inner_left,
      mul_comm]
  · have h1 : ∫ z, ‖g z‖ ^ 2 = ∫ z in Q, ‖g z‖ ^ 2 :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hg0 z hz]).symm
    rw [h1, ← integral_const_mul]
    refine setIntegral_mono_on ((hgs.continuous.norm.pow 2).continuousOn.integrableOn_compact hQ)
      ((((hηs.continuousOn.norm.pow 2).mul ha.continuousOn).mono hQU).integrableOn_compact
        hQ |>.const_mul K) hQ.measurableSet fun z hz => ?_
    obtain ⟨h2, h3⟩ := haK z (hQU hz)
    have h4 : ‖adjointCLM (k z) (η (F z).1 (F z).2)‖ ≤ ‖k z‖ * ‖η (F z).1 (F z).2‖ := by
      have h4 := (adjointCLM (k z)).le_opNorm (η (F z).1 (F z).2)
      rwa [adjointCLM_apply, LinearIsometryEquiv.norm_map] at h4
    rw [hgU z (hQU hz), norm_smul, Real.norm_of_nonneg h2]
    calc (a z * ‖adjointCLM (k z) (η (F z).1 (F z).2)‖) ^ 2
        ≤ (a z * (‖k z‖ * ‖η (F z).1 (F z).2‖)) ^ 2 := by gcongr
      _ = a z * ‖k z‖ ^ 2 * (‖η (F z).1 (F z).2‖ ^ 2 * a z) := by ring
      _ ≤ K * (‖η (F z).1 (F z).2‖ ^ 2 * a z) :=
          mul_le_mul_of_nonneg_right h3 (mul_nonneg (sq_nonneg _) h2)

end

/-- **Products in a chart** of a holomorphic curve. -/
theorem IsSurfaceChart.exists_isDualChart {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y}
    {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsSurfaceChart he v K U F E A A' C)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
    (hd : IsRetraction e σ d foot R)
    (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ], ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖)) (hK : 1 ≤ K)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    (hk' : ∀ z ∈ U, ∀ (b : ℂ) (h : ℍ[ℝ]),
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h →
        h * k' z b = imQ (v (F z).1 (F z).2) * derivMap e σ (F z) (E z b)) :
    ∃ a, IsDualChart he u v σ d foot Ω (K ^ 6) U F (fun z => (derivMap e σ (F z)).comp (E z)) k'
      a := by
  have hFs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U := IsSurfaceChart.contMDiffOn hF
  have hp (z : ℂ) (hz : z ∈ U) := hF.isCurvePoint hu hu0 hv hv1 hσ h0 hz
  set M := surfaceMap he F E with hM
  set k : ℂ → ℂ →L[ℝ] ℍ[ℝ] := fun z => (derivMap e σ (F z)).comp (E z) with hk
  have hkn : k = fun z => chartNormal (derivMap e σ (F z)) (M z) :=
    funext fun z => by rw [hk, chartNormal, hM, surfaceMap, ContinuousLinearMap.coprod_comp_inr]
  have hkc (z : ℂ) (hz : z ∈ U) :
      k' z = chartConormal (v (F z).1 (F z).2) (derivMap e σ (F z)) (M z) := by
    ext1 b
    refine mul_left_cancel₀ (hp z hz).apply_one_ne_zero ?_
    rw [hk' z hz b _ (hF.mfderiv_eq hz 1), (hp z hz).mul_chartConormal]
    exact congrArg _ (DFunLike.congr_fun (congrFun hkn z) b)
  obtain ⟨k₀, hC, hk₀⟩ := hF.exists_isCurveChart hu hu0 hv hv1 hσ hd hc hK h0
  have hk₀' (z : ℂ) (hz : z ∈ U) : k₀ z = k' z := by
    ext1 b
    refine mul_left_cancel₀ (hp z hz).apply_one_ne_zero ?_
    rw [hk' z hz b _ (hF.mfderiv_eq hz 1), hk₀ z hz b _ (hF.mfderiv_eq hz 1)]
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  -- the density of the area
  set a : ℂ → ℝ := fun z => √(‖M z (1, 0)‖ ^ 2 * ‖M z (I, 0)‖ ^ 2 -
    ⟪M z (1, 0), M z (I, 0)⟫ ^ 2) with ha
  have ha1 (z : ℂ) (hz : z ∈ U) : 1 ≤ K ^ 2 * a z := (hp z hz).sqrt_bounds.1
  have ha2 (z : ℂ) (hz : z ∈ U) : a z ≤ K ^ 2 := (hp z hz).sqrt_bounds.2
  have has : ContDiffOn ℝ ∞ a U := by
    have h1 (b : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun z => M z b) U :=
      hF.contDiffOn_surfaceMap.clm_apply contDiffOn_const
    refine ((((h1 _).norm_sq ℝ).mul ((h1 _).norm_sq ℝ)).sub
      (((h1 _).inner ℝ (h1 _)).pow 2)).sqrt fun z hz h2 => ?_
    have h3 := ha1 z hz
    simp only [ha, h2, Real.sqrt_zero, mul_zero] at h3
    linarith
  have hks : ContDiffOn ℝ ∞ k U := hkn ▸ hF.contDiffOn_chartNormal hσ
  have hks' : ContDiffOn ℝ ∞ k' U :=
    (hF.contDiffOn_chartConormal hu hu0 hv hv1 hσ h0).congr hkc
  have hcI {φ : ℝ → Y → ℝ} (hφ : Continuous fun p : ℝ × Y => φ p.1 p.2) {Q : Set ℂ}
      (hQ : IsCompact Q) (hQU : Q ⊆ U) (h : ∀ t y, σ t y = 0 → φ t y ≠ 0 → (t, y) ∈ F '' Q) :
      curveIntegral e σ foot φ = ∫ z in Q, φ (F z).1 (F z).2 * a z :=
    curveIntegral_eq_integral hu hu0 hv hv1 hσ hd hc hF.isOpen hQ hQU hFs hF.injOn h0
      (fun z hz => ⟨hF.mfderiv_eq hz 1, hF.mfderiv_eq hz I, hF.linearIndependent_surfaceMap hz⟩)
      hφ h
  have hLK (z : ℂ) (hz : z ∈ U) (b : ℂ) : ‖b‖ ≤ K ^ 2 * ‖k z b‖ := by
    rw [hkn]
    exact ((hp z hz).norm_chartNormal b).1.trans
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) (norm_nonneg _))
  have hLK' (z : ℂ) (hz : z ∈ U) (b : ℂ) : ‖b‖ ≤ K ^ 2 * ‖k' z b‖ := by
    rw [hkc z hz]
    exact ((hp z hz).norm_chartConormal b).1
  refine ⟨a, hF.isOpen, hF.injOn, fun z hz => (h0 z hz).2, fun z hz h h' h1 h2 => ?_,
    fun φ hφ Q hQ hQU h => hcI hφ hQ hQU h,
    fun η hη hηv hηΩ => ?_, fun η hη Q hQ hQU h => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · rw [injective_tangentVector he (h1.symm.trans (hF.mfderiv_eq hz 1)),
      injective_tangentVector he (h2.symm.trans (hF.mfderiv_eq hz I))]
  · exact exists_coordinates hη hC hn hn1 hv hvl hv1 hσ hd hc (by positivity) hF.isOpen
      hFs (fun z hz => (h0 z hz).1) hks (fun z hz => mem_immersive_of_injective
        ((injective_iff_map_eq_zero _).2 fun b hb => by
          have h1 := hLK z hz b
          rwa [hb, norm_zero, mul_zero, norm_le_zero_iff] at h1))
      (fun z hz => by
        obtain ⟨b, -, hb⟩ := (hp z hz).exists_chartNormal_eq (hηv (F z).1 (F z).2)
        exact ⟨b.2, by rw [hkn, ← hb]⟩) hηΩ
  · rw [hcI (hη.1.continuous.norm.pow 2) hQ hQU fun t y h1 h2 => h t y h1 fun h3 =>
      h2 (by simp [h3])]
    refine exists_function hη hF.isOpen hFs hF.injOn (fun z hz => (h0 z hz).2) hks has
      (fun z hz => ⟨Real.sqrt_nonneg _, ?_⟩) hQ hQU h
    have h1 : ‖k z‖ ≤ K := (k z).opNorm_le_bound (by positivity) fun b => by
      rw [hkn]
      exact ((hp z hz).norm_chartNormal b).2
    have h2 : ‖k z‖ ^ 2 ≤ K ^ 2 := by gcongr
    calc a z * ‖k z‖ ^ 2 ≤ K ^ 2 * K ^ 2 :=
          mul_le_mul (ha2 z hz) h2 (sq_nonneg _) (sq_nonneg K)
      _ = K ^ 4 := by ring
      _ ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  · obtain ⟨c, hc1, hct, hc2⟩ := exists_isPlaneTest_inner hF.isOpen hks hLK has ha1 hg
    obtain ⟨s, _, h1, -, h2, -, h3, h4, -⟩ := hC.exists_field c hc1
    refine ⟨s, h1, h2, fun t y h5 h6 => (h4 t y h5 fun h7 => h6 (image_mono hct h7)).1,
      fun z hz b => ?_⟩
    rw [(h3 z hz).1]
    exact (hc2 z hz).1 b
  · obtain ⟨c, hc1, hct, hc2⟩ := exists_isPlaneTest_inner hF.isOpen hks' hLK' has ha1 hg
    obtain ⟨w, h1, h2, h3, h4⟩ := hC.exists_conormal c hc1
    have h5 (t : ℝ) (y : Y) (h5 : σ t y = 0) (h6 : (t, y) ∉ F '' tsupport g) : w t y = 0 :=
      h4 t y h5 fun h7 => h6 (image_mono hct h7)
    refine ⟨w, h1, h2, h5, fun z hz b => ?_, fun Ω' hΩ' => ?_, ?_⟩
    · rw [h3 z hz, hk₀' z hz]
      exact (hc2 z hz).1 b
    · obtain ⟨C₁, hC0, hC₁⟩ := exists_norm_le_discMap hc
      refine isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC₁ h1.1
        (IsCompact.image_of_continuousOn hg.hasCompactSupport
          (hFs.continuousOn.mono hg.tsupport_subset)) ?_
        (fun t y h6 h7 => by_contra fun h8 => h7 (h5 t y h6 h8)) hΩ'
      rintro _ ⟨z, hz, rfl⟩
      have h6 := h0 z (hg.tsupport_subset hz)
      exact hσ.mem_regularSet hn1 hv1 (interior_subset h6.1) h6.2
    · rw [hcI (h1.1.continuous.norm.pow 2) hg.hasCompactSupport hg.tsupport_subset
        fun t y h6 h7 => by_contra fun h8 => h7 (by simp [h5 t y h6 h8]), ← integral_const_mul]
      have h6 : Integrable fun z => K ^ 6 * ‖g z‖ ^ 2 :=
        ((hg.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (hg.hasCompactSupport.mono fun z hz h0 => hz (by simp [h0]))).const_mul _
      refine (setIntegral_mono_on ?_ h6.integrableOn (isClosed_tsupport g).measurableSet
        fun z hz => ?_).trans (setIntegral_le_integral h6 (ae_of_all _ fun z => by positivity))
      · have h7 : ContinuousOn (fun z => w (F z).1 (F z).2) U :=
          h1.1.continuous.comp_continuousOn hFs.continuousOn
        exact (((h7.norm.pow 2).mul has.continuousOn).mono
          hg.tsupport_subset).integrableOn_compact hg.hasCompactSupport
      · have hzU := hg.tsupport_subset hz
        rw [h3 z hzU, hk₀' z hzU]
        exact (hc2 z hzU).2

end SeibergWitten.VortexSurface
