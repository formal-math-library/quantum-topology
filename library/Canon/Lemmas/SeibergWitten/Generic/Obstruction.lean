/-
The linearised equations in the slice and the closed perturbations together have dense range at an
irreducible monopole.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.Generic.GaugeKernel
import Canon.Lemmas.SeibergWitten.Generic.SliceMap
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation
import Canon.Lemmas.SeibergWitten.Generic.UniqueContinuation.Basic

/-!
# The obstruction space

Let `f = (ψ, a)` be a smooth monopole with `ψ` not identically zero on a connected closed
three-manifold.  A square integrable triple `w` with function of mean zero that is orthogonal to
the image of the linearised equations in the slice and to all co-closed one-forms vanishes: it is
smooth and solves the linearised equations, its function vanishes and its one-form is exact, say
`2 dk`; then its spinor differs from that of the gauge direction of `k` by a harmonic spinor which
is a multiple of `ψ n` where `ψ` does not vanish, so by unique continuation `w` is a gauge
direction, and these are in the image.

## Main result

* `SeibergWitten.ae_eq_zero_of_orthogonal_slice_of_orthogonal_closed`.
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold
open Manifold.FrameHodge
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- Where the polarised quadratic map of `ψ` and `χ` vanishes and `ψ` does not, `χ` is a real
multiple of `ψ n`. -/
theorem eq_smul_of_quadraticPolar_eq_zero (n : Fin 3 → ℝ) (ψ χ : ℍ[ℝ])
    (h : ∀ k : Fin 3, (quadraticPolar n ψ χ (Pi.single k 1)).im = 0) (hz : ψ * imQ n ≠ 0) :
    χ = (⟪χ, ψ * imQ n⟫ / ⟪ψ * imQ n, ψ * imQ n⟫) • (ψ * imQ n) := by
  set z := ψ * imQ n with hzdef
  have hk : ∀ k : Fin 3, (imQ (Pi.single k 1) * z * star χ).re = 0 := fun k => by
    have h1 := h k
    rw [quadraticPolar_im] at h1
    fin_cases k <;>
      simp [hzdef, spinorInner, spinorSMul, clifford, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 ⊢ <;>
      linarith
  have hr : z * star χ = ((⟪χ, z⟫ : ℝ) : ℍ[ℝ]) := by
    have h1 := hk 0
    have h2 := hk 1
    have h3 := hk 2
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h1 h2 h3
    ext <;> simp [Quaternion.inner_def] <;> linarith
  have hn : ⟪z, z⟫ ≠ 0 := fun h0 => hz (inner_self_eq_zero.1 h0)
  have h2 := congrArg (fun q => star (star z * q)) hr
  simp only [star_mul, star_star, Quaternion.star_coe] at h2
  rw [mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
    ← real_inner_self_eq_norm_mul_norm, Quaternion.mul_coe_eq_smul,
    Quaternion.coe_mul_eq_smul] at h2
  rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hn, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The symbol in the slice at the jet of a function alone is its gauge direction. -/
theorem sliceSymbol_function (x : M) (p : C₇) (k : ℝ) (dk : Fin 3 → ℝ) :
    sliceSymbol he u x p (((0, 0, k) : V₈), fun i => (0, 0, dk i)) =
      (k • (p.1 * imQ (direction he u x)), (2 : ℝ) • dk, 0) := by
  have h := linearizationSymbol_function_jet (u := u) he x (0 : C₇) k dk
  simp only [Prod.fst_zero, Prod.snd_zero] at h
  rw [sliceSymbol, linearizationSymbol_function_jet he x p k dk, h]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The symbol in the slice on a smooth triple differs from the linearised operator in the
function. -/
theorem sliceSymbol_eq_linearizedValue (f : M → C₇) (b : M → V₈) (x : M) :
    sliceSymbol he u x (f x) (b x, fun i => frameDeriv e i b x) =
      linearizedValue he u f b x - (linearizationCross (direction he u x) (f x) (b x) -
        pairProj (linearizationCross (direction he u x) (f x) (b x))) := by
  rw [sliceSymbol_eq, linearizedValue, linearizationSymbol_eq_add_cross he u x (f x).1 (f x).2]
  simp only [Prod.mk.eta]
  abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
include hu in
/-- The part of the potential in the function, moved to the other factor. -/
theorem inner_sub_pairProj_cross (x : M) (c : C₇) (v b : V₈) :
    ⟪tripleEquiv v, tripleEquiv (linearizationCross (direction he u x) c b -
        pairProj (linearizationCross (direction he u x) c b))⟫ =
      ⟪potentialAt (direction he u x) c (v - pairProj v), tripleEquiv b⟫ := by
  rw [inner_potentialAt he hu x, potentialAt_apply, inner_tripleEquiv 0, inner_tripleEquiv 0]
  simp [spinorInner]

include hu in
/-- **Regularity of the obstructions.** -/
theorem exists_contMDiff_ae_eq_of_orthogonal_slice (hE : finrank ℝ E = 3) {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) (w : Lp TripleSpace 2 (frameVolume e))
    (horth : ∀ J : ↥(frameSobolevJets V₈ he),
      ∫ x, ⟪w x, tripleEquiv (sliceSymbol he u x (f x) (J.1 x))⟫ ∂frameVolume e = 0) :
    ∃ v : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ v ∧ ∀ᵐ x ∂frameVolume e, w x = tripleEquiv (v x) := by
  have := isFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  set B : M → C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace := fun x => potentialAt (direction he u x)
  have hB : ContMDiff I 𝓘(ℝ, C₇ →L[ℝ] V₈ →L[ℝ] TripleSpace) ∞ B := contMDiff_potentialAt he hu
  have hsym : ∀ x c v w, ⟪B x c v, tripleEquiv w⟫ = ⟪tripleEquiv v, B x c w⟫ :=
    fun x => inner_potentialAt he hu x
  set A : M → V₈ →L[ℝ] TripleSpace :=
    fun x => B x (f x) ∘L (ContinuousLinearMap.id ℝ V₈ - pairProj)
  have hA : ContMDiff I 𝓘(ℝ, V₈ →L[ℝ] TripleSpace) ∞ A :=
    ((ContinuousLinearMap.compL ℝ V₈ V₈ TripleSpace).flip
      (ContinuousLinearMap.id ℝ V₈ - pairProj)).contMDiff.comp (hB.clm_apply hf)
  set v₀ : M → V₈ := fun x => tripleEquiv.symm (w x)
  have hv : MemLp v₀ 2 (frameVolume e) :=
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈).comp_memLp' (Lp.memLp w)
  have hc4 : MemLp f 4 (frameVolume e) :=
    hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hweak : ∀ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b →
      ∫ x, ⟪tripleEquiv (v₀ x),
          operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) + B x (f x) (b x)⟫
        ∂frameVolume e = ∫ x, ⟪A x (v₀ x), tripleEquiv (b x)⟫ ∂frameVolume e := by
    intro b hb
    have i1 : Integrable (fun x => ⟪tripleEquiv (v₀ x),
        operatorZeroAt he u x (b x, fun i => frameDeriv e i b x) + B x (f x) (b x)⟫)
        (frameVolume e) := by
      obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
        (tripleEquiv.continuous.comp (contMDiff_linearizedValue he hu hf hb).continuous).continuousOn
      have hw : Integrable (fun x => tripleEquiv (v₀ x)) (frameVolume e) :=
        ((tripleEquiv : V₈ →L[ℝ] TripleSpace).comp_memLp' hv).integrable one_le_two
      refine ((hw.norm.mul_const R).mono' ?_ (ae_of_all _ fun x => ?_))
      · refine hw.1.inner (((tripleEquiv.continuous.comp
          (contMDiff_linearizedValue he hu hf hb).continuous).congr fun x => ?_).aestronglyMeasurable)
        exact tripleEquiv_linearizedValue he u f b x
      · rw [← tripleEquiv_linearizedValue]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hR x (mem_univ x)) (norm_nonneg _))
    have i2 : Integrable (fun x => ⟪A x (v₀ x), tripleEquiv (b x)⟫) (frameVolume e) := by
      obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
        (tripleEquiv.continuous.comp hb.continuous).continuousOn
      have hg := (memLp_clm_field hA.continuous hv).integrable one_le_two
      exact (hg.norm.mul_const R).mono' (hg.1.inner
        (tripleEquiv.continuous.comp hb.continuous).aestronglyMeasurable) (ae_of_all _ fun x =>
          (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hR x (mem_univ x)) (norm_nonneg _)))
    rw [← sub_eq_zero, ← integral_sub i1 i2, ← horth (smoothJet he hb)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_smoothJet he hb] with x hx
    have hw : w x = tripleEquiv (v₀ x) := (tripleEquiv.apply_symm_apply _).symm
    rw [hx, hw, sliceSymbol_eq_linearizedValue, map_sub tripleEquiv (linearizedValue he u f b x),
      inner_sub_right, ← tripleEquiv_linearizedValue, inner_sub_pairProj_cross he hu]
    rfl
  obtain ⟨J, hJ, hJ'⟩ := exists_jet_of_weakSolution he hu hE hB hsym hc4 hv
    (memLp_clm_field hA.continuous hv) hweak
  have hJ'' : ∀ᵐ x ∂frameVolume e,
      operatorZeroAt he u x (J.1 x) + B x (f x) (J.1 x).1 = A x (J.1 x).1 := by
    filter_upwards [hJ, hJ'] with x h1 h2
    rw [h2, h1]
  have hk : ∀ k, MemFrameL2Sobolev he (k + 1) fun x => (J.1 x).1 := fun k => by
    induction k with
    | zero => exact memFrameL2Sobolev_one_jet J
    | succ k ih =>
      exact memFrameL2Sobolev_succ_of_solution he hu hE hB hsym (k + 1)
        (memFrameL2Sobolev_of_contMDiff he _ hf) (ih.clm_field hA) J hJ''
  obtain ⟨v, hv', hv''⟩ := SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev he
    fun k => (hk k).of_succ
  refine ⟨v, hv', ?_⟩
  filter_upwards [hJ, hv''] with x h1 h2
  rw [← h2, h1]
  exact (tripleEquiv.apply_symm_apply _).symm

include hu in
/-- **The equations of a smooth obstruction.** -/
theorem linearizedValue_eq_of_orthogonal_slice (hE : finrank ℝ E = 3) {f : M → C₇}
    (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f) {v : M → V₈} (hv : ContMDiff I 𝓘(ℝ, V₈) ∞ v)
    (horth : ∀ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b → ∫ x, ⟪tripleEquiv (v x),
      tripleEquiv (sliceSymbol he u x (f x) (b x, fun i => frameDeriv e i b x))⟫ ∂frameVolume e = 0)
    (x : M) :
    linearizedValue he u f v x =
      linearizationCross (direction he u x) (f x) (v x - pairProj (v x)) := by
  have := isOpenPosMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g (frameVolume e) := fun hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set b : M → V₈ := fun y => linearizedValue he u f v y -
    linearizationCross (direction he u y) (f y) (v y - pairProj (v y))
  have hb : ContMDiff I 𝓘(ℝ, V₈) ∞ b := (contMDiff_linearizedValue he hu hf hv).sub
    (((contMDiff_linearizationCross_direction he hu).clm_apply hf).clm_apply
      (hv.sub (pairProj.contMDiff.comp hv)))
  have hL := (tripleEquiv.continuous.comp (contMDiff_linearizedValue he hu hf hv).continuous)
  have hK : Continuous fun y =>
      potentialAt (direction he u y) (f y) (v y - pairProj (v y)) :=
    (((contMDiff_potentialAt he hu).clm_apply hf).clm_apply
      (hv.sub (pairProj.contMDiff.comp hv))).continuous
  have hbt := tripleEquiv.continuous.comp hb.continuous
  have hsq : ∫ y, ⟪tripleEquiv (b y), tripleEquiv (b y)⟫ ∂frameVolume e = 0 := by
    rw [← horth b hb]
    simp only [sliceSymbol_eq_linearizedValue, map_sub tripleEquiv (linearizedValue he u f b _),
      inner_sub_right, inner_sub_pairProj_cross he hu]
    have i1 : Integrable (fun y => ⟪tripleEquiv (v y), tripleEquiv (linearizedValue he u f b y)⟫)
        (frameVolume e) := hint ((tripleEquiv.continuous.comp hv.continuous).inner
      (tripleEquiv.continuous.comp (contMDiff_linearizedValue he hu hf hb).continuous))
    have i2 : Integrable (fun y => ⟪potentialAt (direction he u y) (f y) (v y - pairProj (v y)),
        tripleEquiv (b y)⟫) (frameVolume e) := hint (hK.inner hbt)
    have i3 : Integrable (fun y => ⟪tripleEquiv (linearizedValue he u f v y), tripleEquiv (b y)⟫)
        (frameVolume e) := hint (hL.inner hbt)
    rw [integral_sub i1 i2, ← integral_inner_linearizedValue he hu hf hE hv hb,
      ← integral_sub i3 i2]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [potentialAt_apply, ← inner_sub_left, ← map_sub]
    rfl
  have hz := congrFun (((hbt.inner hbt).ae_eq_iff_eq _ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (fun y => real_inner_self_nonneg)
      (hint (hbt.inner hbt))).1 hsq)) x
  exact sub_eq_zero.1
    (tripleEquiv.injective ((inner_self_eq_zero.1 hz).trans (map_zero tripleEquiv).symm))

/-- A one-form orthogonal to the co-closed ones is exact. -/
theorem exists_frameDeriv_eq_of_orthogonal_closed {β : M → Fin 3 → ℝ}
    (hβ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ β)
    (horth : ∀ κ : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ κ →
      (∀ x, codifferential he (fun i y => κ y i) x = 0) →
      ∫ x, ∑ l, β x l * κ x l ∂frameVolume e = 0) :
    ∃ r : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ r ∧ ∀ x l, β x l = frameDeriv e l r x := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ :=
    exists_signature_decomposition_smooth he (y := fun x => imQCLM (β x)) (contMDiff_imQCLM hβ)
  obtain ⟨-, hh⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq
  have hr : ContMDiff I 𝓘(ℝ) ∞ fun y => reCoord (p y) := reCoord.contMDiff.comp hp
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => imCoords (p x) := imCoords.contMDiff.comp hp
  set z : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => imCoords (p y) i) k x
  have hz : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ z := contMDiff_frameCurl_pi he hc
  have hdr := contMDiff_frameDeriv_pi he hr
  set h := fun x => imCoords (q x)
  obtain ⟨hhs, -, hhd⟩ := (mem_harmonicForms he).1 hh
  have hsum : ∀ x k, frameDeriv e k (fun y => reCoord (p y)) x + z x k + h x k = β x k :=
    fun x k => by
      have h1 := congrArg (imCoord k) (hpq x)
      rwa [map_add, imCoord_signature he (hp.mdifferentiableAt (by simp)), imCoord_imQCLM] at h1
  have h1 := horth z hz (codifferential_frameCurl he hc)
  have h2 := horth h hhs hhd
  have h3 := integral_sum_frameCurl_mul_eq_zero he hc hdr fun k y => frameCurl_frameDeriv he hr k y
  have h4 : ∫ x, ∑ l, frameDeriv e l (fun y => reCoord (p y)) x * h x l ∂frameVolume e = 0 := by
    have hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => mk (reCoord (p y)) 0 := contMDiff_mk_zero hr
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
      ((integral_inner_signature he hs (contMDiff_imQCLM hhs)).symm.trans ?_)
    · simp only [signature_mk_zero he (hr.mdifferentiableAt (by simp))]
      rw [inner_eq_coord]
      simp
    · simp [(contMDiff_and_signature_eq_zero hh).2]
  have hint : ∀ {a b : M → Fin 3 → ℝ}, Continuous a → Continuous b →
      Integrable (fun x => ∑ k, a x k * b x k) (frameVolume e) := fun ha hb =>
    (continuous_finsetSum _ fun k _ => ((continuous_apply k).comp ha).mul
      ((continuous_apply k).comp hb)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set d : M → Fin 3 → ℝ := fun x l => frameDeriv e l (fun y => reCoord (p y)) x
  have h0 : ∀ x, imQCLM (β x - d x) = 0 := eq_zero_of_integral_inner_self he
    (imQCLM.continuous.comp (hβ.continuous.sub hdr.continuous)) (by
      have e1 : (fun x => ⟪imQCLM (β x - d x), imQCLM (β x - d x)⟫) = fun x =>
          ∑ k, β x k * z x k - ∑ k, z x k * d x k +
            (∑ k, β x k * h x k - ∑ k, d x k * h x k) := by
        funext x
        simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Pi.sub_apply]
        exact Finset.sum_congr rfl fun k _ => by simp only [d]; rw [← hsum x k]; ring
      have i1 : Integrable (fun x => ∑ k, β x k * z x k - ∑ k, z x k * d x k) (frameVolume e) :=
        (hint hβ.continuous hz.continuous).sub (hint hz.continuous hdr.continuous)
      have i2 : Integrable (fun x => ∑ k, β x k * h x k - ∑ k, d x k * h x k) (frameVolume e) :=
        (hint hβ.continuous hhs.continuous).sub (hint hdr.continuous hhs.continuous)
      rw [e1, integral_add i1 i2, integral_sub (hint hβ.continuous hz.continuous)
          (hint hz.continuous hdr.continuous), integral_sub (hint hβ.continuous hhs.continuous)
          (hint hdr.continuous hhs.continuous), h1, h2, h3, h4]
      simp)
  refine ⟨_, hr, fun x l => ?_⟩
  simpa [d, sub_eq_zero] using congrArg (imCoord l) (h0 x)

variable {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  (hη : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => η x ![e i x, e j x])
  {f : M → C₇} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
  (hf0 : ∀ x, seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x) = 0)

include hu hη hf hf0 in
/-- **A smooth pair in the kernel of the linearised equations with exact one-form is a gauge
direction.** -/
theorem exists_gaugeDirectionField_eq [PreconnectedSpace M] (hE : finrank ℝ E = 3)
    {x₀ : M} (hx₀ : (f x₀).1 ≠ 0) {v : M → C₇} (hv : ContMDiff I 𝓘(ℝ, C₇) ∞ v)
    (hv0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (v x, fun i => frameDeriv e i v x))) = 0)
    {r : M → ℝ} (hr : ContMDiff I 𝓘(ℝ) ∞ r) (hvr : ∀ x l, (v x).2 l = frameDeriv e l r x) :
    ∃ j : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ j ∧ ∀ x, v x = gaugeDirectionField he u f j x := by
  have hn1 := fun x => direction_sq_add_sq_add_sq he u (hu.2 x)
  set n := direction he u with hndef
  have hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n := contMDiff_direction he u hu.1 hu.2
  set k : M → ℝ := fun x => (1 / 2 : ℝ) * r x
  have hk : ContMDiff I 𝓘(ℝ) ∞ k :=
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).contMDiff.comp hr
  have hdk : ∀ x l, frameDeriv e l k x = (1 / 2 : ℝ) * frameDeriv e l r x := fun x l =>
    frameDeriv_clm_apply e l ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (hr.mdifferentiableAt (by simp))
  -- the spinor `m = ψ n` of the constant function
  set m : M → ℍ[ℝ] := fun x => (f x).1 * imQ (n x)
  have hm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ m := contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf) (imQCLM.contMDiff.comp hdir)
  set χ : M → ℍ[ℝ] := fun x => (v x).1 - k x • m x
  have hχ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ χ :=
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hv).sub (hk.smul hm)
  set inl : ℍ[ℝ] →L[ℝ] C₇ := ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)
  have hspin : ∀ (z : M → ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ z → ∀ x,
      tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
        (pairJetToTriple (inl (z x), fun i => frameDeriv e i (fun y => inl (z y)) x))) = 0 →
      dirac he u x (f x).2 (z x) (fun i => frameDeriv e i z x) = 0 ∧
        ∀ l, (quadraticPolar (n x) (f x).1 (z x) (Pi.single l 1)).im = 0 := by
    intro z hz x h
    rw [show (fun i => frameDeriv e i (fun y => inl (z y)) x) = fun i => inl (frameDeriv e i z x) from
      funext fun i => frameDeriv_clm_apply e i inl (hz.mdifferentiableAt (by simp))] at h
    simp only [inl, ContinuousLinearMap.inl_apply, pairJetToTriple_apply] at h
    refine ⟨?_, fun l => ?_⟩
    · simpa [linearizationSymbol, linearizationSpinor, clifford, spinorSMul,
        show imQ (0 : Fin 3 → ℝ) = 0 from map_zero imQCLM] using congrArg Prod.fst h
    · simpa [linearizationSymbol, linearizationForm, hndef] using congrFun (congrArg Prod.snd h) l
  set G := gaugeDirectionField he u f k
  have hG : ContMDiff I 𝓘(ℝ, C₇) ∞ G := contMDiff_gaugeDirectionField he hu hf hk
  have hsplit : v = fun x => G x + inl (χ x) := funext fun x => by
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp [G, gaugeDirectionField, inl, χ, m, hndef]
    · simp [G, gaugeDirectionField, inl, hdk, hvr]
  have hLχ : ∀ x, dirac he u x (f x).2 (χ x) (fun i => frameDeriv e i χ x) = 0 ∧
      ∀ l, (quadraticPolar (n x) (f x).1 (χ x) (Pi.single l 1)).im = 0 := fun x => by
    refine hspin χ hχ x ?_
    have h := hv0 x
    rw [hsplit] at h
    have hJ : ((G x + inl (χ x), fun i => frameDeriv e i (fun y => G y + inl (χ y)) x) :
          C₇ × (Fin 3 → C₇)) =
        (G x, fun i => frameDeriv e i G x) + (inl (χ x), fun i => frameDeriv e i (fun y => inl (χ y)) x) :=
      Prod.ext rfl (funext fun i => frameDeriv_fun_add e i (hG.mdifferentiableAt (by simp))
        ((inl.contMDiff.comp hχ).mdifferentiableAt (by simp)))
    rw [hJ, map_add, linearizationSymbol_add, map_add,
      tripleToPair_linearizationSymbol_gaugeDirectionField he hu hη hf hf0 hE hk, zero_add] at h
    exact h
  have hLm : ∀ x, dirac he u x (f x).2 (m x) (fun i => frameDeriv e i m x) = 0 := fun x => by
    refine (hspin m hm x ?_).1
    have hfun : (fun y => inl (m y)) = gaugeDirectionField he u f fun _ => 1 := funext fun y => by
      refine Prod.ext ?_ ?_
      · simp [gaugeDirectionField, inl, m, hndef]
      · funext l
        simp [gaugeDirectionField, inl, frameDeriv_fun_const]
    rw [show inl (m x) = gaugeDirectionField he u f (fun _ => 1) x from congrFun hfun x, hfun]
    exact tripleToPair_linearizationSymbol_gaugeDirectionField he hu hη hf hf0 hE contMDiff_const x
  -- the ratio near `x₀`
  have hm0 : m x₀ ≠ 0 := mul_ne_zero hx₀ fun h0 => by
    have h1 := congrArg QuaternionAlgebra.imI h0
    have h2 := congrArg QuaternionAlgebra.imJ h0
    have h3 := congrArg QuaternionAlgebra.imK h0
    simp [imQ] at h1 h2 h3
    simpa [h1, h2, h3] using hn1 x₀
  set c : M → ℝ := fun x => ⟪χ x, m x⟫ / ⟪m x, m x⟫
  have hev : ∀ᶠ x in 𝓝 x₀, m x ≠ 0 := hm.continuous.continuousAt.eventually_ne hm0
  have hcs : ∀ x, m x ≠ 0 → ContMDiffAt I 𝓘(ℝ) ∞ c x := fun x hx =>
    ((contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hχ hm) x).div₀
      ((contMDiff_bilin (innerSL ℝ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ) hm hm) x)
      fun h0 => hx (inner_self_eq_zero.1 h0)
  have hdc : ∀ᶠ x in 𝓝 x₀, ∀ i, frameDeriv e i c x = 0 := by
    filter_upwards [hev.eventually_nhds] with x hx
    have hx' : m x ≠ 0 := hx.self_of_nhds
    have hloc : χ =ᶠ[𝓝 x] fun y => c y • m y :=
      hx.mono fun y hy => eq_smul_of_quadraticPolar_eq_zero (n y) _ _ (hLχ y).2 hy
    have hd : (fun i => frameDeriv e i χ x) =
        (fun i => frameDeriv e i c x • m x) + c x • fun i => frameDeriv e i m x := funext fun i => by
      rw [show frameDeriv e i χ x = frameDeriv e i (fun y => c y • m y) x from
          congrArg (fun L : TangentSpace I x →L[ℝ] ℍ[ℝ] => L (e i x)) hloc.mfderiv_eq,
        frameDeriv_fun_smul e i ((hcs x hx').mdifferentiableAt (by simp))
          (hm.mdifferentiableAt (by simp))]
      simp [add_comm]
    have h := (hLχ x).1
    rw [hd, show χ x = c x • m x from hloc.self_of_nhds, ← zero_add (c x • m x), dirac_add, dirac_smul, hLm, smul_zero,
      add_zero] at h
    have h' : imQ (fun i => frameDeriv e i c x) * m x = 0 := by
      refine Eq.trans ?_ h
      rw [← clifford, ← sum_clifford_single_smul]
      simp [dirac, spinorDeriv, clifford_smul]
    intro i
    have h0 := (mul_eq_zero.1 h').resolve_right hx'
    fin_cases i
    · simpa [imQ] using congrArg QuaternionAlgebra.imI h0
    · simpa [imQ] using congrArg QuaternionAlgebra.imJ h0
    · simpa [imQ] using congrArg QuaternionAlgebra.imK h0
  have hconst : ∀ᶠ x in 𝓝 x₀, c x = c x₀ := eventually_eq_of_frameDeriv_eq_zero he
    (hev.mono fun x hx => (hcs x hx).mdifferentiableAt (by simp)) hdc
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := (-c x₀) • ContinuousLinearMap.id ℝ ℍ[ℝ]
  set z : M → ℍ[ℝ] := fun x => χ x + L (m x)
  have hz : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ z := hχ.add (L.contMDiff.comp hm)
  have hLz : ∀ x, dirac he u x (f x).2 (z x) (fun i => frameDeriv e i z x) = 0 := fun x => by
    have hd : (fun i => frameDeriv e i z x) =
        (fun i => frameDeriv e i χ x) + (-c x₀) • fun i => frameDeriv e i m x := funext fun i => by
      show frameDeriv e i (fun y => χ y + L (m y)) x = _
      rw [frameDeriv_fun_add (g := fun y => L (m y)) e i (hχ.mdifferentiableAt (by simp))
        ((L.contMDiff.comp hm).mdifferentiableAt (by simp)),
        frameDeriv_clm_apply e i L (hm.mdifferentiableAt (by simp))]
      rfl
    rw [hd, show z x = χ x + (-c x₀) • m x from rfl, dirac_add, dirac_smul, (hLχ x).1, hLm,
      smul_zero, add_zero]
  have hz0 : ∀ᶠ x in 𝓝 x₀, z x = 0 := by
    filter_upwards [hev, hconst] with x hx hc
    show χ x + (-c x₀) • m x = 0
    rw [eq_smul_of_quadraticPolar_eq_zero (n x) _ _ (hLχ x).2 hx, ← hc, neg_smul, ← sub_eq_add_neg,
      sub_eq_zero]
  have hzero := eq_zero_of_dirac_eq_zero hE he hu
    ((continuous_snd.comp hf.continuous)) hz hLz hz0
  refine ⟨fun x => k x + c x₀, hk.add contMDiff_const, fun x => Prod.ext ?_ (funext fun l => ?_)⟩
  · have h : (v x).1 - k x • m x + (-c x₀) • m x = 0 := hzero x
    show (v x).1 = (k x + c x₀) • m x
    linear_combination (norm := module) h
  · simp [gaugeDirectionField, frameDeriv_fun_add e l (hk.mdifferentiableAt (by simp))
      mdifferentiableAt_const, frameDeriv_fun_const, hdk, hvr]

include hu hη hf hf0 in
/-- **Transversality.**  At a smooth monopole with spinor not identically zero on a connected
manifold, the image of the linearised equations in the slice and the co-closed one-forms together
are dense in the square integrable triples with function of mean zero. -/
theorem ae_eq_zero_of_orthogonal_slice_of_orthogonal_closed [PreconnectedSpace M]
    (hE : finrank ℝ E = 3) {x₀ : M} (hx₀ : (f x₀).1 ≠ 0) (w : Lp TripleSpace 2 (frameVolume e))
    (hmean : ∫ x, (tripleEquiv.symm (w x)).2.2 ∂frameVolume e = 0)
    (horth : ∀ J : ↥(frameSobolevJets V₈ he),
      ∫ x, ⟪w x, tripleEquiv (sliceSymbol he u x (f x) (J.1 x))⟫ ∂frameVolume e = 0)
    (hcl : ∀ κ : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ κ →
      (∀ x, codifferential he (fun i y => κ y i) x = 0) →
      ∫ x, ⟪w x, tripleEquiv ((0, κ x, 0) : V₈)⟫ ∂frameVolume e = 0) :
    w = 0 := by
  have := isOpenPosMeasure_frameVolume he
  have := isFiniteMeasure_frameVolume he
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨v, hv, hwv⟩ := exists_contMDiff_ae_eq_of_orthogonal_slice he hu hE hf w horth
  have horth' : ∀ b : M → V₈, ContMDiff I 𝓘(ℝ, V₈) ∞ b → ∫ x, ⟪tripleEquiv (v x),
      tripleEquiv (sliceSymbol he u x (f x) (b x, fun i => frameDeriv e i b x))⟫ ∂frameVolume e = 0 :=
    fun b hb => by
    rw [← horth (smoothJet he hb)]
    refine integral_congr_ae ?_
    filter_upwards [hwv, coeFn_smoothJet he hb] with x h1 h2
    rw [h1, h2]
  set p : M → C₇ := fun x => tripleToPair (v x)
  have hp : ContMDiff I 𝓘(ℝ, C₇) ∞ p := tripleToPair.contMDiff.comp hv
  set g : M → ℝ := fun x => (v x).2.2
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ))).contMDiff.comp hv
  have hvsplit : v = fun x => pairToTriple (p x) + ((0, 0, g x) : V₈) := funext fun x => by
    simp [p, g]
  have heq : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (p x, fun i => frameDeriv e i p x))) =
        (0, -((2 : ℝ) • fun i => frameDeriv e i g x)) := fun x => by
    have h := congrArg tripleToPair (linearizedValue_eq_of_orthogonal_slice he hu hE hf hv horth' x)
    rw [linearizedValue, hvsplit, linearizationSymbol_pair_add_function he x (f x)
      (hp.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))] at h
    simp only [pairProj_apply, pairToTriple_apply, Prod.mk_add_mk, zero_add, add_zero,
      Prod.mk_sub_mk, sub_self, sub_zero, linearizationCross_function, map_add] at h
    rw [← eq_sub_iff_add_eq] at h
    rw [h]
    refine Prod.ext ?_ (funext fun i => ?_) <;> simp
  have hdg : ∀ i x, frameDeriv e i g x = 0 := by
    have h := integral_configurationPairing_linearization_gaugeDirectionField he hu hη hf hf0 hp hg
    simp only [heq] at h
    have hd : Continuous fun x => imQCLM fun i => frameDeriv e i g x :=
      imQCLM.continuous.comp (contMDiff_frameDeriv_pi he hg).continuous
    have h0 := eq_zero_of_integral_inner_self he hd ?_
    · exact fun i x => by simpa using congrArg (imCoord i) (h0 x)
    · have e1 : ∀ x, configurationPairing ((0, -((2 : ℝ) • fun i => frameDeriv e i g x)) : C₇)
          (gaugeDirectionField he u f g x) =
            (-4) * ⟪imQCLM (fun i => frameDeriv e i g x), imQCLM (fun i => frameDeriv e i g x)⟫ :=
        fun x => by
          rw [inner_eq_coord]
          simp [configurationPairing, gaugeDirectionField, dotProduct,
            Fin.sum_univ_three]
          ring
      simp only [e1, integral_const_mul] at h
      linarith
  have hg0 : ∀ x, g x = 0 := fun x => by
    have hc : ∀ y, g y = g x := fun y =>
      eq_of_frameDeriv_eq_zero he (hg.mdifferentiable (by simp)) hdg y x
    have h1 : ∫ y, g y ∂frameVolume e = 0 := by
      rw [← hmean]
      refine integral_congr_ae ?_
      filter_upwards [hwv] with y hy
      rw [hy, tripleEquiv.symm_apply_apply]
    rw [funext hc, integral_const, smul_eq_mul, mul_eq_zero] at h1
    refine h1.resolve_left fun h2 => ?_
    rw [measureReal_eq_zero_iff] at h2
    exact (isOpen_univ (X := M)).measure_ne_zero (frameVolume e) ⟨x, trivial⟩ h2
  have hv0 : ∀ x, tripleToPair (linearizationSymbol he u x (f x).1 (f x).2
      (pairJetToTriple (p x, fun i => frameDeriv e i p x))) = 0 := fun x => by
    rw [heq x, show (fun i => frameDeriv e i g x) = 0 from funext fun i => hdg i x, smul_zero,
      neg_zero]
    rfl
  obtain ⟨r, hr, hvr⟩ := exists_frameDeriv_eq_of_orthogonal_closed he (β := fun x => (p x).2)
    ((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hp) fun κ hκ hκd => by
      rw [← hcl κ hκ hκd]
      refine integral_congr_ae ?_
      filter_upwards [hwv] with x hx
      rw [hx, inner_tripleEquiv 0]
      simp [p, spinorInner, dotProduct]
  obtain ⟨j, hj, hpj⟩ := exists_gaugeDirectionField_eq he hu hη hf hf0 hE hx₀ hp hv0 hr hvr
  -- the gauge direction is in the image
  set L : ℝ →L[ℝ] V₈ := (ContinuousLinearMap.inr ℝ ℍ[ℝ] _) ∘L
    ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ
  have h := horth' (fun x => L (j x)) (L.contMDiff.comp hj)
  have hD : ∀ x, sliceSymbol he u x (f x) (L (j x), fun i => frameDeriv e i (fun y => L (j y)) x) =
      v x := fun x => by
    simp only [frameDeriv_clm_apply e _ L (hj.mdifferentiableAt (by simp))]
    refine (sliceSymbol_function he x (f x) (j x) _).trans ?_
    rw [congrFun hvsplit x, hg0 x, hpj x]
    simp [gaugeDirectionField]
  simp only [hD] at h
  have hvc := tripleEquiv.continuous.comp hv.continuous
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg)
    ((hvc.inner hvc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h
  refine Lp.ext ?_
  filter_upwards [hwv, hz, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x h1 h2 h3
  rw [h3, h1]
  exact inner_self_eq_zero.1 h2

end SeibergWitten
