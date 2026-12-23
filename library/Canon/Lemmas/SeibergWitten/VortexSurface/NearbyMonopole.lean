/-
Monopoles near approximate monopoles on a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Affine
import Canon.Lemmas.SeibergWitten.VortexSurface.Equations
import Canon.Lemmas.SeibergWitten.VortexSurface.SupBound
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantPath

/-!
# Monopoles near approximate monopoles

Let a constant path of connections and spinors nearly solve the Seiberg-Witten equations on the
product of the line with a three-manifold. If the uniform estimates with slow directions hold for
it, then there is a monopole near it. The extended Hessian at the monopole is injective, so the
monopole is not degenerate.

## Main definition

* `SeibergWitten.VortexSurface.transversePart`: the pair without the component along the line.

## Main results

* `SeibergWitten.VortexSurface.HasSlowBounds.exists_isMonopole`: monopoles from the estimates on the
  three-manifold.
* `SeibergWitten.VortexSurface.exists_isMonopole_of_isUniformlyOnto`: monopoles near approximate
  monopoles.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open FarTopology.InstantonClosed hiding imPart
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {r : ℝ} {A φ : Y → ℍ[ℝ]}

/-- The pair of a connection and a spinor without the component along the line. -/
def transversePart (A φ : Y → ℍ[ℝ]) : MonopoleFloer.Field Y := (fun y => imPart (A y), φ)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothField_transversePart (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : IsSmoothField (transversePart A φ) :=
  ⟨imVecCLM.contMDiff.comp hA, hφ⟩

omit [IsManifold (𝓡 3) ∞ Y] in
theorem contMDiff_re_div_two (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (A y).re / 2 :=
  (((2 : ℝ)⁻¹ • innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp hA).congr fun y => by
    simp [Quaternion.inner_def, div_eq_inv_mul]

/-- The error of a constant path is the gradient and an infinitesimal gauge transformation. -/
theorem pathError_const (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A) :
    pathError he u (fun _ y => r • v y - b y) (fun _ => A) (fun _ => φ) 0 =
      extendedSection (0, gradient he u (perturbation v b r) (transversePart A φ) +
        orbitDirection he u (transversePart A φ) fun y => (A y).re / 2) := by
  have h1 := timeDeriv_add_gradient_add_orbitDirection (he := he) (u := u) (v := v) (b := b)
    (r := r) (P := fun _ => A) (φ := fun _ => φ) (hA.comp contMDiff_snd) 0
  have h2 : timeDeriv 1 (fun _ => ((fun y => imPart (A y), φ) : MonopoleFloer.Field Y)) 0 = 0 :=
    Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
  rw [h2, zero_add] at h1
  rw [transversePart, h1]
  funext y
  have h3 (q : ℍ[ℝ]) (hq : q.re = 0) : imQ (imPart q) = q := by
    ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK, hq]
  have h4 (q : ℍ[ℝ]) (n : Fin 3 → ℝ) : (q * imQ n * star q).re = 0 := by
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  rw [extendedSection_apply, pathError]
  refine congrArg _ (Prod.ext ?_ rfl)
  simp only
  have h5 : imQ (r • v y - b y) = r • imQ (v y) - imQ (b y) := by
    rw [← imQ_smul]
    exact map_sub imQCLM _ _
  rw [h3 _ (by simp [pathCurvature, h4, imQ_re]), h5, Pi.zero_apply, Quaternion.coe_zero, sub_zero,
    add_sub_assoc]

/-- The linearised equations on a constant path are the extended Hessian and a term with the
component of the connection along the line. -/
theorem pathHessian_const_eq_add (s : ℝ) (V : Y → SpinorPair) (y : Y) :
    pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) 0 y =
      systemApply sliceSymbol (sliceTerm u (transversePart A φ) he) e V y +
        WithLp.toLp 2 (0, (-(s * ((A y).re / 2))) • ((V y).snd * imQ (direction he u y))) := by
  have h2 : (A y).im = imQ (imPart (A y)) := by
    ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [pathHessian_eq, systemApply, systemApply, sliceTerm_eq_add (V y) y (x := transversePart A φ),
    fieldTerm, deriv_const, smul_zero, zero_add]
  simp only [transversePart]
  rw [h2, sub_mul, sub_mul, mul_assoc ((s * (A y).re : ℝ) : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
  have h3 (X Z : ℍ[ℝ]) (c : ℝ) : (WithLp.toLp 2 (0, (1 / 2 : ℝ) • (X - (s * c) • Z)) : SpinorPair) =
      WithLp.toLp 2 (0, (1 / 2 : ℝ) • X) + WithLp.toLp 2 (0, (-(s * (c / 2))) • Z) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
    exact congrArg _ (Prod.ext rfl (by module))
  rw [h3]
  abel

theorem norm_pathHessian_const_sub_le {s : ℝ} (hs : s = 1 ∨ s = -1) (hu0 : ∀ y, u y ≠ 0)
    (V : Y → SpinorPair) (y : Y) :
    ‖pathHessian he u s (fun _ => A) (fun _ => φ) (fun _ => V) 0 y -
      systemApply sliceSymbol (sliceTerm u (transversePart A φ) he) e V y‖ ≤
        ‖(A y).re / 2‖ * ‖(V y).snd‖ := by
  have h2 : ‖s‖ = 1 := by obtain rfl | rfl := hs <;> simp
  rw [pathHessian_const_eq_add, add_sub_cancel_left, WithLp.norm_toLp_snd, norm_smul, norm_mul,
    norm_imQ (dotProduct_direction_self he u (hu0 y)), mul_one, norm_neg, norm_mul, h2, one_mul]

/-- Orthogonal parts of a section. -/
theorem meanNorm_extendedSection_le [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {g o : MonopoleFloer.Field Y} (hg : IsSmoothField g) (ho : IsSmoothField o)
    (h : fieldInner e g o = 0) :
    meanNorm e (extendedSection (0, g)) ≤ meanNorm e (extendedSection (0, g + o)) ∧
      meanNorm e (extendedSection (0, o)) ≤ meanNorm e (extendedSection (0, g + o)) := by
  let G : FrameFields he SpinorPair := .mk he _ (contMDiff_extendedSection (w := (0, g))
    ⟨contMDiff_const, hg⟩)
  let O : FrameFields he SpinorPair := .mk he _ (contMDiff_extendedSection (w := (0, o))
    ⟨contMDiff_const, ho⟩)
  have h1 : ⟪G, O⟫ = 0 := by
    rw [FrameFields.inner_def, ← h]
    refine integral_congr_ae (ae_of_all _ fun y => (inner_extendedSection (0, g) (0, o) y).trans ?_)
    simp
  have h2 : ⇑(G + O) = extendedSection (0, g + o) := by
    rw [FrameFields.coe_add]
    show extendedSection (0, g) + extendedSection (0, o) = _
    rw [← map_add]
    simp
  have h3 := norm_add_sq_real G O
  rw [h1, mul_zero, add_zero] at h3
  rw [← h2, ← FrameFields.norm_eq]
  constructor
  · exact (FrameFields.norm_eq G).symm.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by linarith [sq_nonneg ‖O‖]))
  · exact (FrameFields.norm_eq O).symm.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by linarith [sq_nonneg ‖G‖]))

/-- The norm in mean square is bounded by the adjoint. -/
theorem HasSlowBounds.meanNorm_le [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {m n : Y → Fin 3 → ℝ}
    {χ : Y → ℝ} {c l : ℝ} {D D' : (Y → SpinorPair) → Y → SpinorPair}
    (h : HasSlowBounds v m n χ e c l D D') (hc : 0 ≤ c) (hl : 1 ≤ l) {V : Y → SpinorPair}
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) : meanNorm e V ≤ 2 * c * meanNorm e (D' V) := by
  have hn0 (V : Y → SpinorPair) : 0 ≤ meanNorm e V := ENNReal.toReal_nonneg
  have h6 := h.abs_inner_le V V hV hV
  have h7 := h.slowNorm_le he hV.continuous (ε := (l ^ 2)⁻¹)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hl))
  simp only [real_inner_self_eq_norm_sq] at h6
  rw [← meanNorm_sq he hV.continuous, abs_of_nonneg (sq_nonneg _), sq] at h6
  obtain h8 | h8 := (hn0 V).eq_or_lt
  · rw [← h8]
    exact mul_nonneg (by positivity) (hn0 _)
  · refine le_of_mul_le_mul_right (h6.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h7 hc) (hn0 _)).trans_eq ?_)) h8
    ring

/-- **Slow bounds for near operators.** -/
theorem HasSlowBounds.of_norm_sub_le [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {m n : Y → Fin 3 → ℝ}
    {χ : Y → ℝ} {c l : ℝ} {D D' T : (Y → SpinorPair) → Y → SpinorPair}
    (h : HasSlowBounds v m n χ e c l D D') (hc : 1 ≤ c) (hl : 1 ≤ l) {f : Y → ℝ} (hf : Continuous f)
    (hfl : 6 * c ^ 2 * l ^ 4 * l4Norm e f ≤ 1)
    (hT : ∀ V, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V → Continuous (T V))
    (hD : ∀ V, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      Continuous (D V) ∧ ∀ y, ‖D V y - T V y‖ ≤ ‖f y‖ * ‖V y‖)
    (hD' : ∀ V, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V →
      Continuous (D' V) ∧ ∀ y, ‖D' V y - T V y‖ ≤ ‖f y‖ * ‖V y‖) :
    HasSlowBounds v m n χ e (4 * c) l T T := by
  have hn0 (V : Y → SpinorPair) : 0 ≤ meanNorm e V := ENNReal.toReal_nonneg
  have hf0 := l4Norm_nonneg (e := e) f
  have key (V : Y → SpinorPair) (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) :
      meanNorm e (D V) ≤ 2 * meanNorm e (T V) ∧ meanNorm e (D' V) ≤ 2 * meanNorm e (T V) := by
    have h1 {G : Y → SpinorPair} (hG : Continuous G) (hGT : ∀ y, ‖G y - T V y‖ ≤ ‖f y‖ * ‖V y‖) :
        meanNorm e G ≤ meanNorm e (T V) + l4Norm e f * l4Norm e V := by
      have h2 := meanNorm_le_l4Norm_mul he (f := G - T V) hf hV.continuous zero_le_one
        fun y => (hGT y).trans_eq (one_mul _).symm
      have h3 := meanNorm_add_le he (hT V hV) (hG.sub (hT V hV))
      rw [add_sub_cancel] at h3
      linarith
    have h2 := h1 (hD V hV).1 (hD V hV).2
    have h3 := h1 (hD' V hV).1 (hD' V hV).2
    have h4 := h.l4Norm_sq_le V hV
    have h5 := h.meanNorm_le he (by positivity) hl hV
    set N := meanNorm e V
    set H := meanNorm e (D V)
    set H' := meanNorm e (D' V)
    set t := meanNorm e (T V)
    set a := l4Norm e f
    have hN : 0 ≤ N := hn0 V
    have hH : 0 ≤ H := hn0 _
    have h8 : l4Norm e V ≤ c * l ^ 4 * (N + H) := by
      refine (sq_le_sq₀ (l4Norm_nonneg _) (by positivity)).1 (h4.trans ?_)
      calc c * (l ^ 8 * N * (N + H) + H ^ 2) = c * (l ^ 8 * N * (N + H) + 1 * (H * (0 + H))) := by
            ring
        _ ≤ c * (l ^ 8 * N * (N + H) + l ^ 8 * (H * (N + H))) := by
          gcongr
          exact one_le_pow₀ hl
        _ = c * (l ^ 8 * (N + H) ^ 2) := by ring
        _ ≤ c ^ 2 * (l ^ 8 * (N + H) ^ 2) := by
          gcongr
          exact le_self_pow₀ hc two_ne_zero
        _ = _ := by ring
    have h9 : a * l4Norm e V ≤ t := by
      set y := a * l4Norm e V with hy
      have ht : 0 ≤ t := hn0 _
      have hy0 : 0 ≤ y := mul_nonneg hf0 (l4Norm_nonneg _)
      have h10 : N + H ≤ 3 * c * (t + y) := by
        have h11 : N ≤ 2 * c * (t + y) := h5.trans (by gcongr)
        have h12 : 1 * (t + y) ≤ c * (t + y) := by gcongr
        linarith
      have h11 : y ≤ a * (c * l ^ 4 * (3 * c * (t + y))) := by
        refine mul_le_mul_of_nonneg_left (h8.trans ?_) hf0
        gcongr
      have h12 := mul_le_mul_of_nonneg_right hfl (add_nonneg ht hy0)
      linarith
    constructor <;> linarith
  refine ⟨h.toIsSlowFrame, fun F U hF hU => ?_, fun V hV => ?_, fun V hV => ?_⟩
  · have h1 : 0 ≤ slowNorm v m n χ e (l ^ 2)⁻¹ F := slowNorm_nonneg (by positivity) F
    have h2 := hn0 (T U)
    calc _ ≤ c * slowNorm v m n χ e (l ^ 2)⁻¹ F * (2 * meanNorm e (T U)) :=
          (h.abs_inner_le F U hF hU).trans (by gcongr; exact (key U hU).2)
      _ = 2 * (c * slowNorm v m n χ e (l ^ 2)⁻¹ F * meanNorm e (T U)) := by ring
      _ ≤ 4 * (c * slowNorm v m n χ e (l ^ 2)⁻¹ F * meanNorm e (T U)) := by
        gcongr
        norm_num
      _ = _ := by ring
  · refine (h.l4Norm_sq_le V hV).trans ?_
    have h1 := hn0 V
    have h2 := hn0 (T V)
    have h3 := hn0 (D V)
    have h4 := (key V hV).1
    calc _ ≤ c * (l ^ 8 * meanNorm e V * (meanNorm e V + 2 * meanNorm e (T V)) +
          (2 * meanNorm e (T V)) ^ 2) := by gcongr
      _ ≤ c * (l ^ 8 * meanNorm e V * (4 * meanNorm e V + 4 * meanNorm e (T V)) +
          (2 * meanNorm e (T V)) ^ 2) := by
        gcongr
        · linarith
        · norm_num
      _ = _ := by ring
  · refine (h.l4Norm_fastPart_le V hV).trans ?_
    have h1 := hn0 V
    have h2 := hn0 (T V)
    have h4 := (key V hV).1
    calc _ ≤ c * (4 * meanNorm e V + 4 * meanNorm e (T V)) := by
          gcongr
          · linarith
          · linarith
      _ = _ := by ring

/-- The extended Hessian of a function is the infinitesimal gauge transformation. -/
theorem systemApply_extendedSection (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {w : MonopoleFloer.Field Y} (hw : IsSmoothField w) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    systemApply sliceSymbol (sliceTerm u w he) e (extendedSection (f, 0)) =
      extendedSection (0, orbitDirection he u w f) := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 := coe_sliceOperator_zero hn hw
    (.mk he _ (contMDiff_extendedSection (w := (f, 0)) ⟨hf, h0⟩))
  rw [coe_sliceOperator, FrameFields.coe_mk, LinearEquiv.symm_apply_apply] at h1
  rw [← h1]
  have h2 := (isSmoothMap_gradient hn isSmoothMap_zero).fieldDerivative_smul hw h0 (c := 0)
  rw [zero_smul, zero_smul] at h2
  rw [pairHessian, h2, zero_add]
  refine congrArg extendedSection (Prod.ext (funext fun y => ?_) rfl)
  have h3 (i : Fin 3) : frameDeriv e i (fun _ : Y => (0 : ℝ)) y = 0 := frameDeriv_fun_const e i 0 y
  simp [orbitAdjoint, h3]

/-- Functions are bounded by their infinitesimal gauge transformations. -/
theorem exists_l4Norm_le_orbitDirection [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
    [T2Space Y] (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c l : ℝ) (v m n : Y → Fin 3 → ℝ) (χ : Y → ℝ) (w : MonopoleFloer.Field Y)
      (D D' : (Y → SpinorPair) → Y → SpinorPair) (f : Y → ℝ), HasSlowBounds v m n χ e c l D D' →
      1 ≤ c → 1 ≤ l → IsSmoothField w → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      D' (extendedSection (f, 0)) = extendedSection (0, orbitDirection he u w f) →
      l4Norm e f ≤ C * c * meanNorm e (extendedSection (0, orbitDirection he u w f)) := by
  obtain ⟨C, hC, hC'⟩ := exists_l4Norm_le (V := ℝ) he finrank_euclideanSpace_fin
  refine ⟨5 * C + 1, by linarith, fun c l v m n χ w D D' f h hc hl hw hf hD => ?_⟩
  set O := extendedSection (0, orbitDirection he u w f)
  have hU := contMDiff_extendedSection (w := (f, 0)) ⟨hf, contMDiff_const, contMDiff_const⟩
  have h1 := h.meanNorm_le he (by positivity) hl hU
  rw [hD] at h1
  have h2 : meanNorm e f ≤ 1 * meanNorm e (extendedSection (f, 0)) :=
    meanNorm_le_mul he hU.continuous zero_le_one fun y => by
      have h3 : imQ 0 = 0 := map_zero imQCLM
      rw [extendedSection_apply, one_mul]
      simp [h3]
  have h3 (i : Fin 3) : meanNorm e (frameDeriv e i f) ≤ 1 * meanNorm e O :=
    meanNorm_le_mul he (contMDiff_extendedSection (w := (0, orbitDirection he u w f))
      ⟨contMDiff_const, isSmoothField_orbitDirection hf hn hw⟩).continuous zero_le_one fun y => by
      have h4 : ‖frameDeriv e i f y‖ ≤ ‖(O y).fst‖ := by
        have h5 : ‖(O y).fst‖ * ‖(O y).fst‖ = ∑ k, frameDeriv e k f y ^ 2 := by
          rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
          simp only [O, extendedSection_apply, orbitDirection, Fin.sum_univ_three]
          simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        rw [← sq] at h5
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [h5, Real.norm_eq_abs, sq_abs]
        exact Finset.single_le_sum (f := fun k => frameDeriv e k f y ^ 2)
          (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      exact (h4.trans (WithLp.norm_fst_le _ _)).trans_eq (one_mul _).symm
  have h4 := (hC' f hf).1
  have h5 : jetNorm e 1 f = meanNorm e f + ∑ i, meanNorm e (frameDeriv e i f) := rfl
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
  have hO : 0 ≤ meanNorm e O := ENNReal.toReal_nonneg
  have h7 : 1 * meanNorm e O ≤ c * meanNorm e O := by gcongr
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
  push_cast at h6
  calc l4Norm e f ≤ C * (5 * (c * meanNorm e O)) := h4.trans (by gcongr; linarith)
    _ ≤ C * (5 * (c * meanNorm e O)) + c * meanNorm e O := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

theorem sub_star_eq (a : ℍ[ℝ]) (p : Fin 3 → ℝ) :
    a - 2 * star ((1 / 2 : ℝ) • imQ p - ((-(a.re / 2) : ℝ) : ℍ[ℝ])) = imQ (imPart a + p) := by
  obtain ⟨t, ht⟩ : ∃ t, a.re / 2 = t := ⟨_, rfl⟩
  rw [two_mul, ht]
  ext <;> simp [imPart, imQ_re, imQ_imI, imQ_imJ, imQ_imK, Matrix.vecHead, Matrix.vecTail]
  · linarith
  all_goals ring

theorem pathError_const_apply {w : Y → Fin 3 → ℝ} {A φ : Y → ℍ[ℝ]} (t : ℝ) :
    pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) t =
      pathError he u (fun _ => w) (fun _ => A) (fun _ => φ) 0 :=
  funext fun y => by simp only [pathError, pathCurvature, pathDirac, deriv_const]

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

include hu hu0

/-- **The uniform estimates for the extended Hessian** at an approximate monopole. -/
theorem exists_hasSlowBounds_sliceTerm : ∃ C : ℝ, 1 ≤ C ∧ ∀ (c l r : ℝ) (v b m : Y → Fin 3 → ℝ)
      (χ : Y → ℝ) (A φ : Y → ℍ[ℝ]), C ≤ c → c ^ 7 ≤ l →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      IsTame he u (perturbation v b r) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      HasSlowBounds v m (direction he u) χ e c l
        (fun V => pathHessian he u 1 (fun _ => A) (fun _ => φ) (fun _ => V) 0)
        (fun V => pathHessian he u (-1) (fun _ => A) (fun _ => φ) (fun _ => V) 0) →
      l ^ 8 * meanNorm e
        (pathError he u (fun _ y => r • v y - b y) (fun _ => A) (fun _ => φ) 0) ≤ c →
      HasSlowBounds v m (direction he u) χ e (4 * c) l
        (systemApply sliceSymbol (sliceTerm u (transversePart A φ) he) e)
        (systemApply sliceSymbol (sliceTerm u (transversePart A φ) he) e) ∧
      l ^ 8 * meanNorm e
        (extendedSection (0, gradient he u (perturbation v b r) (transversePart A φ))) ≤ c ∧
      l ^ 8 * l4Norm e (fun y => (A y).re / 2) ≤ c ^ 3 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC, hC'⟩ := exists_l4Norm_le_orbitDirection hn
  refine ⟨6 * C, by linarith, fun c l r v b m χ A φ hc hcl hv hb ht hA hφ h hE => ?_⟩
  have hc1 : 1 ≤ c := by linarith
  have hl1 : 1 ≤ l := (one_le_pow₀ hc1).trans hcl
  have hw := isSmoothField_transversePart hA hφ
  have hf := contMDiff_re_div_two hA
  have hg := isSmoothField_gradient_perturbation (he := he) hn hv hb r hw
  have ho := isSmoothField_orbitDirection (he := he) hf hn hw
  rw [pathError_const hA] at hE
  obtain ⟨h1, h2⟩ := meanNorm_extendedSection_le he hg ho
    (fieldInner_gradient_orbitDirection hf hu hu0 ht hw)
  have hl8 : 0 ≤ l ^ 8 := by positivity
  have h3 := hC' c l v m (direction he u) χ (transversePart A φ) _ _ _ h hc1 hl1 hw hf (by
    funext y
    have h4 := norm_pathHessian_const_sub_le (he := he) (A := A) (φ := φ) (.inr rfl) hu0
      (extendedSection ((fun y => (A y).re / 2), 0)) y
    have h5 : (extendedSection ((fun y => (A y).re / 2), 0) y).snd = 0 := rfl
    rw [h5, norm_zero, mul_zero, systemApply_extendedSection hn hw hf] at h4
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4))
  have h4 := l4Norm_nonneg (e := e) fun y => (A y).re / 2
  have h5 : l ^ 8 * l4Norm e (fun y => (A y).re / 2) ≤ C * c ^ 2 := by
    calc _ ≤ l ^ 8 * (C * c * meanNorm e _) := mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hl8
      _ = C * c * (l ^ 8 * meanNorm e _) := by ring
      _ ≤ C * c * c := by gcongr
      _ = _ := by ring
  refine ⟨h.of_norm_sub_le he hc1 hl1 hf.continuous ?_ (fun V hV => (contMDiff_systemApply he
      (contMDiff_sliceTerm hu hu0 hw) hV).continuous)
      (fun V hV => ⟨(contMDiff_pathHessian_const hu hu0 hA hφ hV).continuous, fun y => ?_⟩)
      fun V hV => ⟨(contMDiff_pathHessian_const hu hu0 hA hφ hV).continuous, fun y => ?_⟩,
    (mul_le_mul_of_nonneg_left h1 hl8).trans hE, h5.trans ?_⟩
  · refine le_of_mul_le_mul_right ?_ (by positivity : 0 < l ^ 4)
    calc 6 * c ^ 2 * l ^ 4 * l4Norm e (fun y => (A y).re / 2) * l ^ 4 =
          6 * c ^ 2 * (l ^ 8 * l4Norm e fun y => (A y).re / 2) := by ring
      _ ≤ 6 * c ^ 2 * (C * c ^ 2) := by gcongr
      _ = 6 * C * c ^ 4 := by ring
      _ ≤ c * c ^ 4 := by gcongr
      _ = c ^ 5 := by ring
      _ ≤ c ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
      _ ≤ l := hcl
      _ ≤ l ^ 4 := le_self_pow₀ hl1 (by norm_num)
      _ = _ := (one_mul _).symm
  · exact (norm_pathHessian_const_sub_le (.inl rfl) hu0 V y).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ _) (norm_nonneg _))
  · exact (norm_pathHessian_const_sub_le (.inr rfl) hu0 V y).trans
      (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ _) (norm_nonneg _))
  · calc C * c ^ 2 ≤ c * c ^ 2 := by gcongr; linarith
      _ = _ := by ring

/-- **Monopoles from slow bounds.** -/
theorem HasSlowBounds.exists_isMonopole [ConnectedSpace Y] {w : MonopoleFloer.Field Y}
    (hw : IsSmoothField w) {c l r : ℝ} {m : Y → Fin 3 → ℝ} {χ : Y → ℝ}
    (h : HasSlowBounds v m (direction he u) χ e c l
      (systemApply sliceSymbol (sliceTerm u w he) e) (systemApply sliceSymbol (sliceTerm u w he) e))
    (hc : 128 ≤ c) (hcl : c ^ 7 ≤ l) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (ht : IsTame he u (perturbation v b r))
    (hf : l ^ 8 * meanNorm e (extendedSection (0, gradient he u (perturbation v b r) w)) ≤ c) :
    ∃ z : MonopoleFloer.Field Y, IsSmoothField z ∧
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b r) (w + z) ∧
      MonopoleFloer.IsNondegenerate he u (perturbation v b r) (blowUp e (w + z)) ∧
      l ^ 8 * meanNorm e (extendedSection (0, z)) ≤ c ^ 11 ∧
      l ^ 4 * l4Norm e (extendedSection (0, z)) ≤ c ^ 11 ∧
      l ^ 8 * l4Norm e (fastPart v m (direction he u) χ (extendedSection (0, z))) ≤ c ^ 11 ∧
      ∀ y, systemApply sliceSymbol (sliceTerm u w he) e (extendedSection (0, z)) y +
        pathQuadratic (direction he u y) (extendedSection (0, z) y) (extendedSection (0, z) y) +
          extendedSection (0, gradient he u (perturbation v b r) w) y = 0 := by
  have hn := contMDiff_direction he u hu hu0
  have hg := isSmoothField_gradient_perturbation (he := he) hn hv hb r hw
  obtain ⟨V, hV, hV1, hV2, hV3, hinj⟩ := h.exists_add_eq_zero (contMDiff_sliceTerm hu hu0 hw)
    (coe_sliceOperator_zero hn hw) (isSymmetric_sliceOperator hn isSmoothMap_zero hw
      (isGradientOf_chernSimonsDirac he u hu hu0)) hn hc hcl
    (f := .mk he _ (contMDiff_extendedSection (w := (0, gradient he u (perturbation v b r) w))
      ⟨contMDiff_const, hg⟩)) (by rwa [FrameFields.norm_eq, FrameFields.coe_mk])
  obtain ⟨⟨ξ, z⟩, hVz⟩ : ∃ ζ, extendedSection.symm ⇑V = ζ := ⟨_, rfl⟩
  have hVs := isSmoothExtended_symm V.contMDiff
  rw [hVz] at hVs
  have hVe : ⇑V = extendedSection (ξ, z) := by rw [← hVz, LinearEquiv.apply_symm_apply]
  have hx : IsSmoothField (w + z) := ⟨hw.1.add hVs.2.1, hw.2.add hVs.2.2⟩
  -- the equation
  have h1 : gradient he u (perturbation v b r) (w + z) + orbitDirection he u (w + z) ξ = 0 := by
    have h2 : extendedSection (orbitAdjoint he u w z, gradient he u (perturbation v b r) (w + z) +
        orbitDirection he u (w + z) ξ) = 0 := funext fun y => by
      have h3 := extendedSection_gradient_add (v := v) (b := b) hn hw V r y
      rw [hVz] at h3
      have h4 : pathQuadratic (direction he u y) (V y) (V y) = WithLp.toLp 2
          ((-(1 / 2) : ℝ) • ((V y).snd * imQ (direction he u y) * star (V y).snd),
            (V y).fst * (V y).snd * imQ (direction he u y)) := by
        refine congrArg _ (Prod.ext ?_ ?_)
        · simp only
          module
        · simp only [add_mul]
          module
      rw [h3, Pi.zero_apply, ← hV y, h4, add_comm _ (FrameFields.mk he _ _ y), ← add_assoc]
      rfl
    exact congrArg Prod.snd ((map_eq_zero_iff _ extendedSection.injective).1 h2)
  have ho := isSmoothField_orbitDirection (he := he) hVs.1 hn hx
  have h2 := fieldInner_add_left he (isSmoothField_gradient_perturbation (he := he) hn hv hb r hx)
    ho ho
  rw [h1, fieldInner_gradient_orbitDirection hVs.1 hu hu0 ht hx, zero_add] at h2
  have h3 := eq_zero_of_fieldInner_self he ho (h2.symm.trans (by simp [fieldInner]))
  rw [h3, add_zero] at h1
  -- the spinor is not zero
  have hx0 : (w + z).2 ≠ 0 := fun h0 => by
    have h4 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    have h5 := hinj (.mk he _ (contMDiff_extendedSection (w := (fun _ => 1, 0))
      ⟨contMDiff_const, h4⟩)) fun y => by
        have h6 : (V y).snd = z.2 y := by rw [hVe]; rfl
        have h7 : w.2 y = -z.2 y := eq_neg_of_add_eq_zero_left (congrFun h0 y)
        have h8 : imQ 0 = 0 := map_zero imQCLM
        have h9 (k : Fin 3) : frameDeriv e k (fun _ : Y => (1 : ℝ)) y = 0 :=
          frameDeriv_fun_const e k 1 y
        rw [coe_sliceOperator_zero hn hw, FrameFields.coe_mk,
          systemApply_extendedSection hn hw contMDiff_const, extendedSection_apply,
          extendedSection_apply, shiftTerm, massTerm_apply, h6]
        simp only [orbitDirection, h9, h7, spinorSMul_I]
        refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
        · have h10 : imQ (fun _ => (0 : ℝ)) = 0 := h8
          simp [h10]
        · simp [h8]
    have h6 := congrArg (fun s : FrameFields he SpinorPair => (s (Classical.arbitrary Y)).fst.re) h5
    simp [extendedSection_apply, imQ_re] at h6
  have hξ := eq_zero_of_orbitDirection_eq_zero hu0 hx0 hVs.1 h3
  subst hξ
  have hmon : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b r) (w + z) :=
    ⟨⟨hx, h1⟩, hx0⟩
  rw [FrameFields.norm_eq] at hV1
  rw [hVe] at hV1 hV2 hV3
  simp only [coe_sliceOperator_zero hn hw, hVe] at hV
  have hinj' (U : FrameFields he SpinorPair) (hU : sliceOperator hn ht.smooth hx U = 0) : U = 0 :=
    hinj U fun y => by
      have h4 : systemApply sliceSymbol (sliceTerm u (w + z) he) e U y = 0 :=
        (congrFun (coe_sliceOperator_of_eq_const (q := perturbation v b r)
          (c := perturbation v b r 0) rfl hn ht.smooth hx U) y).symm.trans
            (congrArg (fun s : FrameFields he SpinorPair => s y) hU)
      have h5 : (V y).fst = (1 / 2 : ℝ) • imQ (z.1 y) ∧ (V y).snd = z.2 y := by
        rw [hVe, extendedSection_apply]
        simp
      have h6 : imQ (w.1 y + z.1 y) = imQ (w.1 y) + imQ (z.1 y) := map_add imQCLM _ _
      have h7 : sliceTerm u (w + z) he y (U y) =
          sliceTerm u w he y (U y) + shiftTerm (direction he u y) (V y) (U y) := by
        rw [sliceTerm_eq_add (U y) y (x := w + z), sliceTerm_eq_add (U y) y (x := w), shiftTerm,
          h5.1, h5.2]
        have h8 : massTerm ((w + z).2 y * imQ (direction he u y)) (U y) =
            massTerm (w.2 y * imQ (direction he u y)) (U y) +
              massTerm (z.2 y * imQ (direction he u y)) (U y) := by
          rw [← _root_.add_apply, ← map_add, ← add_mul]
          rfl
        have h9 : (WithLp.toLp 2 (0, (1 / 2 : ℝ) • (imQ ((w + z).1 y) * (U y).snd *
            imQ (direction he u y))) : SpinorPair) =
            WithLp.toLp 2 (0, (1 / 2 : ℝ) • (imQ (w.1 y) * (U y).snd * imQ (direction he u y))) +
              WithLp.toLp 2 (0, (1 / 2 : ℝ) • imQ (z.1 y) * (U y).snd *
                imQ (direction he u y)) := by
          rw [show (w + z).1 y = w.1 y + z.1 y from rfl, h6, ← WithLp.toLp_add, Prod.mk_add_mk,
            add_zero]
          refine congrArg _ (Prod.ext rfl ?_)
          simp only [add_mul, smul_add, smul_mul_assoc]
        rw [h8, h9]
        abel
      rw [coe_sliceOperator_zero hn hw]
      rw [systemApply, h7, ← add_assoc] at h4
      exact h4
  refine ⟨z, hVs.2, hmon, (hmon.isNondegenerate_blowUp_iff hu hu0 ht).2
    ⟨(injective_iff_map_eq_zero _).2 hinj', fun U => ?_⟩, hV1, hV2, hV3, hV⟩
  obtain ⟨U', hU', -⟩ := (solvableOperator_sliceOperator ht.smooth hx ht hu hu0
    hn).exists_apply_sub_eq 0 (f := U) fun s hs => by
      rw [hinj' s (by simpa using hs), inner_zero_right]
  exact ⟨U', by simpa using hU'⟩

/-- **Monopoles near approximate monopoles**, from the estimates on the three-manifold. -/
theorem exists_isMonopole_of_hasSlowBounds [ConnectedSpace Y] : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (c l r : ℝ) (v b m : Y → Fin 3 → ℝ) (χ : Y → ℝ) (A φ : Y → ℍ[ℝ]), C ≤ c → (4 * c) ^ 7 ≤ l →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b →
      IsTame he u (perturbation v b r) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      HasSlowBounds v m (direction he u) χ e c l
        (fun V => pathHessian he u 1 (fun _ => A) (fun _ => φ) (fun _ => V) 0)
        (fun V => pathHessian he u (-1) (fun _ => A) (fun _ => φ) (fun _ => V) 0) →
      l ^ 8 * meanNorm e
        (pathError he u (fun _ y => r • v y - b y) (fun _ => A) (fun _ => φ) 0) ≤ c →
      ∃ (V : Y → SpinorPair) (x : MonopoleFloer.Field Y), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V ∧
        (∀ y, A y - 2 * star (V y).fst = imQ (x.1 y) ∧ φ y + (V y).snd = x.2 y) ∧
        FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b r) x ∧
        MonopoleFloer.IsNondegenerate he u (perturbation v b r) (blowUp e x) ∧
        (l ^ 8 * meanNorm e V ≤ (4 * c) ^ 12 ∧ l ^ 4 * l4Norm e V ≤ (4 * c) ^ 12 ∧
          l ^ 8 * l4Norm e (fastPart v m (direction he u) χ V) ≤ (4 * c) ^ 12) ∧
        ∀ y, pathError he u (fun _ y => r • v y - b y) (fun _ => A) (fun _ => φ) 0 y +
          pathHessian he u 1 (fun _ => A) (fun _ => φ) (fun _ => V) 0 y +
            pathQuadratic (direction he u y) (V y) (V y) = 0 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, hC, hC'⟩ := exists_hasSlowBounds_sliceTerm (he := he) hu hu0
  obtain ⟨C', hC0, hCf⟩ := exists_meanNorm_le_l4Norm he SpinorPair
  refine ⟨C + C' + 32, by linarith, fun c l r v b m χ A φ hc hcl hv hb ht hA hφ h hE => ?_⟩
  have hc1 : 32 ≤ c := by linarith
  have hl1 : 1 ≤ l := (one_le_pow₀ (by linarith)).trans hcl
  have hw := isSmoothField_transversePart hA hφ
  set w := transversePart A φ with hwd
  set f : Y → ℝ := fun y => (A y).re / 2
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := contMDiff_re_div_two hA
  obtain ⟨h1, h2, h3⟩ := hC' c l r v b m χ A φ (by linarith)
    ((pow_le_pow_left₀ (by linarith) (by linarith) 7).trans hcl) hv hb ht hA hφ h hE
  obtain ⟨z, hz, hz1, hz2, hz3, hz4, hz5, hz6⟩ := h1.exists_isMonopole hu hu0 hw (by linarith) hcl
    hv hb ht (h2.trans (by linarith))
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hF := contMDiff_extendedSection (w := (-f, 0)) ⟨hf.neg, h0⟩
  have hZ := contMDiff_extendedSection (w := (0, z)) ⟨contMDiff_const, hz⟩
  have hFZ : extendedSection (-f, z) = extendedSection (-f, 0) + extendedSection (0, z) := by
    rw [← map_add]
    simp
  have hFn (y : Y) : ‖extendedSection (-f, 0) y‖ ≤ 1 * ‖f y‖ := by
    have h4 : imQ 0 = 0 := map_zero imQCLM
    rw [extendedSection_apply, one_mul]
    simp [h4]
  have hF4 : l4Norm e (extendedSection (-f, 0)) ≤ l4Norm e f :=
    (l4Norm_le_mul he zero_le_one hf.continuous hFn).trans_eq (one_mul _)
  have h4 : l ^ 8 * l4Norm e (extendedSection (-f, 0)) ≤ c ^ 3 :=
    (mul_le_mul_of_nonneg_left hF4 (by positivity)).trans h3
  have h5 := l4Norm_nonneg (e := e) (extendedSection (-f, 0))
  have h6 {a : ℝ} (ha : a ≤ c * c ^ 3) : a + (4 * c) ^ 11 ≤ (4 * c) ^ 12 := by
    calc a + (4 * c) ^ 11 ≤ (4 * c) ^ 11 + (4 * c) ^ 11 := by
          gcongr
          calc a ≤ c ^ 4 := ha.trans_eq (by ring)
            _ ≤ (4 * c) ^ 4 := by gcongr; linarith
            _ ≤ (4 * c) ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = 2 * (4 * c) ^ 11 := by ring
      _ ≤ 4 * c * (4 * c) ^ 11 := by gcongr; linarith
      _ = _ := by ring
  refine ⟨extendedSection (-f, z), w + z, contMDiff_extendedSection ⟨hf.neg, hz⟩,
    fun y => ⟨?_, ?_⟩, hz1, hz2, ⟨?_, ?_, ?_⟩, fun y => ?_⟩
  · exact sub_star_eq (A y) (z.1 y)
  · rfl
  · rw [hFZ]
    refine (mul_le_mul_of_nonneg_left (meanNorm_add_le he hF.continuous hZ.continuous)
      (by positivity)).trans ((mul_add _ _ _).trans_le ((add_le_add ?_ hz3).trans (h6 le_rfl)))
    calc _ ≤ l ^ 8 * (C' * l4Norm e (extendedSection (-f, 0))) := by
          gcongr
          exact hCf _ hF.continuous
      _ = C' * (l ^ 8 * l4Norm e (extendedSection (-f, 0))) := by ring
      _ ≤ c * c ^ 3 := by
        gcongr
        linarith
  · rw [hFZ]
    refine (mul_le_mul_of_nonneg_left (l4Norm_add_le he hF.continuous hZ.continuous)
      (by positivity)).trans ((mul_add _ _ _).trans_le ((add_le_add ?_ hz4).trans (h6 le_rfl)))
    calc _ ≤ l ^ 8 * l4Norm e (extendedSection (-f, 0)) := by
          gcongr
          norm_num
      _ ≤ 1 * c ^ 3 := h4.trans_eq (one_mul _).symm
      _ ≤ c * c ^ 3 := by
        gcongr
        linarith
  · rw [hFZ, fastPart_add]
    refine (mul_le_mul_of_nonneg_left (l4Norm_add_le he (h.continuous_fastPart hF.continuous)
      (h.continuous_fastPart hZ.continuous)) (by positivity)).trans ((mul_add _ _ _).trans_le
        ((add_le_add ?_ hz5).trans (h6 le_rfl)))
    calc _ ≤ l ^ 8 * (2 * l4Norm e (extendedSection (-f, 0))) := by
          gcongr
          exact l4Norm_le_mul he zero_le_two hF.continuous (h.norm_fastPart_le _)
      _ = 2 * (l ^ 8 * l4Norm e (extendedSection (-f, 0))) := by ring
      _ ≤ c * c ^ 3 := by
        gcongr
        linarith
  · have h7 : systemApply sliceSymbol (sliceTerm u w he) e (extendedSection (-f, z)) y =
        systemApply sliceSymbol (sliceTerm u w he) e (extendedSection (0, z)) y -
          extendedSection (0, orbitDirection he u w f) y := by
      let F : FrameFields he SpinorPair :=
        .mk he _ (contMDiff_extendedSection (w := (f, 0)) ⟨hf, h0⟩)
      let Z : FrameFields he SpinorPair := .mk he _ hZ
      have h8 : extendedSection (-f, z) = ⇑(Z - F) := by
        show _ = extendedSection (0, z) - extendedSection (f, 0)
        rw [← map_sub]
        simp
      rw [h8, ← coe_sliceOperator_zero hn hw, map_sub, ← systemApply_extendedSection hn hw hf]
      exact congrArg₂ (· - ·) (congrFun (coe_sliceOperator_zero hn hw Z) y)
        (congrFun (coe_sliceOperator_zero hn hw F) y)
    have h8 : pathQuadratic (direction he u y) (extendedSection (-f, z) y)
        (extendedSection (-f, z) y) = pathQuadratic (direction he u y) (extendedSection (0, z) y)
          (extendedSection (0, z) y) +
            WithLp.toLp 2 (0, f y • (z.2 y * imQ (direction he u y))) := by
      rw [extendedSection_apply, extendedSection_apply, pathQuadratic, pathQuadratic,
        ← WithLp.toLp_add, Prod.mk_add_mk, add_zero]
      refine congrArg _ (Prod.ext rfl ?_)
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, Pi.neg_apply, Pi.zero_apply, Quaternion.coe_neg,
        Quaternion.coe_zero, sub_neg_eq_add, sub_zero, add_mul, Quaternion.coe_mul_eq_smul,
        smul_mul_assoc]
      module
    have h9 : extendedSection (0, gradient he u (perturbation v b r) w + orbitDirection he u w f) =
        extendedSection (0, gradient he u (perturbation v b r) w) +
          extendedSection (0, orbitDirection he u w f) := by
      rw [← map_add]
      simp
    have h10 : (WithLp.toLp 2 (0, (-(1 * ((A y).re / 2))) •
        ((extendedSection (-f, z) y).snd * imQ (direction he u y))) : SpinorPair) =
          -WithLp.toLp 2 (0, f y • (z.2 y * imQ (direction he u y))) := by
      rw [one_mul, ← WithLp.toLp_neg, Prod.neg_mk, neg_zero, ← neg_smul]
      rfl
    rw [pathError_const hA, pathHessian_const_eq_add, ← hwd, h7, h8, h9, h10, Pi.add_apply]
    refine Eq.trans ?_ (hz6 y)
    abel

/-- **Monopoles near approximate monopoles** on the three-manifold. -/
theorem exists_isMonopole_of_isUniformlyOnto [ConnectedSpace Y] :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ τ, 0 < τ → N * τ ≤ 1 → ∃ ρ₀ : ℝ,
      ∀ (ρ r : ℝ) (v b m : Y → Fin 3 → ℝ) (χ : Y → ℝ) (A φ : Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → (∀ y, v y ⬝ᵥ v y = 1) →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → IsTame he u (perturbation v b r) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsUniformlyOnto he u (fun _ => v) (fun _ => m) τ ρ (fun _ => χ) (fun _ => A) (fun _ => φ) →
      (∀ y, ‖A y‖ ≤ ρ ^ (1 + τ) ∧ ‖φ y‖ ≤ ρ ^ (1 + τ) ∧ ‖pathError he u (fun _ y => r • v y - b y)
        (fun _ => A) (fun _ => φ) 0 y‖ ≤ ρ ^ (1 + τ)) → 0 ≤ r → r ≤ ρ ^ (2 + τ) →
      windowMean e (pathError he u (fun _ y => r • v y - b y) (fun _ => A) fun _ => φ) 0 ≤
        ρ ^ (τ - 1) →
      ∃ (V : Y → SpinorPair) (x : MonopoleFloer.Field Y), ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V ∧
        (∀ y, A y - 2 * star (V y).fst = imQ (x.1 y) ∧ φ y + (V y).snd = x.2 y) ∧
        FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b r) x ∧
        MonopoleFloer.IsNondegenerate he u (perturbation v b r) (blowUp e x) ∧
        windowMean e (fun _ => V) 0 ≤ ρ ^ (N * τ - 1) ∧ (∀ y, ‖V y‖ ≤ ρ ^ (1 / 2 + N * τ)) ∧
        IsSlowlySmall he u (fun _ => v) (fun _ => m) (N * τ) ρ (fun _ => χ) fun _ => V := by
  obtain ⟨C, hC, H⟩ := exists_isMonopole_of_hasSlowBounds (he := he) hu hu0
  have hn := contMDiff_direction he u hu hu0
  refine ⟨112, by norm_num, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₁, hρ₁⟩ := exists_norm_le_of_windowFour_le he hn
    (fun y => dotProduct_direction_self he u (hu0 y)) (τ := 24 * τ) (by positivity) (by linarith)
  obtain ⟨ρ₂, hρ₂⟩ := eventually_atTop.1 ((tendsto_rpow_atTop hτ).eventually_ge_atTop (C + 16))
  refine ⟨max (max ρ₁ ρ₂) 1, fun ρ r v b m χ A φ hρ hv hv1 hb ht hA hφ h hAφ _ _ hE => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_right _ _).trans hρ
  have hρ0 : 0 < ρ := by linarith
  have hp : C + 16 ≤ ρ ^ τ := hρ₂ ρ ((le_max_right _ _).trans ((le_max_left _ _).trans hρ))
  have hl (k : ℕ) : (ρ ^ (1 / 8 : ℝ)) ^ k = ρ ^ (k / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    ring_nf
  have hX (k : ℕ) : (4 * (4 * ρ ^ τ)) ^ k ≤ ρ ^ (2 * k * τ) := by
    have h1 : 4 * (4 * ρ ^ τ) ≤ ρ ^ τ * ρ ^ τ := by nlinarith
    refine (pow_le_pow_left₀ (by positivity) h1 k).trans_eq ?_
    rw [← Real.rpow_add hρ0, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    ring_nf
  have key {a : ℝ} {k : ℕ} (ha : (ρ ^ (1 / 8 : ℝ)) ^ k * a ≤ (4 * (4 * ρ ^ τ)) ^ 12) :
      a ≤ ρ ^ (24 * τ - k / 8) := by
    have h1 := ha.trans (hX 12)
    rw [hl k] at h1
    refine le_of_mul_le_mul_left (h1.trans_eq ?_) (Real.rpow_pos_of_pos hρ0 (k / 8))
    rw [← Real.rpow_add hρ0]
    push_cast
    ring_nf
  have hmono {a c : ℝ} (hac : a ≤ c) : ρ ^ a ≤ ρ ^ c := Real.rpow_le_rpow_of_exponent_le hρ1 hac
  set E := pathError he u (fun _ y => r • v y - b y) (fun _ => A) fun _ => φ with hEd
  have hEc : E = fun _ => E 0 := funext fun t => pathError_const_apply t
  have hE0 : Continuous (E 0) := by
    have hw := isSmoothField_transversePart hA hφ
    have hg := isSmoothField_gradient_perturbation (he := he) hn hv hb r hw
    have ho := isSmoothField_orbitDirection (he := he) (contMDiff_re_div_two hA) hn hw
    rw [hEd, pathError_const hA]
    exact (contMDiff_extendedSection (w := (0, _ + _)) ⟨contMDiff_const, hg.1.add ho.1,
      hg.2.add ho.2⟩).continuous
  rw [hEc, windowMean_const he hE0] at hE
  have hs := h.hasSlowBounds hu hu0 hA hφ hv.continuous hv1 hρ0.le
  obtain ⟨V, x, hV, hx, hmon, hnd, ⟨h1, h2, h3⟩, h4⟩ := H (4 * ρ ^ τ) (ρ ^ (1 / 8 : ℝ)) r v b m χ
    A φ (by linarith) ((hX 7).trans (hmono (by norm_num; linarith))) hv hb ht hA hφ hs (by
      refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_
      rw [hl 8, ← Real.rpow_add hρ0]
      norm_num
      linarith)
  have h5 (s : ℝ) : windowFour e (fun _ => V) s ≤ ρ ^ (24 * τ - 1 / 2) := by
    rw [windowFour_const he hV.continuous]
    refine (key h2).trans_eq ?_
    norm_num
  refine ⟨V, x, hV, hx, hmon, hnd, ?_, fun y => ?_, fun s => ⟨?_, ?_⟩⟩
  · rw [windowMean_const he hV.continuous]
    exact (key h1).trans (hmono (by norm_num; linarith))
  · obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hV.continuous.continuousOn
    refine (hρ₁ ρ (fun _ y => r • v y - b y) (fun _ => A) (fun _ => φ) (fun _ => V)
      ((le_max_left _ _).trans ((le_max_left _ _).trans hρ)) (hV.comp contMDiff_snd)
      ⟨B, fun _ y => hB y (mem_univ y)⟩ (fun t y => ?_) (fun t y => ?_) h5 0 y).trans
        (hmono (by linarith))
    · have h6 : ρ ^ (1 + τ) ≤ ρ ^ (1 + 24 * τ) := hmono (by linarith)
      have h7 := congrFun (congrFun hEc t) y
      refine ⟨(hAφ y).1.trans h6, (hAφ y).2.1.trans h6, ?_⟩
      rw [← hEd, h7]
      exact (hAφ y).2.2.trans h6
    · rw [← hEd, congrFun hEc t, pathHessian_const]
      exact h4 y
  · exact (h5 s).trans (hmono (by linarith))
  · have h6 : fastVariation he u (fun _ => v) (fun _ => m) (fun _ => χ) (fun _ => V) =
        fun _ => fastPart v m (direction he u) χ V := rfl
    rw [h6, windowFour_const he (hs.continuous_fastPart hV.continuous)]
    exact (key h3).trans (hmono (by norm_num; linarith))

end SeibergWitten.VortexSurface
