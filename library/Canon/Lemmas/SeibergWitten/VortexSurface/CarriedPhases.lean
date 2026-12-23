/-
A phase that makes the spinors of another frame parallel on the normal discs of a curve.
-/
import Canon.Lemmas.SeibergWitten.LargeField.WindingTime
import Canon.Lemmas.SeibergWitten.VortexSurface.BoundedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedDerivatives
import Canon.Lemmas.SeibergWitten.VortexSurface.ConormalAlgebra
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldCommutator
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalMap
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnPhases

/-!
# Parallel turns

An isometry between two frames turns the spinors at each point. On the line bundle of the normal
section `σ` of a curve the derivative of the turn is a multiple of the complex structure. So there
is a phase, of first order in `σ`, that makes the turn parallel along the normal discs of the curve,
up to terms of first order.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_norm_pathDeriv_normalVector_sub_le`: the
  derivative of a normal section along its normal vectors.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.inner_pathDeriv_phase`: the derivative of a turn
  with a phase.
* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_isParallel`: **parallel turns.**
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Skew forms** on the lines `v σ = σ n` are multiples of each other. -/
theorem inner_mul_inner_eq {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {L M : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : ∀ p q, ⟪L p, M q⟫ = -⟪L q, M p⟫) {w x p q : ℍ[ℝ]} (hw : imQ v * w = w * imQ n)
    (hx : imQ v * x = x * imQ n) (hp : imQ v * p = p * imQ n) (hq : imQ v * q = q * imQ n) :
    ⟪w, x⟫ * ⟪L p, M q⟫ = ⟪L w, M (x * imQ n)⟫ * ⟪p * imQ n, q⟫ := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  wlog h1 : ‖w‖ = 1 generalizing w
  · have h2 := this (w := ‖w‖⁻¹ • w) (by rw [mul_smul_comm, hw, smul_mul_assoc])
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0)) h0) (norm_smul_inv_norm h0)
    rw [real_inner_smul_left, map_smul, real_inner_smul_left, mul_assoc, mul_assoc] at h2
    exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 h0)) h2
  obtain ⟨J, hJ⟩ : ∃ J, imQ v * w = J := ⟨_, rfl⟩
  have hJn : w * imQ n = J := by rw [← hw, hJ]
  have hJJ : J * imQ n = -w := by
    rw [← hJn, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one]
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have hwJ : ⟪w, J⟫ = 0 := by
    have h3 := LargeField.inner_imQ_mul v w w
    rw [real_inner_comm, hJ] at h3
    linarith
  have hJx : ⟪J, x * imQ n⟫ = ⟪w, x⟫ := by rw [← hJn, inner_mul_imQ_mul_imQ hn]
  have hG {p q : ℍ[ℝ]} (hp : imQ v * p = p * imQ n) (hq : imQ v * q = q * imQ n) :
      ⟪L p, M q⟫ = (⟪w, p⟫ * ⟪J, q⟫ - ⟪J, p⟫ * ⟪w, q⟫) * ⟪L w, M J⟫ := by
    have h2 := h w w
    have h3 := h J J
    have h4 := h J w
    conv_lhs => rw [eq_inner_smul_add hn hw hp h1, eq_inner_smul_add hn hw hq h1]
    simp only [hJ, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [h4, show ⟪L w, M w⟫ = 0 by linarith, show ⟪L J, M J⟫ = 0 by linarith]
    ring
  have h2 : ⟪p * imQ n, q⟫ = ⟪w, p⟫ * ⟪J, q⟫ - ⟪J, p⟫ * ⟪w, q⟫ := by
    conv_lhs => rw [eq_inner_smul_add hn hw hp h1, hJ, add_mul, smul_mul_assoc, smul_mul_assoc, hJn,
      hJJ, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left]
    ring
  rw [h2, hG hp hq, hG (q := x * imQ n) hw (by rw [← mul_assoc, hx]), hww, real_inner_comm w J, hwJ,
    hJx]
  ring

/-- The transpose is the adjoint. -/
private theorem inner_rotQ (A : Matrix (Fin 3) (Fin 3) ℝ) (p q : ℍ[ℝ]) :
    ⟪rotQ A p, q⟫ = ⟪p, rotQ Aᵀ q⟫ := by
  simp only [Quaternion.inner_def, re_mul_imVec, imVec_star, Quaternion.re_star, rotQ_re,
    imVec_rotQ, dotProduct_neg]
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ P B : ℝ → Y → ℍ[ℝ]}

/-- Normal vectors are bounded by the derivatives of the section. -/
private theorem norm_normalVector_le_mul {t : ℝ} {y : Y} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x, ‖pathDeriv e σ t y x‖ ≤ D * ‖x‖) (w : ℍ[ℝ]) :
    ‖normalVector e σ t y w‖ ≤ D * ‖w‖ := by
  have h1 := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (h (normalVector e σ t y w)) (norm_nonneg w))
  rw [inner_pathDeriv, real_inner_self_eq_norm_sq] at h1
  rcases (norm_nonneg (normalVector e σ t y w)).eq_or_lt with h2 | h2
  · rw [← h2]
    positivity
  · nlinarith

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}

/-- **The derivative along normal vectors** is the identity, up to terms of first order. -/
theorem IsNormalSection.exists_norm_pathDeriv_normalVector_sub_le [CompactSpace Y]
    (h : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv : HasBoundedDerivs e v)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) : ∃ C, 0 ≤ C ∧ ∀ t y, (t, y) ∈ Ω → ∀ w : ℍ[ℝ],
      imQ (v t y) * w = w * imQ (direction he u y) →
        ‖pathDeriv e σ t y (normalVector e σ t y w) - w‖ ≤ C * ‖σ t y‖ * ‖w‖ := by
  obtain ⟨K, hK, h1⟩ := exists_norm_betaPart_pathDeriv_le hn hn1 hv.contMDiff hv.exists_norm_le
  obtain ⟨C, hC⟩ := h.exists_normalVector_le
  obtain ⟨D, hD, h2⟩ := exists_norm_pathDeriv_le_of_forall fun l =>
    (h.exists_norm_le l).imp fun C hC t y => (hC t y).1
  set M := |C| * (1 + (D ^ 2 + 1) ^ 2)
  have hM : 0 ≤ M := by positivity
  refine ⟨M + 1 + K * D, by positivity, fun t y hp w hw => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ a, normalVector e σ t y a = N a :=
    ⟨normalCLM e σ t y, fun a => (normalCLM_apply t y a).symm⟩
  set E := pathDeriv e σ t y (normalVector e σ t y w)
  have hNw : ‖N w‖ ≤ D * ‖w‖ := hN w ▸ norm_normalVector_le_mul hD (h2 t y) w
  have hE : ‖E‖ ≤ D ^ 2 * ‖w‖ := by
    have h3 := (h2 t y (N w)).trans (mul_le_mul_of_nonneg_left hNw hD)
    rwa [← mul_assoc, ← sq, ← hN] at h3
  -- the part in the line bundle
  set x := alphaPart (v t y) (direction he u y) E - w
  have hx : imQ (v t y) * x = x * imQ (direction he u y) := by
    rw [mul_sub, sub_mul, imQ_mul_alphaPart (hv1 t y) (hn1 y), hw]
  have hxw : ‖x‖ ≤ (D ^ 2 + 1) * ‖w‖ := by
    have h3 := (norm_sub_le (alphaPart (v t y) (direction he u y) E) w).trans
      (add_le_add_left (norm_alphaPart_le (hv1 t y) (hn1 y) E) _)
    linarith
  have h3 : ‖x‖ ^ 2 = 1 / 4 * ((‖N (w + x)‖ ^ 2 - ‖w + x‖ ^ 2) -
      (‖N (w - x)‖ ^ 2 - ‖w - x‖ ^ 2)) := by
    have h4 : ‖x‖ ^ 2 = ⟪N w, N x⟫ - ⟪w, x⟫ := by
      rw [← hN, ← hN x, ← inner_pathDeriv, ← inner_alphaPart_left (hv1 t y) (hn1 y) hx,
        ← inner_sub_left, real_inner_self_eq_norm_sq]
    simp only [h4, map_add, map_sub, norm_add_sq_real, norm_sub_sq_real]
    ring
  have h4 : ‖x‖ ≤ (M + 1) * ‖σ t y‖ * ‖w‖ := by
    have h5 := hC t y hp (w + x) (by rw [mul_add, add_mul, hw, hx])
    have h6 := hC t y hp (w - x) (by rw [mul_sub, sub_mul, hw, hx])
    rw [hN] at h5 h6
    have h7 := parallelogram_law_with_norm ℝ w x
    have h8 := pow_le_pow_left₀ (norm_nonneg x) hxw 2
    have h9 : ‖x‖ ^ 2 ≤ M * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2 := by
      have h10 := abs_le.1 h5
      have h11 := abs_le.1 h6
      have h12 : ‖x‖ ^ 2 ≤ 1 / 2 * (C * ‖σ t y‖ ^ 2 * (‖w‖ ^ 2 + ‖x‖ ^ 2)) := by
        have h13 := congrArg (C * ‖σ t y‖ ^ 2 * ·) h7
        simp only [mul_add] at h13 ⊢
        linarith
      have h13 : C * ‖σ t y‖ ^ 2 * (‖w‖ ^ 2 + ‖x‖ ^ 2) ≤
          |C| * ‖σ t y‖ ^ 2 * (‖w‖ ^ 2 + ((D ^ 2 + 1) * ‖w‖) ^ 2) := by
        gcongr
        exact le_abs_self C
      refine h12.trans ((mul_le_mul_of_nonneg_left h13 (by norm_num)).trans ?_)
      have h14 : |C| * ‖σ t y‖ ^ 2 * (‖w‖ ^ 2 + ((D ^ 2 + 1) * ‖w‖) ^ 2) =
          M * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2 := by ring
      rw [h14]
      have h15 : 0 ≤ M * ‖σ t y‖ ^ 2 * ‖w‖ ^ 2 := by positivity
      linarith
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    refine h9.trans ?_
    rw [mul_pow, mul_pow]
    gcongr
    nlinarith
  have h5 := h1 σ h.contMDiff h.imQ_mul t y (normalVector e σ t y w)
  have h6 : E - w = x + betaPart (v t y) (direction he u y) E := by
    conv_lhs => rw [← alphaPart_add_betaPart (v t y) (direction he u y) E]
    exact add_sub_right_comm _ _ _
  rw [h6]
  refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans ?_)
  rw [hN]
  have h7 := mul_le_mul_of_nonneg_left hNw (show 0 ≤ K * ‖σ t y‖ by positivity)
  linarith

namespace FrameTurn.Carries

variable {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T : FrameTurn Y} (hT : T.Carries he u he' u')
include hT

private theorem imQ_mulVec (y : Y) : imQ (T.matrix y *ᵥ direction he u (T.map y)) =
    T.unit y * imQ (direction he' u' y) * star (T.unit y) := by
  have h1 : T.unit y * star (T.unit y) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hT.norm_unit]
    simp
  rw [hT.imQ_direction, mul_assoc, mul_assoc, h1, mul_one, ← mul_assoc, h1, one_mul]

/-- The unit field of the first frame is smooth. -/
theorem contMDiff_direction_left (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u')) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u) := by
  have h1 := contMDiff_bilin (.mul ℝ ℍ[ℝ]) (contMDiff_bilin (.mul ℝ ℍ[ℝ]) hT.contMDiff_unit
    (imQCLM.contMDiff.comp hn')) (starQuaternionCLM.contMDiff.comp hT.contMDiff_unit)
  have h2 := (contMDiff_turnSpinor (A := fun y => (T.matrix y)ᵀ)
    (fun i k => hT.contMDiff_matrix k i) (contMDiff_const (c := 1))).clm_apply h1
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => direction he u (T.map y) := by
    refine (imVecCLM.contMDiff.comp h2).congr fun y => ?_
    have h4 : imVecCLM (rotQ (T.matrix y)ᵀ (T.unit y * imQ (direction he' u' y) *
        star (T.unit y)) * 1) = direction he u (T.map y) := by
      rw [← hT.imQ_mulVec, mul_one, rotQ_imQ, Matrix.mulVec_mulVec,
        mul_eq_one_comm.1 (hT.mul_transpose y), Matrix.one_mulVec]
      exact imVec_imQ _
    exact h4.symm
  exact (h3.comp T.map.symm.contMDiff).congr fun y =>
    congrArg (direction he u) (T.map.apply_symm_apply y).symm

/-- The unit field of the first frame has length one. -/
theorem dotProduct_direction_left
    (hn' : ∀ y, direction he' u' y ⬝ᵥ direction he' u' y = 1) (y : Y) :
    direction he u y ⬝ᵥ direction he u y = 1 := by
  obtain ⟨y, rfl⟩ := T.map.surjective y
  have h1 : star (T.unit y) * T.unit y = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hT.norm_unit]
    simp
  have h2 : imQ (T.matrix y *ᵥ direction he u (T.map y)) *
      imQ (T.matrix y *ᵥ direction he u (T.map y)) = -1 := by
    rw [hT.imQ_mulVec]
    calc _ = T.unit y * imQ (direction he' u' y) * (star (T.unit y) * T.unit y) *
        imQ (direction he' u' y) * star (T.unit y) := by simp only [mul_assoc]
      _ = _ := by
        rw [h1, mul_one, mul_assoc (T.unit y), imQ_mul_self_of_dotProduct_self (hn' y), mul_neg_one,
          neg_mul, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hT.norm_unit]
        simp
  rw [← dotProduct_mulVec_mulVec (mul_eq_one_comm.1 (hT.mul_transpose y))]
  have h3 := congrArg QuaternionAlgebra.re h2
  rw [imQ_mul_imQ_eq] at h3
  simpa [imQ_re] using h3

variable [CompactSpace Y]

/-- The derivative of a turn with a phase, on a line. -/
theorem inner_pathDeriv_phase (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u'))
    (hn1' : ∀ y, direction he' u' y ⬝ᵥ direction he' u' y = 1) {θ : Y → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ) (b : Y → Fin 3 → ℝ) (t : ℝ) {y : Y} {a : Fin 3 → ℝ}
    (ha : a ⬝ᵥ a = 1) {p q : ℍ[ℝ]} (hp : imQ a * p = p * imQ (direction he u (T.map y)))
    (hq : imQ a * q = q * imQ (direction he u (T.map y))) (h : ℍ[ℝ]) :
    let T' : FrameTurn Y := { T with
      unit := fun y => spinorSMul (direction he' u' y) (Complex.exp (θ y * Complex.I)) (T.unit y)
      base := b }
    ⟪pathDeriv e' (fun _ => T'.turn) t y h p, T'.turn y q⟫ =
      ⟪pathDeriv e' (fun _ => T.turn) t y h p, T.turn y q⟫ -
        pathDeriv e' (fun _ => θ) t y h * ⟪p * imQ (direction he u (T.map y)), q⟫ := by
  intro T'
  set N : Y → ℍ[ℝ] := fun y => imQ (direction he' u' y)
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ N := imQCLM.contMDiff.comp hn'
  have hNN (y : Y) : N y * N y = -1 := imQ_mul_self_of_dotProduct_self (hn1' y)
  set c : Y → ℍ[ℝ] := fun y => Real.cos (θ y) • 1 - Real.sin (θ y) • N y
  have hcos : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => Real.cos (θ y) :=
    Real.contDiff_cos.comp_contMDiff hθ
  have hsin : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => Real.sin (θ y) :=
    Real.contDiff_sin.comp_contMDiff hθ
  have hT' (y : Y) (p : ℍ[ℝ]) : T'.turn y p = T.turn y p * c y := by
    have h1 (r : ℝ) : (r : ℍ[ℝ]) = r • 1 := by ext <;> simp
    change rotQ (T.matrix y) p * (T.unit y * (((Complex.exp (θ y * Complex.I)).re : ℍ[ℝ]) -
      (Complex.exp (θ y * Complex.I)).im • N y)) = rotQ (T.matrix y) p * T.unit y * c y
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h1, mul_assoc]
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c := (hcos.smul contMDiff_const).sub (hsin.smul hN)
  obtain ⟨m, hm⟩ : ∃ m, pathDeriv e' (fun _ => N) t y h = m := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, pathDeriv e' (fun _ => θ) t y h = x := ⟨_, rfl⟩
  have hN' := hasBoundedDerivs_const he' hN
  have hθd := (hasBoundedDerivs_const he' hθ).mdifferentiableAt (t := t) (y := y)
  have h1 : m * N y + N y * m = 0 := by
    have h2 := hN'.pathDeriv_bilin hN' (.mul ℝ ℍ[ℝ]) (t := t) (y := y) h
    simp only [ContinuousLinearMap.mul_apply', hNN, pathDeriv_const, hm] at h2
    exact h2.symm
  have h2 : pathDeriv e' (fun _ => c) t y h =
      -(x * Real.sin (θ y)) • 1 - (x * Real.cos (θ y)) • N y - Real.sin (θ y) • m := by
    have h3 := VortexSurface.pathDeriv_comp (e := e') (f := fun _ => θ) hθd
      Real.differentiable_cos.differentiableAt h
    have h4 := VortexSurface.pathDeriv_comp (e := e') (f := fun _ => θ) hθd
      Real.differentiable_sin.differentiableAt h
    have h5 := (hasBoundedDerivs_const he' hcos).pathDeriv_clm (t := t) (y := y)
      (.toSpanSingleton ℝ (1 : ℍ[ℝ])) h
    have h6 := (hasBoundedDerivs_const he' hsin).pathDeriv_bilin hN' (.lsmul ℝ ℝ) (t := t) (y := y)
      h
    have h7 := HasBoundedDerivs.pathDeriv_sub
      (hasBoundedDerivs_const he' (hcos.smul (contMDiff_const (c := (1 : ℍ[ℝ])))))
      (hasBoundedDerivs_const he' (hsin.smul hN)) (t := t) (y := y) h
    simp only [fderiv_eq_smul_deriv, Real.deriv_cos, Real.deriv_sin, hx, smul_eq_mul] at h3 h4
    simp only [ContinuousLinearMap.toSpanSingleton_apply, h3, h4, hm,
      ContinuousLinearMap.lsmul_apply] at h5 h6
    refine h7.trans ((congrArg₂ (· - ·) h5 h6).trans ?_)
    module
  have h3 : pathDeriv e' (fun _ => T'.turn) t y h p =
      pathDeriv e' (fun _ => T.turn) t y h p * c y +
        T.turn y p * pathDeriv e' (fun _ => c) t y h := by
    have hτ := hasBoundedDerivs_const he' hT.contMDiff_turn
    have h4 := hτ.pathDeriv_clm (t := t) (y := y) (.apply ℝ ℍ[ℝ] p) h
    have h5 := hasBoundedDerivs_const he' (hT.contMDiff_turn.clm_apply (contMDiff_const (c := p)))
    have h6 := h5.pathDeriv_bilin (hasBoundedDerivs_const he' hc) (.mul ℝ ℍ[ℝ]) (t := t) (y := y) h
    have hτ' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T'.turn := by
      refine ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hc).clm_comp hT.contMDiff_turn
        |>.congr fun y => ContinuousLinearMap.ext fun p => ?_
      exact hT' y p
    have h7 := (hasBoundedDerivs_const he' hτ').pathDeriv_clm (t := t) (y := y) (.apply ℝ ℍ[ℝ] p) h
    simp only [ContinuousLinearMap.apply_apply, hT'] at h4 h7
    rw [← h7, ← h4]
    exact h6
  have hsc : star (c y) = Real.cos (θ y) • 1 + Real.sin (θ y) • N y := by
    simp only [c, N, star_sub, Quaternion.star_smul, star_one, LargeField.star_imQ, smul_neg,
      sub_neg_eq_add]
  have h4 : c y * star (c y) = 1 := by
    rw [hsc]
    simp only [c, sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hNN]
    match_scalars
    · linear_combination Real.sin_sq_add_cos_sq (θ y)
    · ring
  have h5 : pathDeriv e' (fun _ => c) t y h * star (c y) = -(x • N y) -
      (Real.sin (θ y) * Real.cos (θ y)) • m - (Real.sin (θ y) ^ 2) • (m * N y) := by
    rw [h2, hsc]
    simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hNN]
    match_scalars
    · ring
    · linear_combination -x * Real.sin_sq_add_cos_sq (θ y)
    · ring
    · ring
  have h6 (β : ℍ[ℝ]) (hβ : β * N y = -(N y * β)) :
      (T.turn y p * β * star (T.turn y q)).re = 0 := by
    refine re_mul_star_eq_zero (v := T.matrix y *ᵥ a) (n := direction he' u' y) ?_ ?_ ?_
    · rw [dotProduct_mulVec_mulVec (mul_eq_one_comm.1 (hT.mul_transpose y)), ha]
    · rw [← rotQ_imQ, ← hT.turn_mul, hq, hT.turn_mul_direction]
    · rw [← mul_assoc, ← rotQ_imQ, ← hT.turn_mul, hp, hT.turn_mul_direction, mul_assoc, mul_assoc,
        hβ, mul_neg, neg_neg]
  rw [h3, hT' y q, inner_add_left, ← hT.inner_turn y (p * _), hT.turn_mul_direction]
  simp only [Quaternion.inner_def, star_mul]
  have h7 (a d : ℍ[ℝ]) : a * d * (star (c y) * star (T.turn y q)) =
      a * (d * star (c y)) * star (T.turn y q) := by simp only [mul_assoc]
  have h8 : m * N y = -(N y * m) := eq_neg_of_add_eq_zero_left h1
  rw [h7, h7, h4, h5, mul_one, mul_sub, mul_sub, mul_neg, sub_mul, sub_mul, neg_mul]
  simp only [mul_smul_comm, smul_mul_assoc, Quaternion.re_sub, Quaternion.re_neg,
    Quaternion.re_smul]
  rw [h6 m h8, h6 (m * N y) (by rw [h8, neg_mul, mul_assoc, h8, mul_neg, neg_neg]), hx, smul_zero,
    smul_zero, sub_zero, sub_zero, ← sub_eq_add_neg, smul_eq_mul]

/-- **The phase.** It is zero where the turn does not change. -/
theorem exists_isParallel
    (hu' : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) Y))) (hu0' : ∀ x, u' x ≠ 0)
    (h : IsNormalSection he u v Ω σ P B)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hvs : ∀ t, v t = v 0) (hσs : ∀ t, σ t = σ 0) :
    ∃ θ : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ θ ∧
      (∀ y, (∀ᶠ z in 𝓝 y, T.turn z = T.turn y) → θ y = 0) ∧
      let T' : FrameTurn Y := { T with
        unit := fun y => spinorSMul (direction he' u' y) (Complex.exp (θ y * Complex.I)) (T.unit y)
        base := (gaugeField he' u' (fun y => Complex.exp (θ y * Complex.I)) (T.base, 0)).1 }
      T'.Carries he u he' u' ∧ T'.IsParallel he u e' v Ω σ := by
  have hn' := contMDiff_direction he' u' hu' hu0'
  have hn1' (y : Y) := dotProduct_direction_self he' u' (hu0' y)
  have hn := hT.contMDiff_direction_left hn'
  have hn1 := hT.dotProduct_direction_left hn1'
  obtain ⟨v₀, rfl⟩ : ∃ v₀ : Y → Fin 3 → ℝ, v = fun _ => v₀ := ⟨v 0, funext hvs⟩
  obtain ⟨σ₀, rfl⟩ : ∃ σ₀ : Y → ℍ[ℝ], σ = fun _ => σ₀ := ⟨σ 0, funext hσs⟩
  have hv₀ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v₀ :=
    hv.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  have hσ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ₀ :=
    h.contMDiff.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  -- derivatives of functions that do not depend on the time
  have hD {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : Y → W}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ f) (k : Fin 4) :
      ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ fun y => pathDeriv e' (fun _ => f) 0 y (VortexSurface.unit k) :=
    (contMDiff_pathDeriv he' (f := fun _ : ℝ => f) (hf.comp contMDiff_snd) _).comp
      (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)
  set s : Y → ℍ[ℝ] := fun y => σ₀ (T.map y)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s := hσ₀.comp T.map.contMDiff
  set K : Fin 4 → Y → ℍ[ℝ] := fun k y => T.turn y
    (pathDeriv e' (fun _ => s) 0 y (VortexSurface.unit k)) * imQ (direction he' u' y)
  have hK (k : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (K k) :=
    contMDiff_bilin (.mul ℝ ℍ[ℝ]) (hT.contMDiff_turn.clm_apply (hD hs k))
      (imQCLM.contMDiff.comp hn')
  let ip : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℝ :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := ℍ[ℝ])).toContinuousLinearMap
  set Λ : Y → ℍ[ℝ] →L[ℝ] ℝ := fun y => ∑ k, (ip (K k y)).comp
    (pathDeriv e' (fun _ => T.turn) 0 y (VortexSurface.unit k))
  have hΛ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℝ) ∞ Λ := contMDiff_finsetSum fun k _ =>
    (ip.contMDiff.comp (hK k)).clm_comp (hD hT.contMDiff_turn k)
  have hθ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => Λ y (s y) := hΛ.clm_apply hs
  refine ⟨_, hθ, fun y hy => ?_, hT.phase hu' hu0' hθ, ?_⟩
  · have h0 (i : Fin 3) : frameDeriv e' i T.turn y = 0 := by
      rw [frameDeriv, Filter.EventuallyEq.mfderiv_eq hy, mfderiv_const]
      rfl
    have h1 (x : ℍ[ℝ]) : pathDeriv e' (fun _ => T.turn) 0 y x = 0 := by simp [pathDeriv, h0]
    simp [Λ, h1]
  -- the bounds
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_pathDeriv_le_of_forall
    (hasBoundedDerivs_const he' hΛ).exists_norm_le
  obtain ⟨C₂, h2⟩ := (hasBoundedDerivs_const he' hΛ).exists_norm_le []
  obtain ⟨C₃, hC₃, h3⟩ := exists_norm_pathDeriv_le_of_forall
    (hasBoundedDerivs_const he' hT.contMDiff_turn).exists_norm_le
  obtain ⟨C₄, hC₄, h4⟩ := h.exists_norm_pathDeriv_normalVector_sub_le hn hn1
    (hasBoundedDerivs_const he hv₀) hv1
  obtain ⟨C₅, hC₅, h5⟩ := exists_norm_betaPart_pathDeriv_le hn hn1 hv
    (hasBoundedDerivs_const he hv₀).exists_norm_le
  obtain ⟨C₆, hC₆, h6⟩ := exists_norm_pathDeriv_le_of_forall fun l =>
    (h.exists_norm_le l).imp fun C hC t y => (hC t y).1
  refine ⟨C₁ * C₆ + |C₂| * C₄ + 4 * (C₅ * C₃), fun t y hy p q w hpqw => ?_⟩
  have hp := hpqw p (by simp)
  have hq := hpqw q (by simp)
  have hw := hpqw w (by simp)
  rw [hT.inner_pathDeriv_phase hn' hn1' hθ _ t (hv1 t (T.map y)) hp hq]
  set X := rotQ (T.matrix y) (normalVector e (fun _ => σ₀) t (T.map y) w)
  have hst {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Y → W) (x : ℍ[ℝ]) :
      pathDeriv e' (fun _ => f) t y x = pathDeriv e' (fun _ => f) 0 y x := by
    simp [pathDeriv]
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ k,
    pathDeriv e' (fun _ => T.turn) 0 y (VortexSurface.unit k) = L k := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin 4 → ℍ[ℝ], ∀ k,
    pathDeriv e' (fun _ => s) 0 y (VortexSurface.unit k) = D k := ⟨_, fun _ => rfl⟩
  set x : Fin 4 → ℍ[ℝ] := fun k => alphaPart (v₀ (T.map y)) (direction he u (T.map y)) (D k)
  set β : Fin 4 → ℍ[ℝ] := fun k => betaPart (v₀ (T.map y)) (direction he u (T.map y)) (D k)
  set n := imQ (direction he u (T.map y))
  have hx (k : Fin 4) : imQ (v₀ (T.map y)) * x k = x k * n :=
    imQ_mul_alphaPart (hv1 t (T.map y)) (hn1 (T.map y))
  have hDk (k : Fin 4) : pathDeriv e (fun _ => σ₀) t (T.map y)
      (rotQ (T.matrix y)ᵀ (VortexSurface.unit k)) = D k := by
    have h7 := hT.pathDeriv_comp (f := fun _ => σ₀) (t := t) (y := y)
      (h.contMDiff.mdifferentiableAt (by simp)) (VortexSurface.unit k)
    rw [← hD, ← h7]
    exact hst s _
  have hXk (k : Fin 4) : ⟪VortexSurface.unit k, X⟫ = ⟪w, x k⟫ := by
    rw [real_inner_comm (x k) w, inner_alphaPart_left (hv1 t (T.map y)) (hn1 (T.map y)) hw, ← hDk,
      inner_pathDeriv, inner_rotQ, Matrix.transpose_transpose]
  have hskew (k : Fin 4) (p q : ℍ[ℝ]) : ⟪L k p, T.turn y q⟫ = -⟪L k q, T.turn y p⟫ := by
    have hτ (p : ℍ[ℝ]) := hT.contMDiff_turn.clm_apply (contMDiff_const (c := p))
    have h7 := (hasBoundedDerivs_const he' (hτ p)).pathDeriv_bilin
      (hasBoundedDerivs_const he' (hτ q)) ip (t := 0) (y := y) (VortexSurface.unit k)
    have h8 (p : ℍ[ℝ]) := (hasBoundedDerivs_const he' hT.contMDiff_turn).pathDeriv_clm (t := 0)
      (y := y) (.apply ℝ ℍ[ℝ] p) (VortexSurface.unit k)
    have h9 : (fun (_ : ℝ) y => ip (T.turn y p) (T.turn y q)) = fun _ _ => ⟪p, q⟫ :=
      funext₂ fun _ y => hT.inner_turn y p q
    simp only [ContinuousLinearMap.apply_apply, hL] at h8
    rw [h9, pathDeriv_const, h8, h8] at h7
    have h10 : 0 = ⟪L k p, T.turn y q⟫ + ⟪T.turn y p, L k q⟫ := h7
    rw [real_inner_comm (L k q)] at h10
    linarith
  have h7 : ⟪pathDeriv e' (fun _ => T.turn) t y X p, T.turn y q⟫ =
      (∑ k, ⟪L k w, T.turn y (x k * n)⟫) * ⟪p * n, q⟫ := by
    rw [hst, pathDeriv_eq_sum, sum_apply, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hL, hXk, smul_apply, real_inner_smul_left]
    exact inner_mul_inner_eq (hn1 (T.map y)) (hskew k) hw (hx k) hp hq
  have h8 : pathDeriv e' (fun _ y => Λ y (s y)) t y X =
      pathDeriv e' (fun _ => Λ) t y X (s y) + Λ y (pathDeriv e (fun _ => σ₀) t (T.map y)
        (normalVector e (fun _ => σ₀) t (T.map y) w) - w) + Λ y w := by
    have h8 := (hasBoundedDerivs_const he' hΛ).pathDeriv_bilin (hasBoundedDerivs_const he' hs)
      (.id ℝ (ℍ[ℝ] →L[ℝ] ℝ)) (t := t) (y := y) X
    have h9 := hT.pathDeriv_comp (f := fun _ => σ₀) (t := t) (y := y)
      (h.contMDiff.mdifferentiableAt (by simp)) X
    rw [rotQ_rotQ_of_mul_eq_one (mul_eq_one_comm.1 (hT.mul_transpose y))] at h9
    rw [← h9, add_assoc, ← map_add, sub_add_cancel]
    exact h8
  have h9 : Λ y w = ∑ k, ⟪L k w, T.turn y (x k * n)⟫ + ∑ k, ⟪L k w, T.turn y (β k * n)⟫ := by
    rw [← Finset.sum_add_distrib]
    refine (sum_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    have h10 : D k = x k + β k := (alphaPart_add_betaPart _ _ _).symm
    rw [← inner_add_right, ← map_add, ← add_mul, ← h10, hT.turn_mul_direction, real_inner_comm,
      ← hD, ← hL]
    rfl
  have h10 : ‖X‖ ≤ C₆ * ‖w‖ := by
    rw [norm_rotQ (hT.mul_transpose y)]
    exact norm_normalVector_le_mul hC₆ (h6 t (T.map y)) w
  have h11 : |pathDeriv e' (fun _ => Λ) t y X (s y)| ≤ C₁ * C₆ * ‖σ₀ (T.map y)‖ * ‖w‖ := by
    refine (((pathDeriv e' (fun _ => Λ) t y X).le_opNorm (s y)).trans (mul_le_mul_of_nonneg_right
      ((h1 t y X).trans (mul_le_mul_of_nonneg_left h10 hC₁)) (norm_nonneg (s y)))).trans_eq ?_
    ring
  have h12 : |Λ y (pathDeriv e (fun _ => σ₀) t (T.map y)
      (normalVector e (fun _ => σ₀) t (T.map y) w) - w)| ≤
        |C₂| * C₄ * ‖σ₀ (T.map y)‖ * ‖w‖ := by
    refine (((Λ y).le_opNorm _).trans (mul_le_mul ((h2 t y).trans (le_abs_self C₂))
      (h4 t (T.map y) hy w hw) (norm_nonneg _) (abs_nonneg C₂))).trans_eq ?_
    ring
  have h13 : |∑ k, ⟪L k w, T.turn y (β k * n)⟫| ≤ 4 * (C₅ * C₃) * ‖σ₀ (T.map y)‖ * ‖w‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => C₃ * ‖w‖ * (C₅ * ‖σ₀ (T.map y)‖)) fun k _ => ?_).trans_eq ?_)
    · refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      · have h14 := h3 0 y (VortexSurface.unit k)
        rw [VortexSurface.norm_unit, mul_one, hL] at h14
        exact (L k).le_of_opNorm_le h14 w
      · have h14 := h5 (fun _ => σ₀) h.contMDiff h.imQ_mul t (T.map y)
          (rotQ (T.matrix y)ᵀ (VortexSurface.unit k))
        rw [hDk, norm_rotQ (by
          rw [Matrix.transpose_transpose, mul_eq_one_comm.1 (hT.mul_transpose y)]),
          VortexSurface.norm_unit, mul_one] at h14
        rw [hT.norm_turn, norm_mul, norm_imQ (hn1 (T.map y)), mul_one]
        exact h14
    · simp
      ring
  have h14 : |⟪p * n, q⟫| ≤ ‖p‖ * ‖q‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_mul, norm_imQ (hn1 (T.map y)), mul_one]
  rw [h7, h8, h9, ← sub_mul, abs_mul]
  have h15 := mul_le_mul (add_le_add (add_le_add h11 h12) h13) h14 (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans (h15.trans_eq (by ring))
  rw [abs_sub_comm]
  refine (le_of_eq (congrArg _ ?_)).trans (abs_add_three _ _ _)
  ring

end FrameTurn.Carries

end SeibergWitten.VortexSurface
