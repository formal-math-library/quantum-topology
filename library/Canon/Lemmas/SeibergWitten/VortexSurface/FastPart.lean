/-
The symbol of the linearised Seiberg-Witten equations on fast parts.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.PlaneFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Fast parts and the symbol

On the fast parts of variations the symbol of the linearised Seiberg-Witten equations is complex
linear along the planes that stand for the normal directions. So the terms with the curvature of the
connection, and those with the derivatives of the spinor, contain only the sum of the equations of
the connection and of the spinor.

## Main definition

* `SeibergWitten.VortexSurface.spinorRight`: right multiplication of the spinor of a variation.

## Main results

* `SeibergWitten.VortexSurface.IsPlaneFrame.pathSymbol_imQ_mul`: the symbol on fast parts.
* `SeibergWitten.VortexSurface.IsPlaneFrame.abs_sum_inner_massTerm_le`: the term with the
  derivatives of the spinor.
* `SeibergWitten.VortexSurface.IsPlaneFrame.le_sum_symbolProduct`: the term with the curvature.
-/

open MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Right multiplication of the spinor of a variation. The one-form is omitted. -/
def spinorRight : ℍ[ℝ] →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun q V => WithLp.toLp 2 ((0 : ℍ[ℝ]), V.snd * q))
      (fun _ _ _ => (WithLp.ofLp_injective 2) (Prod.ext (add_zero _).symm (mul_add _ _ _)))
      (fun _ _ _ => (WithLp.ofLp_injective 2) (Prod.ext (smul_zero _).symm (mul_smul_comm _ _ _)))
      (fun _ _ _ => (WithLp.ofLp_injective 2) (Prod.ext (add_zero _).symm (add_mul _ _ _)))
      fun _ _ _ => (WithLp.ofLp_injective 2) (Prod.ext (smul_zero _).symm (smul_mul_assoc _ _ _))))

variable (s : ℝ) (c q : ℍ[ℝ]) (n : Fin 3 → ℝ) (V W : SpinorPair)

theorem spinorRight_apply : spinorRight q V = WithLp.toLp 2 ((0 : ℍ[ℝ]), V.snd * q) :=
  rfl

theorem norm_spinorRight_le : ‖spinorRight q V‖ ≤ ‖q‖ * ‖V‖ := by
  rw [spinorRight_apply, WithLp.norm_toLp_snd, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ V) (norm_nonneg q)

/-- The symbol is complex linear. -/
theorem pathSymbol_spinorRight :
    pathSymbol s c (spinorRight q V) = spinorRight q (pathSymbol s c V) :=
  (WithLp.ofLp_injective 2) (Prod.ext (mul_zero _) (mul_assoc _ _ _).symm)

/-- Multiplication by an imaginary quaternion is skew. -/
theorem inner_spinorRight :
    ⟪V, spinorRight (imQ n) W⟫ = -⟪spinorRight (imQ n) V, W⟫ := by
  rw [spinorRight_apply, spinorRight_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪V.fst, (0 : ℍ[ℝ])⟫ + ⟪V.snd, W.snd * imQ n⟫ =
    -(⟪(0 : ℍ[ℝ]), W.fst⟫ + ⟪V.snd * imQ n, W.snd⟫)
  rw [inner_mul_imQ, inner_zero_left, inner_zero_right, zero_add, zero_add, neg_neg]

theorem inner_self_spinorRight : ⟪V, spinorRight (imQ n) V⟫ = 0 := by
  have h := inner_spinorRight n V V
  rw [real_inner_comm V (spinorRight (imQ n) V)] at h
  linarith

theorem symbolProduct_spinorRight {s : ℝ} (hs : s = 1 ∨ s = -1) (j k : Fin 4) :
    symbolProduct s j k V (spinorRight (imQ n) W) =
      symbolProduct s j k W (spinorRight (imQ n) V) := by
  rw [symbolProduct_swap hs j k W, symbolProduct_apply, symbolProduct_apply,
    pathSymbol_spinorRight, pathSymbol_spinorRight, inner_spinorRight, inner_spinorRight]
  ring

/-- The symbol in terms of the units. -/
theorem pathSymbol_eq_sum : pathSymbol s q V = ∑ k, ⟪q, unit k⟫ • pathSymbol s (unit k) V := by
  conv_lhs => rw [← sum_inner_smul_unit q, ← symbolBilin_apply]
  simp only [map_sum, map_smul, sum_apply, smul_apply, symbolBilin_apply]

/-- The terms that are linear in the field, with the symbol of the one-form. -/
theorem fieldTerm_eq_sub (a φ : ℍ[ℝ]) : fieldTerm s n a φ V =
    massTerm (φ * imQ n) V - (1 / 2 : ℝ) • pathSymbol s a (spinorRight (imQ n) V) := by
  rw [fieldTerm, pathSymbol_spinorRight]
  refine Eq.trans (congrArg (massTerm (φ * imQ n) V + ·) ?_) (sub_eq_add_neg _ _).symm
  refine (WithLp.ofLp_injective 2) (Prod.ext (neg_eq_zero.2 (smul_zero _)).symm ?_)
  change (1 / 2 : ℝ) • (_ * V.snd * imQ n) = -((1 / 2 : ℝ) • (_ * V.snd * imQ n))
  rw [← smul_neg, ← neg_mul, ← neg_mul, neg_sub]

private theorem pathSymbol_one : pathSymbol 1 c V = WithLp.toLp 2 (c * V.fst, star c * V.snd) := by
  rw [pathSymbol, one_mul, ← neg_add_eq_sub, ← Quaternion.im_star]
  have h1 : c.im + (c.re : ℍ[ℝ]) = c := by ext <;> simp
  have h2 : (star c).im + (c.re : ℍ[ℝ]) = star c := by ext <;> simp
  rw [h1, h2]

private theorem pathSymbol_neg_one :
    pathSymbol (-1) c V = WithLp.toLp 2 (-(star c * V.fst), -(c * V.snd)) := by
  have h1 : c.im + ((-1 * c.re : ℝ) : ℍ[ℝ]) = -star c := by ext <;> simp
  have h2 : ((-1 * c.re : ℝ) : ℍ[ℝ]) - c.im = -c := by ext <;> simp
  rw [pathSymbol, h1, h2, neg_mul, neg_mul]

variable {s n V} {v m : Fin 3 → ℝ} {h k : ℍ[ℝ]}

/-- The product of the symbol and the mass term. -/
theorem inner_pathSymbol_massTerm_self :
    ⟪pathSymbol s c V, massTerm q V⟫ = 2 * ⟪(pathSymbol s c V).fst * q, V.snd⟫ := by
  obtain ⟨a, ψ⟩ := V
  simp [pathSymbol, massTerm_apply, WithLp.prod_inner_apply, Quaternion.inner_def]
  ring

namespace IsPlaneFrame

variable (hf : IsPlaneFrame v m h k) (hn : n ⬝ᵥ n = 1) (hs : s = 1 ∨ s = -1)
  (hV : slowHalf s v m n V = 0)

include hf hs hV

/-- **The symbol on fast parts** is complex linear along the normal plane. -/
theorem pathSymbol_imQ_mul : pathSymbol s (imQ v * h) V =
    WithLp.toLp 2 (-((pathSymbol s h V).fst * imQ v), (pathSymbol s h V).snd * imQ n) := by
  have hv2 (x : ℍ[ℝ]) : imQ v * (imQ v * x) = -x := hf.imQ_mul_imQ_mul x
  have hm2 (x : ℍ[ℝ]) : imQ m * (imQ m * x) = -x := by
    rw [← mul_assoc, imQ_mul_self_of_unit hf.right_unit, neg_one_mul]
  have hvs : star (imQ v) = -imQ v := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h0 {x y : ℍ[ℝ]} (h : (1 / 2 : ℝ) • (x - y) = 0) : x = y :=
    sub_eq_zero.1 ((smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).1 h)
  rcases hs with rfl | rfl
  · rw [slowHalf, if_pos one_pos] at hV
    have h1 : V.fst = imQ m * V.fst * imQ v := h0 (congrArg WithLp.fst hV)
    have h2 : V.snd = imQ v * V.snd * imQ n := h0 (congrArg WithLp.snd hV)
    rw [pathSymbol_one, pathSymbol_one]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change imQ v * h * V.fst = -(h * V.fst * imQ v)
      conv_lhs => rw [hf.mul_normal, h1, mul_assoc, mul_assoc, hm2]
      rw [mul_neg, mul_assoc]
    · change star (imQ v * h) * V.snd = star h * V.snd * imQ n
      conv_lhs => rw [h2, star_mul, hvs, mul_neg, neg_mul, mul_assoc, mul_assoc, hv2]
      rw [mul_neg, neg_neg, mul_assoc]
  · rw [slowHalf, if_neg (by norm_num)] at hV
    have h1 : V.fst = -(imQ v * V.fst * imQ v) := h0 (by
      rw [sub_neg_eq_add]
      exact congrArg WithLp.fst hV)
    have h2 : V.snd = -(imQ m * V.snd * imQ n) := h0 (by
      rw [sub_neg_eq_add]
      exact congrArg WithLp.snd hV)
    rw [pathSymbol_neg_one, pathSymbol_neg_one]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
    · change -(star (imQ v * h) * V.fst) = -(-(star h * V.fst) * imQ v)
      conv_lhs => rw [h1, star_mul, hvs]
      simp only [mul_neg, neg_mul, neg_neg, mul_assoc, hv2]
    · change -(imQ v * h * V.snd) = -(h * V.snd) * imQ n
      conv_lhs => rw [hf.mul_normal, h2, mul_neg, neg_neg, mul_assoc, mul_assoc, hm2]
      rw [mul_neg, neg_mul, mul_assoc]

/-- **The term with the derivatives of the spinor** is small on fast parts, if the derivatives along
the second plane and the value of the Dirac operator are so. -/
theorem abs_sum_inner_massTerm_le (hn : n ⬝ᵥ n = 1) {D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} {b : ℝ} (h1 : ‖D k‖ ≤ b)
    (h2 : ‖D (imQ v * k)‖ ≤ b) (h3 : ‖∑ i, star (unit i) * D (unit i)‖ ≤ b) :
    |∑ i, ⟪pathSymbol s (unit i) V, massTerm (D (unit i) * imQ n) V⟫| ≤ 8 * b * ‖V‖ ^ 2 := by
  have h4 : ∑ i, ⟪pathSymbol s (unit i) V, massTerm (D (unit i) * imQ n) V⟫ =
      ⟪pathSymbol s h V, massTerm (D h * imQ n) V⟫ +
        ⟪pathSymbol s (imQ v * h) V, massTerm (D (imQ v * h) * imQ n) V⟫ +
        ⟪pathSymbol s k V, massTerm (D k * imQ n) V⟫ +
        ⟪pathSymbol s (imQ v * k) V, massTerm (D (imQ v * k) * imQ n) V⟫ :=
    hf.sum_unit ((innerₗ SpinorPair).compl₁₂ ((symbolBilin s).flip V).toLinearMap
      ((massTerm.flip V).toLinearMap ∘ₗ LinearMap.mulRight ℝ (imQ n) ∘ₗ D))
  have h5 : ∑ i, star (unit i) * D (unit i) = star h * D h + star (imQ v * h) * D (imQ v * h) +
      star k * D k + star (imQ v * k) * D (imQ v * k) :=
    hf.sum_unit ((LinearMap.mul ℝ ℍ[ℝ]).compl₁₂ starQuaternionCLM.toLinearMap D)
  have h6 {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hD : ‖D x‖ ≤ b) :
      |⟪pathSymbol s x V, massTerm (D x * imQ n) V⟫| ≤ b * ‖V‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_pathSymbol hs, norm_massTerm, norm_mul, norm_imQ hn, hx, one_mul, mul_one]
    linarith [mul_le_mul_of_nonneg_right hD (sq_nonneg ‖V‖)]
  have h7 := h6 hf.norm_along h1
  have h8 := h6 (x := imQ v * k) (by rw [hf.norm_imQ_mul, hf.norm_along]) h2
  have h9 : ‖D h - imQ v * D (imQ v * h)‖ ≤ 3 * b := by
    have hh : h * star h = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hf.norm_normal, one_mul,
        Quaternion.coe_one]
    have hvs : star (imQ v) = -imQ v := by ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    have h10 : D h - imQ v * D (imQ v * h) = h *
        (∑ i, star (unit i) * D (unit i) - star k * D k - star (imQ v * k) * D (imQ v * k)) := by
      rw [h5, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right, mul_add, ← mul_assoc,
        hh, one_mul, star_mul, hvs, ← mul_assoc, ← mul_assoc, hh, one_mul, neg_mul, sub_eq_add_neg]
    rw [h10, norm_mul, hf.norm_normal, one_mul]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul, norm_mul, norm_star, norm_star, hf.norm_imQ_mul, hf.norm_along]
    linarith
  have h10 : ⟪pathSymbol s h V, massTerm (D h * imQ n) V⟫ +
      ⟪pathSymbol s (imQ v * h) V, massTerm (D (imQ v * h) * imQ n) V⟫ =
        2 * ⟪(pathSymbol s h V).fst * ((D h - imQ v * D (imQ v * h)) * imQ n), V.snd⟫ := by
    rw [inner_pathSymbol_massTerm_self, inner_pathSymbol_massTerm_self,
      hf.pathSymbol_imQ_mul hs hV, ← mul_add, ← inner_add_left]
    congr 2
    change _ + -((pathSymbol s h V).fst * imQ v) * (D (imQ v * h) * imQ n) = _
    simp only [neg_mul, sub_mul, mul_sub, mul_assoc]
    exact (sub_eq_add_neg _ _).symm
  have h11 : |2 * ⟪(pathSymbol s h V).fst * ((D h - imQ v * D (imQ v * h)) * imQ n), V.snd⟫| ≤
      6 * b * ‖V‖ ^ 2 := by
    have h12 := abs_real_inner_le_norm
      ((pathSymbol s h V).fst * ((D h - imQ v * D (imQ v * h)) * imQ n)) V.snd
    have h13 := WithLp.norm_fst_le _ (pathSymbol s h V)
    rw [norm_pathSymbol hs, hf.norm_normal, one_mul] at h13
    rw [norm_mul, norm_mul, norm_imQ hn, mul_one] at h12
    have h14 := mul_le_mul (mul_le_mul h13 h9 (norm_nonneg _) (norm_nonneg _))
      (WithLp.norm_snd_le _ V) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans h9))
    rw [abs_mul, abs_two]
    linarith
  rw [h4, h10]
  rw [abs_le] at h7 h8 h11 ⊢
  constructor <;> linarith

/-- **The term with the curvature** is bounded below on fast parts, if the derivatives along the
second plane, the components along it and the self-dual part of the curvature are so. -/
theorem le_sum_symbolProduct (hn : n ⬝ᵥ n = 1) {D : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} {b : ℝ} (h1 : ‖D k‖ ≤ b)
    (h2 : ‖D (imQ v * k)‖ ≤ b) (h3 : ∀ x, |⟪D x, k⟫| ≤ b * ‖x‖)
    (h4 : ∀ x, |⟪D x, imQ v * k⟫| ≤ b * ‖x‖) (h5 : ∑ i, ⟪D (unit i), imQ v * unit i⟫ ≤ b) :
    -(9 * b * ‖V‖ ^ 2) ≤ ∑ i, ∑ j, ⟪D (unit i), unit j⟫ *
      symbolProduct s i j V (spinorRight (imQ n) V) := by
  set J := spinorRight (imQ n)
  have hJ (X : SpinorPair) : ⟪X, J X⟫ = 0 := inner_self_spinorRight n X
  have hJ1 : ‖J V‖ ≤ ‖V‖ := by simpa [norm_imQ hn] using norm_spinorRight_le (imQ n) V
  have h6 (i : Fin 4) : ∑ j, ⟪D (unit i), unit j⟫ * symbolProduct s i j V (J V) =
      ⟪pathSymbol s (unit i) V, pathSymbol s (D (unit i)) (J V)⟫ := by
    rw [pathSymbol_eq_sum s (D (unit i))]
    simp only [inner_sum, real_inner_smul_right, symbolProduct_apply, hJ, mul_zero, sub_zero]
  have h7 : ∑ i, ⟪pathSymbol s (unit i) V, pathSymbol s (D (unit i)) (J V)⟫ =
      ⟪pathSymbol s h V, pathSymbol s (D h) (J V)⟫ +
        ⟪pathSymbol s (imQ v * h) V, pathSymbol s (D (imQ v * h)) (J V)⟫ +
        ⟪pathSymbol s k V, pathSymbol s (D k) (J V)⟫ +
        ⟪pathSymbol s (imQ v * k) V, pathSymbol s (D (imQ v * k)) (J V)⟫ :=
    hf.sum_unit ((innerₗ SpinorPair).compl₁₂ ((symbolBilin s).flip V).toLinearMap
      (((symbolBilin s).flip (J V)).toLinearMap ∘ₗ D))
  have h8 (X : SpinorPair) (w : ℍ[ℝ]) : ⟪X, pathSymbol s w (J V)⟫ =
      ⟪w, h⟫ * ⟪X, pathSymbol s h (J V)⟫ +
        ⟪w, imQ v * h⟫ * ⟪X, pathSymbol s (imQ v * h) (J V)⟫ +
        ⟪w, k⟫ * ⟪X, pathSymbol s k (J V)⟫ +
        ⟪w, imQ v * k⟫ * ⟪X, pathSymbol s (imQ v * k) (J V)⟫ := by
    rw [pathSymbol_eq_sum s w, inner_sum]
    simp only [real_inner_smul_right]
    exact hf.sum_unit ((LinearMap.mul ℝ ℝ).compl₁₂ (innerₗ ℍ[ℝ] w)
      (innerₗ SpinorPair X ∘ₗ ((symbolBilin s).flip (J V)).toLinearMap))
  have h9 : ∑ i, ⟪D (unit i), imQ v * unit i⟫ = ⟪D h, imQ v * h⟫ +
      ⟪D (imQ v * h), imQ v * (imQ v * h)⟫ + ⟪D k, imQ v * k⟫ +
        ⟪D (imQ v * k), imQ v * (imQ v * k)⟫ :=
    hf.sum_unit ((innerₗ ℍ[ℝ]).compl₁₂ D (LinearMap.mulLeft ℝ (imQ v)))
  set P := ‖(pathSymbol s h V).snd‖ ^ 2
  have hS (x : ℍ[ℝ]) : pathSymbol s x (J V) = J (pathSymbol s x V) := pathSymbol_spinorRight s x _ V
  have h10 : ⟪pathSymbol s h V, pathSymbol s (imQ v * h) (J V)⟫ = -P := by
    rw [hS, hf.pathSymbol_imQ_mul hs hV, WithLp.prod_inner_apply]
    change ⟪(pathSymbol s h V).fst, (0 : ℍ[ℝ])⟫ +
      ⟪(pathSymbol s h V).snd, (pathSymbol s h V).snd * imQ n * imQ n⟫ = -P
    rw [mul_assoc, imQ_mul_self_of_unit hn, mul_neg_one, inner_neg_right, inner_zero_right,
      real_inner_self_eq_norm_sq, zero_add]
  have h11 : ⟪pathSymbol s (imQ v * h) V, pathSymbol s h (J V)⟫ = P := by
    rw [hS, hf.pathSymbol_imQ_mul hs hV, WithLp.prod_inner_apply]
    change ⟪_, (0 : ℍ[ℝ])⟫ +
      ⟪(pathSymbol s h V).snd * imQ n, (pathSymbol s h V).snd * imQ n⟫ = P
    rw [inner_zero_right, real_inner_self_eq_norm_sq, zero_add, norm_mul, norm_imQ hn, mul_one]
  have h12 : P ≤ ‖V‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_snd_le _ _).trans ?_) 2
    rw [norm_pathSymbol hs, hf.norm_normal, one_mul]
  have hb : 0 ≤ b := (norm_nonneg _).trans h1
  have h13 {x y : ℍ[ℝ]} {a : ℝ} (hx : ‖x‖ = 1) (hy : |a| * ‖y‖ ≤ b) :
      |a * ⟪pathSymbol s x V, pathSymbol s y (J V)⟫| ≤ b * ‖V‖ ^ 2 := by
    have h14 := abs_real_inner_le_norm (pathSymbol s x V) (pathSymbol s y (J V))
    rw [norm_pathSymbol hs, norm_pathSymbol hs, hx, one_mul] at h14
    rw [abs_mul]
    calc |a| * |⟪pathSymbol s x V, pathSymbol s y (J V)⟫|
        ≤ |a| * (‖V‖ * (‖y‖ * ‖V‖)) := by gcongr; exact h14.trans (by gcongr)
      _ = |a| * ‖y‖ * ‖V‖ ^ 2 := by ring
      _ ≤ b * ‖V‖ ^ 2 := by gcongr
  have hvh : ‖imQ v * h‖ = 1 := by rw [hf.norm_imQ_mul, hf.norm_normal]
  have hvk : ‖imQ v * k‖ = 1 := by rw [hf.norm_imQ_mul, hf.norm_along]
  rw [Finset.sum_congr rfl fun i _ => h6 i, h7, h8 _ (D h), h8 _ (D (imQ v * h)), h10, h11, hS h,
    hS (imQ v * h), hJ, hJ]
  have t1 := h13 (y := k) (a := ⟪D h, k⟫) hf.norm_normal (by
    simpa [hf.norm_along, hf.norm_normal] using h3 h)
  have t2 := h13 (y := imQ v * k) (a := ⟪D h, imQ v * k⟫) hf.norm_normal (by
    simpa [hvk, hf.norm_normal] using h4 h)
  have t3 := h13 (y := k) (a := ⟪D (imQ v * h), k⟫) hvh (by
    simpa [hf.norm_along, hvh] using h3 (imQ v * h))
  have t4 := h13 (y := imQ v * k) (a := ⟪D (imQ v * h), imQ v * k⟫) hvh (by
    simpa [hvk, hvh] using h4 (imQ v * h))
  have t5 := h13 (y := D k) (a := 1) hf.norm_along (by simpa using h1)
  have t6 := h13 (y := D (imQ v * k)) (a := 1) hvk (by simpa using h2)
  have t7 := h4 k
  have t8 := h3 (imQ v * k)
  rw [h9, hf.imQ_mul_imQ_mul, hf.imQ_mul_imQ_mul, inner_neg_right, inner_neg_right] at h5
  rw [hf.norm_along, mul_one] at t7
  rw [hvk, mul_one] at t8
  rw [abs_le] at t1 t2 t3 t4 t5 t6 t7 t8
  have t9 : (⟪D h, imQ v * h⟫ - ⟪D (imQ v * h), h⟫) * P ≤ 3 * b * ‖V‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : _ ≤ 3 * b) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h12 (by linarith))
  linarith

end IsPlaneFrame

end SeibergWitten.VortexSurface
