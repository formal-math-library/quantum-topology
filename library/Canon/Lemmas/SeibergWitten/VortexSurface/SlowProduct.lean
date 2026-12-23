/-
Slow fields and the products in the square of the linearised Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldProduct
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowField

/-!
# Slow fields and products

Slow variations and slow values are the pairs on which the products with certain quaternions from
the left and from the right agree. The products of a slow pair with a vector and a spinor are nearly
slow if the vector is nearly normal to the planes `m` and the spinor is nearly in the line bundle.
So the terms in the square of the linearised Seiberg-Witten equations take slow pairs to nearly slow
ones.

## Main definitions

* `SeibergWitten.VortexSurface.defectMap`: the difference of products from the left and the right.
* `SeibergWitten.VortexSurface.sides`: the quaternions for slow variations and slow values.
* `SeibergWitten.VortexSurface.planeTurn`: the part of a vector along the planes, turned.

## Main results

* `SeibergWitten.VortexSurface.abs_inner_le_of_norm_defectMap_le`: scalar products of nearly slow
  and fast pairs.
* `SeibergWitten.VortexSurface.norm_defectMap_sum_le`,
  `SeibergWitten.VortexSurface.norm_defectMap_deriv_le`,
  `SeibergWitten.VortexSurface.norm_defectMap_square_le`: the terms of the square.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-! ### Vectors along the planes -/

section Plane

variable (m v : Fin 3 → ℝ)

/-- Twice the part of `c` along the plane of the vectors `h` with `v h = -h m`, turned by a right
angle. -/
def planeTurn (c : ℍ[ℝ]) : ℍ[ℝ] := imQ v * c - c * imQ m

/-- The part along the plane moves from one factor of a contraction to the other. -/
theorem sum_planeTurn {E : Type*} [AddCommGroup E] [Module ℝ E] (B : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] E) :
    ∑ k, B (planeTurn m v (unit k)) (unit k) = -∑ k, B (unit k) (planeTurn m v (unit k)) := by
  have h1 (a b : ℍ[ℝ]) : ⟪planeTurn m v b, a⟫ = -⟪planeTurn m v a, b⟫ := by
    simp [planeTurn, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    ring
  have h2 (k : Fin 4) : B (planeTurn m v (unit k)) (unit k) =
      ∑ i, ⟪planeTurn m v (unit k), unit i⟫ • B (unit i) (unit k) := by
    conv_lhs => rw [← sum_inner_smul_unit (planeTurn m v (unit k))]
    simp [map_sum, LinearMap.sum_apply]
  have h3 (k : Fin 4) : B (unit k) (planeTurn m v (unit k)) =
      ∑ i, ⟪planeTurn m v (unit k), unit i⟫ • B (unit k) (unit i) := by
    conv_lhs => rw [← sum_inner_smul_unit (planeTurn m v (unit k))]
    simp [map_sum]
  simp only [h2, h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1 (unit i), neg_smul]

variable {m v} (hm : m ⬝ᵥ m = 1) (hv : v ⬝ᵥ v = 1)

include hm hv

/-- The turned part belongs to the plane. -/
theorem imQ_mul_planeTurn (c : ℍ[ℝ]) : imQ v * planeTurn m v c = -(planeTurn m v c * imQ m) := by
  rw [planeTurn, mul_sub, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv, sub_mul, mul_assoc c,
    imQ_mul_self_of_dotProduct_self hm]
  simp [mul_assoc]
  abel

theorem norm_planeTurn_le (c : ℍ[ℝ]) : ‖planeTurn m v c‖ ≤ 2 * ‖c‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_imQ hv, norm_imQ hm]
  linarith

/-- The turned part of a covector that is small on the plane. -/
theorem norm_planeTurn_le_of_abs_inner_le {a : ℍ[ℝ]} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ h, imQ v * h = -(h * imQ m) → |⟪a, h⟫| ≤ c * ‖h‖) : ‖planeTurn m v a‖ ≤ 2 * c := by
  set b := planeTurn m v a with hb
  have h1 := imQ_mul_planeTurn hm hv a
  have h2 : ⟪b, b⟫ = 2 * ⟪a, b * imQ m⟫ := by
    have h3 : ⟪b, b⟫ = -⟪a, imQ v * b⟫ + ⟪a, b * imQ m⟫ := by
      nth_rw 1 [hb]
      simp [planeTurn, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
      ring
    rw [h3, h1, inner_neg_right]
    ring
  have h4 := ha (b * imQ m) (by rw [← mul_assoc, h1, neg_mul])
  rw [norm_mul, norm_imQ hm, mul_one] at h4
  rw [real_inner_self_eq_norm_sq] at h2
  have h5 := le_abs_self ⟪a, b * imQ m⟫
  rcases (norm_nonneg b).eq_or_lt with h6 | h6
  · rw [← h6]
    positivity
  · refine le_of_mul_le_mul_right ?_ h6
    linarith [sq ‖b‖]

end Plane

/-! ### Slow and fast pairs -/

/-- The differences of the products of a pair with quaternions from the left and from the right. -/
def defectMap : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair →L[ℝ] SpinorPair :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ (fun l V => WithLp.toLp 2 (l.1 * V.fst - V.fst * l.2.2.1,
        l.2.1 * V.snd - V.snd * l.2.2.2))
      (fun l l' V => (WithLp.ofLp_injective 2) (Prod.ext
        (by simp [add_mul, mul_add]; abel) (by simp [add_mul, mul_add]; abel)))
      (fun c l V => (WithLp.ofLp_injective 2) (Prod.ext (by simp [smul_sub]) (by simp [smul_sub])))
      (fun l V W => (WithLp.ofLp_injective 2) (Prod.ext
        (by simp [add_mul, mul_add]; abel) (by simp [add_mul, mul_add]; abel)))
      (fun c l V => (WithLp.ofLp_injective 2)
        (Prod.ext (by simp [smul_sub]) (by simp [smul_sub])))))

theorem defectMap_apply (l : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ]) (V : SpinorPair) : defectMap l V =
    WithLp.toLp 2 (l.1 * V.fst - V.fst * l.2.2.1, l.2.1 * V.snd - V.snd * l.2.2.2) := rfl

/-- The quaternions whose products from the left and from the right agree on slow variations for
`s = 1`, and on slow values for `s = -1`. -/
def sides (s : ℝ) (m v n : Fin 3 → ℝ) : ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] × ℍ[ℝ] :=
  (((1 + s) / 2) • imQ m + ((1 - s) / 2) • imQ v, ((1 + s) / 2) • imQ v + ((1 - s) / 2) • imQ m,
    s • imQ v, s • imQ n)

theorem sides_one (m v n : Fin 3 → ℝ) : sides 1 m v n = (imQ m, imQ v, imQ v, imQ n) := by
  norm_num [sides]

theorem sides_neg_one (m v n : Fin 3 → ℝ) :
    sides (-1) m v n = (imQ v, imQ m, -imQ v, -imQ n) := by
  norm_num [sides]

/-- The scalar product with a quaternion that anticommutes. -/
private theorem inner_eq_of_anticommute {l r x w : ℍ[ℝ]} (hl : star l = -l) (hr : star r = -r)
    (hr1 : r * r = -1) (hw : l * w = -(w * r)) : ⟪x, w⟫ = -(1 / 2) * ⟪l * x - x * r, w * r⟫ := by
  have h1 (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
    simp
    ring
  have h2 : star w * l = -(r * star w) := by
    have h3 := congrArg star hw
    rw [star_mul, star_neg, star_mul, hl, hr, mul_neg, neg_mul, neg_neg] at h3
    rw [← h3, neg_neg]
  have h3 : r * star r = 1 := by rw [hr, mul_neg, hr1, neg_neg]
  have h4 : ⟪l * x - x * r, w * r⟫ = -2 * ⟪x, w⟫ := by
    rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, sub_mul, Quaternion.re_sub,
      mul_assoc l, h1 l, mul_assoc x r, ← mul_assoc r, h3, one_mul, mul_assoc x,
      mul_assoc (star r), h2, mul_neg, ← mul_assoc (star r), hr, neg_mul, hr1, neg_neg, one_mul,
      mul_neg, Quaternion.re_neg]
    ring
  rw [h4]
  ring

variable {s : ℝ} (hs : s = 1 ∨ s = -1) {m v n : Fin 3 → ℝ} (hm : m ⬝ᵥ m = 1) (hv : v ⬝ᵥ v = 1)
  (hn : n ⬝ᵥ n = 1) {V W X : SpinorPair}

include hs hm hv hn

/-- Slow pairs. -/
theorem defectMap_sides_eq_zero (h : slowHalf s v m n V = V) :
    defectMap (sides s m v n) V = 0 := by
  rcases hs with rfl | rfl
  · rw [slowHalf, if_pos one_pos, slowPart] at h
    have h1 : alphaPart m v V.fst = V.fst := congrArg (fun V : SpinorPair => V.fst) h
    have h2 : alphaPart v n V.snd = V.snd := congrArg (fun V : SpinorPair => V.snd) h
    have h3 := imQ_mul_alphaPart hm hv (φ := V.fst)
    have h4 := imQ_mul_alphaPart hv hn (φ := V.snd)
    rw [h1] at h3
    rw [h2] at h4
    rw [defectMap_apply, sides_one]
    simp [h3, h4]
  · rw [slowHalf, if_neg (by norm_num), slowValue] at h
    have h1 : betaPart v v V.fst = V.fst := congrArg (fun V : SpinorPair => V.fst) h
    have h2 : betaPart m n V.snd = V.snd := congrArg (fun V : SpinorPair => V.snd) h
    have h3 := imQ_mul_betaPart hv hv (φ := V.fst)
    have h4 := imQ_mul_betaPart hm hn (φ := V.snd)
    rw [h1] at h3
    rw [h2] at h4
    rw [defectMap_apply, sides_neg_one]
    simp [h3, h4]

/-- Fast pairs. -/
theorem anticommute_of_slowHalf_eq_zero (h : slowHalf s v m n W = 0) :
    (sides s m v n).1 * W.fst = -(W.fst * (sides s m v n).2.2.1) ∧
      (sides s m v n).2.1 * W.snd = -(W.snd * (sides s m v n).2.2.2) := by
  rcases hs with rfl | rfl
  · rw [slowHalf, if_pos one_pos, slowPart] at h
    have h1 : alphaPart m v W.fst = 0 := congrArg (fun V : SpinorPair => V.fst) h
    have h2 : alphaPart v n W.snd = 0 := congrArg (fun V : SpinorPair => V.snd) h
    have h3 := imQ_mul_betaPart hm hv (φ := W.fst)
    have h4 := imQ_mul_betaPart hv hn (φ := W.snd)
    have h5 := alphaPart_add_betaPart m v W.fst
    have h6 := alphaPart_add_betaPart v n W.snd
    rw [h1, zero_add] at h5
    rw [h2, zero_add] at h6
    rw [h5] at h3
    rw [h6] at h4
    rw [sides_one]
    exact ⟨h3, h4⟩
  · rw [slowHalf, if_neg (by norm_num), slowValue] at h
    have h1 : betaPart v v W.fst = 0 := congrArg (fun V : SpinorPair => V.fst) h
    have h2 : betaPart m n W.snd = 0 := congrArg (fun V : SpinorPair => V.snd) h
    have h3 := imQ_mul_alphaPart hv hv (φ := W.fst)
    have h4 := imQ_mul_alphaPart hm hn (φ := W.snd)
    have h5 := alphaPart_add_betaPart v v W.fst
    have h6 := alphaPart_add_betaPart m n W.snd
    rw [h1, add_zero] at h5
    rw [h2, add_zero] at h6
    rw [h5] at h3
    rw [h6] at h4
    rw [sides_neg_one]
    exact ⟨by simpa using h3, by simpa using h4⟩

omit hm in
/-- The sides are imaginary. -/
theorem sides_mul_self : star (sides s m v n).1 = -(sides s m v n).1 ∧
    star (sides s m v n).2.1 = -(sides s m v n).2.1 ∧
    star (sides s m v n).2.2.1 = -(sides s m v n).2.2.1 ∧
    star (sides s m v n).2.2.2 = -(sides s m v n).2.2.2 ∧
    (sides s m v n).2.2.1 * (sides s m v n).2.2.1 = -1 ∧
    (sides s m v n).2.2.2 * (sides s m v n).2.2.2 = -1 := by
  have h0 (n : Fin 3 → ℝ) : star (imQ n) = -imQ n := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h1 := imQ_mul_self_of_dotProduct_self hv
  have h2 := imQ_mul_self_of_dotProduct_self hn
  rcases hs with rfl | rfl
  · rw [sides_one]
    exact ⟨h0 m, h0 v, h0 v, h0 n, h1, h2⟩
  · rw [sides_neg_one]
    exact ⟨h0 v, h0 m, by simp [h0], by simp [h0], by simpa using h1, by simpa using h2⟩

/-- The scalar product with a fast pair. -/
theorem abs_inner_le_of_slowHalf_eq_zero (h : slowHalf s v m n W = 0) :
    |⟪X, W⟫| ≤ ‖defectMap (sides s m v n) X‖ * ‖W‖ := by
  obtain ⟨h1, h2⟩ := anticommute_of_slowHalf_eq_zero hs hm hv hn h
  obtain ⟨h3, h4, h5, h6, h7, h8⟩ := sides_mul_self hs hv hn
  set l := sides s m v n
  set w : SpinorPair := WithLp.toLp 2 (W.fst * l.2.2.1, W.snd * l.2.2.2)
  have h9 {r : ℍ[ℝ]} (hr1 : r * r = -1) : ‖r‖ = 1 := by
    have h10 : ‖r‖ * ‖r‖ = 1 := by rw [← norm_mul, hr1, norm_neg, norm_one]
    nlinarith [norm_nonneg r]
  have h10 : ‖w‖ = ‖W‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    show ‖W.fst * l.2.2.1‖ ^ 2 + ‖W.snd * l.2.2.2‖ ^ 2 = _
    rw [norm_mul, norm_mul, h9 h7, h9 h8, mul_one, mul_one]
  have h11 : ⟪X, W⟫ = -(1 / 2) * ⟪defectMap l X, w⟫ := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, mul_add]
    exact congrArg₂ (· + ·) (inner_eq_of_anticommute h3 h5 h7 h1)
      (inner_eq_of_anticommute h4 h6 h8 h2)
  rw [h11, abs_mul, ← h10]
  have h12 := abs_real_inner_le_norm (defectMap l X) w
  have h13 : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [h13]
  linarith [abs_nonneg ⟪defectMap l X, w⟫]

/-- **The scalar product of a nearly slow pair with a fast one.** -/
theorem abs_inner_le_of_norm_defectMap_le {L X₁ X₂ X₃ X₄ : SpinorPair} {c₁ c₂ c₃ c₄ c : ℝ}
    (hW : slowHalf s v m n W = 0) (h1 : ‖defectMap (sides s m v n) X₁‖ ≤ c₁)
    (h2 : ‖defectMap (sides s m v n) X₂‖ ≤ c₂) (h3 : ‖defectMap (sides s m v n) X₃‖ ≤ c₃)
    (h4 : ‖defectMap (sides s m v n) X₄‖ ≤ c₄) (h : ‖L - (X₁ + X₂ + X₃ - X₄)‖ ≤ c) :
    |⟪L, W⟫| ≤ (c₁ + c₂ + c₃ + c₄ + c) * ‖W‖ := by
  have h5 := abs_inner_le_of_slowHalf_eq_zero hs hm hv hn hW (X := X₁ + X₂ + X₃ - X₄)
  have h6 := abs_real_inner_le_norm (L - (X₁ + X₂ + X₃ - X₄)) W
  have h7 : ‖defectMap (sides s m v n) (X₁ + X₂ + X₃ - X₄)‖ ≤ c₁ + c₂ + c₃ + c₄ := by
    rw [map_sub, map_add, map_add]
    exact norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le h1 h2) h3) h4
  have h8 : ⟪L, W⟫ = ⟪X₁ + X₂ + X₃ - X₄, W⟫ + ⟪L - (X₁ + X₂ + X₃ - X₄), W⟫ := by
    rw [← inner_add_left, add_sub_cancel]
  rw [h8, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (h5.trans (mul_le_mul_of_nonneg_right h7 (norm_nonneg _)))
    (h6.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))

/-! ### Products of slow pairs -/

omit hm hv hn in
/-- The products of the sides with a vector. -/
theorem sides_mul_sideValue (c : ℍ[ℝ]) : (sides s m v n).2.1 * sideValue s c -
    sideValue s c * (sides s m v n).1 = sideValue s (planeTurn m v c) := by
  have h0 (n : Fin 3 → ℝ) : star (imQ n) = -imQ n := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rcases hs with rfl | rfl
  · simp only [sides_one, sideValue_one, planeTurn]
  · simp only [sides_neg_one, sideValue_neg_one, planeTurn, star_sub, star_mul, h0, mul_neg,
      neg_mul]
    abel

omit hm in
/-- The products of a slow pair with a vector and a spinor. -/
theorem defectMap_crossTerm (hV : defectMap (sides s m v n) V = 0) (c χ : ℍ[ℝ]) :
    defectMap (sides s m v n) (crossTerm s V c χ) = crossTerm s V (planeTurn m v c) χ +
      crossTerm s V c ((sides s m v n).2.2.1 * χ - χ * (sides s m v n).2.2.2) := by
  obtain ⟨h3, h4, h5, h6, -, -⟩ := sides_mul_self hs (m := m) hv hn
  rw [crossTerm_apply, crossTerm_apply, crossTerm_apply, ← sides_mul_sideValue hs (n := n)]
  rw [defectMap_apply] at hV ⊢
  generalize sideValue s c = b
  generalize sides s m v n = l at *
  have h1 : l.1 * V.fst = V.fst * l.2.2.1 :=
    sub_eq_zero.1 (congrArg (fun V : SpinorPair => V.fst) hV)
  have h2 : l.2.1 * V.snd = V.snd * l.2.2.2 :=
    sub_eq_zero.1 (congrArg (fun V : SpinorPair => V.snd) hV)
  have h7 (x : ℍ[ℝ]) : l.1 * (V.fst * x) = V.fst * (l.2.2.1 * x) := by
    rw [← mul_assoc, h1, mul_assoc]
  have h8 (x : ℍ[ℝ]) : l.2.1 * (V.snd * x) = V.snd * (l.2.2.2 * x) := by
    rw [← mul_assoc, h2, mul_assoc]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp only [WithLp.snd, WithLp.fst, WithLp.ofLp_add, Prod.mk_add_mk, star_sub, star_mul, h3, h4,
      h5, h6, mul_sub, sub_mul, mul_assoc, mul_neg, neg_mul] at h8 ⊢
    rw [h8]
    abel
  · simp only [WithLp.snd, WithLp.fst, WithLp.ofLp_add, Prod.mk_add_mk, mul_sub, sub_mul,
      mul_assoc] at h7 ⊢
    rw [h7]
    abel

omit hm in
/-- The products of the second component of a slow pair with two vectors. -/
theorem defectMap_turnTerm (hV : defectMap (sides s m v n) V = 0) (c a : ℍ[ℝ]) :
    defectMap (sides s m v n) (turnTerm s (V.snd * imQ n) c a) =
      turnTerm s (V.snd * imQ n) (planeTurn m v c) a +
        turnTerm s (V.snd * imQ n) c (planeTurn m v a) := by
  obtain ⟨h3, h4, -, -, -, -⟩ := sides_mul_self hs (m := m) hv hn
  have h9 : (sides s m v n).2.2.2 * imQ n = imQ n * (sides s m v n).2.2.2 := by simp [sides]
  rw [turnTerm_apply, turnTerm_apply, turnTerm_apply, ← sides_mul_sideValue hs (n := n),
    ← sides_mul_sideValue hs (n := n)]
  rw [defectMap_apply] at hV ⊢
  generalize sideValue s c = b
  generalize sideValue s a = b'
  generalize sides s m v n = l at *
  have h2 : l.2.1 * V.snd = V.snd * l.2.2.2 :=
    sub_eq_zero.1 (congrArg (fun V : SpinorPair => V.snd) hV)
  have h8 (x : ℍ[ℝ]) : l.2.1 * (V.snd * x) = V.snd * (l.2.2.2 * x) := by
    rw [← mul_assoc, h2, mul_assoc]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp
  · simp only [WithLp.snd, WithLp.ofLp_add, Prod.mk_add_mk, star_sub, star_mul, h3, h4, mul_sub,
      sub_mul, mul_assoc, mul_neg, neg_mul] at h8 ⊢
    rw [h8, h9]
    abel

omit hm hv hn in
/-- The terms with the symbol. -/
theorem defectMap_pathSymbol_fieldTerm (W : SpinorPair) (c a φ : ℍ[ℝ]) :
    defectMap (sides s m v n) (pathSymbol (-s) c (fieldTerm s n a φ W) +
      fieldTerm (-s) n a φ (pathSymbol s c W)) =
        ⟪c, a⟫ • WithLp.toLp 2 (0, (defectMap (sides s m v n) W).snd * imQ n) := by
  have h9 : (sides s m v n).2.2.2 * imQ n = imQ n * (sides s m v n).2.2.2 := by simp [sides]
  rw [pathSymbol_fieldTerm_add hs, defectMap_apply, defectMap_apply]
  generalize sides s m v n = l at *
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp
  · show l.2.1 * (⟪c, a⟫ • (W.snd * imQ n)) - ⟪c, a⟫ • (W.snd * imQ n) * l.2.2.2 =
      ⟪c, a⟫ • ((l.2.1 * W.snd - W.snd * l.2.2.2) * imQ n)
    rw [sub_mul, mul_assoc W.snd, h9, smul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc]

/-! ### The terms of the square -/

omit hm hv in
/-- **The terms of order one.** -/
theorem norm_defectMap_sum_le {A φ : ℍ[ℝ]} {W : Fin 4 → SpinorPair} {b : ℝ}
    (hW : ∀ k, ‖defectMap (sides s m v n) (W k)‖ ≤ b) :
    ‖defectMap (sides s m v n) (∑ k, (pathSymbol (-s) (unit k) (fieldTerm s n A φ (W k)) +
      fieldTerm (-s) n A φ (pathSymbol s (unit k) (W k))))‖ ≤ 4 * ‖A‖ * b := by
  have h1 (k : Fin 4) : ‖defectMap (sides s m v n) (pathSymbol (-s) (unit k)
      (fieldTerm s n A φ (W k)) + fieldTerm (-s) n A φ (pathSymbol s (unit k) (W k)))‖ ≤
        ‖A‖ * b := by
    rw [defectMap_pathSymbol_fieldTerm hs, norm_smul]
    have h2 : ‖⟪unit k, A⟫‖ ≤ ‖A‖ := by
      simpa [norm_unit] using norm_inner_le_norm (𝕜 := ℝ) (unit k) A
    refine mul_le_mul h2 ?_ (norm_nonneg _) (norm_nonneg _)
    rw [WithLp.norm_toLp_snd, norm_mul, norm_imQ hn, mul_one]
    exact (WithLp.norm_snd_le _ _).trans (hW k)
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun k _ => h1 k).trans (le_of_eq ?_)
  simp
  ring

/-- **The terms with derivatives of the field.** -/
theorem norm_defectMap_deriv_le {A φ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} {b : ℝ} (hb : 0 ≤ b)
    (hV : defectMap (sides s m v n) V = 0)
    (h1 : ∀ h, imQ v * h = -(h * imQ m) → ‖A h‖ ≤ b * ‖h‖ ∧ ‖φ h‖ ≤ b * ‖h‖ ∧
      ∀ i, |⟪A (unit i), h⟫| ≤ b * ‖h‖)
    (h2 : ∀ k, ‖imQ v * φ (unit k) - φ (unit k) * imQ n‖ ≤ b) :
    ‖defectMap (sides s m v n) (∑ k, pathSymbol (-s) (unit k)
      (fieldTerm s n (A (unit k)) (φ (unit k)) V))‖ ≤ 20 * b * ‖V‖ := by
  set N := imQ n
  have hN : ‖N‖ = 1 := norm_imQ hn
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have h3 (h : ℍ[ℝ]) := h1 _ (imQ_mul_planeTurn hm hv h)
  have h4 (k : Fin 4) : ‖planeTurn m v (A (unit k))‖ ≤ 2 * b :=
    norm_planeTurn_le_of_abs_inner_le hm hv hb fun h hh => (h1 h hh).2.2 k
  have h5 := sum_planeTurn m v ((turnTerm s (V.snd * N)).compl₂ A)
  have h6 := sum_planeTurn m v ((crossTerm s V).compl₂ ((LinearMap.mulRight ℝ N).comp φ))
  simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearMap.mulRight_apply] at h5 h6
  have h7 (k : Fin 4) : defectMap (sides s m v n) (pathSymbol (-s) (unit k)
      (fieldTerm s n (A (unit k)) (φ (unit k)) V)) =
        (1 / 2 : ℝ) • turnTerm s (V.snd * N) (planeTurn m v (unit k)) (A (unit k)) +
          (1 / 2 : ℝ) • turnTerm s (V.snd * N) (unit k) (planeTurn m v (A (unit k))) -
          s • crossTerm s V (planeTurn m v (unit k)) (φ (unit k) * N) -
          s • crossTerm s V (unit k) (s • ((imQ v * φ (unit k) - φ (unit k) * N) * N)) := by
    rw [pathSymbol_fieldTerm hs, map_sub, map_smul, map_smul, defectMap_turnTerm hs hv hn hV,
      defectMap_crossTerm hs hv hn hV, smul_add, smul_add, sub_sub]
    have h8 (x : ℍ[ℝ]) : (sides s m v n).2.2.1 * (x * N) - x * N * (sides s m v n).2.2.2 =
        s • ((imQ v * x - x * N) * N) := by
      simp [sides, sub_mul, mul_assoc, smul_sub, N]
    rw [h8]
  rw [map_sum, Finset.sum_congr rfl fun k _ => h7 k]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [h5, h6]
  have h8 {f : Fin 4 → SpinorPair} {c : ℝ} (hf : ∀ k, ‖f k‖ ≤ c * ‖V‖) :
      ‖∑ k, f k‖ ≤ 4 * c * ‖V‖ := by
    refine (norm_sum_le_of_le _ fun k _ => hf k).trans (le_of_eq ?_)
    simp [mul_assoc]
  have hq : ‖V.snd * N‖ ≤ ‖V‖ := by
    rw [norm_mul, hN, mul_one]
    exact WithLp.norm_snd_le _ V
  have h9 {x : ℍ[ℝ]} {c : ℝ} (hx : ‖x‖ ≤ c) (k : Fin 4) :
      ‖turnTerm s (V.snd * N) (unit k) x‖ ≤ c * ‖V‖ := by
    rw [norm_turnTerm hs, norm_unit, one_mul]
    exact mul_le_mul hx hq (norm_nonneg _) ((norm_nonneg _).trans hx)
  have h10 {x : ℍ[ℝ]} {c : ℝ} (hx : ‖x‖ ≤ c) (k : Fin 4) :
      ‖crossTerm s V (unit k) x‖ ≤ c * ‖V‖ := by
    rw [norm_crossTerm hs, norm_unit, one_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h11 (k : Fin 4) : b * ‖planeTurn m v (unit k)‖ ≤ 2 * b := by
    rw [mul_comm 2]
    refine mul_le_mul_of_nonneg_left ?_ hb
    simpa [norm_unit] using norm_planeTurn_le hm hv (unit k)
  have i1 := h8 fun k => h9 ((h3 (unit k)).1.trans (h11 k)) k
  have i2 := h8 fun k => h9 (h4 k) k
  have i3 := h8 fun k => h10 (x := φ (planeTurn m v (unit k)) * N)
    (by rw [norm_mul, hN, mul_one]; exact (h3 (unit k)).2.1.trans (h11 k)) k
  have i4 := h8 fun k => h10 (x := s • ((imQ v * φ (unit k) - φ (unit k) * N) * N))
    (by rw [norm_smul, hs1, one_mul, norm_mul, hN, mul_one]; exact h2 k) k
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
  simp only [norm_smul, norm_neg, hs1, one_mul, Real.norm_of_nonneg one_half_pos.le]
  linarith

/-- **The terms of order zero.** -/
theorem norm_defectMap_square_le {A φ : ℍ[ℝ]} {K b : ℝ} (hK : 0 ≤ K)
    (hV : defectMap (sides s m v n) V = 0) (hA : ‖A‖ ≤ b) (hφ : ‖φ‖ ≤ b)
    (h1 : ∀ h, imQ v * h = -(h * imQ m) → |⟪A, h⟫| ≤ K * ‖h‖)
    (h2 : ‖imQ v * φ - φ * imQ n‖ ≤ K) :
    ‖defectMap (sides s m v n) (fieldTerm (-s) n A φ (fieldTerm s n A φ V))‖ ≤
      2 * K * b * ‖V‖ := by
  have hs1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have h3 : ‖planeTurn m v A‖ ≤ 2 * K := norm_planeTurn_le_of_abs_inner_le hm hv hK h1
  have h4 : defectMap (sides s m v n) (WithLp.toLp 2 (0, V.snd)) = 0 := by
    have h5 := congrArg (fun V : SpinorPair => V.snd) hV
    exact (WithLp.ofLp_injective 2) (Prod.ext (by simp [defectMap_apply]) h5)
  have h5 : (sides s m v n).2.2.1 * φ - φ * (sides s m v n).2.2.2 =
      s • (imQ v * φ - φ * imQ n) := by simp [sides, smul_sub]
  have h6 : defectMap (sides s m v n) (fieldTerm (-s) n A φ (fieldTerm s n A φ V)) =
      -((s / 2) • (crossTerm s V (planeTurn m v A) φ +
        crossTerm s V A (s • (imQ v * φ - φ * imQ n)))) := by
    rw [fieldTerm_fieldTerm hs hn, map_sub, map_add, map_smul, map_smul, map_smul, hV, h4,
      defectMap_crossTerm hs hv hn hV, h5]
    simp
  rw [h6, norm_neg, norm_smul, norm_div, hs1]
  have h7 := norm_add_le (crossTerm s V (planeTurn m v A) φ)
    (crossTerm s V A (s • (imQ v * φ - φ * imQ n)))
  rw [norm_crossTerm hs, norm_crossTerm hs, norm_smul, hs1, one_mul] at h7
  have h8 := mul_le_mul h3 hφ (norm_nonneg _) (by positivity)
  have h9 := mul_le_mul hA h2 (norm_nonneg _) ((norm_nonneg _).trans hA)
  have h10 := mul_le_mul_of_nonneg_right (add_le_add h8 h9) (norm_nonneg V)
  have h11 : 0 ≤ K * b * ‖V‖ :=
    mul_nonneg (mul_nonneg hK ((norm_nonneg _).trans hA)) (norm_nonneg V)
  rw [add_mul] at h10
  have h12 : 1 / ‖(2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h12]
  linarith

end SeibergWitten.VortexSurface
