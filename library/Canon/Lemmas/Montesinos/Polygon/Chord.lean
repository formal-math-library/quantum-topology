import Canon.Lemmas.Montesinos.Polygon.Action
import Canon.Lemmas.Montesinos.Turning.Bound

/-!
# The normal of a chord

For real numbers `x < y` the line with the ends `x` and `y` has a unit normal that pairs
negatively with the null vector of the point at infinity.  For two crossing chords the product of
the normals is the cosine of `π` times the turning, and the sign of the turning is opposite to
that of the product of the point at infinity with their cross product.  These pairings do not
change when all matrices are conjugated.

## Main results

* `PolygonPlane.form_chordNormal_eq_cos`, `PolygonPlane.form_infinityVec_cross`
* `PolygonPlane.eq_or_eq_neg_chordNormal`
* `PolygonPlane.form_conjVec`, `PolygonPlane.form_conjVec_cross`
-/

noncomputable section

open MirrorChamber Real
open Montesinos.Turning (Crosses turn angle ratio)

namespace PolygonPlane

/-- The unit normal of a chord, negative at infinity. -/
def chordNormal (c : ℝ × ℝ) : Fin 3 → ℝ :=
  ![(c.1 + c.2) / (c.1 - c.2), (1 - c.1 * c.2) / (c.1 - c.2), (-1 - c.1 * c.2) / (c.1 - c.2)]

/-- The null vector of the point at infinity. -/
def infinityVec : Fin 3 → ℝ :=
  ![0, 1 / 2, 1 / 2]

theorem form_chordNormal_self {c : ℝ × ℝ} (hc : c.1 < c.2) :
    form (chordNormal c) (chordNormal c) = 1 := by
  have : c.1 - c.2 ≠ 0 := by linarith
  simp only [form_apply, chordNormal, Matrix.cons_val]
  field_simp
  ring

theorem form_infinityVec_self : form infinityVec infinityVec = 0 := by
  simp [form_apply, infinityVec]

/-- A chord normal is negative at infinity. -/
theorem form_chordNormal_infinityVec {c : ℝ × ℝ} (hc : c.1 < c.2) :
    form (chordNormal c) infinityVec < 0 := by
  have h : c.1 - c.2 < 0 := by linarith
  have e : form (chordNormal c) infinityVec = 1 / (c.1 - c.2) := by
    simp only [form_apply, chordNormal, infinityVec, Matrix.cons_val]
    field_simp
    ring
  rw [e]
  exact one_div_neg.2 h

/-- The product of the normals of increasing crossing chords is the cosine of the turning. -/
theorem form_chordNormal_eq_cos {c c' : ℝ × ℝ} (h : Crosses c c' ∨ Crosses c' c) :
    form (chordNormal c) (chordNormal c') = cos (π * turn c c') := by
  have key : ∀ {c c' : ℝ × ℝ}, Crosses c c' →
      form (chordNormal c) (chordNormal c') = cos (π * turn c c') := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    rw [Montesinos.Turning.turn_of_crosses h]
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at h1 h2 h3 ⊢
    set q := ratio x y x' y' with hq
    have hq0 : 0 < q := div_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith))
    rw [angle, ← hq, show π * (2 / π * arctan √q) = 2 * arctan √q by field_simp, cos_two_mul,
      cos_sq_arctan, sq_sqrt hq0.le]
    have n1 : x - y ≠ 0 := by linarith
    have n2 : x' - y' ≠ 0 := by linarith
    have hp : 0 < (y - x') * (y' - x) := mul_pos (by linarith) (by linarith)
    have e : 1 + q = (y - x) * (y' - x') / ((y - x') * (y' - x)) := by
      rw [hq, ratio, one_add_div hp.ne']
      ring
    have n3 : y - x ≠ 0 := by linarith
    have n4 : y' - x' ≠ 0 := by linarith
    rw [e, one_div_div, show (y - x) * (y' - x') = (x - y) * (x' - y') by ring]
    simp only [form_apply, chordNormal, Matrix.cons_val]
    field_simp
    ring
  rcases h with h | h
  · exact key h
  · rw [Montesinos.Turning.turn_swap c' c, mul_neg, cos_neg, form_comm, key h]

/-- The cross product of chord normals at infinity tells the order of the chords. -/
theorem form_infinityVec_cross (c c' : ℝ × ℝ) :
    form infinityVec (cross (chordNormal c) (chordNormal c')) =
      ((c.1 + c.2) - (c'.1 + c'.2)) / ((c.1 - c.2) * (c'.1 - c'.2)) := by
  simp only [form_apply, chordNormal, infinityVec, cross, Matrix.cons_val]
  field_simp
  ring

/-- A unit normal whose matrix has the two ends as eigenvectors is the chord normal up to sign. -/
theorem eq_or_eq_neg_chordNormal {c : ℝ × ℝ} (hc : c.1 < c.2) {u : Fin 3 → ℝ}
    (hu : form u u = 1) (h1 : ∃ a : ℝ, a • (c.1, (1 : ℝ)) = planeMap (toMat u) (c.1, 1))
    (h2 : ∃ a : ℝ, a • (c.2, (1 : ℝ)) = planeMap (toMat u) (c.2, 1)) :
    u = chordNormal c ∨ u = -chordNormal c := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  simp [planeMap_apply, toMat] at ha hb
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  subst a2 b2
  rw [form_apply] at hu
  set R := u 1 - u 2 with hR
  have hne : c.1 - c.2 ≠ 0 := by linarith
  have h0 : R * (c.1 + c.2) = 2 * u 0 :=
    mul_left_cancel₀ hne (by linear_combination a1 - b1)
  have hq : u 1 + u 2 = -(R * c.1 * c.2) := by linear_combination -a1 + c.1 * h0
  have hsq : R * (c.1 - c.2) = 2 ∨ R * (c.1 - c.2) = -2 := by
    refine mul_self_eq_mul_self_iff.1 ?_
    rw [hR] at h0 hq ⊢
    linear_combination 4 * hu - 4 * (u 1 - u 2) * hq +
      ((u 1 - u 2) * (c.1 + c.2) + 2 * u 0) * h0
  rcases hsq with h | h
  · left
    funext i
    fin_cases i <;> simp only [chordNormal, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val] <;> rw [eq_div_iff hne]
    · linear_combination -(c.1 - c.2) / 2 * h0 + (c.1 + c.2) / 2 * h
    · linear_combination (c.1 - c.2) / 2 * hq + (1 - c.1 * c.2) / 2 * h
    · linear_combination (c.1 - c.2) / 2 * hq + (-1 - c.1 * c.2) / 2 * h
  · right
    funext i
    fin_cases i <;> simp only [chordNormal, Pi.neg_apply, Fin.reduceFinMk, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val] <;> rw [← neg_div, eq_div_iff hne]
    · linear_combination -(c.1 - c.2) / 2 * h0 + (c.1 + c.2) / 2 * h
    · linear_combination (c.1 - c.2) / 2 * hq + (1 - c.1 * c.2) / 2 * h
    · linear_combination (c.1 - c.2) / 2 * hq + (-1 - c.1 * c.2) / 2 * h

/-- The vector of a conjugated matrix. -/
def conjVec (P Q : Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(P * toMat u * Q) 0 0, ((P * toMat u * Q) 0 1 + (P * toMat u * Q) 1 0) / 2,
    ((P * toMat u * Q) 0 1 - (P * toMat u * Q) 1 0) / 2]

variable {P Q : Matrix (Fin 2) (Fin 2) ℝ}

theorem toMat_conjVec (h : Q * P = 1) (u : Fin 3 → ℝ) :
    toMat (conjVec P Q u) = P * toMat u * Q := by
  have ht : (P * toMat u * Q).trace = 0 := by
    rw [Matrix.trace_mul_cycle, h, one_mul, trace_toMat]
  rw [Matrix.trace_fin_two] at ht
  simp only [conjVec]
  generalize P * toMat u * Q = X at ht ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> linarith

/-- Conjugation keeps the form. -/
theorem form_conjVec (h : Q * P = 1) (u v : Fin 3 → ℝ) :
    form (conjVec P Q u) (conjVec P Q v) = form u v := by
  have e := trace_toMat_mul (conjVec P Q u) (conjVec P Q v)
  rw [toMat_conjVec h, toMat_conjVec h,
    show P * toMat u * Q * (P * toMat v * Q) = P * (toMat u * (Q * P) * toMat v) * Q by
      simp only [mul_assoc],
    h, mul_one, Matrix.trace_mul_cycle, h, one_mul, trace_toMat_mul] at e
  linarith

/-- The triple product as a trace. -/
theorem trace_toMat_mul_commutator (w u v : Fin 3 → ℝ) :
    (toMat w * (toMat u * toMat v - toMat v * toMat u)).trace = -4 * form w (cross u v) := by
  simp [toMat, cross, form_apply, Matrix.trace_fin_two]
  ring

/-- Conjugation keeps the triple product. -/
theorem form_conjVec_cross (h : Q * P = 1) (w u v : Fin 3 → ℝ) :
    form (conjVec P Q w) (cross (conjVec P Q u) (conjVec P Q v)) = form w (cross u v) := by
  have e := trace_toMat_mul_commutator (conjVec P Q w) (conjVec P Q u) (conjVec P Q v)
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ, P * X * Q * (P * Y * Q) = P * (X * Y) * Q :=
    fun X Y => by
      rw [show P * X * Q * (P * Y * Q) = P * (X * (Q * P) * Y) * Q by simp only [mul_assoc], h,
        mul_one]
  rw [toMat_conjVec h, toMat_conjVec h, toMat_conjVec h, hmul, hmul,
    show P * (toMat u * toMat v) * Q - P * (toMat v * toMat u) * Q =
      P * (toMat u * toMat v - toMat v * toMat u) * Q by rw [mul_sub, sub_mul],
    hmul, Matrix.trace_mul_cycle, h, one_mul, trace_toMat_mul_commutator] at e
  linarith

/-- A preserving conjugation keeps the point at infinity in the future. -/
theorem conjVec_infinityVec_pos (h : Q * P = 1) (hd : 0 < Q.det) :
    0 < conjVec P Q infinityVec 2 := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  rw [Matrix.det_fin_two] at hd
  have e : conjVec P Q infinityVec 2 * (2 * (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0)) =
      Q 1 1 * Q 1 1 + Q 1 0 * Q 1 0 := by
    simp [conjVec, toMat, infinityVec, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Q 1 1 * Q 1 1 + Q 1 0 * Q 1 0) * h00 -
      (Q 1 1 * Q 0 1 + Q 1 0 * Q 0 0) * h10
  have hpos : 0 < Q 1 1 * Q 1 1 + Q 1 0 * Q 1 0 := by
    rcases eq_or_ne (Q 1 1) 0 with h' | h'
    · have : Q 1 0 ≠ 0 := fun h'' => by simp [h', h''] at hd
      exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 this)
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h') (mul_self_nonneg _)
  nlinarith

/-- The matrix of a linear map of the plane. -/
def linMat (L : Module.End ℝ (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(L (1, 0)).1, (L (0, 1)).1; (L (1, 0)).2, (L (0, 1)).2]

theorem planeMap_linMat (L : Module.End ℝ (ℝ × ℝ)) (v : ℝ × ℝ) :
    planeMap (linMat L) v = L v := by
  conv_rhs =>
    rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) from
      Prod.ext (by simp) (by simp)]
  rw [map_add, map_smul, map_smul]
  exact Prod.ext (by simp [planeMap_apply, linMat]; ring) (by simp [planeMap_apply, linMat]; ring)

theorem linMat_mul (L L' : Module.End ℝ (ℝ × ℝ)) : linMat (L * L') = linMat L * linMat L' := by
  have h : ∀ v, planeMap (linMat (L * L')) v = planeMap (linMat L * linMat L') v := fun v => by
    rw [planeMap_mul, Module.End.mul_apply, planeMap_linMat, planeMap_linMat, planeMap_linMat,
      Module.End.mul_apply]
  have a := h (1, 0)
  have b := h (0, 1)
  simp [planeMap_apply] at a b
  ext i j
  fin_cases i <;> fin_cases j
  exacts [a.1, b.1, a.2, b.2]

theorem linMat_one : linMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [linMat]

end PolygonPlane

end
