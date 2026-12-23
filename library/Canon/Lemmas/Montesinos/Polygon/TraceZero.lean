import Canon.Lemmas.Montesinos.Polygon.Incircle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Reflections as matrices of trace zero

The form of signature `(2, 1)` is minus the determinant on real `2 × 2` matrices of trace zero, a
unit normal becomes a matrix of determinant `-1`, and the reflection in it is minus conjugation by
that matrix.  Hence a word in the generators whose product of matrices is scalar is trivial in
the Coxeter group, and conversely relators give scalar products.

## Main results

* `PolygonPlane.toMat_reflect`
* `PolygonPlane.wordProd_eq_one_iff`
-/

noncomputable section

open MirrorChamber Matrix

namespace PolygonPlane

/-- The matrix of trace zero of a vector. -/
def toMat (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0, x 1 + x 2; x 1 - x 2, -x 0]

theorem det_toMat (x : Fin 3 → ℝ) : (toMat x).det = -form x x := by
  simp only [toMat, Matrix.det_fin_two_of, form_apply]; ring

theorem trace_toMat (x : Fin 3 → ℝ) : (toMat x).trace = 0 := by
  simp [toMat, Matrix.trace_fin_two]

theorem trace_toMat_mul (x y : Fin 3 → ℝ) : (toMat x * toMat y).trace = 2 * form x y := by
  simp [toMat, Matrix.trace_fin_two, form_apply]; ring

theorem toMat_mul_self (x : Fin 3 → ℝ) : toMat x * toMat x = form x x • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat, form_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Every matrix of trace zero comes from a vector. -/
theorem exists_toMat_eq {X : Matrix (Fin 2) (Fin 2) ℝ} (h : X.trace = 0) : ∃ x, toMat x = X := by
  refine ⟨![X 0 0, (X 0 1 + X 1 0) / 2, (X 0 1 - X 1 0) / 2], ?_⟩
  rw [Matrix.trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMat] <;> linarith

theorem toMat_injective : Function.Injective toMat := by
  intro x y h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [toMat] at h00 h01 h10
  funext i
  fin_cases i
  · exact h00
  · show x 1 = y 1; linarith
  · show x 2 = y 2; linarith

/-- The reflection in a unit vector is minus the conjugation by its matrix. -/
theorem toMat_reflect {u : Fin 3 → ℝ} (hu : form u u = 1) (x : Fin 3 → ℝ) :
    toMat (reflect form u x) = -(toMat u * toMat x * toMat u) := by
  rw [form_apply] at hu
  rw [reflect_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMat, form_apply] <;>
    first
      | linear_combination (-(x 0)) * hu
      | linear_combination (-(x 1 + x 2)) * hu
      | linear_combination (-(x 1 - x 2)) * hu
      | linear_combination (x 0) * hu

variable {B : Type*} {M : CoxeterMatrix B} {n : B → Fin 3 → ℝ}

/-- The product of the matrices of a word. -/
def matProd (n : B → Fin 3 → ℝ) (l : List B) : Matrix (Fin 2) (Fin 2) ℝ :=
  (l.map fun i => toMat (n i)).prod

theorem matProd_mul_reverse (hn : IsMirrorSystem form M n) (l : List B) :
    matProd n l * matProd n l.reverse = 1 := by
  induction l with
  | nil => simp [matProd]
  | cons i l ih =>
    simp only [matProd, List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [mul_assoc, ← mul_assoc _ (List.prod _) (toMat (n i)), ih, one_mul, toMat_mul_self, hn.unit,
      one_smul]

/-- The action of a word is a signed conjugation by the product of its matrices. -/
theorem toMat_rep_wordProd (hn : IsMirrorSystem form M n) (l : List B) (x : Fin 3 → ℝ) :
    toMat (hn.rep (M.toCoxeterSystem.wordProd l) x) =
      (-1 : ℝ) ^ l.length • (matProd n l * toMat x * matProd n l.reverse) := by
  induction l with
  | nil => simp [matProd]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, M.toCoxeterSystem_simple, hn.rep_simple,
      Module.End.mul_apply, toMat_reflect (hn.unit i), ih, List.length_cons, pow_succ', mul_smul,
      neg_one_smul]
    simp only [matProd, List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_smul, Matrix.smul_mul,
      mul_assoc]

/-- The determinant of the product of the matrices of a word. -/
theorem det_matProd (hn : IsMirrorSystem form M n) (l : List B) :
    (matProd n l).det = (-1) ^ l.length := by
  induction l with
  | nil => simp [matProd]
  | cons i l ih =>
    rw [matProd, List.map_cons, List.prod_cons, det_mul, det_toMat, hn.unit, ← matProd, ih,
      List.length_cons, pow_succ']

/-- **The matrices present the group up to scalars.**  A word is trivial in the Coxeter group
exactly when the product of its matrices is a scalar. -/
theorem wordProd_eq_one_iff (hn : IsMirrorSystem form M n) (hne : (chamber form n).Nonempty)
    (l : List B) :
    M.toCoxeterSystem.wordProd l = 1 ↔ ∃ c : ℝ, matProd n l = c • 1 := by
  have hQ := matProd_mul_reverse hn l
  constructor
  · intro h
    have hx : ∀ x, (-1 : ℝ) ^ l.length • (matProd n l * toMat x) = toMat x * matProd n l := by
      intro x
      have e := toMat_rep_wordProd hn l x
      rw [h, map_one, Module.End.one_apply] at e
      have hQ' : matProd n l.reverse * matProd n l = 1 := mul_eq_one_comm.1 hQ
      rw [show (-1 : ℝ) ^ l.length • (matProd n l * toMat x) =
        (-1 : ℝ) ^ l.length • (matProd n l * toMat x * matProd n l.reverse) * matProd n l by
          rw [Matrix.smul_mul, mul_assoc _ (matProd n l.reverse), hQ', mul_one], ← e]
    have hd := det_matProd hn l
    set P := matProd n l
    set s : ℝ := (-1) ^ l.length with hs
    have e0 := hx ![1, 0, 0]
    have e1 := hx ![0, 1, 0]
    have a00 := congrFun (congrFun e0 0) 0
    have a01 := congrFun (congrFun e0 0) 1
    have a10 := congrFun (congrFun e0 1) 0
    have b01 := congrFun (congrFun e1 0) 1
    have b00 := congrFun (congrFun e1 0) 0
    simp [toMat, Matrix.mul_apply, Fin.sum_univ_two] at a00 a01 a10 b01 b00
    rw [Matrix.det_fin_two] at hd
    rcases neg_one_pow_eq_or ℝ l.length with hp | hp
    · rw [← hs] at hp
      rw [hp] at a00 a01 a10 b01 b00
      refine ⟨P 0 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    · rw [← hs] at hp
      rw [hp] at a00 a01 a10 b01 b00 hd
      exfalso
      have z0 : P 0 0 = 0 := by linarith
      have z1 : P 1 1 = 0 := by
        have a11 := congrFun (congrFun e0 1) 1
        simp [toMat, Matrix.mul_apply, Fin.sum_univ_two, hp] at a11
        linarith
      have e2 := hx ![0, 0, 1]
      have c00 := congrFun (congrFun e2 0) 0
      simp [toMat, Matrix.mul_apply, Fin.sum_univ_two, hp] at c00
      rw [z0, z1] at hd
      have z01 : P 0 1 = 0 := by linarith
      rw [z01] at hd
      linarith
  · rintro ⟨c, hc⟩
    have hd := det_matProd hn l
    rw [hc, det_smul, det_one, Fintype.card_fin, mul_one] at hd
    have hsq : c ^ 2 = 1 := by
      rcases neg_one_pow_eq_or ℝ l.length with hp | hp <;> rw [hp] at hd
      · exact hd
      · linarith [sq_nonneg c]
    rw [hc, Matrix.smul_mul, one_mul] at hQ
    refine hn.rep_injective hne (LinearMap.ext fun x => toMat_injective ?_)
    rw [map_one, Module.End.one_apply, toMat_rep_wordProd hn l x, hc, Matrix.smul_mul, one_mul,
      Matrix.smul_mul, ← Matrix.mul_smul, hQ, mul_one]
    rw [← hd, hsq, one_smul]

end PolygonPlane

end
