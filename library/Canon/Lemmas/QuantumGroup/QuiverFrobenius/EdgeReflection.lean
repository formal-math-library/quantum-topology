/-
The moment map factors of one arrow satisfy reflection equations.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeSymmetry
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.GaugePairs

/-!
# The moment map factor `1 + c X D`

For an edge pair, `Y = 1 + c X D` exchanges with `X` and with `D` through R-matrices, so it
satisfies a reflection equation.

* `QuantumGroup.QuiverFrobenius.IsEdgePair.momentFactor_x`, `momentFactor_d`: the exchanges.
* `QuantumGroup.QuiverFrobenius.IsEdgePair.momentFactor_reflection`,
  `momentFactor_inv_reflection`: the equations of `1 + c X D` and of its inverse.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

theorem legOne_one_add_smul (c : k) (P : Matrix (Fin N) (Fin N) B) (n : ℕ) :
    legOne (1 + c • P) n = 1 + c • legOne P n := by
  ext ⟨i, j⟩ ⟨x, y⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, kronecker_one_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hj : j = y <;> simp [hj]

theorem legTwo_one_add_smul (c : k) (P : Matrix (Fin N) (Fin N) B) (n : ℕ) :
    legTwo n (1 + c • P) = 1 + c • legTwo n P := by
  ext ⟨i, j⟩ ⟨x, y⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, one_kronecker_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hi : i = x <;> simp [hi]

theorem rMat_eq_inv_add_flip (q : kˣ) (n : ℕ) :
    (rMat q n : Matrix _ _ B) = rMat21 q⁻¹ n + ((q : k) - ↑q⁻¹) • flipMat B n n := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [Matrix.add_apply, Matrix.smul_apply]
  simp only [submatrix_apply, Matrix.map_apply, flipMat, Matrix.of_apply, Algebra.smul_def,
    ← map_one (algebraMap k B), ← map_zero (algebraMap k B), ← apply_ite (algebraMap k B),
    ← map_mul, ← map_add]
  refine congrArg _ ?_
  simp only [glRMatrix, Matrix.of_apply, Prod.swap, Prod.mk.injEq, inv_inv]
  rcases lt_trichotomy i j with h | h | h <;> grind

theorem rMat21_eq_inv_add_flip (q : kˣ) (n : ℕ) :
    (rMat21 q n : Matrix _ _ B) = rMat q⁻¹ n + ((q : k) - ↑q⁻¹) • flipMat B n n := by
  ext ⟨i, j⟩ ⟨a, b⟩
  rw [Matrix.add_apply, Matrix.smul_apply]
  simp only [submatrix_apply, Matrix.map_apply, flipMat, Matrix.of_apply, Algebra.smul_def,
    ← map_one (algebraMap k B), ← map_zero (algebraMap k B), ← apply_ite (algebraMap k B),
    ← map_mul, ← map_add]
  refine congrArg _ ?_
  simp only [glRMatrix, Matrix.of_apply, Prod.swap, Prod.mk.injEq, inv_inv]
  rcases lt_trichotomy i j with h | h | h <;> grind

/-- The inverse of a solution of a reflection equation solves the inverse equation. -/
theorem reflection_inv {G : Type*} [Monoid G] {r r' s s' a a' b b' : G}
    (h : r * a * s * b = b * r * a * s) (hr : r * r' = 1) (hr' : r' * r = 1) (hs : s * s' = 1)
    (hs' : s' * s = 1) (ha : a * a' = 1) (ha' : a' * a = 1) (hb : b * b' = 1) (hb' : b' * b = 1) :
    s' * a' * r' * b' = b' * s' * a' * r' := by
  let u : Gˣ := ⟨r, r', hr, hr'⟩
  let v : Gˣ := ⟨s, s', hs, hs'⟩
  let x : Gˣ := ⟨a, a', ha, ha'⟩
  let y : Gˣ := ⟨b, b', hb, hb'⟩
  have e : u * x * v * y = y * u * x * v := Units.ext h
  have e' := congrArg Inv.inv e
  simp only [mul_inv_rev, ← mul_assoc] at e'
  exact (congrArg Units.val e').symm

namespace IsEdgePair

variable {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B} (h : IsEdgePair q X D)
include h

theorem dx_swap :
    legOne D N * rMat21 q⁻¹ N * legTwo N X =
      legTwo M X * rMat21 q M * legOne D M + flipMat B M N := by
  have h' := congrArg (fun T => T.submatrix (Equiv.prodComm (Fin M) (Fin N))
    (Equiv.prodComm (Fin N) (Fin M))) h.dx
  simp only [submatrix_add, Pi.add_apply,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin N) (Fin N)) _,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodComm (Fin M) (Fin M)) _, Equiv.coe_prodComm,
    kronecker_one_submatrix_swap, one_kronecker_submatrix_swap] at h'
  rw [show (flipMat B N M).submatrix Prod.swap Prod.swap = flipMat B M N by
    ext x y; simp [flipMat, and_comm]] at h'
  exact h'

/-- `Y₁ R₂₁⁻¹ X₂ = R X₂ Y₁` for `Y = 1 + c X D`. -/
theorem momentFactor_x :
    legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) N * rMat21 q⁻¹ N * legTwo N X =
      rMat q N * legTwo N X * legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) M := by
  set c : k := (q : k) - ↑q⁻¹
  have hxx : rMat q N * (legTwo N X * legOne X M) = legOne X N * legTwo M X * rMat21 q M := by
    rw [← Matrix.mul_assoc]
    exact h.xx
  calc legOne (1 + c • (X * D)) N * rMat21 q⁻¹ N * legTwo N X
      = rMat21 q⁻¹ N * legTwo N X +
          c • (legOne X N * (legOne D N * rMat21 q⁻¹ N * legTwo N X)) := by
        simp only [legOne_one_add_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
          ← kronecker_one_mul, Matrix.mul_assoc]
    _ = rMat21 q⁻¹ N * legTwo N X +
          c • (rMat q N * (legTwo N X * legOne X M) * legOne D M +
            flipMat B N N * legTwo N X) := by
        rw [h.dx_swap, Matrix.mul_add, legOne_mul_flipMat, hxx]
        simp only [Matrix.mul_assoc]
    _ = (rMat21 q⁻¹ N + c • flipMat B N N) * legTwo N X +
          c • (rMat q N * legTwo N X * legOne X M * legOne D M) := by
        simp only [Matrix.add_mul, Matrix.smul_mul, smul_add, Matrix.mul_assoc]
        abel
    _ = rMat q N * legTwo N X * legOne (1 + c • (X * D)) M := by
        rw [← rMat_eq_inv_add_flip, legOne_one_add_smul, Matrix.mul_add, Matrix.mul_one,
          Matrix.mul_smul, Matrix.mul_assoc (rMat q N * legTwo N X), kronecker_one_mul]

/-- `Y₁ D₂ = D₂ R⁻¹ Y₁ R₂₁⁻¹` for `Y = 1 + c X D`. -/
theorem momentFactor_d :
    legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) M * legTwo N D =
      legTwo N D * (rMat q⁻¹ N : Matrix _ _ B) * legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) N *
        (rMat21 q⁻¹ N : Matrix _ _ B) := by
  set c : k := (q : k) - ↑q⁻¹
  have hdd : rMat q M * (legTwo M D * legOne D N) = legOne D M * legTwo N D * rMat21 q N := by
    rw [← Matrix.mul_assoc]
    exact h.dd
  set R : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat q⁻¹ N with hR
  set S : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat21 q⁻¹ N with hS
  set T : Matrix (Fin N × Fin N) (Fin N × Fin N) B := rMat21 q N with hT
  set P : Matrix (Fin N × Fin N) (Fin N × Fin N) B := flipMat B N N with hP
  have hTS : T * S = 1 := rMat21_mul_inv q N
  have hRP : R + c • P = T := (rMat21_eq_inv_add_flip q N).symm
  set X₁ : Matrix (Fin N × Fin N) (Fin M × Fin N) B := legOne X N
  set D₁ : Matrix (Fin M × Fin N) (Fin N × Fin N) B := legOne D N
  set D₂ : Matrix (Fin N × Fin M) (Fin N × Fin N) B := legTwo N D
  set X' : Matrix (Fin N × Fin M) (Fin M × Fin M) B := legOne X M
  set D' : Matrix (Fin M × Fin M) (Fin N × Fin M) B := legOne D M
  have h1 : D₂ * R * X₁ * D₁ = X' * (D' * D₂ * T) + D₂ * P := by
    rw [show D₂ * R * X₁ = _ from h.dx, Matrix.add_mul, ← legTwo_mul_flipMat, ← hdd]
    simp only [Matrix.mul_assoc, X', D₂, P, D₁]
  have h2 : legOne (1 + c • (X * D)) N = 1 + c • (X₁ * D₁) := by
    rw [legOne_one_add_smul]
    exact congrArg (fun Z => 1 + c • Z) (kronecker_one_mul X D).symm
  have h3 : legOne (1 + c • (X * D)) M = 1 + c • (X' * D') := by
    rw [legOne_one_add_smul]
    exact congrArg (fun Z => 1 + c • Z) (kronecker_one_mul X D).symm
  rw [h2, h3, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc (D₂ * R) X₁ D₁,
    h1, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.add_mul, Matrix.mul_assoc X' _ S, Matrix.mul_assoc (D' * D₂) T S, hTS, Matrix.mul_one,
    ← Matrix.mul_assoc X' D' D₂, smul_add, add_left_comm, ← Matrix.smul_mul c (D₂ * P),
    ← Matrix.mul_smul D₂ c P, ← Matrix.add_mul, ← Matrix.mul_add, hRP, Matrix.mul_assoc D₂, hTS,
    Matrix.mul_one, add_comm]

/-- The reflection equation `R⁻¹ Y₁ R₂₁⁻¹ Y₂ = Y₂ R⁻¹ Y₁ R₂₁⁻¹` of `Y = 1 + c X D`. -/
theorem momentFactor_reflection :
    rMat q⁻¹ N * legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) N * rMat21 q⁻¹ N *
        legTwo N (1 + ((q : k) - ↑q⁻¹) • (X * D)) =
      legTwo N (1 + ((q : k) - ↑q⁻¹) • (X * D)) * rMat q⁻¹ N *
        legOne (1 + ((q : k) - ↑q⁻¹) • (X * D)) N * rMat21 q⁻¹ N := by
  have hx := h.momentFactor_x
  have hd := h.momentFactor_d
  set c : k := (q : k) - ↑q⁻¹
  set Y := 1 + c • (X * D) with hY
  have e : rMat q⁻¹ N * legOne Y N * rMat21 q⁻¹ N * (legTwo N X * legTwo N D) =
      legTwo N X * legTwo N D * rMat q⁻¹ N * legOne Y N * rMat21 q⁻¹ N := by
    calc rMat q⁻¹ N * legOne Y N * rMat21 q⁻¹ N * (legTwo N X * legTwo N D)
        = rMat q⁻¹ N * (legOne Y N * rMat21 q⁻¹ N * legTwo N X) * legTwo N D := by
          simp only [Matrix.mul_assoc]
      _ = rMat q⁻¹ N * rMat q N * legTwo N X * (legOne Y M * legTwo N D) := by
          rw [hx]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [rMat_inv_mul, Matrix.one_mul, hd]
          simp only [Matrix.mul_assoc]
  have hY2 : legTwo N Y = 1 + c • (legTwo N X * legTwo N D) := by
    rw [hY, legTwo_one_add_smul, one_kronecker_mul]
  rw [hY2, Matrix.mul_add, Matrix.mul_smul, e, Matrix.mul_one]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]

/-- An inverse of `1 + c X D` satisfies the reflection equation `R₂₁ A₁ R A₂ = A₂ R₂₁ A₁ R`. -/
theorem momentFactor_inv_reflection {A : Matrix (Fin N) (Fin N) B}
    (hA : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * A = 1)
    (hA' : A * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1) :
    rMat21 q N * legOne A N * rMat q N * legTwo N A =
      legTwo N A * rMat21 q N * legOne A N * rMat q N :=
  reflection_inv h.momentFactor_reflection (rMat_inv_mul q N) (rMat_mul_inv q N)
    (rMat21_inv_mul q N) (rMat21_mul_inv q N)
    (by rw [kronecker_one_mul, hA, one_kronecker_one])
    (by rw [kronecker_one_mul, hA', one_kronecker_one])
    (by rw [one_kronecker_mul, hA, one_kronecker_one])
    (by rw [one_kronecker_mul, hA', one_kronecker_one])

end IsEdgePair

end QuantumGroup.QuiverFrobenius
