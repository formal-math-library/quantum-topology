/-
The isomorphism of Morton and Samuelson from brackets, generation and independence.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.EllipticHall.Straightening
import Canon.Lemmas.SkeinStructure.Interface.SlopePowerSum
import Mathlib.Data.Prod.Lex

/-!
# Assembling the isomorphism with the specialised elliptic Hall algebra

If a family `P` on the lattice consists of the elements `P_x` of the skein algebra of the torus,
satisfies the bracket, generates, and has independent ordered products for the lexicographic order,
then straightening identifies the skein algebra with the elliptic Hall algebra at `q = t = s⁻²`,
`P_x` going to `(s^(-d) - s^d) u_x`.

## Main results

* `SkeinStructure.exists_algEquiv_diagonalAlgebra_of_family`: the isomorphism and all brackets.
-/

noncomputable section

namespace SkeinStructure

open Homfly Homfly.TorusAlgebra EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

/-- There is no `P_0`. -/
theorem ne_zero_of_isSlopePowerSum {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s x P) : x ≠ 0 := by
  obtain ⟨γ, k, hk, rfl, -⟩ := exists_decorate_of_isSlopePowerSum h
  intro h
  simp only [Prod.mk_eq_zero, mul_eq_zero, Int.natCast_eq_zero, hk.ne', false_or] at h
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, h.1, h.2] at hdet
  simp at hdet

/-- The rescaling `{-d}` of a generator is `s^(-d) - s^d`. -/
theorem qDiff_neg_natCast (s : Kˣ) (d : ℕ) :
    qDiff s (-(d : ℤ)) = (s : K)⁻¹ ^ d - (s : K) ^ d := by
  simp [qDiff]

/-- Brackets, generation and independence of ordered products of a family of slope power sums
give the isomorphism with the specialised elliptic Hall algebra and the relation of all pairs. -/
theorem exists_algEquiv_diagonalAlgebra_of_family (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
    (P : ℤ × ℤ → TorusAlgebra v s) (h0 : P 0 = 0)
    (hP : ∀ x Q, IsSlopePowerSum v s x Q → Q = P x)
    (hbracket : ∀ x y, P x * P y - P y * P x = qDiff s (EllipticHall.det x y) • P (x + y))
    (hgen : Algebra.adjoin K (Set.range P) = ⊤)
    (hind : LinearIndependent K fun l : {l : List (ℤ × ℤ) //
        l.Pairwise (fun a b => toLex a ≤ toLex b) ∧ (0 : ℤ × ℤ) ∉ l} => (l.1.map P).prod) :
    (∃ Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s,
      ∀ (x : ℤ × ℤ) (hx : x ≠ 0) (Q : TorusAlgebra v s), IsSlopePowerSum v s x Q →
        Φ Q = ((s : K)⁻¹ ^ Int.gcd x.1 x.2 - (s : K) ^ Int.gcd x.1 x.2) •
          DiagonalAlgebra.u s ⟨x, hx⟩) ∧
    ∀ (x y : ℤ × ℤ) (Q Q' : TorusAlgebra v s), IsSlopePowerSum v s x Q →
      IsSlopePowerSum v s y Q' →
        (x + y = 0 → Q * Q' = Q' * Q) ∧
        ∀ S : TorusAlgebra v s, IsSlopePowerSum v s (x + y) S →
          Q * Q' - Q' * Q =
            (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
              ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) • S := by
  classical
  have : Std.Total (fun a b : ℤ × ℤ => toLex a ≤ toLex b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans (ℤ × ℤ) (fun a b => toLex a ≤ toLex b) := ⟨fun a b c => le_trans⟩
  obtain ⟨e, he⟩ := DiagonalAlgebra.exists_algEquiv s hs P h0 hbracket hgen
    (fun a b => toLex a ≤ toLex b) hind
  refine ⟨⟨e.symm, fun x hx Q hQ => ?_⟩, fun x y Q Q' hQ hQ' => ⟨fun hxy => ?_, fun S hS => ?_⟩⟩
  · rw [hP x Q hQ, ← he x, AlgEquiv.symm_apply_apply, DiagonalAlgebra.wVec, dif_neg hx,
      qDiff_neg_natCast]
    rfl
  · have h := hbracket x y
    have hy : y = -x := eq_neg_of_add_eq_zero_right hxy
    rw [hP x Q hQ, hP y Q' hQ', ← sub_eq_zero, h, hy,
      show EllipticHall.det x (-x) = 0 by simp [EllipticHall.det]; ring, qDiff_zero, zero_smul]
  · rw [hP x Q hQ, hP y Q' hQ', hP _ S hS]
    exact hbracket x y

end SkeinStructure
