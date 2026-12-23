/-
The commutation relations of the skein algebra of the torus from two families of them.
-/
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum
import Canon.Lemmas.SkeinStructure.TorusSkein.Collinear
import Canon.Lemmas.SkeinStructure.TorusSkein.DiagonalIso
import Canon.Lemmas.SkeinStructure.TorusSkein.Relations

/-!
# The commutation relations of the torus skein algebra

The relations `[P_(1,0), P_(-1,k)] = {k} P_(0,k)` for `k > 0` and `[P_(1,0), P_(0,2)] = {2} P_(1,2)`
give `[P_x, P_y] = {det x y} P_(x+y)` for all `x`, `y`.

## Main results

* `SkeinStructure.exists_bracketFamily`: the elements `P_x` as a function on the lattice, with all
  the relations.
-/

noncomputable section

namespace SkeinStructure

open Matrix Homfly Homfly.TorusAlgebra EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

variable (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1)
  (ha : ∀ k : ℕ, 0 < k → ∀ P Q S : TorusAlgebra v s, IsSlopePowerSum v s (1, 0) P →
    IsSlopePowerSum v s (-1, (k : ℤ)) Q → IsSlopePowerSum v s (0, (k : ℤ)) S →
      P * Q - Q * P = qDiff s k • S)
  (hb : ∀ P Q S : TorusAlgebra v s, IsSlopePowerSum v s (1, 0) P →
    IsSlopePowerSum v s (0, 2) Q → IsSlopePowerSum v s (1, 2) S →
      P * Q - Q * P = qDiff s 2 • S)

include hs ha hb in
/-- The elements `P_x`, and `0` at the origin, satisfy all the relations. -/
theorem exists_bracketFamily :
    ∃ W : ℤ × ℤ → TorusAlgebra v s, W 0 = 0 ∧ (∀ x, x ≠ 0 → IsSlopePowerSum v s x (W x)) ∧
      (∀ x Q, IsSlopePowerSum v s x Q → Q = W x) ∧
      ∀ x y, W x * W y - W y * W x = qDiff s (EllipticHall.det x y) • W (x + y) := by
  classical
  let W : ℤ × ℤ → TorusAlgebra v s :=
    fun x => if h : x = 0 then 0 else (existsUnique_isSlopePowerSum v s h fun j hj _ => pow_two_mul_ne_one hs j hj).exists.choose
  have hW : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (W x) := fun x hx => by
    simp only [W, dif_neg hx]
    exact (existsUnique_isSlopePowerSum v s hx fun j hj _ => pow_two_mul_ne_one hs j hj).exists.choose_spec
  have h0 : W 0 = 0 := dif_pos rfl
  refine ⟨W, h0, hW,
    fun x Q hQ => isSlopePowerSum_unique v s hQ (hW x (ne_zero_of_isSlopePowerSum hQ)),
    SatisfiesBracket.of_basic hs (fun x y h => ?_) (fun γ => ?_) (fun k hk => ?_) ?_⟩
  · by_cases hx : x = 0
    · rw [hx, h0]; exact Commute.zero_left _
    by_cases hy : y = 0
    · rw [hy, h0]; exact Commute.zero_right _
    exact commute_slopePowerSum v s (hW x hx) (hW y hy) h
  · refine ⟨(mappingClassAlgEquiv _ _ _ γ).toAlgHom, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, h0]
    exact isSlopePowerSum_unique v s (mappingClassAlgEquiv_slopePowerSum v s (hW x hx) γ)
      (hW _ (moveVec_ne_zero γ hx))
  · have hsum : ((1 : ℤ), (0 : ℤ)) + (-1, (k : ℤ)) = (0, (k : ℤ)) := by simp
    have e := ha k hk _ _ _ (hW (1, 0) (by simp)) (hW (-1, (k : ℤ)) (by simp))
      (hW (0, (k : ℤ)) (by simp; omega))
    rw [SatisfiesBracket, hsum, e]
    simp [EllipticHall.det]
  · have hsum : ((1 : ℤ), (0 : ℤ)) + (0, 2) = (1, 2) := by simp
    have e := hb _ _ _ (hW (1, 0) (by simp)) (hW (0, 2) (by simp)) (hW (1, 2) (by simp))
    rw [SatisfiesBracket, hsum, e]
    simp [EllipticHall.det]

end SkeinStructure
