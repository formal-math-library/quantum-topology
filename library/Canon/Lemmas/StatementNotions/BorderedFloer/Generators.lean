/-
The generators of homotopy equivalent reduced type D structures.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Relations
import Mathlib.Data.Fintype.BigOperators

/-!
# Generators of reduced structures

A structure whose coefficients are sums of named elements of the torus algebra has no idempotent
part.  Homotopy equivalent structures without idempotent parts have the same generators, counted
in either idempotent; if all of them lie in one idempotent, the coefficients of the Reeb element
from that idempotent to itself form conjugate matrices.

## Main statements

* `StatementNotions.TypeDGenerators.isStrictlyUpper_of_e₀_eq_e₁`: structures without idempotent parts.
* `StatementNotions.TypeDGenerators.exists_generator_equiv`: their generators.
* `StatementNotions.TypeDGenerators.exists_conj_of_idem_eq`: their coefficients in one idempotent.
-/

namespace StatementNotions.TypeDGenerators

open BorderedFloer BorderedFloer.TorusAlgebra BorderedFloer.CurveClassification
  BorderedFloer.CurveUniqueness

variable {G G' : Type*} [Fintype G] [Fintype G'] [DecidableEq G] [DecidableEq G'] {N : TypeD G}
  {N' : TypeD G'}

/-- A named element has the same coefficient at both idempotents. -/
theorem e₀_ρ_eq_e₁_ρ (S : Finset (ZMod 4)) : e₀ (ρ S) = e₁ (ρ S) := by
  unfold ρ
  split_ifs <;> simp

/-- A structure whose coefficients have equal coefficients at both idempotents, such as one with
sums of named elements, has no idempotent part. -/
theorem isStrictlyUpper_of_e₀_eq_e₁ (h : ∀ x y, e₀ (N.δ x y) = e₁ (N.δ x y)) :
    IsStrictlyUpper N := by
  have h0 : ∀ x y, (N.δ x y).1 0 0 = 0 := fun x y => by
    by_cases hx : N.idem x = 0
    · refine (h x y).trans (coe_apply_eq_zero_of_isCompatible isCompatible_δ (k := 1) fun h' => ?_)
      rw [hx] at h'
      exact absurd h'.1 (by decide)
    · exact coe_apply_eq_zero_of_isCompatible isCompatible_δ (k := 0) fun h' => hx h'.1
  intro x y k
  have h1 : (N.δ x y).1 1 1 = 0 := (h x y).symm.trans (h0 x y)
  obtain ⟨-, h02, h13⟩ := (N.δ x y).2
  fin_cases k
  · exact h0 x y
  · exact h1
  · exact h02.symm.trans (h0 x y)
  · exact h13.symm.trans h1

omit [DecidableEq G] in
/-- The vectors on a side are the functions on the generators in its idempotent. -/
theorem card_isOnSide (idem : G → ZMod 2) (s : Fin 4) :
    Nat.card {x : G → ZMod 2 // IsOnSide idem s x} =
      2 ^ Nat.card {a : G // idem a = sideIdem s} := by
  classical
  let e : {x : G → ZMod 2 // IsOnSide idem s x} ≃ ({a : G // idem a = sideIdem s} → ZMod 2) :=
    { toFun := fun x a => x.1 a
      invFun := fun y => ⟨fun a => if h : idem a = sideIdem s then y ⟨a, h⟩ else 0, fun a ha => by
        by_contra h
        exact ha (dif_neg h)⟩
      left_inv := fun x => Subtype.ext (funext fun a => by
        by_cases h : idem a = sideIdem s
        · exact dif_pos h
        · exact (dif_neg h).trans (by_contra fun h' => h (x.2 a (Ne.symm h'))))
      right_inv := fun y => funext fun a => dif_pos a.2 }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Nat.card_eq_fintype_card]

/-- Homotopy equivalent structures without idempotent parts have the same generators, with the same
idempotents. -/
theorem exists_generator_equiv (hN : IsStrictlyUpper N) (hN' : IsStrictlyUpper N')
    (h : N.IsHomotopyEquivalent N') : ∃ e : G ≃ G', ∀ x, N'.idem (e x) = N.idem x := by
  obtain ⟨f, g, hf, hg, hgf, hfg, -, -⟩ := exists_lead_inverse hN hN' h
  have key : ∀ i : ZMod 2, Nonempty ({x // N.idem x = i} ≃ {y // N'.idem y = i}) := fun i => by
    obtain ⟨s, rfl⟩ : ∃ s, sideIdem s = i := by revert i; decide
    refine ⟨Fintype.equivOfCardEq (Nat.pow_right_injective le_rfl ?_)⟩
    simp only
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← card_isOnSide, ← card_isOnSide]
    exact Nat.card_congr
      { toFun := fun x => ⟨lead f s x.1, hf s x.1⟩
        invFun := fun y => ⟨lead g s y.1, hg s y.1⟩
        left_inv := fun x => Subtype.ext (hgf s x.1 x.2)
        right_inv := fun y => Subtype.ext (hfg s y.1 y.2) }
  exact ⟨(Equiv.sigmaFiberEquiv N.idem).symm.trans ((Equiv.sigmaCongrRight fun i =>
    (key i).some).trans (Equiv.sigmaFiberEquiv N'.idem)), fun x =>
      ((key (N.idem x)).some ⟨x, rfl⟩).2⟩

/-- An entry on the diagonal, a character of the torus algebra. -/
def diagonalEntry (k : Fin 4) : torusSubalgebra →+* ZMod 2 where
  toFun a := a.1 k k
  map_one' := by simp
  map_mul' a b := by
    refine (coe_mul_apply a b k k).trans (Finset.sum_eq_single k (fun m _ hm => ?_) (by simp))
    rcases lt_or_gt_of_ne hm with h | h
    · exact mul_eq_zero_of_left (a.2.1 k m h) _
    · exact mul_eq_zero_of_right _ (b.2.1 m k h)
  map_zero' := rfl
  map_add' a b := rfl

/-- A composite that differs from the identity by a boundary is the identity on the diagonal. -/
theorem map_diagonalEntry_eq_one (hN : IsStrictlyUpper N) {k : Fin 4}
    (hi : ∀ x, N.idem x = sideIdem k) {c a : Matrix G G torusSubalgebra}
    (hc : c = N.idMatrix + N.δ * a + a * N.δ) : c.map (diagonalEntry k) = 1 := by
  have hδ : N.δ.map (diagonalEntry k) = 0 := Matrix.ext fun x y => hN x y k
  have hid : N.idMatrix.map (diagonalEntry k) = 1 := by
    rw [TypeD.idMatrix, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_one]
    congr 1
    funext x
    exact (coe_ι_apply _ k k).trans (if_pos ⟨rfl, (hi x).symm⟩)
  rw [hc, Matrix.map_add _ (map_add _), Matrix.map_add _ (map_add _), Matrix.map_mul,
    Matrix.map_mul, hδ, hid, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero]

/-- If all generators lie in one idempotent, the coefficients of the Reeb element from it to itself
form conjugate matrices. -/
theorem exists_conj_of_idem_eq (hN : IsStrictlyUpper N) (hN' : IsStrictlyUpper N')
    (h : N.IsHomotopyEquivalent N') {k : Fin 4} (hi : ∀ x, N.idem x = sideIdem k)
    (hi' : ∀ x, N'.idem x = sideIdem k) :
    ∃ (F : Matrix G G' (ZMod 2)) (F' : Matrix G' G (ZMod 2)), F * F' = 1 ∧ F' * F = 1 ∧
      (N.δ.map fun a => a.1 k (k + 2)) * F = F * N'.δ.map fun a => a.1 k (k + 2) := by
  obtain ⟨f, g, p, q, hf, hg, -, -, hd, -, hfg, hgf⟩ := h
  refine ⟨f.map (diagonalEntry k), g.map (diagonalEntry k), ?_, ?_, Matrix.ext fun x z => ?_⟩
  · rw [← Matrix.map_mul, map_diagonalEntry_eq_one hN hi hfg]
  · rw [← Matrix.map_mul, map_diagonalEntry_eq_one hN' hi' hgf]
  have hne : ∀ m, m ≠ k → m ≠ k + 2 → ¬ sideIdem k = sideIdem m := by
    clear hi hi'
    revert k
    decide
  have h1 := congrArg (fun a : torusSubalgebra => a.1 k (k + 2)) (congrFun (congrFun hd x) z)
  simp only [Matrix.add_apply, AddMemClass.coe_add, coe_mul_matrix_apply] at h1
  have e1 : ∀ y, ∑ m, (N.δ x y).1 k m * (f y z).1 m (k + 2) =
      (N.δ x y).1 k (k + 2) * diagonalEntry k (f y z) := fun y => by
    have hf2 : (f y z).1 (k + 2) (k + 2) = (f y z).1 k k := by
      obtain ⟨-, h02, h13⟩ := (f y z).2
      match k with
      | 0 => exact h02.symm
      | 1 => exact h13.symm
      | 2 => exact h02
      | 3 => exact h13
    refine (Finset.sum_eq_single (k + 2) (fun m _ hm => ?_) (by simp)).trans (congrArg _ hf2)
    by_cases hmk : m = k
    · rw [hmk, hN, zero_mul]
    · rw [coe_apply_eq_zero_of_isCompatible isCompatible_δ fun h' => hne m hmk hm
        ((hi y).symm.trans h'.2), zero_mul]
  have e2 : ∀ y, ∑ m, (f x y).1 k m * (N'.δ y z).1 m (k + 2) =
      diagonalEntry k (f x y) * (N'.δ y z).1 k (k + 2) := fun y => by
    refine Finset.sum_eq_single k (fun m _ hm => ?_) (by simp)
    by_cases hmk : m = k + 2
    · rw [hmk, hN', mul_zero]
    · rw [coe_apply_eq_zero_of_isCompatible isCompatible_δ fun h' => hne m hm hmk
        ((hi' y).symm.trans h'.1), mul_zero]
  simp only [e1, e2] at h1
  exact CharTwo.add_eq_zero.1 h1

end StatementNotions.TypeDGenerators
