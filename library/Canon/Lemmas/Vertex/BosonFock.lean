import Canon.Lemmas.Vertex.StateField
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic

/-!
# The modes of a free boson

The Fock space of one free boson is the space of polynomials in the oscillators `α₋₁, α₋₂, …`.
For every momentum `p` the modes `αₙ` of the current act on it, and the current is a field that is
local with itself.
-/

open MvPolynomial VertexOperator VertexOperator.Local

noncomputable section

namespace BosonFock

/-- The Fock space: the polynomials in the oscillators, of which `X k` is `α₋ₖ₋₁`. -/
abbrev Fock : Type := MvPolynomial ℕ ℂ

/-- The mode `αₙ` of the current for the momentum `p`: it multiplies by an oscillator for `n < 0`,
by `p` for `n = 0`, and is `n` times a derivative for `n > 0`. -/
def mode (p : ℂ) (n : ℤ) : Module.End ℂ Fock :=
  if n < 0 then LinearMap.mulLeft ℂ (X (-n - 1).toNat)
  else if n = 0 then p • 1 else (n : ℂ) • (pderiv (n - 1).toNat).toLinearMap

variable (p : ℂ)

theorem mode_neg (k : ℕ) (f : Fock) : mode p (-k - 1) f = f * X k := by
  rw [mode, if_pos (by omega), show (-(-(k : ℤ) - 1) - 1).toNat = k by omega, mul_comm]
  rfl

theorem mode_zero (f : Fock) : mode p 0 f = p • f := by
  rw [mode, if_neg (lt_irrefl 0), if_pos rfl]
  rfl

theorem mode_pos (k : ℕ) (f : Fock) : mode p (k + 1) f = ((k : ℂ) + 1) • pderiv k f := by
  rw [mode, if_neg (by omega), if_neg (by omega), show ((k : ℤ) + 1 - 1).toNat = k by omega]
  push_cast
  rfl

/-- An integer is `-k - 1`, `0` or `k + 1` for a natural number `k`. -/
theorem int_cases {P : ℤ → Prop} (hneg : ∀ k : ℕ, P (-k - 1)) (h0 : P 0)
    (hpos : ∀ k : ℕ, P (k + 1)) (n : ℤ) : P n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have := hneg (-n - 1).toNat
    rwa [show -((-n - 1).toNat : ℤ) - 1 = n by omega] at this
  · exact h0
  · have := hpos (n - 1).toNat
    rwa [show ((n - 1).toNat : ℤ) + 1 = n by omega] at this

theorem pderiv_mul_X (i k : ℕ) (f : Fock) :
    pderiv i (f * X k) = pderiv i f * X k + if i = k then f else 0 := by
  classical
  rw [pderiv_mul, pderiv_X, Pi.single_apply]
  split_ifs with h h' h'
  · rw [mul_one]
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · rw [mul_zero]

theorem pderiv_comm (i j : ℕ) (f : Fock) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f k hf =>
    simp only [pderiv_mul_X, map_add, hf]
    split_ifs <;> simp [add_comm, add_left_comm]

/-- The relations of the Heisenberg algebra. -/
theorem mode_commutator (m n : ℤ) (f : Fock) : mode p m (mode p n f) =
    mode p n (mode p m f) + if m + n = 0 then (m : ℂ) • f else 0 := by
  induction m using int_cases with
  | hneg k =>
    induction n using int_cases with
    | hneg l =>
      rw [mode_neg, mode_neg, mode_neg, mode_neg, if_neg (by omega), add_zero, mul_right_comm]
    | h0 =>
      rw [mode_zero, mode_zero, mode_neg, mode_neg, if_neg (by omega), add_zero, smul_mul_assoc]
    | hpos l =>
      rw [mode_pos, mode_pos, mode_neg, mode_neg, pderiv_mul_X, smul_add, smul_mul_assoc, add_assoc,
        left_eq_add]
      by_cases h : l = k
      · subst h
        rw [if_pos rfl, if_pos (by omega), ← add_smul]
        push_cast
        ring_nf
        simp
      · rw [if_neg h, if_neg (by omega), smul_zero, add_zero]
  | h0 =>
    rw [mode_zero, mode_zero, map_smul, Int.cast_zero, zero_smul, ite_self, add_zero]
  | hpos k =>
    induction n using int_cases with
    | hneg l =>
      rw [mode_pos, mode_pos, mode_neg, mode_neg, pderiv_mul_X, smul_add, smul_mul_assoc]
      congr 1
      by_cases h : k = l
      · subst h
        rw [if_pos rfl, if_pos (by omega)]
        push_cast
        rfl
      · rw [if_neg h, if_neg (by omega), smul_zero]
    | h0 =>
      rw [mode_zero, mode_zero, map_smul, if_neg (by omega), add_zero]
    | hpos l =>
      rw [mode_pos, mode_pos, mode_pos, mode_pos, Derivation.map_smul, Derivation.map_smul,
        pderiv_comm, smul_comm, if_neg (by omega), add_zero]

/-- The modes of large index kill a polynomial. -/
theorem bddBelow_mode (f : Fock) :
    BddBelow (Function.support fun k : ℤ => mode p (-k - 1) f) := by
  refine ⟨-(f.vars.sup id : ℕ) - 2, fun k hk => ?_⟩
  by_contra h
  refine hk ?_
  obtain ⟨l, hl⟩ : ∃ l : ℕ, -k - 1 = l + 1 := ⟨(-k - 2).toNat, by omega⟩
  dsimp only
  rw [hl, mode_pos, pderiv_eq_zero_of_notMem_vars, smul_zero]
  intro hmem
  have := Finset.le_sup (f := id) hmem
  simp only [id] at this
  omega

/-- The current `∑ αₙ z⁻ⁿ⁻¹`. -/
def current : VertexOperator ℂ Fock :=
  VertexOperator.of_coeff (fun k => mode p (-k - 1)) (bddBelow_mode p)

theorem ncoeff_current (n : ℤ) : ncoeff (current p) n = mode p n := by
  rw [current, ncoeff_of_coeff]
  congr 1
  ring

theorem isLocal_current : IsLocal (current p) (current p) := by
  have h₀ : ∀ m n : ℤ, commutatorExpansion (current p) (current p) 0 m n =
      if m + n = 0 then (m : ℂ) • 1 else 0 := fun m n => by
    refine LinearMap.ext fun f => ?_
    rw [commutatorExpansion_zero, ncoeff_current, ncoeff_current, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, mode_commutator, add_sub_cancel_left]
    split_ifs <;> rfl
  have h₁ : ∀ m n : ℤ, commutatorExpansion (current p) (current p) 1 m n =
      if m + n + 1 = 0 then 1 else 0 := fun m n => by
    rw [← zero_add (1 : ℤ), ← commutatorExpansion_sub, h₀, h₀]
    by_cases h : m + n + 1 = 0
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      push_cast
      module
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  refine isLocal_of_forall 2 fun m n => ?_
  rw [← one_add_one_eq_two, ← commutatorExpansion_sub, h₁, h₁, sub_eq_zero]
  exact if_congr (by omega) rfl rfl

end BosonFock
