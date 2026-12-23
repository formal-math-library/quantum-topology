import Canon.Lemmas.LinkPoly.PlatVertexModel
import Canon.Lemmas.Links3.TemperleyLieb.BracketRepresentation
import Canon.Lemmas.Links3.TemperleyLieb.PlatCaps

/-!
# The vertex model of a plat closure on tensor powers

`TemperleyLieb.VertexModel` writes the Kauffman bracket of a plat closure with functions of spin
states `ℕ → Bool`: a vector of cups, the operators of the letters of a braid word, and a pairing
with caps. Its spin up is the letter `0` and its spin down the letter `1` of the basis of the
natural module of quantum `sl₂`. On the words in these letters the cups and the caps are the
official matrices of the diagrams of cups and caps, and the operator of a braid word is the official
bracket representation.

## Main definitions

* `Published3.Links.PlatVertexModel.ofWord`: the spin state of a word.
* `Published3.Links.PlatVertexModel.toWord`: the word of the first spins of a state.

## Main results

* `Published3.Links.PlatVertexModel.capPairing_eq_tensorMatrix`
* `Published3.Links.PlatVertexModel.cupVector_eq_tensorMatrix`
* `Published3.Links.PlatVertexModel.platOperator_eq_bracketRep`
-/

noncomputable section

open TemperleyLieb.VertexModel

namespace Published3.Links.PlatVertexModel

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The spin state of a word of `n` letters, followed by the spins of `b`. The letter `0` is the
spin up. -/
def ofWord (b : ℕ → Bool) (t : Fin n → Fin 2) (x : ℕ) : Bool :=
  if h : x < n then decide (t ⟨x, h⟩ = 0) else b x

/-- A spin at a place of the word. -/
theorem ofWord_of_lt (b : ℕ → Bool) (t : Fin n → Fin 2) {x : ℕ} (h : x < n) :
    ofWord b t x = decide (t ⟨x, h⟩ = 0) :=
  dif_pos h

/-- A spin behind the word. -/
theorem ofWord_of_le (b : ℕ → Bool) (t : Fin n → Fin 2) {x : ℕ} (h : n ≤ x) : ofWord b t x = b x :=
  dif_neg h.not_gt

/-- The word of the first spins of a state. -/
def toWord (n : ℕ) (s : ℕ → Bool) (k : Fin n) : Fin 2 :=
  if s k then 0 else 1

/-- A state is the state of its word. -/
theorem ofWord_toWord {b s : ℕ → Bool} (h : ∀ x, n ≤ x → s x = b x) :
    ofWord b (toWord n s) = s := by
  funext x
  by_cases hx : x < n
  · rw [ofWord_of_lt b _ hx, toWord]
    cases h' : s x <;> simp
  · rw [ofWord_of_le b _ (not_lt.1 hx), h x (not_lt.1 hx)]

/-- The first spin of a pair. -/
theorem override_left (ε : Fin n → Bool) (s : ℕ → Bool) (j : Fin n) :
    override n ε s (2 * j) = ε j := by
  simp [override]

/-- The second spin of a pair. -/
theorem override_right (ε : Fin n → Bool) (s : ℕ → Bool) (j : Fin n) :
    override n ε s (2 * j + 1) = !ε j := by
  simp [override, Nat.add_mod, show (2 * (j : ℕ) + 1) / 2 = j by omega]

/-- **The pairing with the caps.** It is the official matrix of the diagram of `n` caps, applied to
the values of the function at the words of `2 * n` letters. -/
theorem capPairing_eq_tensorMatrix (q : Rˣ) (f : (ℕ → Bool) → R) :
    capPairing (q : R) n f = (TemperleyLieb.tensorMatrix (TemperleyLieb.quantumForm q)
      (TemperleyLieb.platCaps n)).mulVec (fun t => f (ofWord (fun _ => false) t)) Fin.elim0 := by
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  simp only [Matrix.mulVec, dotProduct, TemperleyLieb.tensorMatrix_platCaps]
  refine Fintype.sum_of_injective (fun ε => toWord (2 * n) (override n ε (comb n))) ?_ _ _ ?_ ?_
  · intro ε ε' h
    funext j
    have h' := congrFun h ⟨2 * j, by omega⟩
    simp only [toWord, override_left] at h'
    cases h3 : ε j <;> cases h4 : ε' j <;> simp [h3, h4] at h' ⊢
  · intro t ht
    by_cases h : ∃ j : Fin n, t ⟨2 * j, by omega⟩ = t ⟨2 * j + 1, by omega⟩
    · obtain ⟨j, hj⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
      rw [← hj]
      rcases h2 (t ⟨2 * j, by omega⟩) with h | h <;> simp [h, TemperleyLieb.quantumForm]
    · push Not at h
      refine absurd ⟨fun j => decide (t ⟨2 * j, by omega⟩ = 0), funext fun k => ?_⟩ ht
      obtain ⟨j, hj | hj⟩ : ∃ j : Fin n, (k : ℕ) = 2 * j ∨ (k : ℕ) = 2 * j + 1 :=
        ⟨⟨k / 2, by omega⟩, by dsimp only; omega⟩
      · rw [show k = ⟨2 * j, by omega⟩ from Fin.ext hj]
        simp only [toWord, override_left]
        rcases h2 (t ⟨2 * j, by omega⟩) with h | h <;> simp [h]
      · rw [show k = ⟨2 * j + 1, by omega⟩ from Fin.ext hj]
        simp only [toWord, override_right]
        have h3 := h j
        rcases h2 (t ⟨2 * j, by omega⟩) with h | h <;>
          rcases h2 (t ⟨2 * j + 1, by omega⟩) with h' | h' <;> simp_all
  · intro ε
    rw [ofWord_toWord]
    · congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [toWord, override_left, override_right]
      cases ε j <;> simp [TemperleyLieb.quantumForm]
    · intro x hx
      simp [override, comb, show ¬ x / 2 < n by omega, hx]

/-- **The vector of the cups.** It is the official matrix of the diagram of `n` cups at the states
of words, and zero elsewhere. -/
theorem cupVector_eq_tensorMatrix (q : Rˣ) :
    (∀ t : Fin (2 * n) → Fin 2, cupVector ((q⁻¹ : Rˣ) : R) n (ofWord (fun _ => false) t) =
      TemperleyLieb.tensorMatrix (TemperleyLieb.quantumForm q) (TemperleyLieb.platCaps n).flip t
        Fin.elim0) ∧
    ∀ s, (∀ t : Fin (2 * n) → Fin 2, ofWord (fun _ => false) t ≠ s) →
      cupVector ((q⁻¹ : Rˣ) : R) n s = 0 := by
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  constructor
  · intro t
    rw [cupVector, if_pos fun x hx => ofWord_of_le _ t hx,
      TemperleyLieb.tensorMatrix_flip_platCaps, Finset.prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ofWord_of_lt _ t (by omega), ofWord_of_lt _ t (by omega)]
    rcases h2 (t ⟨2 * j, by omega⟩) with h | h <;>
      rcases h2 (t ⟨2 * j + 1, by omega⟩) with h' | h' <;>
      simp [h, h', TemperleyLieb.quantumForm]
  · intro s hs
    exact if_neg fun h => hs _ (ofWord_toWord h)

/-- Exchanging two neighbouring spins exchanges the letters. -/
theorem flip_ofWord (b : ℕ → Bool) (t : Fin n → Fin 2) (i : Fin (n - 1)) :
    flip (ofWord b t) i = ofWord b (t ∘ Equiv.swap (Export.leftPos i) (Export.rightPos i)) := by
  have e (k : Fin n) : ofWord b t k = decide (t k = 0) := ofWord_of_lt b t k.isLt
  have e' (k : Fin n) : ofWord b (t ∘ Equiv.swap (Export.leftPos i) (Export.rightPos i)) k =
      decide (t (Equiv.swap (Export.leftPos i) (Export.rightPos i) k) = 0) :=
    ofWord_of_lt b _ k.isLt
  have hl := e' (Export.leftPos i)
  have hr := e' (Export.rightPos i)
  rw [Equiv.swap_apply_left, ← e] at hl
  rw [Equiv.swap_apply_right, ← e] at hr
  funext x
  by_cases hi : x = i
  · subst hi
    exact (flip_left _ _).trans hl.symm
  by_cases hi' : x = i + 1
  · subst hi'
    exact (flip_right _ _).trans hr.symm
  rw [flip_of_ne _ hi hi']
  by_cases hx : x < n
  · rw [ofWord_of_lt _ _ hx, ofWord_of_lt _ _ hx, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hi (congrArg Fin.val h)
    · exact fun h => hi' (congrArg Fin.val h)
  · rw [ofWord_of_le _ _ (not_lt.1 hx), ofWord_of_le _ _ (not_lt.1 hx)]

/-- The operator of a pair on the states of words. -/
theorem T_ofWord (ζ : Rˣ) (b : ℕ → Bool) (i : Fin (n - 1)) (f : (ℕ → Bool) → R)
    (t : Fin n → Fin 2) : T (-(ζ : R)) (-((ζ⁻¹ : Rˣ) : R)) i f (ofWord b t) =
      Export.cupCapOp ζ (Export.leftPos i) (Export.rightPos i) (fun t' => f (ofWord b t')) t := by
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have hl : ofWord b t i = decide (t (Export.leftPos i) = 0) := ofWord_of_lt b t _
  have hr : ofWord b t (i + 1) = decide (t (Export.rightPos i) = 0) := ofWord_of_lt b t _
  rw [T_apply, flip_ofWord, hl, hr, TemperleyLieb.cupCapOp_apply_eq]
  · rcases h2 (t (Export.leftPos i)) with h | h <;>
      rcases h2 (t (Export.rightPos i)) with h' | h' <;> simp [h, h']
  · simp [Export.leftPos, Export.rightPos]

/-- **The operator of a braid word.** On the states of the words of `n` letters, with any spins
behind them, it is the official bracket representation of the braid. -/
theorem platOperator_eq_bracketRep (A : Rˣ) (w : List (Fin (n - 1) × Bool)) (b : ℕ → Bool)
    (f : (ℕ → Bool) → R) (t : Fin n → Fin 2) :
    platOperator A w f (ofWord b t) =
      TemperleyLieb.bracketRep A n (FreeGroup.lift BraidGroup.sigma (FreeGroup.mk w))
        (fun t' => f (ofWord b t')) t := by
  induction w generalizing f t with
  | nil => simp [platOperator]
  | cons x w ih =>
    have hw : platOperator A (x :: w) f = (if x.2 then
        (A : R) • 1 + ((A⁻¹ : Rˣ) : R) • T (-(A : R) ^ 2) (-((A⁻¹ : Rˣ) : R) ^ 2) x.1
        else (A : R) • T (-(A : R) ^ 2) (-((A⁻¹ : Rˣ) : R) ^ 2) x.1 + ((A⁻¹ : Rˣ) : R) • 1)
        (platOperator A w f) := rfl
    have hT := T_ofWord (A ^ 2) b x.1 (platOperator A w f) t
    rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hT
    simp only [ih] at hT
    rw [hw, FreeGroup.lift_mk, List.map_cons, List.prod_cons, ← FreeGroup.lift_mk, map_mul,
      Module.End.mul_apply]
    obtain ⟨i, ε⟩ := x
    cases ε
    · simp [TemperleyLieb.bracketRep_sigma_inv, hT, ih, add_comm]
    · simp [TemperleyLieb.bracketRep_sigma, hT, ih]

end Published3.Links.PlatVertexModel
