import Canon.Other.Proofs.DiagramAlgebra.PlanarMatching
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Planar matchings are counted by the Catalan numbers

Read in the circular order of the boundary, a planar matching pairs the points of an interval
without crossings. The partner of the first point cuts such a pairing into one of the points
inside the arc and one of the points after it, which gives the recursion of the Catalan numbers.
-/

namespace Canon.PlanarMatching

open Function Sum

/-- A crossingless pairing of the natural numbers from `a` up to, and excluding, `b`, continued
by the identity. -/
structure IntervalPairing (a b : ℕ) where
  /-- The partner of a point. -/
  toFun : ℕ → ℕ
  apply_outside : ∀ x, x < a ∨ b ≤ x → toFun x = x
  apply_mem : ∀ x, a ≤ x → x < b → a ≤ toFun x ∧ toFun x < b ∧ toFun x ≠ x
  apply_apply : ∀ x, toFun (toFun x) = x
  noncrossing : ∀ x y, ¬(x < y ∧ y < toFun x ∧ toFun x < toFun y)

namespace IntervalPairing

variable {a b c : ℕ}

/-- Interval pairings with the same pairing function are equal. -/
theorem ext' {p q : IntervalPairing a b} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  cases p
  cases q
  simpa using funext h

/-- An arc from `a` to `c` with a pairing inside and one after it. -/
def glue (hac : a < c) (hcb : c < b) (p : IntervalPairing (a + 1) c)
    (q : IntervalPairing (c + 1) b) : IntervalPairing a b where
  toFun x := if x = a then c else if x = c then a else if x < c then p.toFun x else q.toFun x
  apply_outside x hx := by
    have := p.apply_outside x; have := q.apply_outside x
    split_ifs <;> omega
  apply_mem x h₁ h₂ := by
    have := p.apply_mem x; have := q.apply_mem x
    split_ifs <;> omega
  apply_apply x := by
    have := p.apply_outside x; have := q.apply_outside x
    have := p.apply_mem x; have := q.apply_mem x
    have := p.apply_apply x; have := q.apply_apply x
    split_ifs <;> omega
  noncrossing x y := by
    have := p.noncrossing x y; have := q.noncrossing x y
    have := p.apply_outside x; have := q.apply_outside x
    have := p.apply_mem x; have := q.apply_mem x
    have := p.apply_outside y; have := q.apply_outside y
    have := p.apply_mem y; have := q.apply_mem y
    split_ifs <;> omega

/-- The pairing of the points of a smaller interval that a pairing maps into itself. -/
def restrict (p : IntervalPairing a b) (l u : ℕ) (hl : a ≤ l) (hu : u ≤ b)
    (h : ∀ x, l ≤ x → x < u → l ≤ p.toFun x ∧ p.toFun x < u) : IntervalPairing l u where
  toFun x := if l ≤ x ∧ x < u then p.toFun x else x
  apply_outside x hx := if_neg (by omega)
  apply_mem x h₁ h₂ := by
    have := h x h₁ h₂
    have := p.apply_mem x (by omega) (by omega)
    rw [if_pos ⟨h₁, h₂⟩]
    omega
  apply_apply x := by
    have := h x; have := p.apply_apply x
    split_ifs <;> omega
  noncrossing x y := by
    have := p.noncrossing x y
    split_ifs <;> omega

/-- A pairing of an interval of length `N + 2` is an arc at the first point with a pairing
inside it and one after it. -/
theorem bijective_glue (a N : ℕ) : Bijective
    fun z : Σ j : Fin (N + 1), IntervalPairing (a + 1) (a + 1 + j) ×
        IntervalPairing (a + 1 + j + 1) (a + (N + 2)) =>
      glue (a := a) (c := a + 1 + z.1) (b := a + (N + 2)) (by omega) (by omega) z.2.1 z.2.2 := by
  constructor
  · rintro ⟨i, p, q⟩ ⟨j, p', q'⟩ h
    have h' := fun x => congrArg (fun r => IntervalPairing.toFun r x) h
    simp only [glue] at h'
    obtain rfl : i = j := Fin.ext (by have := h' a; simp at this; omega)
    obtain rfl : p = p' := ext' fun x => by
      have hx := h' x
      have := p.apply_outside x; have := p'.apply_outside x
      split_ifs at hx <;> omega
    obtain rfl : q = q' := ext' fun x => by
      have hx := h' x
      have := q.apply_outside x; have := q'.apply_outside x
      split_ifs at hx <;> omega
    rfl
  · intro r
    have ha := r.apply_mem a le_rfl (by omega)
    have hca : r.toFun (r.toFun a) = a := r.apply_apply a
    have hin : ∀ x, a + 1 ≤ x → x < r.toFun a → a + 1 ≤ r.toFun x ∧ r.toFun x < r.toFun a := by
      intro x h₁ h₂
      have := r.noncrossing a x
      have := r.apply_mem x (by omega) (by omega)
      have := r.apply_apply x
      have : r.toFun x ≠ a := fun h => by rw [h] at this; omega
      have : r.toFun x ≠ r.toFun a := fun h => by
        have := r.apply_apply x
        rw [h] at this
        omega
      omega
    have hout : ∀ x, r.toFun a + 1 ≤ x → x < a + (N + 2) →
        r.toFun a + 1 ≤ r.toFun x ∧ r.toFun x < a + (N + 2) := by
      intro x h₁ h₂
      have := r.apply_mem x (by omega) h₂
      have h := r.apply_apply x
      have : r.toFun x ≠ a := fun e => by rw [e] at h; omega
      have : r.toFun x ≠ r.toFun a := fun e => by rw [e] at h; omega
      by_contra
      have := hin (r.toFun x) (by omega) (by omega)
      rw [h] at this
      omega
    refine ⟨⟨⟨r.toFun a - (a + 1), by omega⟩,
      r.restrict _ _ (by omega) (by simp; omega) (fun x h₁ h₂ => ?_),
      r.restrict _ _ (by omega) le_rfl (fun x h₁ h₂ => ?_)⟩, ext' fun x => ?_⟩
    · simp only at h₂ ⊢
      have := hin x h₁ (by omega)
      omega
    · simp only at h₁ ⊢
      have := hout x (by omega) h₂
      omega
    · simp only [glue, restrict]
      have := r.apply_outside x
      by_cases hxa : x = a
      · subst hxa
        rw [if_pos rfl]
        omega
      by_cases hxc : x = r.toFun a
      · subst hxc
        rw [if_neg hxa, if_pos (by omega), hca]
      rw [if_neg hxa, if_neg (by omega)]
      split_ifs <;> omega

/-- Pairings of `N` points: there are Catalan many, and none if `N` is odd. -/
theorem card_eq_catalan (N a : ℕ) : Finite (IntervalPairing a (a + N)) ∧
    Nat.card (IntervalPairing a (a + N)) = if Even N then catalan (N / 2) else 0 := by
  induction N using Nat.strong_induction_on generalizing a with
  | _ N ih =>
    match N with
    | 0 =>
      have : Subsingleton (IntervalPairing a (a + 0)) :=
        ⟨fun p q => ext' fun x => by
          rw [p.apply_outside x (by omega), q.apply_outside x (by omega)]⟩
      have : Nonempty (IntervalPairing a (a + 0)) :=
        ⟨⟨id, fun _ _ => rfl, fun x h₁ h₂ => by omega, fun _ => rfl,
          fun x y => by simp only [id]; omega⟩⟩
      exact ⟨inferInstance, by simp⟩
    | 1 =>
      have : IsEmpty (IntervalPairing a (a + 1)) :=
        ⟨fun p => by have := p.apply_mem a le_rfl (by omega); omega⟩
      exact ⟨inferInstance, by simp⟩
    | N + 2 =>
      have h₁ : ∀ j : Fin (N + 1), _ := fun j => ih j (by omega) (a + 1)
      have h₂ : ∀ j : Fin (N + 1), Finite (IntervalPairing (a + 1 + j + 1) (a + (N + 2))) ∧
          Nat.card (IntervalPairing (a + 1 + j + 1) (a + (N + 2))) =
            if Even (N - j) then catalan ((N - j) / 2) else 0 := fun j => by
        have := ih (N - j) (by omega) (a + 1 + j + 1)
        rwa [show a + 1 + (j : ℕ) + 1 + (N - j) = a + (N + 2) by omega] at this
      have := fun j => (h₁ j).1
      have := fun j => (h₂ j).1
      let e := Equiv.ofBijective _ (bijective_glue a N)
      refine ⟨.of_equiv _ e, ?_⟩
      rw [← Nat.card_congr e, Nat.card_sigma]
      simp only [Nat.card_prod, fun j => (h₁ j).2, fun j => (h₂ j).2]
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
      · rw [if_pos (by simp [parity_simps]), show (2 * k + 2) / 2 = k + 1 by omega, catalan_succ]
        symm
        refine Fintype.sum_of_injective
          (fun i : Fin k.succ => (⟨2 * i, by omega⟩ : Fin (2 * k + 1)))
          (fun i j h => Fin.ext (by simpa using h)) _ _ (fun j hj => ?_) fun i => ?_
        · rw [if_neg, zero_mul]
          rintro ⟨l, hl⟩
          exact hj ⟨⟨l, by omega⟩, Fin.ext (by simp; omega)⟩
        · rw [if_pos ⟨i, by simp; omega⟩, if_pos ⟨k - i, by simp; omega⟩]
          congr 2 <;> simp
          omega
      · rw [if_neg (by simp [parity_simps])]
        refine Finset.sum_eq_zero fun j _ => ?_
        rcases Nat.even_or_odd (j : ℕ) with hj | hj
        · rw [if_neg (c := Even (2 * k + 1 - (j : ℕ))), mul_zero]
          rintro ⟨l, hl⟩
          obtain ⟨i, hi⟩ := hj
          omega
        · rw [if_neg (Nat.not_even_iff_odd.2 hj), zero_mul]

end IntervalPairing

variable {n m : ℕ}

/-- The number of planar matchings from `n` points to `m` points is a Catalan number, or zero
when `n + m` is odd. -/
theorem card_eq_catalan (n m : ℕ) : Nat.card (PlanarMatching n m) =
    if Even (n + m) then catalan ((n + m) / 2) else 0 := by
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have he : ∀ x, (e x : ℕ) = boundaryPosition x := by
    rintro (i | j) <;> simp [e]
    omega
  have hb : ∀ x : Fin n ⊕ Fin m, boundaryPosition x < n + m := fun x => he x ▸ (e x).isLt
  rw [← (IntervalPairing.card_eq_catalan (n + m) 0).2]
  refine Nat.card_eq_of_bijective (fun D : PlanarMatching n m =>
    ({ toFun := fun x =>
         if h : x < n + m then boundaryPosition (D.partner (e.symm ⟨x, h⟩)) else x
       apply_outside := fun x hx => dif_neg (by omega)
       apply_mem := fun x _ h => by
         rw [dif_pos (by omega)]
         refine ⟨Nat.zero_le _, by simpa using hb _, fun hx => D.partner_ne (e.symm ⟨x, by omega⟩)
           (e.injective (Fin.ext ?_))⟩
         rw [he, hx, Equiv.apply_symm_apply]
       apply_apply := fun x => by
         by_cases h : x < n + m
         · rw [dif_pos h, dif_pos (hb _)]
           simp only [show ∀ y, (⟨boundaryPosition y, hb y⟩ : Fin (n + m)) = e y from
             fun y => Fin.ext (he y).symm, Equiv.symm_apply_apply, partner_partner]
           rw [← he, Equiv.apply_symm_apply]
         · rw [dif_neg h, dif_neg h]
       noncrossing := fun x y hxy => by
         by_cases hy : y < n + m
         · by_cases hx : x < n + m
           · rw [dif_pos hx, dif_pos hy] at hxy
             have := D.noncrossing (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)
             simp only [← he, Equiv.apply_symm_apply] at this hxy
             omega
           · rw [dif_neg hx] at hxy
             omega
         · rw [dif_neg hy] at hxy
           split_ifs at hxy
           · have := hb (D.partner (e.symm ⟨x, ‹_›⟩))
             omega
           · omega } : IntervalPairing 0 (0 + (n + m)))) ⟨?_, ?_⟩
  · intro D D' h
    refine PlanarMatching.ext (funext fun z => boundaryPosition_injective ?_)
    have := congrArg (fun p => IntervalPairing.toFun p (e z)) h
    simpa using this
  · intro p
    have hp : ∀ z : Fin n ⊕ Fin m, p.toFun (e z) < n + m := fun z => by
      have := p.apply_mem (e z) (Nat.zero_le _) (by omega)
      omega
    refine ⟨{ partner := fun z => e.symm ⟨p.toFun (e z), hp z⟩
              partner_involutive := fun z => e.injective (Fin.ext (by simp [p.apply_apply]))
              partner_ne := fun z hz => by
                have := p.apply_mem (e z) (Nat.zero_le _) (by omega)
                exact this.2.2 (by simpa [Fin.ext_iff] using congrArg e hz)
              noncrossing := fun x y => by
                have := p.noncrossing (e x) (e y)
                simp only [← he, Equiv.apply_symm_apply] at this ⊢
                omega }, IntervalPairing.ext' fun x => ?_⟩
    dsimp only
    split_ifs with h
    · simp [← he]
    · exact (p.apply_outside x (by omega)).symm

end Canon.PlanarMatching
