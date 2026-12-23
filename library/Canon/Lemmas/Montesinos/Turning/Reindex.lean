/-
Cyclic and dihedral renumbering of chains of reflections.
-/
import Canon.Lemmas.Montesinos.Turning.Euler

/-!
# Renumbering a chain of reflections

The value of a step changes sign when its two reflections change places.  So in a chain of
`k + 1` reflections whose last one acts as the first the band adds nothing, the total turning is
a sum over the cycle `ℤ/k`, and it is multiplied by the sign of a conjugating transformation
under a rotation of the cycle and by the opposite sign under a reflection of the cycle.

## Main results

* `FibredBoundary.stepValue_reverse`
* `FibredBoundary.IsReflectionChain.turningSum_eq_sum`
* `FibredBoundary.IsReflectionChain.turningSum_eq_of_rotate`
* `FibredBoundary.IsReflectionChain.turningSum_eq_of_reflect`
-/

noncomputable section

open Montesinos.Turning

namespace FibredBoundary

variable {L L' L₂ L₂' : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {a a' b b' : Line × Line}

/-- A fixed point of a reflection is one of its pair. -/
theorem IsReflection.eq_or_eq (hL : IsReflection L a) (ha : a.1 ≠ a.2) {x : Line}
    (hx : L • x = x) : x = a.1 ∨ x = a.2 := by
  obtain ⟨u, v, -, h⟩ := exists_fixed_line_pair L hL.reversing
  rcases (h _).1 hx with rfl | rfl <;> rcases (h _).1 hL.fst with e₁ | e₁ <;>
    rcases (h _).1 hL.snd with e₂ | e₂ <;> simp_all

/-- The pair of a reflection is unique up to the order. -/
theorem IsReflection.eq_or_eq_swap (hL : IsReflection L a) (ha : a.1 ≠ a.2)
    (hL' : IsReflection L₂ a') (ha' : a'.1 ≠ a'.2) (h : ∀ x : Line, L • x = L₂ • x) :
    a' = a ∨ a' = a.swap := by
  rcases hL.eq_or_eq ha (by rw [h, hL'.fst]) with e₁ | e₁ <;>
    rcases hL.eq_or_eq ha (by rw [h, hL'.snd]) with e₂ | e₂
  exacts [absurd (e₁.trans e₂.symm) ha', Or.inl (Prod.ext e₁ e₂), Or.inr (Prod.ext e₁ e₂),
    absurd (e₁.trans e₂.symm) ha']

/-- The value of a step only sees the actions on the line. -/
theorem stepValue_congr (h : ∀ x : Line, L • x = L₂ • x) (h' : ∀ x : Line, L' • x = L₂' • x)
    (q : ℕ) (p : Line) (a b : Line × Line) :
    stepValue L L' q p a b = stepValue L₂ L₂' q p a b := by
  have e : rotate L L' = rotate L₂ L₂' := funext fun x => by rw [rotate, rotate, h', h]
  simp only [stepValue, orbitOrientation, e]

/-- The value of a step only sees the unordered pairs. -/
theorem stepValue_congr_pair (ha : a' = a ∨ a' = a.swap) (hb : b' = b ∨ b' = b.swap) (q : ℕ)
    (p : Line) : stepValue L L' q p a' b' = stepValue L L' q p a b := by
  rcases ha with h | h <;> rcases hb with h' | h' <;> rw [h, h']
  exacts [(stepValue_swap L L' q p a b).2, (stepValue_swap L L' q p a b).1,
    (stepValue_swap L L' q p a b.swap).1.trans (stepValue_swap L L' q p a b).2]

/-- A step from a pair to itself has value zero. -/
theorem stepValue_self (q : ℕ) (p : Line) (hb : b = a ∨ b = a.swap) :
    stepValue L L' q p a b = 0 := by
  rw [stepValue_congr_pair (Or.inl rfl) hb]
  simp [stepValue, orbitOrientation, pairOrientation_self]

/-- **A step backwards** has the opposite value. -/
theorem stepValue_reverse (hL : IsReflection L a) (hL' : IsReflection L' b) (ha : a.1 ≠ a.2)
    (hb : b.1 ≠ b.2) {q : ℕ} (hq : 1 ≤ q) (hR : ∀ x, (rotate L L')^[q] x = x) (p : Line) :
    stepValue L' L q p b a = -stepValue L L' q p a b := by
  let A : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ := fun j => if j % 2 = 0 then L else L'
  let P : ℕ → Line × Line := fun j => if j % 2 = 0 then a else b
  have h : IsReflectionChain 2 A P fun _ => q := by
    refine ⟨fun j => ?_, fun j => ?_, fun _ => hq, fun j x => ?_,
      fun j => ⟨by simp [A], by simp [P], rfl⟩⟩
    · simp only [A, P]
      split_ifs
      exacts [hL, hL']
    · simp only [P]
      split_ifs
      exacts [ha, hb]
    · rcases Nat.mod_two_eq_zero_or_one j with e | e <;>
        simp only [A, Nat.add_mod j 1, e, Nat.reduceMod, Nat.reduceAdd, one_ne_zero, if_true,
          if_false]
      exacts [hR x, rotate_iterate_swap hL.involutive hR x]
  obtain ⟨M, c, -, -, hper, -, hsum⟩ := h.exists_chord_chain two_pos
  have e := hsum p
  simp only [turningSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, A, P,
    Nat.reduceMod, Nat.reduceAdd, one_ne_zero, if_true, if_false] at e
  have h2 : c 2 = c 0 := hper 0
  rw [h2, turn_swap (c 0) (c 1)] at e
  linarith

namespace IsReflectionChain

variable {k : ℕ} [NeZero k] {L L' : ℕ → (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {P P' : ℕ → Line × Line}
  {q q' : ℕ → ℕ}

/-- The step of the chain at a place of the cycle. -/
theorem cyclic_step (h : IsReflectionChain (k + 1) L P q)
    (hband : ∀ x : Line, L k • x = L 0 • x) (i : ZMod k) :
    (∀ x, (rotate (L i.val) (L (i + 1).val))^[q i.val] x = x) ∧
      ∀ p, stepValue (L i.val) (L (i.val + 1)) (q i.val) p (P i.val) (P (i.val + 1)) =
        stepValue (L i.val) (L (i + 1).val) (q i.val) p (P i.val) (P (i + 1).val) := by
  have hv : (i + 1).val = (i.val + 1) % k := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  rcases (Nat.succ_le_of_lt i.val_lt).lt_or_eq with hlt | heq
  · rw [hv, Nat.mod_eq_of_lt hlt]
    exact ⟨h.rotate_iterate _, fun _ => rfl⟩
  · change i.val + 1 = k at heq
    rw [hv, heq, Nat.mod_self]
    have hr := h.rotate_iterate i.val
    rw [heq] at hr
    refine ⟨fun x => ?_, fun p => ?_⟩
    · have e : rotate (L i.val) (L 0) = rotate (L i.val) (L k) :=
        funext fun z => by rw [rotate, rotate, hband]
      rw [e, hr]
    · exact (stepValue_congr (fun _ => rfl) hband _ _ _ _).trans (stepValue_congr_pair (Or.inl rfl)
        ((h.reflection 0).eq_or_eq_swap (h.ne 0) (h.reflection k) (h.ne k) fun x => (hband x).symm)
        _ _)

/-- **The band adds nothing**: the total turning is a sum over the cycle. -/
theorem turningSum_eq_sum (h : IsReflectionChain (k + 1) L P q)
    (hband : ∀ x : Line, L k • x = L 0 • x) (p : Line) :
    turningSum (k + 1) L P q p =
      ∑ i : ZMod k, stepValue (L i.val) (L (i + 1).val) (q i.val) p (P i.val) (P (i + 1).val) := by
  have hk : stepValue (L k) (L (k + 1)) (q k) p (P k) (P (k + 1)) = 0 := by
    have h0 := h.periodic 0
    rw [Nat.zero_add] at h0
    rw [h0.1, h0.2.1]
    exact stepValue_self _ _ ((h.reflection k).eq_or_eq_swap (h.ne k) (h.reflection 0) (h.ne 0)
      hband)
  rw [turningSum, Finset.sum_range_succ, hk, add_zero]
  refine (Finset.sum_nbij' (fun i : ZMod k => i.val) (fun j => (j : ZMod k))
    (fun i _ => Finset.mem_range.2 i.val_lt) (fun _ _ => Finset.mem_univ _)
    (fun i _ => ZMod.natCast_zmod_val i) (fun j hj => ZMod.val_natCast_of_lt (Finset.mem_range.1 hj))
    fun i _ => ?_).symm
  exact ((h.cyclic_step hband i).2 p).symm

omit [NeZero k] in
/-- The steps of a conjugate. -/
theorem stepValue_conjugate (h : IsReflectionChain (k + 1) L P q)
    (h' : IsReflectionChain (k + 1) L' P' q') {G : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} {i j u v : ℕ}
    (hi : ∀ x : Line, L' i • x = G • L u • G⁻¹ • x)
    (hj : ∀ x : Line, L' j • x = G • L v • G⁻¹ • x) (α : ℕ) (p : Line) :
    stepValue (L' i) (L' j) α p (P' i) (P' j) =
      sgn (areaFactor G) * stepValue (L u) (L v) α (G⁻¹ • p) (P u) (P v) := by
  have hP : ∀ {i u}, (∀ x : Line, L' i • x = G • L u • G⁻¹ • x) →
      P' i = mapPair G (P u) ∨ P' i = (mapPair G (P u)).swap := fun {i u} he =>
    ((h.conj G).reflection u).eq_or_eq_swap ((h.conj G).ne u) (h'.reflection i) (h'.ne i)
      fun x => by simp only [mul_smul, he]
  rw [stepValue_congr_pair (hP hi) (hP hj),
    stepValue_congr (L₂ := G * L u * G⁻¹) (L₂' := G * L v * G⁻¹) (fun x => by rw [hi, mul_smul,
      mul_smul]) (fun x => by rw [hj, mul_smul, mul_smul]), ← stepValue_conj, smul_inv_smul]

/-- **A rotation of the cycle**, conjugated by `G`. -/
theorem turningSum_eq_of_rotate (h : IsReflectionChain (k + 1) L P q)
    (h' : IsReflectionChain (k + 1) L' P' q') (hband : ∀ x : Line, L k • x = L 0 • x)
    (hband' : ∀ x : Line, L' k • x = L' 0 • x) {G : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (s : ZMod k)
    (hL : ∀ (i : ZMod k) (x : Line), L' i.val • x = G • L (s + i).val • G⁻¹ • x)
    (hq : ∀ i : ZMod k, q' i.val = q (s + i).val) (p p' : Line) :
    turningSum (k + 1) L' P' q' p = sgn (areaFactor G) * turningSum (k + 1) L P q p' := by
  rw [h.turningSum_eq p' (G⁻¹ • p), h.turningSum_eq_sum hband, h'.turningSum_eq_sum hband',
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp (Equiv.addLeft s) fun i => sgn (areaFactor G) *
      stepValue (L i.val) (L (i + 1).val) (q i.val) (G⁻¹ • p) (P i.val) (P (i + 1).val))
  rw [stepValue_conjugate h h' (hL i) (hL (i + 1)), hq, Equiv.coe_addLeft, add_assoc]

/-- **A reflection of the cycle**, conjugated by `G`. -/
theorem turningSum_eq_of_reflect (h : IsReflectionChain (k + 1) L P q)
    (h' : IsReflectionChain (k + 1) L' P' q') (hband : ∀ x : Line, L k • x = L 0 • x)
    (hband' : ∀ x : Line, L' k • x = L' 0 • x) {G : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ} (s : ZMod k)
    (hL : ∀ (i : ZMod k) (x : Line), L' i.val • x = G • L (s - i).val • G⁻¹ • x)
    (hq : ∀ i : ZMod k, q' i.val = q (s - i - 1).val) (p p' : Line) :
    turningSum (k + 1) L' P' q' p = -(sgn (areaFactor G) * turningSum (k + 1) L P q p') := by
  rw [h.turningSum_eq p' (G⁻¹ • p), h.turningSum_eq_sum hband, h'.turningSum_eq_sum hband',
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp (Equiv.subLeft (s - 1)) fun i => -(sgn (areaFactor G) *
      stepValue (L i.val) (L (i + 1).val) (q i.val) (G⁻¹ • p) (P i.val) (P (i + 1).val)))
  rw [stepValue_conjugate h h' (hL i) (hL (i + 1)), hq, Equiv.subLeft_apply,
    show s - 1 - i = s - i - 1 by abel, show s - (i + 1) = s - i - 1 by abel,
    sub_add_cancel, ← mul_neg]
  congr 1
  have hR := (h.cyclic_step hband (s - i - 1)).1
  rw [sub_add_cancel] at hR
  exact stepValue_reverse (h.reflection _) (h.reflection _) (h.ne _) (h.ne _) (h.one_le _) hR _

end IsReflectionChain

end FibredBoundary

end
