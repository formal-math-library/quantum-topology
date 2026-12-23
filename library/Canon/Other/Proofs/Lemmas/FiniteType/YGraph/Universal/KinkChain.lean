import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.LinkingClass
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitKink

/-!
# Chains of kinks on the last strand

A word with kinks on its last strand is stabilised several times, so it presents the class of the
word and its crossing counts grow by the signs of the kinks. In the cable that doubles the kinked
strand every kink becomes a crossing of two pairs, and the chain of them is that many full twists
of the last pair.

## Main definitions

* `Canon.BraidWord.addKinks`: the word with kinks.
* `Canon.BraidWord.doubledKinks`: the letters of the doubled chain.

## Main results

* `Canon.BraidWord.closureClass_addKinks`, `Canon.BraidWord.crossingCount_addKinks`
* `Canon.BraidWord.apply_min_toPerm_addKinks`: numbers extend along the chain.
* `Canon.BraidWord.blockLetters_addKinks`: the cable of the word with kinks.
* `Canon.BraidWord.closureClass_doubledKinks`: the doubled chain twists the last pair.
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup CableFormula

variable {m : ℕ} {α : Type*}

/-- The word followed by a chain of `N` kinks on its last strand, with letters of the sign `o`. -/
def addKinks (v : BraidWord (m + 1)) (o : Bool) : (N : ℕ) → BraidWord (m + N + 1)
  | 0 => v
  | N + 1 => ((addKinks v o N).map fun l => (widenLetter (Nat.le_succ _) l.1, l.2)) ++
      ([(⟨m + N, by omega⟩, o)] : BraidWord (m + (N + 1) + 1))

/-- The letters of a chain of `N` crossings of consecutive pairs from the place `m` on. -/
def doubledKinks (m : ℕ) (o : Bool) : ℕ → List (ℕ × Bool)
  | 0 => []
  | N + 1 => doubledKinks m o N ++ (gridLetters 2 2).map fun k => (m + 2 * N + k, o)

/-- One strand below the place `m` and two from it on. -/
def pairSizes (m : ℕ) {k : ℕ} (q : Fin k) : ℕ :=
  if (q : ℕ) < m then 1 else 2

theorem ofWord_addKinks_succ (v : BraidWord (m + 1)) (o : Bool) (N : ℕ) :
    ofWord (addKinks v o (N + 1)) = stabilization (m + N).succ_pos (ofWord (addKinks v o N)) o := by
  show ofWord (List.append _ _ : BraidWord (m + N + 1 + 1)) = _
  rw [List.append_eq, ofWord_append, ofWord_map_inclusion (Nat.le_succ _) _ (widenLetter _)
    fun _ => rfl]
  cases o <;> simp [stabilization] <;> rfl

/-- The word with kinks starts with the word. -/
theorem exists_addKinks_eq (v : BraidWord (m + 1)) (o : Bool) :
    ∀ N, ∃ t : BraidWord (m + N + 1), addKinks v o N =
      (v.map fun l => (widenLetter (by omega : m + 1 ≤ m + N + 1) l.1, l.2)) ++ t
  | 0 => ⟨[], (List.map_id' v).symm.trans (List.append_nil _).symm⟩
  | N + 1 => by
    obtain ⟨t, ht⟩ := exists_addKinks_eq v o N
    refine ⟨(t.map fun l => (widenLetter (Nat.le_succ _) l.1, l.2)) ++
      ([(⟨m + N, by omega⟩, o)] : BraidWord (m + (N + 1) + 1)), ?_⟩
    rw [addKinks, ht]
    simp only [List.map_append, List.map_map, List.append_assoc]
    rfl

/-- Numbers constant along the permutation extend constantly along the chain. -/
theorem apply_min_toPerm_addKinks {v : BraidWord (m + 1)}
    (hv : toPerm (ofWord v) (Fin.last m) = Fin.last m) (o : Bool) {f : Fin (m + 1) → α}
    (hf : ∀ p, f (toPerm (ofWord v) p) = f p) :
    ∀ (N : ℕ) (q : Fin (m + N + 1)),
      f ⟨min (toPerm (ofWord (addKinks v o N)) q : ℕ) m, by omega⟩ =
        f ⟨min (q : ℕ) m, by omega⟩
  | 0, q => by
    have h : ∀ q : Fin (m + 1), f ⟨min (q : ℕ) m, by omega⟩ = f q := fun q =>
      congrArg f (Fin.ext (by have := q.isLt; show min (q : ℕ) m = q; omega))
    exact (h _).trans ((hf q).trans (h q).symm)
  | N + 1, q => by
    have ih := apply_min_toPerm_addKinks hv o hf N
    obtain ⟨h₁, h₂, h₃⟩ := toPerm_stabilization_apply (ofWord (addKinks v o N)) o
    have hlast : f ⟨min (m + N + 1) m, by omega⟩ = f ⟨min (m + N) m, by omega⟩ :=
      congrArg f (Fin.ext (by simp only; omega))
    let F : ℕ → α := fun k => f ⟨min k m, by omega⟩
    show F (toPerm (ofWord (addKinks v o (N + 1))) q : ℕ) = F q
    rw [ofWord_addKinks_succ]
    induction q using Fin.lastCases with
    | last =>
      rw [show Fin.last (m + (N + 1)) = Fin.last (m + N + 1) from rfl, h₂]
      exact (ih (Fin.last (m + N))).trans hlast.symm
    | cast p =>
      rcases eq_or_ne p (Fin.last (m + N)) with rfl | hp
      · rw [h₁]; exact hlast
      · rw [h₃ p hp]; exact ih p

/-- The places from `m` on form one invariant set. -/
theorem toPerm_addKinks_lt_iff {v : BraidWord (m + 1)}
    (hv : toPerm (ofWord v) (Fin.last m) = Fin.last m) (o : Bool) (N : ℕ) (q : Fin (m + N + 1)) :
    (toPerm (ofWord (addKinks v o N)) q : ℕ) < m ↔ (q : ℕ) < m := by
  have h := apply_min_toPerm_addKinks hv o (f := fun p : Fin (m + 1) => p = Fin.last m)
    (fun p => propext ⟨fun e => (toPerm (ofWord v)).injective (e.trans hv.symm),
      fun e => e.symm ▸ hv⟩) N q
  simp only [Fin.ext_iff, Fin.val_last, eq_iff_iff] at h
  omega

/-- Labels constant along the permutation are constant on the chain, and restrict to the word. -/
theorem apply_addKinks_of_invariant {v : BraidWord (m + 1)}
    (hv : toPerm (ofWord v) (Fin.last m) = Fin.last m) (o : Bool) :
    ∀ (N : ℕ) {f : Fin (m + N + 1) → α},
      (∀ q, f (toPerm (ofWord (addKinks v o N)) q) = f q) →
      (∀ q : Fin (m + N + 1), m ≤ (q : ℕ) → f q = f ⟨m, by omega⟩) ∧
        ∀ p, f (Fin.castLE (by omega) (toPerm (ofWord v) p)) =
          f (Fin.castLE (by omega : m + 1 ≤ m + N + 1) p)
  | 0, f, hf => ⟨fun q hq => congrArg f (Fin.ext (by have := q.isLt; show (q : ℕ) = m; omega)),
      fun p => hf p⟩
  | N + 1, f, hf => by
    obtain ⟨h₁, h₂, h₃⟩ := toPerm_stabilization_apply (ofWord (addKinks v o N)) o
    rw [ofWord_addKinks_succ] at hf
    have e₁ := hf (Fin.last (m + N)).castSucc
    rw [h₁] at e₁
    obtain ⟨ih₁, ih₂⟩ := apply_addKinks_of_invariant hv o N (f := f ∘ Fin.castSucc) fun p => by
      rcases eq_or_ne p (Fin.last (m + N)) with rfl | hp
      · have e₂ := hf (Fin.last (m + N + 1))
        rw [h₂] at e₂
        exact e₂.trans e₁
      · have e₃ := hf p.castSucc
        rwa [h₃ p hp] at e₃
    refine ⟨fun q hq => ?_, ih₂⟩
    induction q using Fin.lastCases with
    | last => exact e₁.trans (ih₁ (Fin.last (m + N)) (by simp))
    | cast p => exact ih₁ p (by simpa using hq)

/-- The chain of kinks keeps the class, its strands framed as the last one. -/
theorem closureClass_addKinks (v : BraidWord (m + 1)) (o : Bool) (φ : Fin (m + 1) → ℤ) :
    ∀ N, closureClass (ofWord (addKinks v o N))
        (fun q : Fin (m + N + 1) => φ ⟨min q m, by omega⟩) = closureClass (ofWord v) φ
  | 0 => congrArg _ (funext fun q => congrArg φ (Fin.ext (by
      have := q.isLt; show min (q : ℕ) m = q; omega)))
  | N + 1 => by
    rw [ofWord_addKinks_succ, ← closureClass_addKinks v o φ N,
      ← closureClass_stabilization (ofWord (addKinks v o N)) _ o]
    congr 1
    funext q
    induction q using Fin.lastCases with
    | last =>
      rw [show Fin.last (m + (N + 1)) = Fin.last (m + N + 1) from rfl, Fin.snoc_last]
      exact congrArg φ (Fin.ext (by simp only [Fin.val_last]; omega))
    | cast p => rw [Fin.snoc_castSucc]; rfl

/-- Every kink adds its sign to the crossings of the label of the last strand with itself. -/
theorem crossingCount_addKinks {v : BraidWord (m + 1)}
    (hv : toPerm (ofWord v) (Fin.last m) = Fin.last m) (o : Bool) (z : Sym2 α) :
    ∀ (N : ℕ) {f : Fin (m + N + 1) → α},
      (∀ q, f (toPerm (ofWord (addKinks v o N)) q) = f q) →
      crossingCount (ofWord (addKinks v o N)) f z =
        crossingCount (ofWord v) (f ∘ Fin.castLE (by omega : m + 1 ≤ m + N + 1)) z +
          N * ((if o then 1 else -1) * pairIndicator z (f ⟨m, by omega⟩) (f ⟨m, by omega⟩))
  | 0, f, _ => by
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rfl
  | N + 1, f, hf => by
    obtain ⟨hm, -⟩ := apply_addKinks_of_invariant hv o (N + 1) hf
    obtain ⟨h₁, h₂, h₃⟩ := toPerm_stabilization_apply (ofWord (addKinks v o N)) o
    set u := ofWord (addKinks v o N)
    rw [ofWord_addKinks_succ] at hf ⊢
    have hi : ∀ p, (f ∘ Fin.castSucc) (toPerm u p) = (f ∘ Fin.castSucc) p := fun p => by
      rcases eq_or_ne p (Fin.last (m + N)) with rfl | hp
      · have e := hf (Fin.last (m + N + 1))
        rw [h₂] at e
        exact e.trans ((hm _ (by simp; omega)).trans (hm _ (by simp)).symm)
      · have e := hf p.castSucc
        rwa [h₃ p hp] at e
    have ih := crossingCount_addKinks hv o z N hi
    have hfu : f ∘ toPerm (inclusion (m + N + 1).le_succ u) = f := funext fun q => by
      induction q using Fin.lastCases with
      | last => rw [Function.comp_apply, toPerm_inclusion_last]
      | cast p =>
        rw [Function.comp_apply, toPerm_inclusion_castSucc]
        exact hi p
    rw [show stabilization (m + N).succ_pos u o = inclusion (m + N + 1).le_succ u *
        ofWord ([(Fin.last (m + N), o)] : BraidWord (m + N + 1 + 1)) from by
      cases o <;> simp [stabilization] <;> rfl,
      crossingCount_mul, crossingCount_inclusion, ih, hfu,
      crossingCount_ofWord ([(Fin.last (m + N), o)] : BraidWord (m + N + 1 + 1)), add_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    show _ + crossingLabelSum (pairIndicator z) ([(Fin.last (m + N), o)] : BraidWord _) f = _
    simp only [crossingLabelSum, add_zero, smul_eq_mul, Nat.cast_succ, add_mul, one_mul]
    rw [hm _ (show m ≤ (left (Fin.last (m + N) : Fin (m + N + 1 + 1 - 1)) : ℕ) by simp [left]),
      hm _ (show m ≤ (right (Fin.last (m + N) : Fin (m + N + 1 + 1 - 1)) : ℕ) by
        simp [right]; omega)]
    rfl

/-- A cable of a word read on more strands has the same letters. -/
theorem blockLetters_map_widenLetter {n n' : ℕ} (h : n ≤ n') :
    ∀ (w : BraidWord n) (s : Fin n' → ℕ),
      blockLetters (w.map fun l => (widenLetter h l.1, l.2) : BraidWord n') s =
        blockLetters w (s ∘ Fin.castLE h)
  | [], _ => rfl
  | (i, b) :: w, s => by
    have hl : left (widenLetter h i) = Fin.castLE h (left i) := Fin.ext rfl
    have hr : right (widenLetter h i) = Fin.castLE h (right i) := Fin.ext rfl
    have hst : blockStart s (Fin.castLE h (left i)) =
        blockStart (s ∘ Fin.castLE h) (left i) := by
      rw [blockStart, blockStart]
      refine (Finset.sum_bij (fun p _ => Fin.castLE h p) (fun p hp => ?_)
        (fun p _ q _ e => Fin.castLE_injective h e) (fun q hq => ?_) fun p _ => rfl).symm
      · rw [Finset.mem_Iio] at hp ⊢
        exact hp
      · have hq' : (q : ℕ) < (left i : ℕ) := Fin.lt_def.1 (Finset.mem_Iio.1 hq)
        exact ⟨⟨q, hq'.trans (left i).isLt⟩, Finset.mem_Iio.2 (Fin.lt_def.2 hq'), Fin.ext rfl⟩
    show blockGrid s (widenLetter h i, b) ++ blockLetters (w.map _ : BraidWord n') _ = _
    rw [blockLetters_map_widenLetter h w, blockLetters_cons]
    congr 1
    · simp only [blockGrid, hl, hr, hst, Function.comp_apply]
    · congr 1
      funext p
      simp only [Function.comp_apply, hl, hr, (Fin.castLE_injective h).swap_apply]

/-- The cable with two strands for the last position and its kinks. -/
theorem blockLetters_addKinks {v : BraidWord (m + 1)}
    (hv : toPerm (ofWord v) (Fin.last m) = Fin.last m) (o : Bool) :
    ∀ N, blockLetters (addKinks v o N) (pairSizes m) =
      blockLetters v (pairSizes m) ++ doubledKinks m o N
  | 0 => (List.append_nil _).symm
  | N + 1 => by
    set w : BraidWord (m + (N + 1) + 1) :=
      (addKinks v o N).map fun l => (widenLetter (Nat.le_succ _) l.1, l.2)
    have hs : (pairSizes m : Fin (m + (N + 1) + 1) → ℕ) ∘ toPerm (ofWord w) = pairSizes m := by
      funext q
      rw [Function.comp_apply, show ofWord w = inclusion (m + N + 1).le_succ
        (ofWord (addKinks v o N)) from ofWord_map_inclusion _ _ _ fun _ => rfl]
      induction q using Fin.lastCases with
      | last => rw [toPerm_inclusion_last]
      | cast p =>
        rw [toPerm_inclusion_castSucc]
        exact if_congr (toPerm_addKinks_lt_iff hv o N p) rfl rfl
    show blockLetters (w ++ _ : BraidWord (m + (N + 1) + 1)) _ = _
    rw [blockLetters_append, blockLetters_map_widenLetter, hs,
      show (pairSizes m : Fin (m + (N + 1) + 1) → ℕ) ∘ Fin.castLE (Nat.le_succ _) = pairSizes m
        from rfl, blockLetters_addKinks hv o N, List.append_assoc, doubledKinks]
    congr 2
    have hstart : blockStart (pairSizes m : Fin (m + (N + 1) + 1) → ℕ)
        (left (⟨m + N, by omega⟩ : Fin (m + (N + 1) + 1 - 1))) = m + 2 * N := by
      rw [blockStart, show Finset.Iio (left (⟨m + N, by omega⟩ : Fin (m + (N + 1) + 1 - 1))) =
        Finset.univ.map (Fin.castLEEmb (by omega : m + N ≤ m + (N + 1) + 1)) from by
          ext q
          simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and, Fin.lt_def]
          exact ⟨fun h => ⟨⟨q, h⟩, Fin.ext rfl⟩, fun ⟨p, hp⟩ => hp ▸ p.isLt⟩,
        Finset.sum_map, Fin.sum_univ_add]
      simp [pairSizes, mul_comm N 2]
    show blockGrid _ (_, o) ++ [] = _
    rw [List.append_nil, blockGrid, hstart]
    simp [pairSizes, left, right, show ¬(m + N < m) by omega, show ¬(m + N + 1 < m) by omega,
      Function.comp_def]

theorem gridLetters_two_two : gridLetters 2 2 = [1, 2, 0, 1] := by
  simp [gridLetters, rowLetters, List.range_succ]

/-- The crossing of two pairs carries the twist of one to the other. -/
theorem lettersValue_grid_mul_sq {M k : ℕ} (hk : k + 4 ≤ M) (o : Bool) :
    lettersValue M ((gridLetters 2 2).map fun a => (k + a, o)) *
        letterElement M (k + 2, o) ^ 2 =
      letterElement M (k, o) ^ 2 * lettersValue M ((gridLetters 2 2).map fun a => (k + a, o)) := by
  simp only [gridLetters_two_two, List.map_cons, List.map_nil, lettersValue_cons,
    lettersValue_nil, mul_one, add_zero]
  set a := letterElement M (k, o)
  set b := letterElement M (k + 1, o)
  set c := letterElement M (k + 2, o)
  have hab : a * b * a = b * a * b := by
    have := natGen_braid (n := M) (i := k) (by omega)
    cases o <;> simp only [a, b, letterElement, cond_true, cond_false]
    · simpa [mul_assoc] using congrArg (·⁻¹) this
    · exact this
  have hbc : b * c * b = c * b * c := by
    have := natGen_braid (n := M) (i := k + 1) (by omega)
    cases o <;> simp only [b, c, letterElement, cond_true, cond_false]
    · simpa [mul_assoc] using congrArg (·⁻¹) this
    · exact this
  have hac : a * c = c * a := by
    have := commute_natGen (n := M) (i := k) (j := k + 2) (Or.inl le_rfl)
    cases o <;> simp only [a, c, letterElement, cond_true, cond_false]
    exacts [this.inv_inv.eq, this.eq]
  have key : b * (c * (a * b)) * c = a * (b * (c * (a * b))) :=
    calc b * (c * (a * b)) * c = b * (a * (c * b * c)) := by
          rw [← mul_assoc c a, ← hac]; simp [mul_assoc]
      _ = (b * a * b) * c * b := by rw [← hbc]; simp [mul_assoc]
      _ = a * b * (a * c) * b := by rw [← hab]; simp [mul_assoc]
      _ = _ := by rw [hac]; simp [mul_assoc]
  rw [pow_two, pow_two, ← mul_assoc, key, mul_assoc, key, mul_assoc]

theorem add_two_le_of_mem_doubledKinks {o : Bool} :
    ∀ {N : ℕ} {a : ℕ × Bool}, a ∈ doubledKinks m o N → a.1 + 2 ≤ m + 2 * N + 2
  | 0, a, h => absurd h (by simp [doubledKinks])
  | N + 1, a, h => by
    rw [doubledKinks, List.mem_append, gridLetters_two_two] at h
    rcases h with h | h
    · have := add_two_le_of_mem_doubledKinks h; omega
    · simp at h; rcases h with rfl | rfl | rfl | rfl <;> simp only <;> omega

/-- Letters in range read on more strands. -/
theorem lettersValue_eq_inclusion {M M' : ℕ} (h : M ≤ M') :
    ∀ {l : List (ℕ × Bool)}, (∀ a ∈ l, a.1 + 2 ≤ M) →
      lettersValue M' l = inclusion h (lettersValue M l)
  | [], _ => by simp [lettersValue]
  | (k, b) :: l, hl => by
    rw [lettersValue_cons, lettersValue_cons, map_mul,
      lettersValue_eq_inclusion h fun x hx => hl x (List.mem_cons_of_mem _ hx)]
    have := hl (k, b) (by simp)
    cases b <;>
      simp [letterElement, inclusion_natGen h (show k < M - 1 by simp at this; omega)]

/-- One more kink of the doubled chain, seen by invariant labels. -/
theorem apply_doubledKinks_succ {E : List (ℕ × Bool)} (hE : ∀ a ∈ E, a.1 + 2 ≤ m + 2) (o : Bool)
    (N : ℕ) {ψ : Fin (m + 2 * (N + 1) + 2) → α}
    (hψ : ∀ q, ψ (toPerm (lettersValue _ (E ++ doubledKinks m o (N + 1))) q) = ψ q) :
    (∀ k < 2, ∀ (h : m + 2 * N + 2 + k < m + 2 * (N + 1) + 2),
        ψ ⟨m + 2 * N + k, by omega⟩ = ψ ⟨m + 2 * N + 2 + k, h⟩) ∧
      ∀ p, ψ (Fin.castLE (by omega)
          (toPerm (lettersValue (m + 2 * N + 2) (E ++ doubledKinks m o N)) p)) =
        ψ (Fin.castLE (by omega : m + 2 * N + 2 ≤ m + 2 * (N + 1) + 2) p) := by
  set C := lettersValue (m + 2 * N + 2) (E ++ doubledKinks m o N)
  have hM : m + 2 * N + 2 ≤ m + 2 * (N + 1) + 2 := by omega
  set G := lettersValue (m + 2 * (N + 1) + 2)
    ((gridLetters 2 2).map fun a => (m + 2 * N + a, o))
  have hC : lettersValue (m + 2 * (N + 1) + 2) (E ++ doubledKinks m o (N + 1)) =
      inclusion hM C * G := by
    rw [doubledKinks, ← List.append_assoc, lettersValue_append,
      lettersValue_eq_inclusion hM fun a ha => ?_]
    rcases List.mem_append.1 ha with h | h
    · have := hE a h; omega
    · exact add_two_le_of_mem_doubledKinks h
  have hG : ∀ x : Fin (m + 2 * (N + 1) + 2), (toPerm G x : ℕ) =
      if (x : ℕ) < m + 2 * N then (x : ℕ)
      else if (x : ℕ) < m + 2 * N + 2 then (x : ℕ) + 2 else (x : ℕ) - 2 := by
    intro x
    have hp : ∀ k (h : k + 1 < m + 2 * (N + 1) + 2),
        toPerm (letterElement (m + 2 * (N + 1) + 2) (k, o)) =
          Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩ := fun k h => by
      cases o <;> simp [letterElement, natGen_of_lt
        (show k < m + 2 * (N + 1) + 2 - 1 by omega)] <;> rfl
    have hs : ∀ k, k + 1 < m + 2 * (N + 1) + 2 → ∀ (y : Fin (m + 2 * (N + 1) + 2)) (v : ℕ),
        ((y : ℕ) = k ∧ v = k + 1 ∨ (y : ℕ) = k + 1 ∧ v = k ∨
          (y : ℕ) ≠ k ∧ (y : ℕ) ≠ k + 1 ∧ v = y) →
        (toPerm (letterElement (m + 2 * (N + 1) + 2) (k, o)) y : ℕ) = v := by
      intro k hk y v hv
      rw [hp k hk]
      rcases hv with ⟨h₁, hv⟩ | ⟨h₁, hv⟩ | ⟨h₁, h₂, rfl⟩
      · rw [show y = ⟨k, by omega⟩ from Fin.ext h₁, Equiv.swap_apply_left, hv]
      · rw [show y = ⟨k + 1, hk⟩ from Fin.ext h₁, Equiv.swap_apply_right, hv]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne h₁) (Fin.ne_of_val_ne h₂)]
    simp only [G, gridLetters_two_two, List.map_cons, List.map_nil, lettersValue_cons,
      lettersValue_nil, mul_one, map_mul, Equiv.Perm.mul_apply, add_zero]
    have := x.isLt
    by_cases h₀ : (x : ℕ) < m + 2 * N
    · rw [if_pos h₀]
      have e₁ := hs (m + 2 * N + 1) (by omega) x x (by omega)
      have e₂ := hs (m + 2 * N) (by omega) _ x (by rw [e₁]; omega)
      have e₃ := hs (m + 2 * N + 2) (by omega) _ x (by rw [e₂]; omega)
      exact hs (m + 2 * N + 1) (by omega) _ x (by rw [e₃]; omega)
    rw [if_neg h₀]
    by_cases h₁ : (x : ℕ) = m + 2 * N
    · rw [if_pos (by omega)]
      have e₁ := hs (m + 2 * N + 1) (by omega) x (m + 2 * N) (by omega)
      have e₂ := hs (m + 2 * N) (by omega) _ (m + 2 * N + 1) (by rw [e₁]; omega)
      have e₃ := hs (m + 2 * N + 2) (by omega) _ (m + 2 * N + 1) (by rw [e₂]; omega)
      exact hs (m + 2 * N + 1) (by omega) _ _ (by rw [e₃]; omega)
    by_cases h₂ : (x : ℕ) = m + 2 * N + 1
    · rw [if_pos (by omega)]
      have e₁ := hs (m + 2 * N + 1) (by omega) x (m + 2 * N + 2) (by omega)
      have e₂ := hs (m + 2 * N) (by omega) _ (m + 2 * N + 2) (by rw [e₁]; omega)
      have e₃ := hs (m + 2 * N + 2) (by omega) _ (m + 2 * N + 3) (by rw [e₂]; omega)
      exact hs (m + 2 * N + 1) (by omega) _ _ (by rw [e₃]; omega)
    rw [if_neg (by omega)]
    by_cases h₃ : (x : ℕ) = m + 2 * N + 2
    · have e₁ := hs (m + 2 * N + 1) (by omega) x (m + 2 * N + 1) (by omega)
      have e₂ := hs (m + 2 * N) (by omega) _ (m + 2 * N) (by rw [e₁]; omega)
      have e₃ := hs (m + 2 * N + 2) (by omega) _ (m + 2 * N) (by rw [e₂]; omega)
      exact hs (m + 2 * N + 1) (by omega) _ _ (by rw [e₃]; omega)
    · have e₁ := hs (m + 2 * N + 1) (by omega) x x (by omega)
      have e₂ := hs (m + 2 * N) (by omega) _ x (by rw [e₁]; omega)
      have e₃ := hs (m + 2 * N + 2) (by omega) _ (m + 2 * N + 2) (by rw [e₂]; omega)
      exact hs (m + 2 * N + 1) (by omega) _ _ (by rw [e₃]; omega)
  have hψ' : ∀ x, ψ (toPerm (inclusion hM C) (toPerm G x)) = ψ x := fun x => by
    have := hψ x
    rwa [hC, map_mul, Equiv.Perm.mul_apply] at this
  have hnew : ∀ k < 2, ∀ (h : m + 2 * N + 2 + k < m + 2 * (N + 1) + 2),
      ψ ⟨m + 2 * N + k, by omega⟩ = ψ ⟨m + 2 * N + 2 + k, h⟩ := fun k hk h => by
    have e := hψ' ⟨m + 2 * N + k, by omega⟩
    rw [show toPerm G ⟨m + 2 * N + k, by omega⟩ = ⟨m + 2 * N + 2 + k, h⟩ from Fin.ext (by
        rw [hG]; simp only; rw [if_neg (by omega), if_pos (by omega)]; omega),
      (toPerm_inclusion_apply hM C).2 _ (by simp)] at e
    exact e.symm
  refine ⟨hnew, fun p => ?_⟩
  show ψ _ = ψ _
  rw [← (toPerm_inclusion_apply hM C).1 p]
  by_cases hp : (p : ℕ) < m + 2 * N
  · have e := hψ' (Fin.castLE hM p)
    rwa [show toPerm G (Fin.castLE hM p) = Fin.castLE hM p from Fin.ext (by
      rw [hG]; simp [hp])] at e
  · have e := hψ' ⟨(p : ℕ) + 2, by omega⟩
    rw [show toPerm G ⟨(p : ℕ) + 2, by omega⟩ = Fin.castLE hM p from Fin.ext (by
      rw [hG]; simp only [Fin.val_castLE]
      rw [if_neg (by omega), if_neg (by omega)]; omega)] at e
    have := p.isLt
    refine e.trans ?_
    have := hnew ((p : ℕ) - (m + 2 * N)) (by omega) (by omega)
    refine ((congrArg ψ (Fin.ext ?_)).trans this.symm).trans (congrArg ψ (Fin.ext ?_))
    · simp only; omega
    · simp only [Fin.val_castLE]; omega

/-- The two sides of the doubled chain. -/
theorem apply_doubledKinks_of_invariant {E : List (ℕ × Bool)} (hE : ∀ a ∈ E, a.1 + 2 ≤ m + 2)
    (o : Bool) :
    ∀ (N : ℕ) {ψ : Fin (m + 2 * N + 2) → α},
      (∀ q, ψ (toPerm (lettersValue _ (E ++ doubledKinks m o N)) q) = ψ q) →
      (∀ q : Fin (m + 2 * N + 2), m ≤ (q : ℕ) →
          ψ q = ψ ⟨m + ((q : ℕ) - m) % 2, by omega⟩) ∧
        ∀ p, ψ (Fin.castLE (by omega) (toPerm (lettersValue (m + 2) E) p)) =
          ψ (Fin.castLE (by omega : m + 2 ≤ m + 2 * N + 2) p)
  | 0, ψ, hψ => by
    refine ⟨fun q hq => congrArg ψ (Fin.ext (by
      have := q.isLt; show (q : ℕ) = m + _; omega)), fun p => ?_⟩
    have := hψ p
    rw [doubledKinks, List.append_nil] at this
    exact this
  | N + 1, ψ, hψ => by
    have hM : m + 2 * N + 2 ≤ m + 2 * (N + 1) + 2 := by omega
    obtain ⟨hnew, hinv⟩ := apply_doubledKinks_succ hE o N hψ
    obtain ⟨ih₁, ih₂⟩ := apply_doubledKinks_of_invariant hE o N (ψ := ψ ∘ Fin.castLE hM) hinv
    refine ⟨fun q hq => ?_, ih₂⟩
    by_cases hlt : (q : ℕ) < m + 2 * N + 2
    · exact ih₁ ⟨q, hlt⟩ hq
    · have := q.isLt
      refine ((congrArg ψ (Fin.ext ?_)).trans
        (hnew ((q : ℕ) - (m + 2 * N + 2)) (by omega) (by omega)).symm).trans
          ((ih₁ ⟨m + 2 * N + ((q : ℕ) - (m + 2 * N + 2)), by omega⟩
            (by simp only; omega)).trans (congrArg ψ (Fin.ext ?_)))
      · simp only; omega
      · simp only [Fin.val_castLE]; omega

/-- The doubled chain twists the last pair as many times as it has kinks. -/
theorem closureClass_doubledKinks {E : List (ℕ × Bool)} (hE : ∀ a ∈ E, a.1 + 2 ≤ m + 2)
    (o : Bool) :
    ∀ (N k : ℕ) (ψ : Fin (m + 2 * N + 2) → ℤ),
      (∀ q, ψ (toPerm (lettersValue _ (E ++ doubledKinks m o N)) q) = ψ q) →
      closureClass (lettersValue _ (E ++ doubledKinks m o N) *
          letterElement (m + 2 * N + 2) (m + 2 * N, o) ^ (2 * k)) ψ =
        closureClass (lettersValue (m + 2) E * letterElement (m + 2) (m, o) ^ (2 * (k + N)))
          (ψ ∘ Fin.castLE (by omega : m + 2 ≤ m + 2 * N + 2))
  | 0, k, ψ, _ => by
    rw [doubledKinks, List.append_nil]
    rfl
  | N + 1, k, ψ, hψ => by
    have hM : m + 2 * N + 2 ≤ m + 2 * (N + 1) + 2 := by omega
    set C := lettersValue (m + 2 * N + 2) (E ++ doubledKinks m o N)
    set φ : Fin (m + 2 * N + 2) → ℤ := ψ ∘ Fin.castLE hM
    have hC : lettersValue (m + 2 * (N + 1) + 2) (E ++ doubledKinks m o (N + 1)) =
        inclusion hM C * lettersValue (m + 2 * (N + 1) + 2)
          ((gridLetters 2 2).map fun a => (m + 2 * N + a, o)) := by
      rw [doubledKinks, ← List.append_assoc, lettersValue_append,
        lettersValue_eq_inclusion hM fun a ha => ?_]
      rcases List.mem_append.1 ha with h | h
      · have := hE a h; omega
      · exact add_two_le_of_mem_doubledKinks h
    have hpure : ∀ {M : ℕ} (i : ℕ) (j : ℕ),
        toPerm (letterElement M (i, o) ^ (2 * j)) = 1 := fun {M} i j => by
      rw [pow_mul, map_pow, map_pow]
      cases o <;>
        simp [letterElement, natGen] <;> split_ifs <;> simp [pow_two]
    have hφ : ∀ q, φ (toPerm C q) = φ q := (apply_doubledKinks_succ hE o N hψ).2
    have hG : ∀ j, lettersValue (m + 2 * (N + 1) + 2)
          ((gridLetters 2 2).map fun a => (m + 2 * N + a, o)) *
        letterElement (m + 2 * (N + 1) + 2) (m + 2 * (N + 1), o) ^ (2 * j) =
      letterElement (m + 2 * (N + 1) + 2) (m + 2 * N, o) ^ (2 * j) *
        lettersValue (m + 2 * (N + 1) + 2)
          ((gridLetters 2 2).map fun a => (m + 2 * N + a, o)) := fun j => by
      rw [pow_mul, pow_mul]
      exact (SemiconjBy.pow_right (lettersValue_grid_mul_sq (by omega) o) j)
    have hinc : inclusion hM (letterElement (m + 2 * N + 2) (m + 2 * N, o)) =
        letterElement (m + 2 * (N + 1) + 2) (m + 2 * N, o) := by
      cases o <;> simp [letterElement, inclusion_natGen hM
        (show m + 2 * N < m + 2 * N + 2 - 1 by omega)]
    obtain ⟨hnew, -⟩ := apply_doubledKinks_succ hE o N hψ
    have hψe : ψ = Fin.snoc (Fin.snoc φ (φ (Fin.last (m + 2 * N)).castSucc))
        (φ (Fin.last (m + 2 * N + 1))) := funext fun q => by
      induction q using Fin.lastCases with
      | last =>
        exact ((Fin.snoc_last (α := fun _ => ℤ) _ _).trans
          ((hnew 1 one_lt_two (by omega)).trans (congrArg ψ (Fin.ext (by simp; omega))))).symm
      | cast q =>
        refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ q).symm
        induction q using Fin.lastCases with
        | last =>
          exact ((Fin.snoc_last (α := fun _ => ℤ) _ _).trans
            ((hnew 0 two_pos (by omega)).trans (congrArg ψ (Fin.ext (by simp; omega))))).symm
        | cast q => exact (Fin.snoc_castSucc (α := fun _ => ℤ) _ φ q).symm
    rw [hC, mul_assoc, hG, ← mul_assoc, ← hinc, ← map_pow, ← map_mul]
    refine (congrArg (closureClass _) hψe).trans
      ((closureClass_kink (C * letterElement (m + 2 * N + 2) (m + 2 * N, o) ^ (2 * k)) φ
        o).trans ?_)
    rw [mul_assoc, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by ring,
      closureClass_doubledKinks hE o N (k + 1) φ hφ, show k + 1 + N = k + (N + 1) by omega]
    rfl

end Canon.BraidWord

end
