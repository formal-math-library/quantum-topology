import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.BoxSum

/-!
# A word of crossings above a box

Crossings fed one after another from the top ends of a box move into the box as a word in the
Temperley–Lieb category. The point from which a top end is fed after some steps is an exit of the
last crossing on that line, so that the new picture is the first one with its points renamed.

## Main definitions

* `Canon.BoxSum.exitsAfter`, `Canon.BoxSum.IsFedWord`

## Main results

* `Canon.BoxSum.boxEval_absorb_word`
-/

noncomputable section

namespace Canon.BoxSum

open Finset CategoryTheory

variable {C Q : Type*} {n m : ℕ}

/-- The left line of two neighbouring ones. -/
def leftLine (l : Fin (m - 1)) : Fin m := ⟨l, by omega⟩

/-- The right line of two neighbouring ones. -/
def rightLine (l : Fin (m - 1)) : Fin m := ⟨l + 1, by omega⟩

/-- The exits of the lines after a crossing, whose slot `r` is at the lower left. -/
def exitsStep (r : Fin 4) (ex : Fin m → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))
    (cl : C × Fin (m - 1)) : Fin m → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m) :=
  Function.update (Function.update ex (leftLine cl.2) (.inl (.inl (cl.1, r + 3))))
    (rightLine cl.2) (.inl (.inl (cl.1, r + 2)))

/-- The exits of the lines after a word of crossings. -/
def exitsAfter (r : Fin 4) (ex : Fin m → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))
    (L : List (C × Fin (m - 1))) : Fin m → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m) :=
  L.foldl (exitsStep r) ex

/-- Each crossing of the word is entered from the two lines on which it lies. -/
def IsFedWord (f : ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m) → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))
    (r : Fin 4) : (Fin m → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) → List (C × Fin (m - 1)) → Prop
  | _, [] => True
  | ex, cl :: L => f (ex (leftLine cl.2)) = .inl (.inl (cl.1, r)) ∧
      f (ex (rightLine cl.2)) = .inl (.inl (cl.1, r + 1)) ∧ IsFedWord f r (exitsStep r ex cl) L

theorem isFedWord_append
    {f : ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m) → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)} {r : Fin 4} :
    ∀ {ex : Fin m → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)} {L L' : List (C × Fin (m - 1))},
      IsFedWord f r ex (L ++ L') ↔
        IsFedWord f r ex L ∧ IsFedWord f r (exitsAfter r ex L) L'
  | _, [], _ => by simp [IsFedWord, exitsAfter]
  | ex, cl :: L, L' => by
    simp only [List.cons_append, IsFedWord, isFedWord_append (L := L), exitsAfter,
      List.foldl_cons, and_assoc]

variable [Fintype C] [DecidableEq C] [DecidableEq Q] [Finite Q] {R : Type*} [CommRing R]

/-- A crossing on two lines with its slot `r` at the lower left, as a combination of its two
smoothings. -/
def crossingTerm (a b d : R) (r : Fin 4) (l : Fin (m - 1)) : TLCat.of d m ⟶ TLCat.of d m :=
  (if (r : ℕ) % 2 = 0 then b else a) • 𝟙 (TLCat.of d m) +
    (if (r : ℕ) % 2 = 0 then a else b) • TL.diagram d (PlanarMatching.capCup l)

/-- A word of crossings as a combination of diagrams, the first one lowest. -/
def wordTerm (a b d : R) (r : Fin 4) (L : List (C × Fin (m - 1))) :
    TLCat.of d m ⟶ TLCat.of d m :=
  L.foldr (fun cl g => crossingTerm a b d r cl.2 ≫ g) (𝟙 _)

variable {f₀ : Equiv.Perm (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m))} {r : Fin 4}

/-- A word of crossings fed from the top ends moves into the box. The new picture is the first
one renamed by `π'`; each crossing of the word is left by itself, its slots `r`, `r + 1` joined to
`r + 3`, `r + 2`. -/
theorem boxEval_absorb_word (a b d : R) (π₀ : Q → Q) (hf : Function.Involutive f₀) :
    ∀ (L : List (C × Fin (m - 1))) (π : Equiv.Perm (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)))
      (ex : Fin m → ((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)) (S : Finset C),
    (∀ i, π (ex i) = .inr (.inr i)) → (L.map Prod.fst).Nodup →
    (∀ c ∈ L.map Prod.fst, c ∉ S ∧ ∀ q, π (.inl (.inl (c, q))) = .inl (.inl (c, q))) →
    IsFedWord f₀ r ex L →
    ∃ π' : Equiv.Perm (((C × Fin 4) ⊕ Q) ⊕ (Fin n ⊕ Fin m)),
      (∀ i, π' (exitsAfter r ex L i) = .inr (.inr i)) ∧
      (∀ x, π x = x → (∀ c ∈ L.map Prod.fst, ∀ q, x ≠ .inl (.inl (c, q))) →
        (∀ i, x ≠ .inr (.inr i)) → π' x = x) ∧
      (∀ c, (c ∈ L.map Prod.fst ∨
          ∀ q, (π * f₀ * π⁻¹) (.inl (.inl (c, q))) = .inl (.inl (c, r + r + 3 - q))) →
        ∀ q, (π' * f₀ * π'⁻¹) (.inl (.inl (c, q))) = .inl (.inl (c, r + r + 3 - q))) ∧
      ∀ w, d ^ L.length * boxEval a b d (⇑(π * f₀ * π⁻¹)) S π₀ w =
        boxEval a b d (⇑(π' * f₀ * π'⁻¹)) (S ∪ (L.map Prod.fst).toFinset) π₀
          (w ≫ wordTerm a b d r L)
  | [], π, ex, S, hπ, _, _, _ => ⟨π, hπ, fun x hx _ _ => hx, fun c hc => by simpa using hc,
      fun w => by simp [wordTerm]⟩
  | (c, l) :: L, π, ex, S, hπ, hnd, hS, hfed => by
    obtain ⟨h₁, h₂, hrest⟩ := hfed
    obtain ⟨hcS, hπc⟩ := hS c (by simp)
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hcL, hndL⟩ := hnd
    have hne : leftLine l ≠ rightLine l := fun h => by
      simpa [leftLine, rightLine] using congrArg Fin.val h
    obtain ⟨σ_top, σ_top', σ_exit, σ_exit'⟩ :=
      exitSwap_apply (Q := Q) (n := n) (c := c) (r := r) hne
    obtain ⟨r32, r30, r31, r20, r21, r10⟩ := slot_ne r
    set σ := exitSwap (Q := Q) (n := n) c r (leftLine l) (rightLine l)
    set f := π * f₀ * π⁻¹
    have hfi : Function.Involutive f := fun x => by simp [f, Equiv.Perm.mul_apply, hf _]
    have hat : ∀ i z, f₀ (ex i) = .inl (.inl (c, z)) →
        f (.inr (.inr i)) = .inl (.inl (c, z)) := fun i z h => by
      rw [← hπ i]
      simp [f, Equiv.Perm.mul_apply, h, hπc]
    have hA := hat _ _ h₁
    have hB := hat _ _ h₂
    have σ_slot : ∀ c', c' ≠ c → ∀ q, σ (.inl (.inl (c', q))) = .inl (.inl (c', q)) :=
      fun c' hc' q => exitSwap_apply_of_ne (by simp) (by simp) (by simp [hc']) (by simp [hc'])
    have hπ₁ : ∀ i, (σ * π) (exitsStep r ex (c, l) i) = .inr (.inr i) := by
      intro i
      rw [Equiv.Perm.mul_apply]
      simp only [exitsStep]
      by_cases hi : i = rightLine l
      · subst hi
        rw [Function.update_self, hπc, σ_exit']
      · rw [Function.update_of_ne hi]
        by_cases hi' : i = leftLine l
        · subst hi'
          rw [Function.update_self, hπc, σ_exit]
        · rw [Function.update_of_ne hi', hπ]
          exact exitSwap_apply_of_ne (by simp [hi']) (by simp [hi]) (by simp) (by simp)
    have hS₁ : ∀ c' ∈ L.map Prod.fst, c' ∉ insert c S ∧
        ∀ q, (σ * π) (.inl (.inl (c', q))) = .inl (.inl (c', q)) := fun c' hc' => by
      obtain ⟨h, h'⟩ := hS c' (List.mem_cons_of_mem _ hc')
      have hcc : c' ≠ c := fun e => hcL (e ▸ hc')
      exact ⟨by simp [h, hcc], fun q => by rw [Equiv.Perm.mul_apply, h', σ_slot c' hcc]⟩
    obtain ⟨π', hex, hfix, hclosed, hval⟩ :=
      boxEval_absorb_word a b d π₀ hf L (σ * π) _ (insert c S) hπ₁ hndL hS₁ hrest
    have hconj : σ * π * f₀ * (σ * π)⁻¹ = absorb f c r (leftLine l) (rightLine l) := by
      simp [absorb, f, σ, mul_assoc]
    refine ⟨π', hex, fun x hx hxL hxt => hfix x ?_ (fun c' hc' => hxL c'
      (List.mem_cons_of_mem _ hc')) hxt, fun c' hc' q => hclosed c' ?_ q, fun w => ?_⟩
    · rw [Equiv.Perm.mul_apply, hx]
      exact exitSwap_apply_of_ne (hxt _) (hxt _) (hxL c (by simp) _) (hxL c (by simp) _)
    · by_cases hcc : c' = c
      · subst hcc
        right
        intro q
        have hfin : ∀ z i, f (.inr (.inr i)) = .inl (.inl (c', z)) →
            f (.inl (.inl (c', z))) = .inr (.inr i) := fun z i h => by rw [← h, hfi]
        have hA' := hfin _ _ hA
        have hB' := hfin _ _ hB
        have σ_in : σ (.inl (.inl (c', r))) = .inl (.inl (c', r)) :=
          exitSwap_apply_of_ne (by simp) (by simp) (by simp [r30.symm]) (by simp [r20.symm])
        have σ_in' : σ (.inl (.inl (c', r + 1))) = .inl (.inl (c', r + 1)) :=
          exitSwap_apply_of_ne (by simp) (by simp) (by simp [r31.symm]) (by simp [r21.symm])
        have hσ : ∀ x, σ⁻¹ x = σ x := fun x => by
          rw [Equiv.Perm.inv_def, σ.symm_apply_eq]
          exact (exitSwap_involutive hne x).symm
        simp only [hconj, absorb, Equiv.Perm.mul_apply]
        rcases four_slots r q with e | e | e | e <;> subst q
        · rw [hσ, σ_in, hA', σ_top, show r + r + 3 - r = r + 3 by abel]
        · rw [hσ, σ_in', hB', σ_top', show r + r + 3 - (r + 1) = r + (3 - 1) by abel]
          rfl
        · rw [hσ, σ_exit', hB, σ_in', show r + r + 3 - (r + 2) = r + (3 - 2) by abel]
          rfl
        · rw [hσ, σ_exit, hA, σ_in, show r + r + 3 - (r + 3) = r by abel]
      · rcases hc' with hc' | hc'
        · simp only [List.map_cons, List.mem_cons] at hc'
          exact .inl (hc'.resolve_left hcc)
        · refine .inr fun q => ?_
          have hq' := hc' q
          rw [hconj, absorb, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
            σ.symm_apply_eq.2 (σ_slot c' hcc q).symm, hq', σ_slot c' hcc]
    · rw [List.length_cons, pow_succ, mul_assoc, boxEval_absorb a b d hfi rfl hA hB hcS π₀ w,
        ← hconj, hval, show insert c S ∪ (L.map Prod.fst).toFinset =
          S ∪ (((c, l) :: L).map Prod.fst).toFinset by ext x; simp]
      simp [wordTerm, crossingTerm, leftLine]

end Canon.BoxSum

end
