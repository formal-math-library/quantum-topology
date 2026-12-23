import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Moves

/-!
# Ascending words for closed braids that are knots

A word is ascending when each of its letters is the first one or at most one above an earlier
letter, so that the positions touched so far always form an initial interval that each new
crossing meets. Rotating a word and exchanging distant letters keep the closed-up diagram up to
renumbering, and they make every word whose closure is a knot ascending.
-/

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ}

/-- Each letter is the first or at most one above an earlier letter. -/
def IsAscending (w : BraidWord n) : Prop :=
  ∀ a x b, w = a ++ x :: b → (x.1 : ℕ) = 0 ∨ ∃ y ∈ a, (x.1 : ℕ) ≤ (y.1 : ℕ) + 1

/-- The two words have closed-up diagrams that differ by a renumbering. -/
def ClosureIso (w w' : BraidWord n) : Prop :=
  w.closureDiagram.IsIso w'.closureDiagram

theorem ClosureIso.refl (w : BraidWord n) : ClosureIso w w :=
  LinkDiagram.isIso_refl _

theorem ClosureIso.symm {w w' : BraidWord n} (h : ClosureIso w w') : ClosureIso w' w :=
  LinkDiagram.IsIso.symm h

theorem ClosureIso.trans {w w' w'' : BraidWord n} (h : ClosureIso w w')
    (h' : ClosureIso w' w'') : ClosureIso w w'' :=
  LinkDiagram.IsIso.trans h h'

/-- A renumbering of the letters that keeps which crossing follows which keeps the diagram with
its orientation. -/
theorem closureIso_of_next {w w' : BraidWord n} (e : Fin w.length ≃ Fin w'.length)
    (hget : ∀ c, w'.get (e c) = w.get c)
    (hnext : ∀ c p, w.Touches c p → w'.nextCrossing p (e c) = e (w.nextCrossing p c)) :
    ClosureIso w w' := by
  obtain ⟨hfree, -⟩ := isIso_of_next e hget hnext
  exact ⟨hfree, e, fun c => congrArg Prod.snd (hget c),
    edge_map_of_next Function.injective_id (fun c => congrArg (fun a => right a.1) (hget c))
      (fun c => congrArg (fun a => left a.1) (hget c)) (fun c => congrArg Prod.snd (hget c))
      hnext⟩

theorem closureIso_rotate (x : Fin (n - 1) × Bool) (w : BraidWord n) :
    ClosureIso (w ++ [x]) (x :: w) :=
  have ⟨e, hget, hnext⟩ := exists_equiv_rotate x w
  closureIso_of_next (w' := x :: w) e hget fun c p hc => hnext p c hc

theorem closureIso_append_comm (a b : BraidWord n) : ClosureIso (a ++ b) (b ++ a) := by
  induction b using List.reverseRecOn generalizing a with
  | nil => simpa using ClosureIso.refl a
  | append_singleton b x ih =>
    rw [← List.append_assoc]
    refine (closureIso_rotate x (a ++ b)).trans ?_
    simpa using ih (x :: a)

/-- Exchanging two distant letters at the top. -/
theorem closureIso_comm_cons {x y : Fin (n - 1) × Bool}
    (h : (x.1 : ℕ) + 2 ≤ y.1 ∨ (y.1 : ℕ) + 2 ≤ x.1) (w : BraidWord n) :
    ClosureIso (x :: y :: w) (y :: x :: w) := by
  let e : Fin (x :: y :: w).length ≃ Fin (y :: x :: w).length :=
    Equiv.swap (0 : Fin (w.length + 2)) 1
  have hget : ∀ c, List.get (y :: x :: w) (e c) = List.get (x :: y :: w) c := by
    intro c
    refine Fin.cases ?_ (fun c => ?_) (show Fin (w.length + 2) from c)
    · simp [e]
    · refine Fin.cases ?_ (fun c => ?_) c
      · simp [e]
      · simp [e, Equiv.swap_apply_def, Fin.ext_iff]
  refine closureIso_of_next e hget fun c p hc => nextCrossing_map_of_lt e hget ?_ c p hc
  intro q c d h₁ h₂ hlt
  by_contra hn
  have hv : ∀ z, (e z : ℕ) = if (z : ℕ) = 0 then 1 else if (z : ℕ) = 1 then 0 else (z : ℕ) :=
    fun z => by
      simp only [e, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      split_ifs <;> rfl
  have hcd : (c : ℕ) < d := hlt
  have hle : (e d : ℕ) ≤ e c := not_lt.1 hn
  rw [hv, hv] at hle
  have : (c : ℕ) = 0 ∧ (d : ℕ) = 1 := by split_ifs at hle <;> omega
  obtain rfl : c = (0 : Fin (w.length + 2)) := Fin.ext this.1
  obtain rfl : d = (1 : Fin (w.length + 2)) := Fin.ext this.2
  simp [Touches, left, right, Fin.ext_iff] at h₁ h₂
  omega

/-- Two words are equivalent by rotations of a word and exchanges of distant letters at the top. -/
inductive RotationEquiv : BraidWord n → BraidWord n → Prop
  | refl (w) : RotationEquiv w w
  | trans {w w' w''} : RotationEquiv w w' → RotationEquiv w' w'' → RotationEquiv w w''
  | append_comm (a b : BraidWord n) : RotationEquiv (a ++ b) (b ++ a)
  | comm_cons {x y : Fin (n - 1) × Bool} (h : (x.1 : ℕ) + 2 ≤ y.1 ∨ (y.1 : ℕ) + 2 ≤ x.1)
      (w : BraidWord n) : RotationEquiv (x :: y :: w) (y :: x :: w)

/-- Words equivalent by rotations and distant exchanges have the same closed-up diagram. -/
theorem RotationEquiv.closureIso {w w' : BraidWord n} (h : RotationEquiv w w') :
    ClosureIso w w' := by
  induction h with
  | refl w => exact ClosureIso.refl w
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | append_comm a b => exact closureIso_append_comm a b
  | comm_cons h w => exact closureIso_comm_cons h w

/-- Two blocks of distant letters may be exchanged inside a word. -/
theorem rotationEquiv_comm_middle {X Y : BraidWord n}
    (h : ∀ x ∈ X, ∀ y ∈ Y, (x.1 : ℕ) + 2 ≤ y.1 ∨ (y.1 : ℕ) + 2 ≤ x.1) (P Q : BraidWord n) :
    RotationEquiv (P ++ (X ++ (Y ++ Q))) (P ++ (Y ++ (X ++ Q))) := by
  have one : ∀ (x : Fin (n - 1) × Bool) (Y P Q : BraidWord n),
      (∀ y ∈ Y, (x.1 : ℕ) + 2 ≤ y.1 ∨ (y.1 : ℕ) + 2 ≤ x.1) →
      RotationEquiv (P ++ (x :: (Y ++ Q))) (P ++ (Y ++ (x :: Q))) := by
    intro x Y
    induction Y with
    | nil => exact fun P Q _ => RotationEquiv.refl _
    | cons y Y ih =>
      intro P Q hY
      have h' := ih (P ++ [y]) Q fun z hz => hY z (List.mem_cons_of_mem _ hz)
      simp only [List.append_assoc, List.cons_append] at h' ⊢
      refine RotationEquiv.trans ?_ h'
      refine (RotationEquiv.append_comm _ _).trans
          (RotationEquiv.trans ?_ (RotationEquiv.append_comm _ _))
      exact .comm_cons (hY y List.mem_cons_self) _
  induction X generalizing P with
  | nil => exact RotationEquiv.refl _
  | cons x X ih =>
    have h' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (P ++ [x])
    simp only [List.append_assoc, List.cons_append] at h' ⊢
    refine h'.trans ?_
    simpa using one x Y P (X ++ Q) (h x List.mem_cons_self)

/-- Letters avoiding `J` may be sorted into those above and those below it. -/
theorem exists_rotationEquiv_sorted (J : ℕ) (u : BraidWord n) (hu : ∀ x ∈ u, (x.1 : ℕ) ≠ J) :
    ∃ hi lo, (∀ x ∈ hi, J < (x.1 : ℕ)) ∧ (∀ x ∈ lo, (x.1 : ℕ) < J) ∧
      ∀ P Q, RotationEquiv (P ++ (u ++ Q)) (P ++ (hi ++ (lo ++ Q))) := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨[], [], by simp, by simp, fun P Q => RotationEquiv.refl _⟩
  | append_singleton u x ih =>
    obtain ⟨hi, lo, hh, hl, h⟩ := ih fun z hz => hu z (by simp [hz])
    rcases (hu x (by simp)).lt_or_gt with hx | hx
    · refine ⟨hi, lo ++ [x], hh, ?_, fun P Q => ?_⟩
      · simp only [List.mem_append, List.mem_singleton]
        rintro z (hz | rfl)
        exacts [hl z hz, hx]
      · simpa using h P ([x] ++ Q)
    · refine ⟨hi ++ [x], lo, ?_, hl, fun P Q => ?_⟩
      · simp only [List.mem_append, List.mem_singleton]
        rintro z (hz | rfl)
        exacts [hh z hz, hx]
      · refine RotationEquiv.trans (by simpa using h P ([x] ++ Q)) ?_
        simpa using rotationEquiv_comm_middle (X := lo) (Y := [x])
          (by simp only [List.mem_singleton]; rintro z hz _ rfl; have := hl z hz; omega)
          (P ++ hi) Q

/-- When no letter is `J` the positions up to `J` are permuted among themselves. -/
theorem toPerm_le_iff {J : ℕ} {w : BraidWord n} (h : ∀ x ∈ w, (x.1 : ℕ) ≠ J) (p : Fin n) :
    ((toPerm (ofWord w) p : Fin n) : ℕ) ≤ J ↔ (p : ℕ) ≤ J := by
  induction w generalizing p with
  | nil => simp
  | cons x w ih =>
    have hx := h x List.mem_cons_self
    have ih := fun q => ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) q
    rw [ofWord_cons, map_mul, Equiv.Perm.mul_apply]
    have hs : ∀ q, ((Equiv.swap (left x.1) (right x.1) q : Fin n) : ℕ) ≤ J ↔ (q : ℕ) ≤ J := by
      intro q
      rw [Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> simp_all [left, right, Fin.ext_iff] <;> omega
    rcases x with ⟨i, _ | _⟩ <;> simp [hs, ih]

/-- Every word whose closure is a knot has an ascending one that rotations and distant exchanges
reach. -/
theorem exists_isAscending_rotationEquiv (w : BraidWord n) (hK : w.closureDiagram.IsKnotDiagram) :
    ∃ w', IsAscending w' ∧ RotationEquiv w w' := by
  have hocc : ∀ w' : BraidWord n, RotationEquiv w w' → ∀ J, J < n - 1 →
      ∃ x ∈ w', (x.1 : ℕ) = J := by
    intro w' hiso J hJ
    by_contra hc
    simp only [not_exists, not_and] at hc
    have hK' : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (toPerm (ofWord w')))) = 1 := by
      rw [← numComponents_closureDiagram]
      exact (LinkDiagram.IsIso.toUnoriented hiso.closureIso).numComponents_eq.symm.trans hK
    obtain ⟨i, hi⟩ : (toPerm (ofWord w')).SameCycle ⟨0, by omega⟩ ⟨J + 1, by omega⟩ :=
      Quotient.exact ((Nat.card_eq_one_iff_unique.1 hK').1.elim (Quotient.mk _ _) (Quotient.mk _ _))
    set π := toPerm (ofWord w')
    have key : ∀ (k : ℤ) (p : Fin n), (((π ^ k) p : Fin n) : ℕ) ≤ J ↔ (p : ℕ) ≤ J := by
      intro k
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => intro p; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, toPerm_le_iff hc]
      | pred k ih =>
        intro p
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, ← toPerm_le_iff hc (π⁻¹ p)]
        simp [π]
    have := (key i ⟨0, by omega⟩).2 (Nat.zero_le _)
    rw [hi] at this
    simp at this
  suffices H : ∀ J, J ≤ n - 1 → ∃ P R, IsAscending P ∧ RotationEquiv w (P ++ R) ∧
      (∀ x ∈ P, (x.1 : ℕ) < J) ∧ (0 < J → ∃ y ∈ P, (y.1 : ℕ) + 1 = J) by
    obtain ⟨P, R, hP, hiso, -, htop⟩ := H (n - 1) le_rfl
    refine ⟨P ++ R, fun a x b h => ?_, hiso⟩
    rcases List.append_eq_append_iff.1 h with ⟨a', rfl, -⟩ | ⟨c, rfl, hc⟩
    · obtain ⟨y, hy, hy'⟩ := htop (by have := x.1.isLt; omega)
      exact .inr ⟨y, List.mem_append_left _ hy, by have := x.1.isLt; omega⟩
    · cases c with
      | nil =>
        rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
        · exact absurd x.1.isLt (by omega)
        · obtain ⟨y, hy, hy'⟩ := htop h0
          exact .inr ⟨y, by simpa using hy, by have := x.1.isLt; omega⟩
      | cons z c =>
        obtain ⟨rfl, -⟩ := List.cons.inj hc
        exact hP a x c rfl
  intro J
  induction J with
  | zero =>
    exact fun _ => ⟨[], w, fun a x b h => by simp at h, RotationEquiv.refl w, by simp,
      fun h => absurd h (lt_irrefl _)⟩
  | succ J ih =>
    intro hJ
    obtain ⟨P, R, hP, hiso, hlt, htop⟩ := ih (by omega)
    obtain ⟨x, hx, hxJ⟩ := hocc _ hiso J (by omega)
    have hxR : x ∈ R := (List.mem_append.1 hx).resolve_left fun h => by
      have := hlt x h; omega
    obtain ⟨z, hz, u, v, rfl, hu⟩ : ∃ z, (z.1 : ℕ) = J ∧ ∃ u v, R = u ++ z :: v ∧
        ∀ y ∈ u, (y.1 : ℕ) ≠ J := by
      clear hiso hx
      induction R with
      | nil => simp at hxR
      | cons a R ih =>
        by_cases ha : (a.1 : ℕ) = J
        · exact ⟨a, ha, [], R, rfl, by simp⟩
        · rcases List.mem_cons.1 hxR with rfl | h
          · exact absurd hxJ ha
          · obtain ⟨z, hz, u, v, rfl, hu⟩ := ih h
            exact ⟨z, hz, a :: u, v, rfl, by simpa [ha] using hu⟩
    obtain ⟨hi, lo, hh, hl, hsort⟩ := exists_rotationEquiv_sorted J u hu
    refine ⟨P ++ (lo ++ [z]), v ++ hi, ?_, ?_, ?_, fun _ => ⟨z, by simp, by omega⟩⟩
    · intro a y b h
      rcases List.append_eq_append_iff.1 h with ⟨a', rfl, h'⟩ | ⟨c, rfl, hc⟩
      · rcases Nat.eq_zero_or_pos J with h0 | h0
        · have hy : y ∈ lo ++ [z] := by rw [h']; simp
          rcases List.mem_append.1 hy with q | q
          · exact absurd (hl y q) (by omega)
          · obtain rfl := List.mem_singleton.1 q
            exact .inl (by omega)
        · obtain ⟨t, ht, ht'⟩ := htop h0
          have hy : y ∈ lo ++ [z] := by rw [h']; simp
          refine .inr ⟨t, List.mem_append_left _ ht, ?_⟩
          rcases List.mem_append.1 hy with q | q
          · have := hl y q; omega
          · obtain rfl := List.mem_singleton.1 q; omega
      · cases c with
        | nil =>
          have hy : y ∈ lo ++ [z] := by rw [← List.nil_append (lo ++ [z]), ← hc]; simp
          rcases Nat.eq_zero_or_pos J with h0 | h0
          · rcases List.mem_append.1 hy with q | q
            · exact absurd (hl y q) (by omega)
            · obtain rfl := List.mem_singleton.1 q
              exact .inl (by omega)
          · obtain ⟨t, ht, ht'⟩ := htop h0
            refine .inr ⟨t, by simpa using ht, ?_⟩
            rcases List.mem_append.1 hy with q | q
            · have := hl y q; omega
            · obtain rfl := List.mem_singleton.1 q; omega
        | cons q c =>
          obtain ⟨rfl, -⟩ := List.cons.inj hc
          exact hP a y c rfl
    · refine hiso.trans ((hsort P (z :: v)).trans ?_)
      have h' := rotationEquiv_comm_middle (X := P) (Y := hi)
        (fun p hp q hq => Or.inl (by have := hlt p hp; have := hh q hq; omega)) []
        (lo ++ z :: v)
      refine RotationEquiv.trans (by simpa using h') ?_
      simpa using RotationEquiv.append_comm hi (P ++ (lo ++ z :: v))
    · intro y hy
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with q | q | rfl
      · have := hlt y q; omega
      · have := hl y q; omega
      · omega

/-- Every word whose closure is a knot has an ascending one with the same diagram. -/
theorem exists_isAscending (w : BraidWord n) (hK : w.closureDiagram.IsKnotDiagram) :
    ∃ w', IsAscending w' ∧ ClosureIso w w' :=
  let ⟨w', h, he⟩ := exists_isAscending_rotationEquiv w hK
  ⟨w', h, he.closureIso⟩

end Canon.BraidWord
