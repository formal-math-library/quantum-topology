import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Closure
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.Factor

/-!
# Diagrams from the empty sequence to two blocks

Diagrams from the empty sequence to `a` strands `s` followed by `b` strands `-s` are composites of
elementary moves: an arc is a cup where the blocks meet followed by crossings inside the blocks,
modulo diagrams with fewer crossings.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

/-- A signed index differs from the opposite one. -/
lemma SignedIndex.swap_ne (s : SignedIndex I) : s.swap ≠ s := by cases s <;> simp

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable [P.IsCyclic] {lam : X} {s : SignedIndex I}

/-- An arc with both legs in two blocks starts in the first block and ends in the second. -/
lemma exists_arc_eq {u c e : SignedSequence I} {t : SignedIndex I} {a b : ℕ}
    (h : u ++ [t] ++ c ++ [t.swap] ++ e = twoBlock s a b) :
    ∃ i p q r, i + 1 + p = a ∧ q + 1 + r = b ∧ t = s ∧ u = List.replicate i s ∧
      c = List.replicate p s ++ List.replicate q s.swap ∧ e = List.replicate r s.swap := by
  have h₁ : u ++ ([t] ++ c ++ [t.swap] ++ e) =
      List.replicate a s ++ List.replicate b s.swap := by simpa [twoBlock] using h
  rcases List.append_eq_append_iff.1 h₁ with ⟨w, hw, hv⟩ | ⟨w, rfl, hv⟩
  · obtain ⟨hl, hu, hw'⟩ := List.append_eq_replicate_iff.1 hw.symm
    cases w with
    | nil =>
      exfalso
      simp only [List.nil_append] at hv
      have m₁ : t ∈ List.replicate b s.swap := hv ▸ by simp
      have m₂ : t.swap ∈ List.replicate b s.swap := hv ▸ by simp
      rw [List.eq_of_mem_replicate m₁] at m₂
      exact SignedIndex.swap_ne _ (List.eq_of_mem_replicate m₂)
    | cons t' w =>
      have hv' : t = t' ∧ c ++ (t.swap :: e) = w ++ List.replicate b s.swap := by simpa using hv
      obtain ⟨rfl, hv''⟩ := hv'
      have hts : t = s := List.eq_of_mem_replicate (hw' ▸ List.mem_cons_self)
      subst hts
      have hwrep : w = List.replicate w.length t := by
        simpa [List.replicate_succ] using hw'
      rcases List.append_eq_append_iff.1 hv'' with ⟨v, hv₁, hv₂⟩ | ⟨v, rfl, hv₂⟩
      · cases v with
        | nil =>
          cases b with
          | zero => simp at hv₂
          | succ b =>
            simp [List.replicate_succ] at hv₂
            refine ⟨u.length, w.length, 0, b, by simp at hl; omega, by omega, rfl, hu, ?_, hv₂⟩
            simpa [← hwrep] using hv₁.symm
        | cons t'' v =>
          exfalso
          simp at hv₂
          have hm : t.swap ∈ w := by simp [hv₁, hv₂.1]
          rw [hwrep] at hm
          exact SignedIndex.swap_ne _ (List.eq_of_mem_replicate hm)
      · obtain ⟨hl₂, hv₃, hv₄⟩ := List.append_eq_replicate_iff.1 hv₂.symm
        refine ⟨u.length, w.length, v.length, e.length, by simp at hl; omega,
          by simp at hl₂; omega, rfl, hu, ?_, ?_⟩
        · rw [← hv₃, ← hwrep]
        · simpa [List.replicate_succ] using hv₄
  · exfalso
    have m₁ : t ∈ List.replicate b s.swap := hv ▸ by simp
    have m₂ : t.swap ∈ List.replicate b s.swap := hv ▸ by simp
    rw [List.eq_of_mem_replicate m₁] at m₂
    exact SignedIndex.swap_ne _ (List.eq_of_mem_replicate m₂)

/-- An arc on top of factored diagrams is factored, if diagrams with fewer crossings are. -/
lemma mul_arc_mem_factored {m : ℕ}
    (hlow : ∀ a b, crossingBelow R P lam m [] (twoBlock s a b) ≤ factored R P lam s 0 0 a b)
    (q r j : ℕ) : ∀ (p i : ℕ) {n : ℕ} {g : (quiver R).DiagramAlgebra k},
      g ∈ crossingLE R P lam n [] (twoBlock s (i + p) (q + r)) →
      g ∈ factored R P lam s 0 0 (i + p) (q + r) → n + (p + q) ≤ m →
      g * arc k R (List.replicate i s) s (List.replicate p s ++ List.replicate q s.swap)
          (List.replicate r s.swap) j ∈ factored R P lam s 0 0 (i + p + 1) (q + r + 1)
  | 0, i, n, g, _, hgf, _ => by
    rw [Nat.add_zero] at hgf ⊢
    have h₁ := (BlockStep.cup (k := k) (R := R) (s := s) i (q + r)).mem_factored
      (P := P) (lam := lam)
    have h₂ := pow_mem_factored (dotAt_mem_factored (k := k) (R := R) (P := P) (lam := lam)
      (u := List.replicate i s) (q := s)
      (v := [s.swap] ++ List.replicate q s.swap ++ List.replicate r s.swap)
      (s := s) (a := i + 1) (b := q + r + 1)
      (by simp [twoBlock, List.replicate_succ' (n := i), ← List.replicate_append_replicate,
        List.replicate_succ (n := q + r)])) j
    have h₃ := chain_right_mem_factored (k := k) (R := R) (P := P) (lam := lam) (s := s)
      (a := i + 1) (n := q) (l := 0) (r := r) (b := q + r + 1) (by omega)
    have h₄ := mul_mem_factored hgf (mul_mem_factored (mul_mem_factored h₁ h₂) h₃)
    simp only [arc, List.replicate_succ' (n := i), List.replicate_zero, List.nil_append,
      List.append_nil, ← List.replicate_append_replicate, List.append_assoc] at h₄ ⊢
    exact h₄
  | p + 1, i, n, g, hgm, hgf, hn => by
    set u := List.replicate i s with hu
    set w := List.replicate p s ++ List.replicate q s.swap with hw
    set e := List.replicate r s.swap with he
    have ha : i + (p + 1) = i + 1 + p := by omega
    have e₁ : twoBlock s (i + (p + 1)) (q + r) = u ++ ([s] ++ w) ++ e := by
      simp [hu, hw, he, twoBlock, ← List.replicate_append_replicate, List.replicate_succ]
    have e₂ : u ++ ([s, s] ++ w ++ [s.swap]) ++ e =
        twoBlock s (i + (p + 1) + 1) (q + r + 1) := by
      rw [show i + (p + 1) + 1 = i + (p + 2) by omega, show q + r + 1 = q + (r + 1) by omega]
      simp [hu, hw, he, twoBlock, List.replicate_succ, List.replicate_add]
    have hstep : BlockStep k R s (i + (p + 1) + 1) (q + r + 1) (i + (p + 1) + 1) (q + r + 1)
        ((quiver R).whisker k u (w ++ [s.swap] ++ e) (crossing k R s s)) := by
      have h := BlockStep.crossLeft (k := k) (R := R) (s := s) (b := q + r + 1) (l := i) (r := p)
        (show i + 2 + p = i + (p + 1) + 1 by omega)
      rwa [show q + r + 1 = q + (r + 1) by omega, List.replicate_add, List.replicate_succ,
        show q + (r + 1) = q + r + 1 by omega,
        show List.replicate p s ++ (List.replicate q s.swap ++
          s.swap :: List.replicate r s.swap) = w ++ [s.swap] ++ e by simp [hw, he]] at h
    have h₁ := mul_arc_mem_factored hlow q r j p (i + 1) (ha ▸ hgm) (ha ▸ hgf) (by omega)
    rw [← ha] at h₁
    have h₂ := mul_mem_factored h₁ (hstep.mem_factored (P := P) (lam := lam))
    rw [e₁] at hgm
    have h₃ := hlow (i + (p + 1) + 1) (q + r + 1) (e₂ ▸ crossingBelow_mono (n := m)
      (by simp [hw]; omega) (mul_mem_crossingBelow_left hgm (whisker_mem_crossingBelow u e
        (whisker_arc_mul_crossing R P (lam + R.seqWeight e) s s w j))))
    have e₃ : g * arc k R u s (List.replicate (p + 1) s ++ List.replicate q s.swap) e j =
        g * arc k R (List.replicate (i + 1) s) s w e j *
            (quiver R).whisker k u (w ++ [s.swap] ++ e) (crossing k R s s) -
          g * (quiver R).whisker k u e
            ((quiver R).whisker k [s] [] (arc k R [] s w [] j) *
              (quiver R).whisker k [] (w ++ [s.swap]) (crossing k R s s) -
            arc k R [] s (s :: w) [] j) := by
      rw [arc_eq_whisker (List.replicate (i + 1) s), arc_eq_whisker u,
        List.replicate_succ' (n := i), List.replicate_succ (n := p), ← hu, List.cons_append, ← hw]
      simp [whisker_whisker, mul_sub, mul_assoc]
    rw [e₃]
    exact sub_mem h₂ h₃

variable (R P) in
/-- Diagrams from the empty sequence to two blocks are factored. -/
lemma crossingLE_nil_le_factored (lam : X) (m a b : ℕ) :
    crossingLE R P lam m [] (twoBlock s a b) ≤ factored R P lam s 0 0 a b := by
  induction m using Nat.strong_induction_on generalizing a b with
  | _ m ihm =>
    have hlow : ∀ a b, crossingBelow R P lam m [] (twoBlock s a b) ≤
        factored R P lam s 0 0 a b := by
      intro a b
      cases m with
      | zero => exact relations_le_factored (s := s) (a := 0) (b := 0)
      | succ m => exact ihm m (by omega) a b
    induction a using Nat.strong_induction_on generalizing b with
    | _ a iha =>
      refine (crossingLE_le_generated R P lam m _).trans (generated_le ?_ ?_)
      · intro j g hj hg
        generalize hz : twoBlock s a b = z at hg
        cases hg with
        | nil hc =>
          obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by simpa [twoBlock] using hz
          simpa using circles_mem_factored (R := R) (P := P) (lam := lam) (s := s) [] []
            (twoBlock_zero_zero (s := s)).symm hc
        | @insert u c e n g t j' h =>
          obtain ⟨i, p, q, r, rfl, rfl, rfl, rfl, rfl, rfl⟩ := exists_arc_eq hz.symm
          simp only [List.length_append, List.length_replicate] at hj
          have hz' : List.replicate i t ++ (List.replicate p t ++ List.replicate q t.swap) ++
              List.replicate r t.swap = twoBlock t (i + p) (q + r) := by
            simp [twoBlock, ← List.replicate_append_replicate]
          have hgm : g ∈ crossingLE R P lam n [] (twoBlock t (i + p) (q + r)) :=
            hz' ▸ h.mem_crossingLE
          have hgf : g ∈ factored R P lam t 0 0 (i + p) (q + r) :=
            iha (i + p) (by omega) _ (crossingLE_mono (by omega) hgm)
          have := mul_arc_mem_factored hlow q r j' p i hgm hgf (by omega)
          rwa [show i + 1 + p = i + p + 1 by omega, show q + 1 + r = q + r + 1 by omega]
      · exact relations_le_factored (s := s) (a := 0) (b := 0)

variable (R P) in
/-- Every combination of diagrams from the empty sequence to two blocks is factored. -/
theorem diagrams_nil_le_factored (lam : X) (a b : ℕ) :
    (quiver R).diagrams k [] (twoBlock s a b) ≤ factored R P lam s 0 0 a b := fun _ hg =>
  let ⟨m, hm⟩ := exists_mem_crossingLE (R := R) (P := P) (lam := lam) hg
  crossingLE_nil_le_factored R P lam m a b hm

end CategorifiedQuantumGroup

end Canon

end
