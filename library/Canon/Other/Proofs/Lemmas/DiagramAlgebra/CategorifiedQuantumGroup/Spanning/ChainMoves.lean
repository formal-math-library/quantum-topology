import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.NormalForm
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Lower
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.TripleCrossing

/-!
# Generators on top of a strand crossing others

A strand carried across others commutes, up to diagrams with fewer crossings, with dots and
crossings of the others and with dots on itself; a cap of two of the others removes two
crossings.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable [P.IsCyclic] {lam : X} {x x' : SignedSequence I}
  {e : (quiver R).DiagramAlgebra k} {n : ℕ}

variable (R P) in
/-- If a diagram commutes with the strand `r` crossing it, it commutes with that strand crossing
it and further strands on both sides. -/
lemma chain_natural [P.IsCyclic] (lam : X) (r : SignedIndex I)
    (c₁ c₂ : SignedSequence I)
    (he : ∀ mu, e ∈ crossingLE R P mu n x x')
    (h : ∀ mu, CongrBelow R P mu (x.length + n) ([r] ++ x) (x' ++ [r])
      (chain k R r x * (quiver R).whisker k [] [r] e)
      ((quiver R).whisker k [r] [] e * chain k R r x')) :
    CongrBelow R P lam ((c₁ ++ x ++ c₂).length + n) ([r] ++ c₁ ++ x ++ c₂) (c₁ ++ x' ++ c₂ ++ [r])
      (chain k R r (c₁ ++ x ++ c₂) * (quiver R).whisker k c₁ (c₂ ++ [r]) e)
      ((quiver R).whisker k ([r] ++ c₁) c₂ e * chain k R r (c₁ ++ x' ++ c₂)) := by
  have he' : e ∈ (quiver R).diagrams k x x' := crossingLE_le_diagrams (he lam)
  have hc₁ := chain_mem_crossingLE (k := k) (R := R) (P := P) r (lam + R.seqWeight (x ++ c₂)) c₁
  have hc₂ := chain_mem_crossingLE (k := k) (R := R) (P := P) r lam c₂
  -- the strands to the right of `x`
  have h₁ : CongrBelow R P lam ((x ++ c₂).length + n) ([r] ++ x ++ c₂) (x' ++ c₂ ++ [r])
      (chain k R r (x ++ c₂) * (quiver R).whisker k [] (c₂ ++ [r]) e)
      ((quiver R).whisker k [r] c₂ e * chain k R r (x' ++ c₂)) := by
    have hl : (quiver R).whisker k [] c₂ (chain k R r x) ∈
        crossingLE R P lam x.length ([r] ++ x ++ c₂) (x ++ [r] ++ c₂) := by
      simpa using whisker_mem_crossingLE (R := R) (P := P) [] c₂ (lam := lam) rfl
        (chain_mem_crossingLE (k := k) r _ x)
    have hr : (quiver R).whisker k x' [] (chain k R r c₂) ∈
        crossingLE R P lam c₂.length (x' ++ [r] ++ c₂) (x' ++ c₂ ++ [r]) := by
      simpa using whisker_mem_crossingLE (R := R) (P := P) x' [] (lam := lam) (mu := lam) (by simp)
          hc₂
    have s₁ : (presentation R P).Congr lam (x ++ [r] ++ c₂) (x' ++ c₂ ++ [r])
        ((quiver R).whisker k x [] (chain k R r c₂) * (quiver R).whisker k [] (c₂ ++ [r]) e)
        ((quiver R).whisker k [] ([r] ++ c₂) e * (quiver R).whisker k x' [] (chain k R r c₂)) := by
      simpa using (slide (S := presentation R P) (lam := lam) (u := []) (m := []) (v := [])
        he' (chain_mem (k := k) (R := R) r c₂)).symm
    have s₂ : CongrBelow R P lam (x.length + n) ([r] ++ x ++ c₂) (x' ++ [r] ++ c₂)
        ((quiver R).whisker k [] c₂ (chain k R r x * (quiver R).whisker k [] [r] e))
        ((quiver R).whisker k [] c₂ ((quiver R).whisker k [r] [] e * chain k R r x')) := by
      simpa using (h (lam + R.seqWeight c₂)).whisker [] c₂
    refine (CongrBelow.of_eq ?_).trans ((CongrBelow.of_congr
      (Congr.mul_left (crossingLE_le_diagrams hl) s₁)).trans ((CongrBelow.of_eq ?_).trans
        (((s₂.mul_right hr).mono (by simp; omega)).trans (CongrBelow.of_eq ?_))))
    · rw [chain_append, mul_assoc]
    · simp [whisker_whisker, mul_assoc]
    · simp [chain_append, whisker_whisker, mul_assoc]
  -- the strands to the left of `x`
  have hl : (quiver R).whisker k [] (x ++ c₂) (chain k R r c₁) ∈
      crossingLE R P lam c₁.length ([r] ++ c₁ ++ x ++ c₂) (c₁ ++ [r] ++ x ++ c₂) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] (x ++ c₂) (lam := lam) rfl hc₁
  have h₂ : CongrBelow R P lam ((x ++ c₂).length + n) (c₁ ++ [r] ++ x ++ c₂)
      (c₁ ++ x' ++ c₂ ++ [r])
      ((quiver R).whisker k c₁ [] (chain k R r (x ++ c₂) *
        (quiver R).whisker k [] (c₂ ++ [r]) e))
      ((quiver R).whisker k c₁ [] ((quiver R).whisker k [r] c₂ e * chain k R r (x' ++ c₂))) := by
    simpa [List.append_assoc] using h₁.whiskerLeft c₁
  have h₃ : (presentation R P).Congr lam ([r] ++ c₁ ++ x ++ c₂) (c₁ ++ [r] ++ x' ++ c₂)
      ((quiver R).whisker k [] (x ++ c₂) (chain k R r c₁) *
        (quiver R).whisker k (c₁ ++ [r]) c₂ e)
      ((quiver R).whisker k ([r] ++ c₁) c₂ e *
        (quiver R).whisker k [] (x' ++ c₂) (chain k R r c₁)) := by
    simpa using slide (S := presentation R P) (lam := lam) (u := []) (m := []) (v := c₂)
      (chain_mem (k := k) (R := R) r c₁) he'
  have hr : (quiver R).whisker k c₁ [] (chain k R r (x' ++ c₂)) ∈
      (quiver R).diagrams k (c₁ ++ [r] ++ x' ++ c₂) (c₁ ++ x' ++ c₂ ++ [r]) := by
    simpa using whisker_mem_diagrams c₁ [] (chain_mem (k := k) (R := R) r (x' ++ c₂))
  refine (CongrBelow.of_eq ?_).trans (((h₂.mono le_rfl).mul_left hl).mono (by simp; omega) |>.trans
    ((CongrBelow.of_eq ?_).trans ((CongrBelow.of_congr (h₃.mul_right hr)).trans
      (CongrBelow.of_eq ?_))))
  · simp [chain_append, whisker_whisker, List.append_assoc, mul_assoc]
  · simp [whisker_whisker, mul_assoc]
  · simp [chain_append, whisker_whisker, List.append_assoc, mul_assoc]

variable (R P lam) in
/-- A dot slides across a crossing strand. -/
lemma chain_natural_dot (r q : SignedIndex I) (c₁ c₂ : SignedSequence I) :
    CongrBelow R P lam (c₁ ++ [q] ++ c₂).length ([r] ++ c₁ ++ [q] ++ c₂) (c₁ ++ [q] ++ c₂ ++ [r])
      (chain k R r (c₁ ++ [q] ++ c₂) *
        (quiver R).whisker k c₁ (c₂ ++ [r]) (dotAt k R [] q []))
      ((quiver R).whisker k ([r] ++ c₁) c₂ (dotAt k R [] q []) *
        chain k R r (c₁ ++ [q] ++ c₂)) := by
  refine chain_natural (n := 0) R P lam r c₁ c₂ (fun mu => dotAt_mem_crossingLE [] q [] rfl)
    fun mu => ?_
  refine CongrBelow.symm (CongrBelow.of_sub_mem ?_ Nat.zero_lt_one)
  simpa [chain, dotAt, whisker_slice] using dot_crossing_right_mem R P mu r q

variable (R P lam) in
/-- A crossing slides across a crossing strand. -/
lemma chain_natural_crossing (r a b : SignedIndex I) (c₁ c₂ : SignedSequence I) :
    CongrBelow R P lam ((c₁ ++ [a, b] ++ c₂).length + 1) ([r] ++ c₁ ++ [a, b] ++ c₂)
      (c₁ ++ [b, a] ++ c₂ ++ [r])
      (chain k R r (c₁ ++ [a, b] ++ c₂) *
        (quiver R).whisker k c₁ (c₂ ++ [r]) (crossing k R a b))
      ((quiver R).whisker k ([r] ++ c₁) c₂ (crossing k R a b) *
        chain k R r (c₁ ++ [b, a] ++ c₂)) := by
  refine chain_natural (n := 1) R P lam r c₁ c₂ (fun mu => crossing_mem_crossingLE a b)
    fun mu => ?_
  refine CongrBelow.of_sub_mem (m := 2) ?_ (by simp)
  simpa [chain, whisker_whisker, mul_assoc] using triple_crossing_mem R P mu r a b

variable (R P lam) in
/-- A strand across two strands closed by a cap loses both crossings. -/
lemma chain_mul_cap_mem (r t : SignedIndex I) (c₁ c₂ : SignedSequence I) :
    chain k R r (c₁ ++ [t, t.swap] ++ c₂) *
        (quiver R).whisker k c₁ (c₂ ++ [r]) ((quiver R).slice k [] (Generator.cap t) []) ∈
      crossingLE R P lam (c₁.length + c₂.length) ([r] ++ c₁ ++ [t, t.swap] ++ c₂)
        (c₁ ++ c₂ ++ [r]) := by
  have hb : ∀ mu, chain k R r [t, t.swap] *
      (quiver R).slice k [] (Generator.cap t) [r] ∈ crossingLE R P mu 0 [r, t, t.swap] [r] := by
    intro mu
    have hX : (quiver R).whisker k [] [t.swap] (crossing k R r t) ∈
        (quiver R).diagrams k [r, t, t.swap] [t, r, t.swap] := by
      simpa using whisker_mem_diagrams [] [t.swap] (crossing_mem (k := k) (R := R) r t)
    have h₁ : (quiver R).whisker k [] [t.swap] (crossing k R r t * crossing k R t r) ∈
        crossingLE R P mu 0 [r, t, t.swap] [r, t, t.swap] := by
      simpa using whisker_mem_crossingLE (R := R) (P := P) [] [t.swap] (lam := mu) rfl
        (crossing_mul_crossing_mem R P (mu + R.seqWeight [t.swap]) r t)
    have h₂ : (quiver R).whisker k [] [t.swap] (crossing k R r t * crossing k R t r) *
        (quiver R).slice k [r] (Generator.cap t) [] ∈ crossingLE R P mu 0 [r, t, t.swap] [r] := by
      simpa using mul_mem_crossingLE h₁ (slice_mem_crossingLE (k := k) (R := R) (P := P) (lam := mu)
        (m := 0) [r] (Generator.cap t) [] (x := [r, t, t.swap]) (y := [r]) rfl rfl le_rfl)
    refine mem_crossingLE_of_congr h₂ ((Congr.of_eq ?_).trans
      ((Congr.mul_left (S := presentation R P) hX (cap_pitchfork R P mu r t).symm).trans
        (Congr.of_eq ?_)))
    · simp [chain, mul_assoc]
    · simp [mul_assoc]
  have hl : (quiver R).whisker k [] ([t, t.swap] ++ c₂) (chain k R r c₁) ∈
      crossingLE R P lam c₁.length ([r] ++ c₁ ++ [t, t.swap] ++ c₂)
        (c₁ ++ [r] ++ [t, t.swap] ++ c₂) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) [] ([t, t.swap] ++ c₂) (lam := lam) rfl
      (chain_mem_crossingLE (k := k) r _ c₁)
  have hm : (quiver R).whisker k c₁ c₂ (chain k R r [t, t.swap] *
      (quiver R).slice k [] (Generator.cap t) [r]) ∈
      crossingLE R P lam 0 (c₁ ++ [r] ++ [t, t.swap] ++ c₂) (c₁ ++ [r] ++ c₂) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) c₁ c₂ (lam := lam) rfl
      (hb (lam + R.seqWeight c₂))
  have hr : (quiver R).whisker k c₁ [] (chain k R r c₂) ∈
      crossingLE R P lam c₂.length (c₁ ++ [r] ++ c₂) (c₁ ++ c₂ ++ [r]) := by
    simpa using whisker_mem_crossingLE (R := R) (P := P) c₁ [] (lam := lam) (mu := lam) (by simp)
      (chain_mem_crossingLE (k := k) r lam c₂)
  have s : (presentation R P).Congr lam ([t, t.swap, r] ++ c₂) (c₂ ++ [r])
      ((quiver R).whisker k [t, t.swap] [] (chain k R r c₂) *
        (quiver R).slice k [] (Generator.cap t) (c₂ ++ [r]))
      ((quiver R).slice k [] (Generator.cap t) ([r] ++ c₂) * chain k R r c₂) := by
    simpa [Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (Generator.cap t)
        (chain_mem (k := k) (R := R) r c₂)).symm
  have hl' : (quiver R).whisker k [] ([t, t.swap] ++ c₂) (chain k R r c₁) *
      (quiver R).whisker k c₁ c₂ (chain k R r [t, t.swap]) ∈ (quiver R).diagrams k
        ([r] ++ c₁ ++ [t, t.swap] ++ c₂) (c₁ ++ [t, t.swap] ++ [r] ++ c₂) := by
    refine mul_mem_diagrams (crossingLE_le_diagrams hl) ?_
    simpa using whisker_mem_diagrams c₁ c₂ (chain_mem (k := k) (R := R) r [t, t.swap])
  refine mem_crossingLE_of_congr
    (by simpa using mul_mem_crossingLE (mul_mem_crossingLE hl hm) hr) ?_
  have s' : (presentation R P).Congr lam (c₁ ++ [t, t.swap] ++ [r] ++ c₂) (c₁ ++ c₂ ++ [r])
      ((quiver R).whisker k c₁ [] ((quiver R).whisker k [t, t.swap] [] (chain k R r c₂) *
        (quiver R).slice k [] (Generator.cap t) (c₂ ++ [r])))
      ((quiver R).whisker k c₁ [] ((quiver R).slice k [] (Generator.cap t) ([r] ++ c₂) *
        chain k R r c₂)) := by
    simpa using congr_whiskerLeft c₁ s
  refine (Congr.of_eq ?_).trans ((Congr.mul_left hl' s').trans (Congr.of_eq ?_))
  · simp only [chain_append, map_mul, whisker_whisker, whisker_slice, List.append_assoc, mul_assoc,
      List.nil_append, List.append_nil]
  · simp [whisker_slice, mul_assoc]

variable (R P) in
/-- A dot on a crossing strand slides back along it. -/
lemma chain_mul_dot (r : SignedIndex I) :
    ∀ (lam : X) (c : SignedSequence I), CongrBelow R P lam c.length ([r] ++ c) (c ++ [r])
      (chain k R r c * dotAt k R c r []) (dotAt k R [] r c * chain k R r c)
  | lam, [] => CongrBelow.of_eq (by simp [chain])
  | lam, q :: c => by
    have hX : (quiver R).whisker k [] c (crossing k R r q) ∈
        crossingLE R P lam 1 ([r, q] ++ c) ([q, r] ++ c) := by
      simpa using whisker_mem_crossingLE (R := R) (P := P) [] c (lam := lam) rfl
        (crossing_mem_crossingLE (k := k) r q)
    have hC : (quiver R).whisker k [q] [] (chain k R r c) ∈
        crossingLE R P lam c.length ([q, r] ++ c) (q :: c ++ [r]) := by
      simpa using whisker_mem_crossingLE (R := R) (P := P) [q] [] (lam := lam) (mu := lam) (by simp)
        (chain_mem_crossingLE (k := k) r lam c)
    have h₁ : CongrBelow R P lam c.length ([q, r] ++ c) (q :: c ++ [r])
        ((quiver R).whisker k [q] [] (chain k R r c * dotAt k R c r []))
        ((quiver R).whisker k [q] [] (dotAt k R [] r c * chain k R r c)) := by
      simpa using (chain_mul_dot r lam c).whiskerLeft [q]
    have h₂ : CongrBelow R P lam 1 ([r, q] ++ c) ([q, r] ++ c)
        ((quiver R).whisker k [] c (crossing k R r q * dotAt k R [q] r []))
        ((quiver R).whisker k [] c (dotAt k R [] r [q] * crossing k R r q)) := by
      have h := CongrBelow.symm (CongrBelow.of_sub_mem (n := 1)
        (dot_crossing_left_mem R P (lam + R.seqWeight c) r q) Nat.zero_lt_one)
      simpa using h.whisker [] c
    refine (CongrBelow.of_eq ?_).trans (((CongrBelow.mul_left hX h₁).mono (by simp; omega)).trans
      ((CongrBelow.of_eq ?_).trans (((h₂.mul_right hC).mono (by simp; omega)).trans
        (CongrBelow.of_eq ?_))))
    · simp [chain, dotAt, whisker_slice, mul_assoc]
    · simp [dotAt, whisker_slice, mul_assoc]
    · simp [chain, dotAt, whisker_slice, mul_assoc]

end CategorifiedQuantumGroup

end Canon
