import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Height
import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Triangulation.Walk

/-!
# Descent to the Farey tessellation

An edge without two different faces has a positive change of weight. If no flip lowers the weight,
the triangles are locally convex, hence no cusp has negative excess over any of them, and every
chord is a Farey edge.

## Main results

* `Canon.Farey.Triangulation.exists_descending`
-/

namespace Canon.FareyCusp

/-- Words keep the lengths of chords. -/
lemma abs_det_smul (g : ModularWord) (a b : FareyCusp) : |det (g • a) (g • b)| = |det a b| := by
  obtain ⟨m, hm⟩ := ModularWord.exists_matrix g
  obtain ⟨e, f, he, hf, h, -⟩ := exists_det_smul m a b
  rw [hm, hm, h, abs_mul]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with rfl | rfl <;>
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hf with rfl | rfl <;> simp

/-- The excess vanishes at the first corner. -/
lemma excess_self (a b c : FareyCusp) : excess a b c a = 0 := by
  simp only [excess, turn, det]; ring

end Canon.FareyCusp

namespace Canon.Farey.Triangulation

open FareyCusp

variable {I : Type*} {G : I → Subgroup ModularWord} {P : Triangulation G}

/-- The change of weight at the square of a dart. -/
noncomputable def Dart.delta (x : P.Dart) : ℤ := flipDelta x.src x.rev.apex x.dst x.apex

/-- Where the same face is on both sides of a dart, the change of weight of its square is
positive. -/
lemma Dart.delta_pos_of_faceAt_eq (x : P.Dart) (h : P.faceAt x = P.faceAt x.rev) : 0 < x.delta := by
  have q₁ : sbtw x.src x.rev.apex x.dst := sbtw_cyclic_left x.rev.isTriangle.1
  have q₂ : sbtw x.src x.dst x.apex := x.isTriangle.1
  have key := flipDelta_mul_abs_det q₁ q₂
  obtain ⟨nab, nbc, nca⟩ := ne_of_sbtw q₁
  obtain ⟨-, ncd, nda⟩ := ne_of_sbtw q₂
  have pos : ∀ {p q : FareyCusp}, p ≠ q → 0 < |det p q| := fun h =>
    abs_pos.2 (det_ne_zero_iff.2 h)
  have hx := pos nca.symm
  have hp := pos nab
  have hq := pos nbc
  refine pos_of_mul_pos_right (a := |det x.src x.dst|) ?_ hx.le
  rw [Dart.delta, key]
  have sw : ∀ p q : FareyCusp, |det p q| = |det q p| := fun p q => by rw [det_swap q p, abs_neg]
  rcases faceAt_eq_iff.1 h with e | e | e <;> obtain ⟨-, g, hg, e₁, e₂⟩ := mkDart_eq_iff.1 e
  · have e₃ : g • x.rev.apex = x.apex :=
      Dart.Rel.smul_apex (x := x.rev) (y := x) rfl hg e₁ e₂
    change g • x.dst = x.src at e₁
    change g • x.src = x.dst at e₂
    have hedge : |det x.src x.dst| = 1 := by
      rcases P.halfTurn x.idx g hg _ _ x.chord e₂ e₁ with k | k <;> simp [k]
    have r₁ : |det x.src x.rev.apex| = |det x.dst x.apex| := by
      rw [← abs_det_smul g x.src x.rev.apex, e₂, e₃]
    have r₂ : |det x.rev.apex x.dst| = |det x.apex x.src| := by
      rw [← abs_det_smul g x.rev.apex x.dst, e₁, e₃]
    rw [← r₁, ← r₂, hedge]
    have h₁ : 0 < |det x.src x.rev.apex| ^ 2 + |det x.rev.apex x.dst| ^ 2 - 1 ^ 2 := by nlinarith
    positivity
  · have e₃ : g • x.rev.apex = x.src :=
      (Dart.Rel.smul_apex (x := x.rev) (y := x.next) rfl hg e₁ e₂).trans x.apex_next
    change g • x.dst = x.dst at e₁
    change g • x.src = x.apex at e₂
    have r₁ : |det x.src x.rev.apex| = |det x.apex x.src| := by
      rw [← abs_det_smul g x.src x.rev.apex, e₂, e₃]
    have r₂ : |det x.rev.apex x.dst| = |det x.src x.dst| := by
      rw [← abs_det_smul g x.rev.apex x.dst, e₁, e₃]
    have r₃ := abs_det_smul g x.dst x.src
    rw [e₁, e₂, sw x.dst x.src] at r₃
    rw [← r₁, r₂, r₃]
    ring_nf
    positivity
  · have e₃ : g • x.rev.apex = x.dst :=
      (Dart.Rel.smul_apex (x := x.rev) (y := x.next.next) rfl hg e₁ e₂).trans x.next.apex_next
    rw [x.next_next_eq] at e₁ e₂
    change g • x.dst = x.apex at e₁
    change g • x.src = x.src at e₂
    have r₁ : |det x.src x.rev.apex| = |det x.src x.dst| := by
      rw [← abs_det_smul g x.src x.rev.apex, e₂, e₃]
    have r₂ : |det x.rev.apex x.dst| = |det x.dst x.apex| := by
      rw [← abs_det_smul g x.rev.apex x.dst, e₁, e₃]
    have r₃ := abs_det_smul g x.dst x.src
    rw [e₁, e₂, sw x.dst x.src] at r₃
    rw [r₁, ← r₂, r₃]
    ring_nf
    positivity

/-- Where no flip descends, a cusp beyond a dart has no negative excess over its triangle. -/
lemma excess_nonneg_of_sbtw (hd : ∀ x : P.Dart, 0 ≤ x.delta) (w : P.Dart) (z : FareyCusp)
    (hz : sbtw w.src z w.dst) : 0 ≤ excess w.src w.dst w.apex z := by
  -- the excess over a triangle from that over its neighbour
  have key : ∀ x : P.Dart, sbtw x.dst z x.src → 0 ≤ excess x.src x.dst x.apex z →
      0 ≤ excess x.dst x.src x.rev.apex z := fun x hz h => by
    rw [← excess_rotate x.dst x.src x.rev.apex]
    exact excess_nonneg_of_neighbour (sbtw_cyclic_left x.rev.isTriangle.1) x.isTriangle.1
      (sbtw_cyclic_right hz) (hd x) h
  refine induction_beyond (motive := fun w => 0 ≤ excess w.src w.dst w.apex z) (fun x hz e => ?_)
    (fun x hz _ ih => key x hz ?_) (fun x hz _ ih => key x hz ?_) w hz
  · refine key x hz ?_
    rw [← e, excess_rotate x.apex x.src x.dst]
    exact (excess_self x.apex x.src x.dst).ge
  · rw [show x.next.apex = x.src from x.apex_next] at ih
    exact (excess_rotate x.src x.dst x.apex z) ▸ ih
  · rw [show x.next.next.apex = x.dst from x.next.apex_next, x.next_next_eq] at ih
    rw [← excess_rotate x.src x.dst x.apex, ← excess_rotate x.dst x.apex x.src]
    exact ih

/-- Where no flip descends, no cusp has negative excess over any triangle. -/
lemma excess_nonneg (hd : ∀ x : P.Dart, 0 ≤ x.delta) (x : P.Dart) (z : FareyCusp) :
    0 ≤ excess x.src x.dst x.apex z := by
  obtain ⟨n₁, n₂, n₃⟩ := ne_of_sbtw x.isTriangle.1
  by_cases h₁ : z = x.src
  · subst h₁; exact (excess_self _ _ _).ge
  by_cases h₂ : z = x.dst
  · subst h₂; rw [← excess_rotate x.src x.dst x.apex]; exact (excess_self _ _ _).ge
  by_cases h₃ : z = x.apex
  · subst h₃
    rw [← excess_rotate x.src x.dst x.apex, ← excess_rotate x.dst x.apex x.src]
    exact (excess_self _ _ _).ge
  rcases sbtw_or_sbtw n₁ h₁ h₂ with h | h
  · exact excess_nonneg_of_sbtw hd x z h
  rcases sbtw_or_sbtw n₂ h₂ h₃ with h' | h'
  · have := excess_nonneg_of_sbtw hd x.next z h'
    rw [show x.next.apex = x.src from x.apex_next] at this
    exact (excess_rotate x.src x.dst x.apex z) ▸ this
  rcases sbtw_or_sbtw n₃ h₃ h₁ with h'' | h''
  · have := excess_nonneg_of_sbtw hd x.next.next z (by rw [x.next_next_eq]; exact h'')
    rw [show x.next.next.apex = x.dst from (x.next.apex_next).trans rfl, x.next_next_eq] at this
    rw [← excess_rotate x.src x.dst x.apex, ← excess_rotate x.dst x.apex x.src]
    exact this
  · exact absurd (sbtw_cyclic_right (sbtw_trans_right (sbtw_cyclic_left h')
      (sbtw_cyclic_left h''))) (sbtw_asymm h)

/-- If some chord is no Farey edge, some flip lowers the weight. -/
theorem exists_descending {i : I} {a b : FareyCusp} (h : P.chord i a b) (hab : ¬IsEdge a b) :
    ∃ x : P.Dart, P.faceAt x ≠ P.faceAt x.rev ∧ x.delta < 0 := by
  by_contra hn
  simp only [not_exists, not_and, not_lt] at hn
  have hd : ∀ x : P.Dart, 0 ≤ x.delta := fun x => by
    by_cases hf : P.faceAt x = P.faceAt x.rev
    · exact (x.delta_pos_of_faceAt_eq hf).le
    · exact hn x hf
  exact hab (isEdge_of_forall_excess_nonneg
    (Dart.isTriangle (⟨i, a, b, h⟩ : P.Dart)).1 fun z => excess_nonneg hd ⟨i, a, b, h⟩ z)

end Canon.Farey.Triangulation
