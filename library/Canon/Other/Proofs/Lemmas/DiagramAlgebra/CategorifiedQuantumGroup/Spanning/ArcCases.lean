import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Pieces

/-!
# A piece on top of the top arc

One lemma for each position of a dot, crossing or cap relative to the two legs of the top arc of
generated diagrams. Each says that the result is again generated, assuming that diagrams with
fewer crossings and pieces on shorter boundaries are.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

variable [P.IsCyclic] {lam : X} {m n : ℕ}
  {u c e x y l r : SignedSequence I}
  {g a b : (quiver R).DiagramAlgebra k}

section Slide

variable {p : (quiver R).DiagramAlgebra k} {c' : ℕ}

omit [P.IsCyclic] in
/-- A piece to the left of the top arc slides below it. -/
lemma mul_piece_left_mem_generated (a : SignedSequence I) (s : SignedIndex I) (j : ℕ)
    (hz : PieceClosed R P lam m (l ++ x ++ a ++ c ++ e))
    (hg : ArcDiagram k R (l ++ x ++ a ++ c ++ e) n g) (hp : Piece k R x y c' p)
    (hn : n + c.length + c' ≤ m) :
    g * arc k R (l ++ x ++ a) s c e j *
        (quiver R).whisker k l (a ++ [s] ++ c ++ [s.swap] ++ e) p ∈
      generated R P lam (n + c.length + c') (l ++ y ++ a ++ [s] ++ c ++ [s.swap] ++ e) := by
  have hgm := crossingLE_le_diagrams (hg.mem_crossingLE (R := R) (P := P) (lam := lam))
  have h₁ : g * (quiver R).whisker k l (a ++ c ++ e) p ∈
      generated R P lam (n + c') (l ++ y ++ a ++ c ++ e) := by
    simpa using hz (hg.mem_generated le_rfl) (l := l) (r := a ++ c ++ e) hp (by simp) (by omega)
  have h₂ := mul_arc_mem_generated (m := n + c.length + c') s j (u := l ++ y ++ a)
    (c := c) (e := e) h₁ (by omega)
  have hs : (presentation R P).Congr lam (l ++ x ++ a ++ c ++ e)
      (l ++ y ++ a ++ [s] ++ c ++ [s.swap] ++ e)
      (arc k R (l ++ x ++ a) s c e j *
        (quiver R).whisker k l (a ++ [s] ++ c ++ [s.swap] ++ e) p)
      ((quiver R).whisker k l (a ++ c ++ e) p * arc k R (l ++ y ++ a) s c e j) := by
    rw [arc_eq_whisker (l ++ x ++ a), arc_eq_whisker (l ++ y ++ a)]
    simpa using (slide (S := presentation R P) (lam := lam) (u := l) (m := a) (v := e)
      hp.mem_diagrams (arc_mem (k := k) (R := R) [] s c [] j)).symm
  refine mem_generated_of_congr (by simpa [mul_assoc] using h₂) ?_
  simpa [mul_assoc] using Congr.mul_left hgm (by simpa using hs)

omit [P.IsCyclic] in
/-- A piece to the right of the top arc slides below it. -/
lemma mul_piece_right_mem_generated (a : SignedSequence I) (s : SignedIndex I) (j : ℕ)
    (hz : PieceClosed R P lam m (u ++ c ++ a ++ x ++ r))
    (hg : ArcDiagram k R (u ++ c ++ a ++ x ++ r) n g) (hp : Piece k R x y c' p)
    (hn : n + c.length + c' ≤ m) :
    g * arc k R u s c (a ++ x ++ r) j *
        (quiver R).whisker k (u ++ [s] ++ c ++ [s.swap] ++ a) r p ∈
      generated R P lam (n + c.length + c') (u ++ [s] ++ c ++ [s.swap] ++ a ++ y ++ r) := by
  have hgm := crossingLE_le_diagrams (hg.mem_crossingLE (R := R) (P := P) (lam := lam))
  have h₁ : g * (quiver R).whisker k (u ++ c ++ a) r p ∈
      generated R P lam (n + c') (u ++ c ++ (a ++ y ++ r)) := by
    simpa using hz (hg.mem_generated le_rfl) (l := u ++ c ++ a) (r := r) hp (by simp) (by omega)
  have h₂ := mul_arc_mem_generated (m := n + c.length + c') s j h₁ (by omega)
  have hs : (presentation R P).Congr lam (u ++ c ++ a ++ x ++ r)
      (u ++ [s] ++ c ++ [s.swap] ++ a ++ y ++ r)
      (arc k R u s c (a ++ x ++ r) j *
        (quiver R).whisker k (u ++ [s] ++ c ++ [s.swap] ++ a) r p)
      ((quiver R).whisker k (u ++ c ++ a) r p * arc k R u s c (a ++ y ++ r) j) := by
    rw [arc_eq_whisker u s c (a ++ x ++ r), arc_eq_whisker u s c (a ++ y ++ r)]
    simpa using slide (S := presentation R P) (lam := lam) (u := u) (m := a) (v := r)
      (arc_mem (k := k) (R := R) [] s c [] j) hp.mem_diagrams
  refine mem_generated_of_congr (by simpa [mul_assoc] using h₂) ?_
  simpa [mul_assoc] using Congr.mul_left hgm (by simpa using hs)

end Slide

/-- A dot on the left leg of the top arc. -/
lemma mul_dot_leg_left_mem_generated (s : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ c ++ e)) :
    g * arc k R u s c e j * dotAt k R u s (c ++ [s.swap] ++ e) ∈
      generated R P lam (n + c.length) (u ++ [s] ++ c ++ [s.swap] ++ e) := by
  refine mem_generated_of_congr (mul_arc_mem_generated s (j + 1) hg le_rfl) ?_
  rw [mul_assoc]
  refine Congr.mul_left (generated_le_diagrams hg) ?_
  rw [arc_eq_whisker u s c e j, arc_eq_whisker u s c e (j + 1)]
  simpa [dotAt, whisker_slice] using
    (arc_mul_dot_left R P (lam + R.seqWeight e) s c j).whisker u e

section Step

variable (hlow : ∀ N ≤ m, ∀ z, crossingBelow R P lam N [] z ≤ generated R P lam N z)
include hlow

omit [P.IsCyclic] in
/-- Fewer crossings on top of generated diagrams give generated diagrams. -/
lemma mul_crossingBelow_mem_generated {i N : ℕ} (hg : g ∈ generated R P lam n (u ++ c ++ e))
    (ha : a ∈ crossingBelow R P (lam + R.seqWeight e) i c y) (hN : n + i ≤ N) (hm : N ≤ m) :
    g * (quiver R).whisker k u e a ∈ generated R P lam N (u ++ y ++ e) :=
  hlow N hm _ (crossingBelow_mono hN
    (mul_mem_crossingBelow_left (generated_le_crossingLE hg) (whisker_mem_crossingBelow u e ha)))

omit [P.IsCyclic] in
/-- Congruence modulo fewer crossings may be used on top of generated diagrams. -/
lemma mem_generated_of_congrBelow {i N : ℕ} (hg : g ∈ generated R P lam n (u ++ c ++ e))
    (h : CongrBelow R P (lam + R.seqWeight e) i c y a b) (hN : n + i ≤ N) (hm : N ≤ m)
    (hb : g * (quiver R).whisker k u e b ∈ generated R P lam N (u ++ y ++ e)) :
    g * (quiver R).whisker k u e a ∈ generated R P lam N (u ++ y ++ e) := by
  simpa [map_sub, mul_sub] using add_mem (mul_crossingBelow_mem_generated hlow hg h hN hm) hb


/-- A piece between the legs of the top arc that commutes with a crossing strand. -/
lemma mul_piece_inside_mem_generated {p : (quiver R).DiagramAlgebra k} {c' : ℕ}
    (d d' : SignedSequence I) (s : SignedIndex I) (j : ℕ)
    (hz : PieceClosed R P lam m (u ++ d ++ x ++ d' ++ e)) (hxy : y.length = x.length)
    (hg : g ∈ generated R P lam n (u ++ (d ++ x ++ d') ++ e)) (hp : Piece k R x y c' p)
    (hnat : CongrBelow R P (lam + R.seqWeight e) ((d ++ x ++ d').length + c')
      ([s.swap] ++ d ++ x ++ d') (d ++ y ++ d' ++ [s.swap])
      (chain k R s.swap (d ++ x ++ d') * (quiver R).whisker k d (d' ++ [s.swap]) p)
      ((quiver R).whisker k ([s.swap] ++ d) d' p * chain k R s.swap (d ++ y ++ d')))
    (hn : n + (d ++ x ++ d').length + c' ≤ m) :
    g * arc k R u s (d ++ x ++ d') e j *
        (quiver R).whisker k (u ++ [s] ++ d) (d' ++ [s.swap] ++ e) p ∈
      generated R P lam (n + (d ++ x ++ d').length + c')
        (u ++ ([s] ++ d ++ y ++ d' ++ [s.swap]) ++ e) := by
  have h₁ : g * (quiver R).whisker k (u ++ d) (d' ++ e) p ∈
      generated R P lam (n + c') (u ++ (d ++ y ++ d') ++ e) := by
    have hg' : g ∈ generated R P lam n (u ++ d ++ x ++ d' ++ e) := by simpa using hg
    simpa using hz hg' (l := u ++ d) (r := d' ++ e) hp (by simp) (by omega)
  have h₂ := mul_arc_mem_generated (m := n + (d ++ x ++ d').length + c') s j h₁
    (by simp [hxy]; omega)
  have h₃ := mem_generated_of_congrBelow hlow hg
    (arc_natural R P (lam + R.seqWeight e) s j d d' hp.mem_diagrams hnat)
    (N := n + (d ++ x ++ d').length + c') (by omega) hn
    (by rw [arc_eq_whisker u s (d ++ y ++ d')] at h₂
        simpa [whisker_whisker, mul_assoc] using h₂)
  rw [arc_eq_whisker u s (d ++ x ++ d')]
  simpa [whisker_whisker, mul_assoc] using h₃

/-- A dot on the right leg of the top arc. -/
lemma mul_dot_leg_right_mem_generated (s : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ c ++ e)) (hn : n + c.length ≤ m) :
    g * arc k R u s c e j * dotAt k R (u ++ [s] ++ c) s.swap e ∈
      generated R P lam (n + c.length) (u ++ [s] ++ c ++ [s.swap] ++ e) := by
  have h₁ := mul_arc_mem_generated (m := n + c.length) s (j + 1) hg le_rfl
  have h₂ := mem_generated_of_congrBelow hlow hg
    (arc_mul_dot_right R P (lam + R.seqWeight e) s c j) le_rfl hn
    (by simpa [arc_eq_whisker u] using h₁)
  rw [arc_eq_whisker u]
  simpa [dotAt, whisker_slice, mul_assoc] using h₂

/-- A crossing of the left leg with the strand to its left. -/
lemma mul_crossing_outer_left_mem_generated (q s : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ ([q] ++ c) ++ e)) (hn : n + c.length + 1 ≤ m) :
    g * arc k R (u ++ [q]) s c e j *
        (quiver R).whisker k u (c ++ [s.swap] ++ e) (crossing k R q s) ∈
      generated R P lam (n + c.length + 1) (u ++ ([s, q] ++ c ++ [s.swap]) ++ e) := by
  have h₁ := mul_arc_mem_generated (m := n + c.length + 1) s j hg (by simp; omega)
  have h₂ := mem_generated_of_congrBelow hlow hg
    (whisker_arc_mul_crossing R P (lam + R.seqWeight e) q s c j)
    (N := n + c.length + 1) (by omega) hn
    (by simpa [arc_eq_whisker u] using h₁)
  rw [arc_eq_whisker]
  simpa [whisker_whisker, mul_assoc] using h₂

/-- A crossing of the left leg with the first strand between the legs. -/
lemma mul_crossing_head_mem_generated (s q : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ ([q] ++ c) ++ e)) (hn : n + (c.length + 1) + 1 ≤ m) :
    g * arc k R u s (q :: c) e j *
        (quiver R).whisker k u (c ++ [s.swap] ++ e) (crossing k R s q) ∈
      generated R P lam (n + (c.length + 1) + 1) (u ++ ([q, s] ++ c ++ [s.swap]) ++ e) := by
  have h := mul_crossingBelow_mem_generated hlow hg
    (arc_mul_crossing_head R P (lam + R.seqWeight e) s q c j)
    (N := n + (c.length + 1) + 1) (by omega) hn
  rw [arc_eq_whisker]
  simpa [whisker_whisker, mul_assoc] using h

/-- A crossing of the two legs of the top arc. -/
lemma mul_crossing_legs_mem_generated (s : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ [] ++ e)) (hn : n + 1 ≤ m) :
    g * arc k R u s [] e j * (quiver R).whisker k u e (crossing k R s s.swap) ∈
      generated R P lam (n + 1) (u ++ [s.swap, s] ++ e) := by
  have h := mul_crossingBelow_mem_generated hlow hg
    (arc_nil_mul_crossing R P (lam + R.seqWeight e) s j) (N := n + 1) le_rfl hn
  rw [arc_eq_whisker]
  simpa [mul_assoc] using h

/-- A crossing of the right leg with the last strand between the legs. -/
lemma mul_crossing_last_mem_generated (s q : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ (c ++ [q]) ++ e)) (hn : n + (c.length + 1) + 1 ≤ m) :
    g * arc k R u s (c ++ [q]) e j *
        (quiver R).whisker k (u ++ [s] ++ c) e (crossing k R q s.swap) ∈
      generated R P lam (n + (c.length + 1) + 1) (u ++ ([s] ++ c ++ [s.swap, q]) ++ e) := by
  have h := mul_crossingBelow_mem_generated hlow hg
    (crossingLE_le_crossingBelow (Nat.lt_succ_self _)
      (arc_mul_crossing_last R P (lam + R.seqWeight e) s q c j))
    (N := n + (c.length + 1) + 1) (by omega) hn
  rw [arc_eq_whisker]
  simpa [whisker_whisker, mul_assoc] using h

omit hlow [P.IsCyclic] in
/-- A crossing of the right leg with the strand to its right. -/
lemma mul_crossing_outer_right_mem_generated (s q : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ (c ++ [q]) ++ e)) :
    g * arc k R u s c ([q] ++ e) j *
        (quiver R).whisker k (u ++ [s] ++ c) e (crossing k R s.swap q) ∈
      generated R P lam (n + c.length + 1) (u ++ [s] ++ (c ++ [q]) ++ [s.swap] ++ e) := by
  have h := mul_arc_mem_generated (m := n + c.length + 1) s j hg (by simp; omega)
  rw [arc_eq_whisker u s (c ++ [q]) e, arc_append_singleton] at h
  rw [arc_eq_whisker u s c ([q] ++ e)]
  simpa [whisker_whisker, mul_assoc] using h

omit hlow in
/-- A cap joining the left leg to the strand on its left. -/
lemma mul_cap_outer_left_mem_generated (t : SignedIndex I) (j : ℕ)
    (hz : ∀ z, z.length = (u ++ [t] ++ c ++ e).length → PieceClosed R P lam m z)
    (hg : g ∈ generated R P lam n (u ++ [t] ++ c ++ e)) (hn : n + c.length ≤ m) :
    g * arc k R (u ++ [t]) t.swap c e j *
        (quiver R).slice k u (Generator.cap t) (c ++ [t] ++ e) ∈
      generated R P lam (n + c.length) (u ++ c ++ [t] ++ e) := by
  have h₁ := (hz _ rfl).mul_dot_pow (n := n) u t (c ++ e) (by simp) hg (by omega) j
  have h₂ := mul_chain_mem_generated hz t c e u rfl h₁ hn
  have h₃ : (presentation R P).Congr lam (u ++ [t] ++ c ++ e) (u ++ c ++ [t] ++ e)
      ((quiver R).whisker k u e ((quiver R).whisker k [t] [] (arc k R [] t.swap c [] j) *
        (quiver R).slice k [] (Generator.cap t) (c ++ [t])))
      ((quiver R).whisker k u e (dotAt k R [] t c ^ j * chain k R t c)) := by
    simpa using (whisker_arc_mul_cap_left R P (lam + R.seqWeight e) t c j).whisker u e
  refine mem_generated_of_congr h₂ ?_
  rw [arc_eq_whisker]
  simpa [dotAt, whisker_slice, whisker_whisker, mul_assoc] using
    Congr.mul_left (generated_le_diagrams hg) h₃

/-- A cap joining the left leg to the first strand between the legs. -/
lemma mul_cap_head_mem_generated (s : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ ([s.swap] ++ c) ++ e)) (hn : n + (c.length + 1) ≤ m) :
    g * arc k R u s (s.swap :: c) e j *
        (quiver R).slice k u (Generator.cap s) (c ++ [s.swap] ++ e) ∈
      generated R P lam (n + (c.length + 1)) (u ++ (c ++ [s.swap]) ++ e) := by
  have h := mul_crossingBelow_mem_generated hlow hg
    (crossingLE_le_crossingBelow (Nat.lt_succ_self _)
      (arc_mul_cap_head R P (lam + R.seqWeight e) s c j))
    (N := n + (c.length + 1)) (by omega) hn
  rw [arc_eq_whisker]
  simpa [whisker_slice, mul_assoc] using h

omit hlow in
/-- A cap closing the top arc. -/
lemma mul_cap_legs_mem_generated (s : SignedIndex I) (j : ℕ)
    (hz : ∀ z, z.length = (u ++ e).length → PieceClosed R P lam m z)
    (hg : g ∈ generated R P lam n (u ++ e)) (hn : n ≤ m) :
    g * arc k R u s [] e j * (quiver R).slice k u (Generator.cap s) e ∈
      generated R P lam n (u ++ e) := by
  have h := mul_circles_mem_generated hz hn e u rfl hg (circle_mem_circles s j)
  simpa [arc, chain, circle, dotAt, whisker_slice, mul_assoc] using h

/-- A cap on two strands between the legs. -/
lemma mul_cap_inside_mem_generated (d d' : SignedSequence I) (s t : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ (d ++ [t, t.swap] ++ d') ++ e))
    (hn : n + (d.length + d'.length + 2) ≤ m) :
    g * arc k R u s (d ++ [t, t.swap] ++ d') e j *
        (quiver R).slice k (u ++ [s] ++ d) (Generator.cap t) (d' ++ [s.swap] ++ e) ∈
      generated R P lam (n + (d.length + d'.length + 2))
        (u ++ ([s] ++ d ++ d' ++ [s.swap]) ++ e) := by
  have h := mul_crossingBelow_mem_generated hlow hg
    (crossingLE_le_crossingBelow (Nat.lt_succ_self _)
      (arc_mul_cap_inside R P (lam + R.seqWeight e) s t d d' j))
    (N := n + (d.length + d'.length + 2)) (by omega) hn
  rw [arc_eq_whisker]
  simpa [whisker_slice, mul_assoc] using h

/-- A cap joining the last strand between the legs to the right leg. -/
lemma mul_cap_last_mem_generated (s : SignedIndex I) (j : ℕ)
    (hg : g ∈ generated R P lam n (u ++ (c ++ [s]) ++ e)) (hn : n + (c.length + 1) ≤ m) :
    g * arc k R u s (c ++ [s]) e j *
        (quiver R).slice k (u ++ [s] ++ c) (Generator.cap s) e ∈
      generated R P lam (n + (c.length + 1)) (u ++ ([s] ++ c) ++ e) := by
  have h := mul_crossingBelow_mem_generated hlow hg
    (crossingLE_le_crossingBelow (Nat.lt_succ_self _)
      (arc_mul_cap_last R P (lam + R.seqWeight e) s c j))
    (N := n + (c.length + 1)) (by omega) hn
  rw [arc_eq_whisker]
  simpa [whisker_slice, mul_assoc] using h

omit hlow in
/-- A cap joining the right leg to the strand on its right. -/
lemma mul_cap_outer_right_mem_generated (s : SignedIndex I) (j : ℕ)
    (hz : ∀ z, z.length = (u ++ c ++ [s] ++ e).length → PieceClosed R P lam m z)
    (hg : g ∈ generated R P lam n (u ++ c ++ [s] ++ e)) (hn : n + c.length ≤ m) :
    g * arc k R u s c ([s] ++ e) j *
        (quiver R).slice k (u ++ [s] ++ c) (Generator.cap s.swap) e ∈
      generated R P lam (n + c.length) (u ++ [s] ++ c ++ e) := by
  have h₁ := mul_chainLeft_mem_generated hz s c e u rfl hg hn
  have h₂ := (hz (u ++ [s] ++ c ++ e) (by simp; omega)).mul_dot_pow u s (c ++ e) (by simp) h₁ hn
    j
  have h₃ : (presentation R P).Congr lam (u ++ c ++ [s] ++ e) (u ++ [s] ++ c ++ e)
      ((quiver R).whisker k u e ((quiver R).whisker k [] [s] (arc k R [] s c [] j) *
        (quiver R).slice k ([s] ++ c) (Generator.cap s.swap) []))
      ((quiver R).whisker k u e (chainLeft k R s c * dotAt k R [] s c ^ j)) := by
    simpa using (whisker_arc_mul_cap_right R P (lam + R.seqWeight e) s c j).whisker u e
  refine mem_generated_of_congr h₂ ?_
  rw [arc_eq_whisker]
  simpa [dotAt, whisker_slice, whisker_whisker, mul_assoc] using
    Congr.mul_left (generated_le_diagrams hg) h₃

end Step

end CategorifiedQuantumGroup

end Canon
