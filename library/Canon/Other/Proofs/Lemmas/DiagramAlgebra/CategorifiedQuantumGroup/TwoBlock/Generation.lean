import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.TwoBlock.Base

/-!
# Diagrams between two blocks are composites of elementary moves

The first or the last strand of the bottom boundary is bent to the top and carried to where the
blocks meet. Each time it passes an opposite strand the decomposition of such a pair leaves, apart
from the passage, terms through a cap, which are diagrams between shorter boundaries.

## Main results

* `Canon.CategorifiedQuantumGroup.diagrams_le_factored`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation SignedIndex
open GradedTwoQuiver hiding degree source target

variable {lam : X} {s : SignedIndex I} {u v : SignedSequence I}
  {g : (quiver R).DiagramAlgebra k}

variable (R P) in
/-- The endomorphisms of the pair `(-s, s)` through a cap, with circles and dots on the right leg of
the cup on top. -/
def pairSpan (lam : X) (s : SignedIndex I) : Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {g | ∃ e ∈ (quiver R).diagrams k [s.swap, s] [s.swap, s],
      ∃ b ∈ circles k R, ∃ j : ℕ, g = e * (quiver R).slice k [] (Generator.cap s.swap) [] * b *
        ((quiver R).slice k [] (Generator.cup s.swap) [] * dotAt k R [s.swap] s [] ^ j)} ⊔
    (presentation R P).relations lam [s.swap, s] [s.swap, s]

/-- A composite through a cap, circles modulo relations and a dotted cup is in `pairSpan`. -/
lemma mem_pairSpan {e b : (quiver R).DiagramAlgebra k}
    (he : e ∈ (quiver R).diagrams k [s.swap, s] [s.swap, s]) (hb : b ∈ circleSpan R P lam)
    (j : ℕ) :
    e * (quiver R).slice k [] (Generator.cap s.swap) [] * b *
      ((quiver R).slice k [] (Generator.cup s.swap) [] * dotAt k R [s.swap] s [] ^ j) ∈
        pairSpan R P lam s := by
  obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.1 hb
  rw [mul_add, add_mul]
  refine add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨e, he, c, hc, j, rfl⟩))
    (Submodule.mem_sup_right (mul_mem_relations_right (y := [])
      (mul_mem_relations_left (mul_mem_diagrams he ?_) hr) ?_))
  · exact slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])
  · exact mul_mem_diagrams (slice_mem_diagrams_of_eq (y := [s.swap, s]) _ _ _
      (by simp [Generator.source]) (by simp [Generator.target]))
      (pow_dotAt_mem_diagrams [s.swap] s [] j)

variable [P.IsCyclic]

omit [P.IsCyclic] in
variable (R P) in
/-- An opposite pair of one label is minus its double crossing plus terms through a cap. -/
lemma one_add_crossing_mul_crossing_mem (lam : X) (s : SignedIndex I) :
    1 + crossing k R s.swap s * crossing k R s s.swap ∈ pairSpan R P lam s := by
  cases s with
  | pos i =>
    have h := congr_of_localRelation (LocalRelation.decomposeFE (R := R) (P := P) lam i)
    set S := ∑ a ∈ Finset.range (-R.coroot i lam).toNat,
      ∑ b ∈ Finset.range ((-R.coroot i lam).toNat - a),
        dotAt k R [neg i] (pos i) [] ^ a * (quiver R).slice k [] (Generator.cap (neg i)) [] *
          clockwiseBubble k R i lam ((-R.coroot i lam).toNat - 1 - a - b) *
          (quiver R).slice k [] (Generator.cup (neg i)) [] * dotAt k R [neg i] (pos i) [] ^ b
      with hS
    have hSm : S ∈ pairSpan R P lam (pos i) := by
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      simpa [mul_assoc] using mem_pairSpan (s := pos i)
        (pow_dotAt_mem_diagrams [neg i] (pos i) [] a)
        (clockwiseBubble_mem_circleSpan (R := R) (P := P) (lam := lam) i lam _) b
    have : _ ∈ pairSpan R P lam (pos i) :=
      add_mem ((le_sup_right : _ ≤ pairSpan R P lam (pos i)) h) hSm
    convert this using 1
    show 1 + crossFE k R i i * crossEF k R i i = _
    abel
  | neg i =>
    have h := congr_of_localRelation (LocalRelation.decomposeEF (R := R) (P := P) lam i)
    set S := ∑ a ∈ Finset.range (R.coroot i lam).toNat,
      ∑ b ∈ Finset.range ((R.coroot i lam).toNat - a),
        dotAt k R [] (pos i) [neg i] ^ a * (quiver R).slice k [] (Generator.cap (pos i)) [] *
          counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - 1 - a - b) *
          (quiver R).slice k [] (Generator.cup (pos i)) [] * dotAt k R [] (pos i) [neg i] ^ b
      with hS
    have hSm : S ∈ pairSpan R P lam (neg i) := by
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      set c := counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - 1 - a - b) with hc
      have hl : dotAt k R [] (pos i) [neg i] ^ a *
          (quiver R).slice k [] (Generator.cap (pos i)) [] * c ∈
            (quiver R).diagrams k [pos i, neg i] [] :=
        mul_mem_diagrams (mul_mem_diagrams (pow_dotAt_mem_diagrams [] (pos i) [neg i] a)
          (slice_mem_diagrams_of_eq _ _ _ rfl rfl))
          (counterclockwiseBubble_mem_diagrams i lam _)
      have h₁ := mem_pairSpan (s := neg i) (pow_dotAt_mem_diagrams [] (pos i) [neg i] a)
        (counterclockwiseBubble_mem_circleSpan (R := R) (P := P) (lam := lam) i lam
          ((R.coroot i lam).toNat - 1 - a - b)) b
      have h₂ := (le_sup_right : _ ≤ pairSpan R P lam (neg i))
        (Congr.mul_left (S := presentation R P) hl (cup_mul_dotAt_pow R P lam (pos i) b).symm)
      have h₃ : _ ∈ pairSpan R P lam (neg i) := add_mem h₂ h₁
      simpa [hc, mul_assoc] using h₃
    have : _ ∈ pairSpan R P lam (neg i) :=
      add_mem ((le_sup_right : _ ≤ pairSpan R P lam (neg i)) h) hSm
    convert this using 1
    show 1 + crossEF k R i i * crossFE k R i i = _
    abel

variable (k R) in
/-- A cap whose right leg is carried to the left over the strands below it, from
`[s] ++ u ++ [-s]` to `u`. -/
def capOverLeft (s : SignedIndex I) (u : SignedSequence I) : (quiver R).DiagramAlgebra k :=
  (quiver R).whisker k [s] [] (chainLeft k R s.swap u) *
    (quiver R).slice k [] (Generator.cap s) u

variable (k R) in
/-- A cap whose left leg is carried to the right over the strands below it, from
`[s] ++ u ++ [-s]` to `u`. -/
def capOverRight (s : SignedIndex I) (u : SignedSequence I) : (quiver R).DiagramAlgebra k :=
  (quiver R).whisker k [] [s.swap] (chain k R s u) *
    (quiver R).slice k u (Generator.cap s) []

omit [P.IsCyclic] in
/-- A cap over no strand, its right leg leading. -/
lemma capOverLeft_nil : capOverLeft k R s [] = (quiver R).slice k [] (Generator.cap s) [] := by
  simp [capOverLeft, chainLeft]

omit [P.IsCyclic] in
/-- A cap over no strand, its left leg leading. -/
lemma capOverRight_nil : capOverRight k R s [] = (quiver R).slice k [] (Generator.cap s) [] := by
  simp [capOverRight, chain]

omit [P.IsCyclic] in
/-- The boundaries of a cap over strands, its right leg leading. -/
lemma capOverLeft_mem : capOverLeft k R s u ∈ (quiver R).diagrams k ([s] ++ u ++ [s.swap]) u := by
  refine mul_mem_diagrams (y := [s, s.swap] ++ u) ?_ (slice_mem_diagrams_of_eq _ _ _
    (by simp [Generator.source]) (by simp [Generator.target]))
  simpa using whisker_mem_diagrams [s] [] (chainLeft_mem (k := k) (R := R) s.swap u)

omit [P.IsCyclic] in
/-- The boundaries of a cap over strands, its left leg leading. -/
lemma capOverRight_mem :
    capOverRight k R s u ∈ (quiver R).diagrams k ([s] ++ u ++ [s.swap]) u :=
  mul_mem_diagrams (whisker_mem_diagrams [] [s.swap] (chain_mem (k := k) (R := R) s u))
    (slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target]))

omit [P.IsCyclic] in
/-- A strand carried to the left across one more strand at the right. -/
lemma chainLeft_append_singleton (r q : SignedIndex I) : ∀ c : SignedSequence I,
    chainLeft k R r (c ++ [q]) = (quiver R).whisker k c [] (crossing k R q r) *
      (quiver R).whisker k [] [q] (chainLeft k R r c)
  | [] => by simp [chainLeft]
  | p :: c => by
    rw [List.cons_append, chainLeft, chainLeft_append_singleton r q c]
    simp [chainLeft, whisker_whisker, mul_assoc]

omit [P.IsCyclic] in
/-- A cap over strands, its right leg passing one more strand first. -/
lemma capOverLeft_append_singleton (q : SignedIndex I) :
    capOverLeft k R s (u ++ [q]) = (quiver R).whisker k ([s] ++ u) [] (crossing k R q s.swap) *
      (quiver R).whisker k [] [q] (capOverLeft k R s u) := by
  simp [capOverLeft, chainLeft_append_singleton, whisker_whisker, whisker_slice, mul_assoc]

omit [P.IsCyclic] in
/-- A cap over strands, its left leg passing one more strand first. -/
lemma capOverRight_cons (q : SignedIndex I) :
    capOverRight k R s (q :: u) = (quiver R).whisker k [] (u ++ [s.swap]) (crossing k R s q) *
      (quiver R).whisker k [q] [] (capOverRight k R s u) := by
  simp [capOverRight, chain, whisker_whisker, whisker_slice, mul_assoc]

variable (R P) in
/-- A cap may be passed by a strand on either of its legs. -/
lemma capOverLeft_congr_capOverRight (r : SignedIndex I) : ∀ (lam : X) (c : SignedSequence I),
    (presentation R P).Congr lam ([r] ++ c ++ [r.swap]) c
      (capOverLeft k R r c) (capOverRight k R r c)
  | lam, [] => Congr.of_eq (by rw [capOverLeft_nil, capOverRight_nil])
  | lam, q :: c => by
    have hA : (quiver R).whisker k [r, q] [] (chainLeft k R r.swap c) ∈
        (quiver R).diagrams k ([r, q] ++ c ++ [r.swap]) ([r, q, r.swap] ++ c) := by
      simpa using whisker_mem_diagrams [r, q] [] (chainLeft_mem (k := k) (R := R) r.swap c)
    have h₁ : (presentation R P).Congr lam ([r, q, r.swap] ++ c) ([q] ++ c)
        ((quiver R).whisker k [r] c (crossing k R q r.swap) *
          (quiver R).slice k [] (Generator.cap r) (q :: c))
        ((quiver R).whisker k [] (r.swap :: c) (crossing k R r q) *
          (quiver R).slice k [q] (Generator.cap r) c) := by
      simpa [whisker_slice, whisker_whisker] using
        ((cap_pitchfork R P (lam + R.seqWeight c) q r).whisker [] c).symm
    have h₂ : (presentation R P).Congr lam ([r, q] ++ c ++ [r.swap]) ([q, r, r.swap] ++ c)
        ((quiver R).whisker k [r, q] [] (chainLeft k R r.swap c) *
          (quiver R).whisker k [] (r.swap :: c) (crossing k R r q))
        ((quiver R).whisker k [] (c ++ [r.swap]) (crossing k R r q) *
          (quiver R).whisker k [q, r] [] (chainLeft k R r.swap c)) := by
      simpa using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
        (crossing_mem (k := k) (R := R) r q) (chainLeft_mem (k := k) (R := R) r.swap c)).symm
    have h₃ := congr_whiskerLeft [q] (capOverLeft_congr_capOverRight r lam c)
    have hX : (quiver R).whisker k [] (c ++ [r.swap]) (crossing k R r q) ∈
        (quiver R).diagrams k ([r, q] ++ c ++ [r.swap]) ([q, r] ++ c ++ [r.swap]) := by
      simpa using whisker_mem_diagrams [] (c ++ [r.swap]) (crossing_mem (k := k) (R := R) r q)
    have hcap : (quiver R).slice k [q] (Generator.cap r) c ∈
        (quiver R).diagrams k ([q, r, r.swap] ++ c) ([q] ++ c) := by
      simpa [Generator.source, Generator.target] using
        generator_mem_diagrams (R := R) (k := k) [q] (Generator.cap r) c
    have h₃' : (presentation R P).Congr lam ([q, r] ++ c ++ [r.swap]) ([q] ++ c)
        ((quiver R).whisker k [q, r] [] (chainLeft k R r.swap c) *
          (quiver R).slice k [q] (Generator.cap r) c)
        ((quiver R).whisker k [q] [] (capOverRight k R r c)) := by
      simpa [capOverLeft, whisker_slice, whisker_whisker] using h₃
    rw [capOverRight_cons]
    refine (Congr.of_eq ?_).trans ((Congr.mul_left hA h₁).trans ((Congr.of_eq ?_).trans
      ((h₂.mul_right hcap).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
        (Congr.mul_left hX h₃')))))
    · simp [capOverLeft, chainLeft, whisker_whisker, mul_assoc]
    · rw [mul_assoc]

variable (R P) in
/-- A cup right of strands, its left leg carried back over them and capped, is a strand across
them. -/
lemma straighten_left (lam : X) (s : SignedIndex I) (c : SignedSequence I) (j : ℕ) :
    (presentation R P).Congr lam ([s] ++ c) (c ++ [s])
      ((quiver R).whisker k [s] [] ((quiver R).slice k c (Generator.cup s.swap) [] *
          dotAt k R (c ++ [s.swap]) s [] ^ j) *
        (quiver R).whisker k [] [s] (capOverLeft k R s c))
      (chain k R s c * dotAt k R c s [] ^ j) := by
  have hcup : (quiver R).slice k ([s] ++ c) (Generator.cup s.swap) [] ∈
      (quiver R).diagrams k ([s] ++ c) ([s] ++ c ++ [s.swap, s]) :=
    slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])
  have h₁ : (presentation R P).Congr lam ([s] ++ c ++ [s.swap, s]) (c ++ [s])
      (dotAt k R ([s] ++ c ++ [s.swap]) s [] ^ j *
        (quiver R).whisker k [] [s] (capOverLeft k R s c))
      ((quiver R).whisker k [] [s] (capOverLeft k R s c) * dotAt k R c s [] ^ j) := by
    simpa [dotAt, whisker_slice, map_pow] using (slide_strands (R := R) (P := P) (lam := lam)
      (u := []) (m := []) (v := []) (capOverLeft_mem (k := k) (R := R) (s := s) (u := c))
      (pow_dotAt_mem_diagrams (k := k) (R := R) [] s [] j)).symm
  have h₂ : (presentation R P).Congr lam ([s] ++ c) (c ++ [s])
      ((quiver R).slice k ([s] ++ c) (Generator.cup s.swap) [] *
        (quiver R).whisker k [] [s] (capOverLeft k R s c))
      (chain k R s c) := by
    have ha : (presentation R P).Congr lam ([s] ++ c) ([s, s.swap] ++ c ++ [s])
        ((quiver R).whisker k [s] [] (arc k R [] s.swap c [] 0))
        ((quiver R).slice k ([s] ++ c) (Generator.cup s.swap) [] *
          (quiver R).whisker k [s] [s] (chainLeft k R s.swap c)) := by
      simpa [whisker_slice, whisker_whisker] using
        congr_whiskerLeft [s] (arc_zero_congr_chainLeft R P s.swap lam c)
    have hcap : (quiver R).slice k [] (Generator.cap s) (c ++ [s]) ∈
        (quiver R).diagrams k ([s, s.swap] ++ c ++ [s]) (c ++ [s]) :=
      slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])
    refine (Congr.of_eq ?_).trans ((ha.mul_right hcap).symm.trans
      ((whisker_arc_mul_cap_left R P lam s c 0).trans (Congr.of_eq (by simp))))
    simp [capOverLeft, whisker_slice, whisker_whisker, mul_assoc]
  have hd : dotAt k R c s [] ^ j ∈ (quiver R).diagrams k (c ++ [s]) (c ++ [s]) := by
    simpa using pow_dotAt_mem_diagrams (k := k) (R := R) c s [] j
  refine (Congr.of_eq ?_).trans ((Congr.mul_left hcup h₁).trans
    ((Congr.of_eq (mul_assoc _ _ _).symm).trans (h₂.mul_right hd)))
  simp [map_pow, dotAt, whisker_slice, mul_assoc]

variable (R P) in
/-- A cup left of strands, its right leg carried over them and capped, is a strand across them. -/
lemma straighten_right (lam : X) (s : SignedIndex I) (c : SignedSequence I) (j : ℕ) :
    (presentation R P).Congr lam (c ++ [s.swap]) ([s.swap] ++ c)
      ((quiver R).whisker k [] [s.swap] ((quiver R).slice k [] (Generator.cup s.swap) c *
          dotAt k R [s.swap] s c ^ j) *
        (quiver R).whisker k [s.swap] [] (capOverRight k R s c))
      (chainLeft k R s.swap c * dotAt k R [] s.swap c ^ j) := by
  have hN : (quiver R).whisker k [s.swap] [] (capOverRight k R s c) ∈
      (quiver R).diagrams k ([s.swap, s] ++ c ++ [s.swap]) ([s.swap] ++ c) := by
    simpa using
      whisker_mem_diagrams [s.swap] [] (capOverRight_mem (k := k) (R := R) (s := s) (u := c))
  have h₁ : (presentation R P).Congr lam (c ++ [s.swap]) ([s.swap, s] ++ c ++ [s.swap])
      ((quiver R).whisker k [] [s.swap] ((quiver R).slice k [] (Generator.cup s.swap) c *
        dotAt k R [s.swap] s c ^ j))
      ((quiver R).whisker k [] [s.swap] ((quiver R).slice k [] (Generator.cup s.swap) c *
        dotAt k R [] s.swap ([s] ++ c) ^ j)) := by
    simpa [map_mul, map_pow, dotAt, whisker_slice] using
      (cup_mul_dotAt_pow R P (lam + R.seqWeight (c ++ [s.swap])) s.swap j).whisker []
        (c ++ [s.swap])
  refine (h₁.mul_right hN).trans ((Congr.of_eq ?_).trans
    ((by simpa using whisker_arc_mul_cap_right R P lam s.swap c j :
      (presentation R P).Congr lam (c ++ [s.swap]) ([s.swap] ++ c)
        ((quiver R).whisker k [] [s.swap] (arc k R [] s.swap c [] j) *
          (quiver R).slice k ([s.swap] ++ c) (Generator.cap s) [])
        (chainLeft k R s.swap c * dotAt k R [] s.swap c ^ j))))
  simp [capOverRight, arc, whisker_slice, whisker_whisker, mul_assoc]

variable (R P) in
/-- All diagrams between the given blocks are factored, whatever the weight at the right. -/
def AllFactored (s : SignedIndex I) (a b c d : ℕ) : Prop :=
  ∀ lam : X, (quiver R).diagrams k (twoBlock s a b) (twoBlock s c d) ≤ factored R P lam s a b c d

omit [P.IsCyclic] in
/-- A diagram with a strand inserted among opposite strands is the sum of its passage and a term
through a cap. -/
lemma mul_pair_mem_split {M : Submodule k ((quiver R).DiagramAlgebra k)} {x : SignedSequence I}
    (F : (quiver R).DiagramAlgebra k →ₗ[k] (quiver R).DiagramAlgebra k)
    (hr : ∀ r ∈ (presentation R P).relations lam x (u ++ [s.swap, s] ++ v), F r ∈ M)
    (hg : g ∈ (quiver R).diagrams k x (u ++ [s.swap, s] ++ v))
    (hX : F (g * (quiver R).whisker k u v (crossing k R s.swap s * crossing k R s s.swap)) ∈ M)
    (hP : ∀ e ∈ (quiver R).diagrams k [s.swap, s] [s.swap, s], ∀ b ∈ circles k R, ∀ j : ℕ,
      F (g * (quiver R).whisker k u v (e * (quiver R).slice k [] (Generator.cap s.swap) [] * b *
        ((quiver R).slice k [] (Generator.cup s.swap) [] * dotAt k R [s.swap] s [] ^ j))) ∈ M) :
    F g ∈ M := by
  have h := one_add_crossing_mul_crossing_mem R P (lam + R.seqWeight v) s
  have hM : 1 + crossing k R s.swap s * crossing k R s s.swap ∈ M.comap
      (F ∘ₗ LinearMap.mulLeft k g ∘ₗ ((quiver R).whisker k u v).toLinearMap) := by
    refine SetLike.le_def.1 (sup_le (Submodule.span_le.2 ?_) ?_) h
    · rintro _ ⟨e, he, b, hb, j, rfl⟩
      exact hP e he b hb j
    · intro r hr'
      refine hr _ (mul_mem_relations_left hg ?_)
      simpa using whisker_mem_relations (S := presentation R P) u v rfl hr'
  simpa [mul_add] using sub_mem hM hX

/-- A diagram through a cap, circles and a cup whose left leg is carried back to the first strand
is factored. -/
lemma mul_cup_mul_capOverLeft_mem_factored {a b c d : ℕ} {e : (quiver R).DiagramAlgebra k}
    (hw : u ++ [s] ++ v = twoBlock s (c + 1) d) (hx : [s] ++ u ++ v = twoBlock s (c + 1) d)
    (hg : g ∈ factored R P lam s a b c d)
    (hchain : (quiver R).whisker k [] v (chain k R s u) ∈
      factored R P lam s (c + 1) d (c + 1) d)
    (he : e ∈ circles k R) (j : ℕ) :
    (quiver R).whisker k [s] [] g * (quiver R).whisker k ([s] ++ u) v e *
        ((quiver R).whisker k ([s] ++ u) v
            ((quiver R).slice k [] (Generator.cup s.swap) [] * dotAt k R [s.swap] s [] ^ j) *
          (quiver R).whisker k [] (s :: v) (capOverLeft k R s u)) ∈
      factored R P lam s (a + 1) b (c + 1) d := by
  have h₁ := mul_mem_factored (whiskerLeft_mem_factored hg) (circles_mem_factored v _ hx he)
  have h₂ := mul_mem_factored hchain (pow_mem_factored (dotAt_mem_factored hw) j)
  have hc := (straighten_left (k := k) R P (lam + R.seqWeight v) s u j).whisker [] v
  rw [List.nil_append, List.nil_append, hx, hw] at hc
  refine mem_factored_of_congr (mul_mem_factored h₁ h₂) (Congr.mul_left (factored_le_diagrams h₁)
    ((Congr.of_eq ?_).trans (hc.trans (Congr.of_eq ?_)))) <;>
  simp [map_mul, map_pow, dotAt, whisker_slice, whisker_whisker]

/-- A diagram through a cap, circles and a cup whose right leg is carried back to the last strand
is factored. -/
lemma mul_cup_mul_capOverRight_mem_factored {a b c d : ℕ} {e : (quiver R).DiagramAlgebra k}
    (hw : u ++ [s.swap] ++ v = twoBlock s c (d + 1))
    (hx : u ++ (v ++ [s.swap]) = twoBlock s c (d + 1))
    (hg : g ∈ factored R P (lam + R.seqWeight [s.swap]) s a b c d)
    (hchain : (quiver R).whisker k u [] (chainLeft k R s.swap v) ∈
      factored R P lam s c (d + 1) c (d + 1))
    (he : e ∈ circles k R) (j : ℕ) :
    (quiver R).whisker k [] [s.swap] g * (quiver R).whisker k u (v ++ [s.swap]) e *
        ((quiver R).whisker k u (v ++ [s.swap])
            ((quiver R).slice k [] (Generator.cup s.swap) [] * dotAt k R [s.swap] s [] ^ j) *
          (quiver R).whisker k (u ++ [s.swap]) [] (capOverRight k R s v)) ∈
      factored R P lam s a (b + 1) c (d + 1) := by
  have h₁ := mul_mem_factored (whiskerRight_mem_factored hg) (circles_mem_factored _ u hx he)
  have h₂ := mul_mem_factored hchain (pow_mem_factored (dotAt_mem_factored hw) j)
  have hc := congr_whiskerLeft u (straighten_right (k := k) R P lam s v j)
  rw [← List.append_assoc u [s.swap], hx, hw] at hc
  refine mem_factored_of_congr (mul_mem_factored h₁ h₂) (Congr.mul_left (factored_le_diagrams h₁)
    ((Congr.of_eq ?_).trans (hc.trans (Congr.of_eq ?_)))) <;>
  simp [map_mul, map_pow, dotAt, whisker_slice, whisker_whisker]

/-- A cap joining the first strand to the first strand of the second block is factored. -/
lemma mul_whisker_capOverLeft_replicate_mem_factored {a b c d : ℕ}
    (hg : g ∈ factored R P lam s a b c (d + 1)) :
    (quiver R).whisker k [s] [] g * (quiver R).whisker k [] (List.replicate d s.swap)
      (capOverLeft k R s (List.replicate c s)) ∈ factored R P lam s (a + 1) b c d := by
  have h₁ := whiskerLeft_mem_factored hg
  have h₂ := mul_mem_factored
    (chain_left_mem_factored (k := k) (R := R) (P := P) (lam := lam) (s := s) (b := d + 1)
      (n := c) (l := 0) (r := 0) (a := c + 1) (by omega))
    (BlockStep.cap (k := k) (R := R) (s := s) c d).mem_factored
  have hc := (capOverLeft_congr_capOverRight (k := k) R P s
    (lam + R.seqWeight (List.replicate d s.swap)) (List.replicate c s)).whisker []
      (List.replicate d s.swap)
  have e₁ : [] ++ ([s] ++ List.replicate c s ++ [s.swap]) ++ List.replicate d s.swap =
      twoBlock s (c + 1) (d + 1) := by simp [twoBlock, List.replicate_succ]
  rw [e₁, List.nil_append] at hc
  refine mem_factored_of_congr (mul_mem_factored h₁ h₂) (Congr.mul_left (factored_le_diagrams h₁)
    (hc.trans (Congr.of_eq ?_)))
  simp [capOverRight, List.replicate_succ, whisker_slice, whisker_whisker]

/-- A cap joining the last strand to the last strand of the first block is factored. -/
lemma mul_whisker_capOverRight_replicate_mem_factored {a b c d : ℕ}
    (hg : g ∈ factored R P (lam + R.seqWeight [s.swap]) s a b (c + 1) d) :
    (quiver R).whisker k [] [s.swap] g * (quiver R).whisker k (List.replicate c s) []
      (capOverRight k R s (List.replicate d s.swap)) ∈ factored R P lam s a (b + 1) c d := by
  have h₁ := whiskerRight_mem_factored hg
  have h₂ := mul_mem_factored
    (chainLeft_right_mem_factored (k := k) (R := R) (P := P) (lam := lam) (s := s) (a := c + 1)
      (n := d) (l := 0) (r := 0) (b := d + 1) (by omega))
    (BlockStep.cap (k := k) (R := R) (s := s) c d).mem_factored
  have hc := congr_whiskerLeft (List.replicate c s)
    (capOverLeft_congr_capOverRight (k := k) R P s lam (List.replicate d s.swap)).symm
  have e₁ : List.replicate c s ++ ([s] ++ List.replicate d s.swap ++ [s.swap]) =
      twoBlock s (c + 1) (d + 1) := by simp [twoBlock, List.replicate_succ']
  rw [e₁] at hc
  refine mem_factored_of_congr (mul_mem_factored h₁ h₂) (Congr.mul_left (factored_le_diagrams h₁)
    (hc.trans (Congr.of_eq ?_)))
  simp [capOverLeft, List.replicate_succ', whisker_slice, whisker_whisker]

/-- A strand of the second block standing among the first is pushed to the right of it, so that a
cap joining it to a further first strand is factored. -/
lemma mul_capOverLeft_mem_factored {a b c d : ℕ} (h₁ : AllFactored R P s a b c (d + 1))
    (h₂ : ∀ c' < c, AllFactored R P s a b c' d) (lam : X) :
    ∀ r l : ℕ, l + r = c → ∀ g ∈ (quiver R).diagrams k (twoBlock s a b)
      (List.replicate l s ++ [s.swap] ++ twoBlock s r d),
      (quiver R).whisker k [s] [] g * (quiver R).whisker k [] (twoBlock s r d)
          (capOverLeft k R s (List.replicate l s)) ∈ factored R P lam s (a + 1) b c d := by
  intro r
  induction r with
  | zero =>
    intro l hl g hg
    obtain rfl : l = c := hl
    exact mul_whisker_capOverLeft_replicate_mem_factored (h₁ lam
      (by simpa [twoBlock, List.replicate_succ] using hg))
  | succ r ih =>
    intro l hl g hg
    obtain rfl : c = l + r + 1 := by omega
    set u := List.replicate l s with hu
    set v := twoBlock s r d with hv
    have hy : u ++ [s] ++ v = twoBlock s (l + r + 1) d := by
      simp [hu, hv, twoBlock, Nat.add_assoc l r 1, List.replicate_succ,
        ← List.replicate_append_replicate]
    rw [← cons_twoBlock r d, ← hv] at hg ⊢
    have hg' : g ∈ (quiver R).diagrams k (twoBlock s a b) (u ++ [s.swap, s] ++ v) := by
      simpa using hg
    refine mul_pair_mem_split (R := R) (P := P) (lam := lam)
      (LinearMap.mulRight k _ ∘ₗ ((quiver R).whisker k [s] []).toLinearMap) ?_ hg' ?_ ?_
    · intro x hx
      refine relations_le_factored (mul_mem_relations_right
        (y := [s] ++ u ++ [s.swap] ++ s :: v) ?_ ?_)
      · simpa [cons_twoBlock] using
          whisker_mem_relations (S := presentation R P) (lam := lam) [s] [] (by simp) hx
      · rw [← hy]
        simpa using whisker_mem_diagrams [] (s :: v)
          (capOverLeft_mem (k := k) (R := R) (s := s) (u := u))
    · have := ih (l + 1) (by omega) (g * (quiver R).whisker k u v (crossing k R s.swap s)) (by
        refine mul_mem_diagrams hg' ?_
        simpa [hu, List.replicate_succ'] using
          whisker_mem_diagrams u v (crossing_mem (k := k) (R := R) s.swap s))
      simpa [List.replicate_succ' (n := l), capOverLeft_append_singleton, whisker_whisker,
        map_mul, mul_assoc] using this
    · intro e he b' hb j
      have hg'' : g * (quiver R).whisker k u v
          (e * (quiver R).slice k [] (Generator.cap s.swap) []) ∈
            factored R P lam s a b (l + r) d := h₂ (l + r) (by omega) lam (by
        rw [show twoBlock s (l + r) d = u ++ v by
          simp [hu, hv, twoBlock, ← List.replicate_append_replicate]]
        refine mul_mem_diagrams hg' ?_
        simpa using whisker_mem_diagrams u v (mul_mem_diagrams he
          (slice_mem_diagrams_of_eq (y := []) _ _ _ (by simp [Generator.source])
            (by simp [Generator.target]))))
      have := mul_cup_mul_capOverLeft_mem_factored (u := u) (v := v) hy
        (by simp [hu, hv, twoBlock, List.replicate_succ, ← List.replicate_append_replicate]) hg''
        (chain_left_mem_factored (n := l) (l := 0) (r := r) (by omega)) hb j
      simpa [whisker_whisker, map_mul, mul_assoc] using this

/-- A strand of the first block standing among the second is pushed to the left of it, so that a
cap joining it to a further second strand is factored. -/
lemma mul_capOverRight_mem_factored {a b c d : ℕ} (h₁ : AllFactored R P s a b (c + 1) d)
    (h₂ : ∀ d' < d, AllFactored R P s a b c d') (lam : X) :
    ∀ r l : ℕ, r + l = d → ∀ g ∈ (quiver R).diagrams k (twoBlock s a b)
      (twoBlock s c r ++ [s] ++ List.replicate l s.swap),
      (quiver R).whisker k [] [s.swap] g * (quiver R).whisker k (twoBlock s c r) []
          (capOverRight k R s (List.replicate l s.swap)) ∈ factored R P lam s a (b + 1) c d := by
  intro r
  induction r with
  | zero =>
    intro l hl g hg
    obtain rfl : l = d := by omega
    have e₁ : twoBlock s c 0 = List.replicate c s := by simp [twoBlock]
    rw [e₁]
    exact mul_whisker_capOverRight_replicate_mem_factored (h₁ _
      (by simpa [twoBlock, List.replicate_succ'] using hg))
  | succ r ih =>
    intro l hl g hg
    obtain rfl : d = r + l + 1 := by omega
    set v := List.replicate l s.swap with hv
    set u := twoBlock s c r with hu
    have hy : u ++ [s.swap] ++ v = twoBlock s c (r + l + 1) := by
      simp [hu, hv, twoBlock, Nat.add_assoc r l 1, List.replicate_succ,
        ← List.replicate_append_replicate]
    rw [← twoBlock_append_swap c r, ← hu] at hg ⊢
    have hg' : g ∈ (quiver R).diagrams k (twoBlock s a b) (u ++ [s.swap, s] ++ v) := by
      simpa using hg
    refine mul_pair_mem_split (R := R) (P := P) (lam := lam + R.seqWeight [s.swap])
      (LinearMap.mulRight k _ ∘ₗ ((quiver R).whisker k [] [s.swap]).toLinearMap) ?_ hg' ?_ ?_
    · intro x hx
      refine relations_le_factored (mul_mem_relations_right
        (y := u ++ [s.swap] ++ [s] ++ v ++ [s.swap]) ?_ ?_)
      · simpa [twoBlock_append_swap] using
          whisker_mem_relations (S := presentation R P) (lam := lam) [] [s.swap] rfl hx
      · rw [← hy]
        simpa using whisker_mem_diagrams (u ++ [s.swap]) []
          (capOverRight_mem (k := k) (R := R) (s := s) (u := v))
    · have := ih (l + 1) (by omega) (g * (quiver R).whisker k u v (crossing k R s.swap s)) (by
        refine mul_mem_diagrams hg' ?_
        simpa [hv, List.replicate_succ] using
          whisker_mem_diagrams u v (crossing_mem (k := k) (R := R) s.swap s))
      simpa [List.replicate_succ, capOverRight_cons, whisker_whisker, map_mul, mul_assoc]
        using this
    · intro e he b' hb j
      have hg'' : g * (quiver R).whisker k u v
          (e * (quiver R).slice k [] (Generator.cap s.swap) []) ∈
            factored R P (lam + R.seqWeight [s.swap]) s a b c (r + l) :=
        h₂ (r + l) (by omega) _ (by
        rw [show twoBlock s c (r + l) = u ++ v by
          simp [hu, hv, twoBlock, ← List.replicate_append_replicate]]
        refine mul_mem_diagrams hg' ?_
        simpa using whisker_mem_diagrams u v (mul_mem_diagrams he
          (slice_mem_diagrams_of_eq (y := []) _ _ _ (by simp [Generator.source])
            (by simp [Generator.target]))))
      have := mul_cup_mul_capOverRight_mem_factored (u := u) (v := v) hy
        (by simp [hu, hv, twoBlock, List.replicate_succ', ← List.replicate_append_replicate]) hg''
        (chainLeft_right_mem_factored (n := l) (l := r) (r := 0) (by omega)) hb j
      simpa [whisker_whisker, map_mul, mul_assoc] using this

omit [P.IsCyclic] in
/-- A diagram with its first bottom strand bent up by a cup and straightened by a cap is
unchanged. -/
lemma congr_bend_left {x y : SignedSequence I}
    (hg : g ∈ (quiver R).diagrams k ([s] ++ x) y) :
    (presentation R P).Congr lam ([s] ++ x) y g
      ((quiver R).whisker k [s] [] ((quiver R).slice k [] (Generator.cup s.swap) x *
          (quiver R).whisker k [s.swap] [] g) *
        (quiver R).slice k [] (Generator.cap s) y) := by
  have hs : (presentation R P).Congr lam ([s, s.swap, s] ++ x) y
      ((quiver R).whisker k [s, s.swap] [] g * (quiver R).slice k [] (Generator.cap s) y)
      ((quiver R).slice k [] (Generator.cap s) ([s] ++ x) * g) := by
    simpa [Generator.source, Generator.target] using
      (slide_slice_left (R := R) (P := P) (lam := lam) [] [] [] (Generator.cap s) hg).symm
  have hl : (quiver R).slice k [s] (Generator.cup s.swap) x ∈
      (quiver R).diagrams k ([s] ++ x) ([s, s.swap, s] ++ x) :=
    slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])
  have hz := zigzagRight_whisker (R := R) (P := P) (lam := lam) (k := k) [] x s
  refine Congr.symm ((Congr.of_eq ?_).trans ((Congr.mul_left hl hs).trans
    ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((Congr.mul_right (by simpa using hz) hg).trans
      (Congr.of_eq (one_mul g))))))
  simp [whisker_slice, whisker_whisker, mul_assoc]

omit [P.IsCyclic] in
/-- A diagram with its last bottom strand bent up by a cup and straightened by a cap is
unchanged. -/
lemma congr_bend_right {x y : SignedSequence I}
    (hg : g ∈ (quiver R).diagrams k (x ++ [s.swap]) y) :
    (presentation R P).Congr lam (x ++ [s.swap]) y g
      ((quiver R).whisker k [] [s.swap] ((quiver R).slice k x (Generator.cup s.swap) [] *
          (quiver R).whisker k [] [s] g) *
        (quiver R).slice k y (Generator.cap s) []) := by
  have hs : (presentation R P).Congr lam (x ++ [s.swap, s, s.swap]) y
      ((quiver R).whisker k [] [s, s.swap] g * (quiver R).slice k y (Generator.cap s) [])
      ((quiver R).slice k (x ++ [s.swap]) (Generator.cap s) [] * g) := by
    simpa [Generator.source, Generator.target] using
      slide_slice_right (R := R) (P := P) (lam := lam) [] [] [] (Generator.cap s) hg
  have hl : (quiver R).slice k x (Generator.cup s.swap) [s.swap] ∈
      (quiver R).diagrams k (x ++ [s.swap]) (x ++ [s.swap, s, s.swap]) :=
    slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])
  have hz := zigzagLeft_whisker (R := R) (P := P) (lam := lam) (k := k) x [] s.swap
  refine Congr.symm ((Congr.of_eq ?_).trans ((Congr.mul_left hl hs).trans
    ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((Congr.mul_right (by simpa using hz) hg).trans
      (Congr.of_eq (one_mul g))))))
  simp [whisker_slice, whisker_whisker, mul_assoc]

variable (R P) in
/-- Bending the first strand of the bottom boundary to the top. -/
lemma allFactored_succ_left {a b c d : ℕ} (h₁ : AllFactored R P s a b c (d + 1))
    (h₂ : ∀ c' < c, AllFactored R P s a b c' d) : AllFactored R P s (a + 1) b c d := by
  intro lam g hg
  rw [← cons_twoBlock] at hg
  have hcup : (quiver R).slice k [] (Generator.cup s.swap) (twoBlock s a b) ∈
      (quiver R).diagrams k (twoBlock s a b) ([s.swap] ++ ([s] ++ twoBlock s a b)) :=
    slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])
  have h := mul_capOverLeft_mem_factored h₁ h₂ lam c 0 (by omega) _ (mul_mem_diagrams hcup
    (by simpa using whisker_mem_diagrams [s.swap] [] hg))
  have hc := congr_bend_left (R := R) (P := P) (lam := lam) (s := s) (x := twoBlock s a b) hg
  rw [List.singleton_append, cons_twoBlock] at hc
  exact mem_factored_of_congr h (hc.trans (Congr.of_eq (by
    simp [capOverLeft_nil, whisker_slice])))

variable (R P) in
/-- Bending the last strand of the bottom boundary to the top. -/
lemma allFactored_succ_right {a b c d : ℕ} (h₁ : AllFactored R P s a b (c + 1) d)
    (h₂ : ∀ d' < d, AllFactored R P s a b c d') : AllFactored R P s a (b + 1) c d := by
  intro lam g hg
  rw [← twoBlock_append_swap] at hg
  have hcup : (quiver R).slice k (twoBlock s a b) (Generator.cup s.swap) [] ∈
      (quiver R).diagrams k (twoBlock s a b) (twoBlock s a b ++ [s.swap] ++ [s]) :=
    slice_mem_diagrams_of_eq _ _ _ (by simp [Generator.source]) (by simp [Generator.target])
  have h := mul_capOverRight_mem_factored h₁ h₂ lam d 0 (by omega) _ (mul_mem_diagrams hcup
    (by simpa using whisker_mem_diagrams [] [s] hg))
  have hc := congr_bend_right (R := R) (P := P) (lam := lam) (s := s) (x := twoBlock s a b) hg
  rw [twoBlock_append_swap] at hc
  exact mem_factored_of_congr h (hc.trans (Congr.of_eq (by
    simp [capOverRight_nil, whisker_slice])))

variable (R P) in
/-- Every combination of diagrams between two-block boundaries is, modulo the relations, a
combination of composites of dots and crossings inside the blocks, circles at the right and caps
and cups where the blocks meet. -/
theorem diagrams_le_factored (lam : X) (s : SignedIndex I) (a b c d : ℕ) :
    (quiver R).diagrams k (twoBlock s a b) (twoBlock s c d) ≤
      factored R P lam s a b c d := by
  suffices ∀ N a b c d, a + b + c + d = N → AllFactored R P s a b c d from
    this _ a b c d rfl lam
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro c d _ mu g hg
        exact diagrams_nil_le_factored R P mu c d (by simpa [twoBlock] using hg)
      | succ b ihb =>
        intro c d hN
        exact allFactored_succ_right R P (ihb (c + 1) d (by omega))
          fun d' hd => ihN _ (by omega) 0 b c d' rfl
    | succ a iha =>
      intro b c d hN
      exact allFactored_succ_left R P (iha b c (d + 1) (by omega))
        fun c' hc => ihN _ (by omega) a b c' d rfl

end CategorifiedQuantumGroup

end Canon

end
