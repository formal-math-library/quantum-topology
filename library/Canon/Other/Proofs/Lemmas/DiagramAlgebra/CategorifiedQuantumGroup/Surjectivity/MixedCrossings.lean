import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.TripleCrossing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.ArcPositions
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.LevelDiagrams

/-!
# An upward strand across downward strands

Modulo diagrams through shorter sequences an upward strand carried across downward strands
commutes with their dots and crossings and with its own dots, and carrying it there and back
multiplies by a scalar.

## Main statements

* `Canon.CategorifiedQuantumGroup.chain_natural_level_short`, `chain_mul_dot_short`.
* `Canon.CategorifiedQuantumGroup.chain_mul_chainLeft_short`.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation Generator
open GradedTwoQuiver hiding degree source target

variable [P.IsCyclic] {lam : X} {x y : SignedSequence I} {n : ℕ}
  {a b e : (quiver R).DiagramAlgebra k}

lemma CongrShort.of_sub_mem_crossingLE_zero (hx : x.length ≤ n) (hy : y.length ≤ n) (hne : x ≠ y)
    (h : a - b ∈ crossingLE R P lam 0 x y) : CongrShort R P lam n x y a b :=
  mem_shortSpan_of_crossingLE_zero hx hy hne h

omit [P.IsCyclic] in
variable (R P) in
/-- Crossing a downward strand and coming back is a scalar. -/
lemma exists_crossing_mul_crossing_short (lam : X) (i j : I) :
    ∃ c : k, CongrShort R P lam 2 [pos i, neg j] [pos i, neg j]
      (crossing k R (pos i) (neg j) * crossing k R (neg j) (pos i)) (c • 1) := by
  by_cases hij : i = j
  · subst hij
    refine ⟨-1, ?_⟩
    set S := ∑ p ∈ Finset.range (R.coroot i lam).toNat,
      ∑ q ∈ Finset.range ((R.coroot i lam).toNat - p),
        dotAt k R [] (pos i) [neg i] ^ p * (quiver R).slice k [] (cap (pos i)) [] *
          counterclockwiseBubble k R i lam ((R.coroot i lam).toNat - 1 - p - q) *
          (quiver R).slice k [] (cup (pos i)) [] * dotAt k R [] (pos i) [neg i] ^ q with hS
    have hSm : S ∈ shortSpan R P lam 2 [pos i, neg i] [pos i, neg i] := by
      refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
      rw [mul_assoc, mul_assoc]
      refine mul_mem_shortSpan (z := []) (by simp) ?_ ?_
      · exact mul_mem_diagrams (y := [pos i, neg i])
          (by simpa using pow_dotAt_mem_diagrams [] (pos i) [neg i] p)
          (generator_mem_diagrams [] (cap (pos i)) [])
      · refine mul_mem_diagrams (y := []) (homogeneousDiagrams_le _ _ _ _
          (counterclockwiseBubble_mem (k := k) (R := R) i lam _)) ?_
        exact mul_mem_diagrams (y := [pos i, neg i]) (generator_mem_diagrams [] (cup (pos i)) [])
          (by simpa using pow_dotAt_mem_diagrams [] (pos i) [neg i] q)
    have h := relations_le_shortSpan (n := 2)
      (congr_of_localRelation (LocalRelation.decomposeEF (R := R) (P := P) lam i))
    show crossEF k R i i * crossFE k R i i - (-1 : k) • (1 : (quiver R).DiagramAlgebra k) ∈ _
    have h' := add_mem h hSm
    rw [← hS] at h'
    rwa [show crossEF k R i i * crossFE k R i i - (-1 : k) • (1 : (quiver R).DiagramAlgebra k) =
      1 - (-(crossEF k R i i * crossFE k R i i) + S) + S by rw [neg_one_smul]; abel]
  · exact ⟨_, CongrShort.of_congr
      (congr_of_localRelation (LocalRelation.mixedEF (R := R) (P := P) lam hij))⟩

omit [P.IsCyclic] in
variable (R P) in
/-- If a strand commutes with a diagram modulo shorter sequences it does so beside further
strands. -/
lemma chain_natural_short (lam : X) (r : SignedIndex I) {q q' : SignedSequence I}
    (c₁ c₂ : SignedSequence I) (he : e ∈ (quiver R).diagrams k q q')
    (h : ∀ mu, CongrShort R P mu (q.length + 1) ([r] ++ q) (q' ++ [r])
      (chain k R r q * (quiver R).whisker k [] [r] e)
      ((quiver R).whisker k [r] [] e * chain k R r q')) :
    CongrShort R P lam ((c₁ ++ q ++ c₂).length + 1) ([r] ++ c₁ ++ q ++ c₂)
      (c₁ ++ q' ++ c₂ ++ [r])
      (chain k R r (c₁ ++ q ++ c₂) * (quiver R).whisker k c₁ (c₂ ++ [r]) e)
      ((quiver R).whisker k ([r] ++ c₁) c₂ e * chain k R r (c₁ ++ q' ++ c₂)) := by
  have hl : (quiver R).whisker k [] (q ++ c₂) (chain k R r c₁) ∈
      (quiver R).diagrams k ([r] ++ c₁ ++ q ++ c₂) (c₁ ++ [r] ++ q ++ c₂) := by
    simpa using whisker_mem_diagrams [] (q ++ c₂) (chain_mem (k := k) (R := R) r c₁)
  have hm : (quiver R).whisker k c₁ c₂ (chain k R r q) ∈
      (quiver R).diagrams k (c₁ ++ [r] ++ q ++ c₂) (c₁ ++ q ++ [r] ++ c₂) := by
    simpa using whisker_mem_diagrams c₁ c₂ (chain_mem (k := k) (R := R) r q)
  have hr : (quiver R).whisker k (c₁ ++ q') [] (chain k R r c₂) ∈
      (quiver R).diagrams k (c₁ ++ q' ++ [r] ++ c₂) (c₁ ++ q' ++ c₂ ++ [r]) := by
    simpa using whisker_mem_diagrams (c₁ ++ q') [] (chain_mem (k := k) (R := R) r c₂)
  have s₁ : (presentation R P).Congr lam (c₁ ++ q ++ [r] ++ c₂) (c₁ ++ q' ++ c₂ ++ [r])
      ((quiver R).whisker k (c₁ ++ q) [] (chain k R r c₂) *
        (quiver R).whisker k c₁ (c₂ ++ [r]) e)
      ((quiver R).whisker k c₁ ([r] ++ c₂) e *
        (quiver R).whisker k (c₁ ++ q') [] (chain k R r c₂)) := by
    simpa using (slide_strands (R := R) (P := P) (lam := lam) (u := c₁) (m := []) (v := [])
      he (chain_mem (k := k) (R := R) r c₂)).symm
  have s₂ : CongrShort R P lam ((c₁ ++ q ++ c₂).length + 1) (c₁ ++ [r] ++ q ++ c₂)
      (c₁ ++ q' ++ [r] ++ c₂)
      ((quiver R).whisker k c₁ c₂ (chain k R r q * (quiver R).whisker k [] [r] e))
      ((quiver R).whisker k c₁ c₂ ((quiver R).whisker k [r] [] e * chain k R r q')) := by
    simpa using (h (lam + R.seqWeight c₂)).whisker c₁ c₂
      (m := (c₁ ++ q ++ c₂).length + 1) (by simp; omega)
  have s₃ : (presentation R P).Congr lam ([r] ++ c₁ ++ q ++ c₂) (c₁ ++ [r] ++ q' ++ c₂)
      ((quiver R).whisker k [] (q ++ c₂) (chain k R r c₁) *
        (quiver R).whisker k (c₁ ++ [r]) c₂ e)
      ((quiver R).whisker k ([r] ++ c₁) c₂ e *
        (quiver R).whisker k [] (q' ++ c₂) (chain k R r c₁)) := by
    simpa using slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := c₂)
      (chain_mem (k := k) (R := R) r c₁) he
  have hlm := mul_mem_diagrams hl hm
  have hmr : (quiver R).whisker k c₁ c₂ (chain k R r q') *
      (quiver R).whisker k (c₁ ++ q') [] (chain k R r c₂) ∈
        (quiver R).diagrams k (c₁ ++ [r] ++ q' ++ c₂) (c₁ ++ q' ++ c₂ ++ [r]) := by
    refine mul_mem_diagrams ?_ hr
    simpa using whisker_mem_diagrams c₁ c₂ (chain_mem (k := k) (R := R) r q')
  have g₁ := CongrShort.of_congr (n := (c₁ ++ q ++ c₂).length + 1)
    (Congr.mul_left (S := presentation R P) hlm s₁)
  have g₂ := CongrShort.mul_left hl (s₂.mul_right hr)
  have g₃ := CongrShort.of_congr (n := (c₁ ++ q ++ c₂).length + 1) (s₃.mul_right hmr)
  simp only [map_mul, whisker_whisker, List.append_nil, List.nil_append, List.append_assoc,
    mul_assoc] at g₁ g₂ g₃
  simpa [chain_append, whisker_whisker, mul_assoc] using g₁.trans (g₂.trans g₃)

variable (R P) in
/-- An upward strand commutes, modulo shorter sequences, with the level diagrams of downward
strands that it crosses. -/
theorem chain_natural_level_short (lam : X) (i : I) (q : List I)
    (ha : a ∈ levelDiagrams k R (q.map neg) y) :
    CongrShort R P lam (q.length + 1) ([pos i] ++ q.map neg) (y ++ [pos i])
      (chain k R (pos i) (q.map neg) * (quiver R).whisker k [] [pos i] a)
      ((quiver R).whisker k [pos i] [] a * chain k R (pos i) y) := by
  let M : SignedSequence I → SignedSequence I → Submodule k ((quiver R).DiagramAlgebra k) :=
    fun x y =>
    { carrier := {a | ∀ q : List I, x = q.map neg → a ∈ (quiver R).diagrams k x y ∧
        CongrShort R P lam (q.length + 1) ([pos i] ++ x) (y ++ [pos i])
          (chain k R (pos i) x * (quiver R).whisker k [] [pos i] a)
          ((quiver R).whisker k [pos i] [] a * chain k R (pos i) y)}
      add_mem' := fun {a b} ha hb q hq => ⟨add_mem (ha q hq).1 (hb q hq).1, by
        simpa [mul_add, add_mul] using (ha q hq).2.add (hb q hq).2⟩
      zero_mem' := fun q _ => ⟨zero_mem _, CongrShort.of_eq (by simp)⟩
      smul_mem' := fun c a ha q hq => ⟨Submodule.smul_mem _ c (ha q hq).1, by
        simpa using (ha q hq).2.const_smul c⟩ }
  refine ((levelDiagrams_le_of_slice (M := M) (fun x q hq => ⟨one_mem_diagrams x,
    CongrShort.of_eq (by simp)⟩) fun l g r y a hg ha q hq => ?_) ha q rfl).2
  obtain ⟨l', q₁, rfl, hq₁, hr⟩ := List.map_eq_append_iff.1 hq.symm
  obtain ⟨l, g', rfl, hl, hg'⟩ := List.map_eq_append_iff.1 hq₁
  obtain ⟨g'', hg'', hcore⟩ : ∃ g'' : List I, g.target = g''.map neg ∧
      ∀ mu, CongrShort R P mu (g.source.length + 1) ([pos i] ++ g.source) (g.target ++ [pos i])
        (chain k R (pos i) g.source *
          (quiver R).whisker k [] [pos i] ((quiver R).slice k [] g []))
        ((quiver R).whisker k [pos i] [] ((quiver R).slice k [] g []) *
          chain k R (pos i) g.target) := by
    cases g with
    | dot s =>
      refine ⟨g', hg'.symm, fun mu => (CongrShort.of_sub_mem_crossingLE_zero
        (by simp [Generator.source])
        (by simp [Generator.source, Generator.target]) ?_ ?_).symm⟩
      · cases s with
        | pos _ => cases g' <;> simp [Generator.source] at hg'
        | neg _ => simp [Generator.source, Generator.target]
      · simpa [chain, dotAt, whisker_slice, Generator.source, Generator.target] using
          dot_crossing_right_mem R P mu (pos i) s
    | crossUp _ _ => cases g' <;> simp [Generator.source] at hg'
    | crossDown j l =>
      refine ⟨[l, j], rfl, fun mu => CongrShort.of_sub_mem_crossingLE_zero
        (by simp [Generator.source])
        (by simp [Generator.source, Generator.target])
        (by simp [Generator.source, Generator.target]) ?_⟩
      simpa [chain, crossing, whisker_slice, Generator.source, Generator.target, mul_assoc] using
        triple_crossing_pos_neg_neg_mem R P mu i j l
    | cup _ => simp [Generator.source, Generator.target] at hg
    | cap _ => simp [Generator.source, Generator.target] at hg
  subst hr hl
  obtain ⟨hm, hc⟩ := ha (l ++ g'' ++ q₁) (by simp [hg''])
  have hlen : g''.length = g'.length := by
    have h₁ := congrArg List.length hg'
    have h₂ := congrArg List.length hg''
    simp only [List.length_map] at h₁ h₂
    omega
  have hstep := chain_natural_short R P lam (pos i) (q := g.source) (q' := g.target)
    (e := (quiver R).slice k [] g []) (l.map neg) (q₁.map neg)
    (by simpa using generator_mem_diagrams (k := k) (R := R) [] g []) hcore
  refine ⟨mul_mem_diagrams (generator_mem_diagrams _ g _) hm, ?_⟩
  have hn : (l ++ g'' ++ q₁).length + 1 = ((l ++ g') ++ q₁).length + 1 := by simp [hlen]
  rw [hn] at hc
  have hs : ((l.map neg ++ g.source ++ q₁.map neg).length + 1) =
      ((l ++ g') ++ q₁).length + 1 := by
    simp [← hg']
  rw [hs] at hstep
  have hW : (quiver R).slice k ([pos i] ++ l.map neg) g (q₁.map neg) ∈ (quiver R).diagrams k
      ([pos i] ++ (l.map neg ++ g.source ++ q₁.map neg))
      ([pos i] ++ (l.map neg ++ g.target ++ q₁.map neg)) := by
    simpa [Generator.source, Generator.target] using
      generator_mem_diagrams (k := k) (R := R) ([pos i] ++ l.map neg) g (q₁.map neg)
  have hA : (quiver R).whisker k [] [pos i] a ∈ (quiver R).diagrams k
      (l.map neg ++ g.target ++ q₁.map neg ++ [pos i]) (y ++ [pos i]) := by
    simpa using whisker_mem_diagrams [] [pos i] hm
  have g₁ := hstep.mul_right hA
  have g₂ := CongrShort.mul_left hW hc
  simp only [whisker_slice, List.append_nil, List.nil_append, List.append_assoc, mul_assoc,
    List.cons_append] at g₁ g₂
  simpa [whisker_slice, mul_assoc] using g₁.trans g₂

variable (R P) in
/-- A dot on an upward strand crossing downward strands slides back along it modulo shorter
sequences. -/
lemma chain_mul_dot_short (i : I) :
    ∀ (lam : X) (q : List I), CongrShort R P lam (q.length + 1) ([pos i] ++ q.map neg)
      (q.map neg ++ [pos i])
      (chain k R (pos i) (q.map neg) * dotAt k R (q.map neg) (pos i) [])
      (dotAt k R [] (pos i) (q.map neg) * chain k R (pos i) (q.map neg))
  | lam, [] => CongrShort.of_eq (by simp [chain])
  | lam, j :: q => by
    set c : SignedSequence I := q.map neg with hc
    have hX : (quiver R).whisker k [] c (crossing k R (pos i) (neg j)) ∈
        (quiver R).diagrams k ([pos i, neg j] ++ c) ([neg j, pos i] ++ c) := by
      simpa using whisker_mem_diagrams [] c (crossing_mem (k := k) (R := R) (pos i) (neg j))
    have hC : (quiver R).whisker k [neg j] [] (chain k R (pos i) c) ∈
        (quiver R).diagrams k ([neg j, pos i] ++ c) (neg j :: c ++ [pos i]) := by
      simpa using whisker_mem_diagrams [neg j] [] (chain_mem (k := k) (R := R) (pos i) c)
    have ih : CongrShort R P lam (q.length + 1 + 1) ([neg j, pos i] ++ c) (neg j :: c ++ [pos i])
        ((quiver R).whisker k [neg j] [] (chain k R (pos i) c * dotAt k R c (pos i) []))
        ((quiver R).whisker k [neg j] [] (dotAt k R [] (pos i) c * chain k R (pos i) c)) := by
      simpa [hc] using (chain_mul_dot_short i lam q).whiskerLeft [neg j] (m := q.length + 1 + 1)
        (by simp; omega)
    have h₂ : CongrShort R P lam (q.length + 1 + 1) ([pos i, neg j] ++ c) ([neg j, pos i] ++ c)
        ((quiver R).whisker k [] c (crossing k R (pos i) (neg j) * dotAt k R [neg j] (pos i) []))
        ((quiver R).whisker k [] c (dotAt k R [] (pos i) [neg j] *
          crossing k R (pos i) (neg j))) := by
      simpa using (CongrShort.of_sub_mem_crossingLE_zero (n := 2) (by simp) (by simp) (by simp)
        (dot_crossing_left_mem R P (lam + R.seqWeight c) (pos i) (neg j))).symm.whisker [] c
          (m := q.length + 1 + 1) (by simp [hc]; omega)
    have g₁ := CongrShort.mul_left hX ih
    have g₂ := h₂.mul_right hC
    simp only [map_mul, dotAt, whisker_slice, List.append_nil, List.nil_append,
      List.singleton_append, mul_assoc] at g₁ g₂
    simpa [chain, dotAt, whisker_slice, hc, mul_assoc] using g₁.trans g₂

omit [P.IsCyclic] in
variable (R P) in
/-- An upward strand carried across downward strands and back is a scalar modulo shorter
sequences. -/
theorem chain_mul_chainLeft_short (i : I) :
    ∀ (lam : X) (q : List I), ∃ c : k, CongrShort R P lam (q.length + 1) ([pos i] ++ q.map neg)
      ([pos i] ++ q.map neg)
      (chain k R (pos i) (q.map neg) * chainLeft k R (pos i) (q.map neg)) (c • 1)
  | lam, [] => ⟨1, CongrShort.of_eq (by simp [chain, chainLeft])⟩
  | lam, j :: q => by
    set w : SignedSequence I := q.map neg with hw
    obtain ⟨c, hc⟩ := chain_mul_chainLeft_short i lam q
    obtain ⟨c', hc'⟩ := exists_crossing_mul_crossing_short R P (lam + R.seqWeight w) i j
    refine ⟨c * c', ?_⟩
    have hX : (quiver R).whisker k [] w (crossing k R (pos i) (neg j)) ∈
        (quiver R).diagrams k ([pos i, neg j] ++ w) ([neg j, pos i] ++ w) := by
      simpa using whisker_mem_diagrams [] w (crossing_mem (k := k) (R := R) (pos i) (neg j))
    have hX' : (quiver R).whisker k [] w (crossing k R (neg j) (pos i)) ∈
        (quiver R).diagrams k ([neg j, pos i] ++ w) ([pos i, neg j] ++ w) := by
      simpa using whisker_mem_diagrams [] w (crossing_mem (k := k) (R := R) (neg j) (pos i))
    have ih : CongrShort R P lam (q.length + 1 + 1) ([neg j, pos i] ++ w) ([neg j, pos i] ++ w)
        ((quiver R).whisker k [neg j] [] (chain k R (pos i) w * chainLeft k R (pos i) w))
        ((quiver R).whisker k [neg j] [] (c • 1)) := by
      simpa [hw] using hc.whiskerLeft [neg j] (m := q.length + 1 + 1) (by simp; omega)
    have h₂ : CongrShort R P lam (q.length + 1 + 1) ([pos i, neg j] ++ w) ([pos i, neg j] ++ w)
        ((quiver R).whisker k [] w (crossing k R (pos i) (neg j) * crossing k R (neg j) (pos i)))
        ((quiver R).whisker k [] w (c' • 1)) := by
      simpa using hc'.whisker [] w (m := q.length + 1 + 1) (by simp [hw]; omega)
    have g₁ := (CongrShort.mul_left hX ih).mul_right hX'
    have g₂ := h₂.const_smul c
    simp only [map_mul, map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, smul_smul,
      mul_assoc] at g₁ g₂
    simpa [chain, chainLeft, hw, mul_assoc] using g₁.trans g₂

/-- Carrying a strand to the left across a concatenation. -/
lemma chainLeft_append (r : SignedIndex I) (c c' : SignedSequence I) :
    chainLeft k R r (c ++ c') =
      (quiver R).whisker k c [] (chainLeft k R r c') *
        (quiver R).whisker k [] c' (chainLeft k R r c) := by
  induction c with
  | nil => simp [chainLeft]
  | cons q c ih => simp [chainLeft, ih, whisker_whisker, mul_assoc]

end CategorifiedQuantumGroup

end Canon
