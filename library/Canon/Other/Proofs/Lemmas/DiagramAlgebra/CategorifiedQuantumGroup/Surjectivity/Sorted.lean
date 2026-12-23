import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.Finiteness
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Surjectivity.MixedCrossings
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Moves.BubbleSlide

/-!
# Diagrams between sequences with the upward strands on the left

Modulo diagrams through shorter sequences every diagram between two sorted sequences is a
combination of a diagram of upward strands beside a diagram of downward strands, neither with a
turn, times circles at the right.

## Main statements

* `Canon.CategorifiedQuantumGroup.diagrams_le_sortedSpan`
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open SignedIndex TwoPresentation
open GradedTwoQuiver hiding degree source target

variable {lam : X} {x y yy : SignedSequence I} {a b F L : (quiver R).DiagramAlgebra k}

variable (k R) in
/-- The span of level diagrams of the upward strands beside level diagrams of the downward strands,
times circles on the right. -/
def sortedSpan (p q p' q' : List I) : Submodule k ((quiver R).DiagramAlgebra k) :=
  Submodule.span k {e | ∃ u ∈ levelDiagrams k R (p.map pos) (p'.map pos),
    ∃ v ∈ levelDiagrams k R (q.map neg) (q'.map neg), ∃ b ∈ circles k R,
      e = (quiver R).whisker k [] (q.map neg) u * (quiver R).whisker k (p'.map pos) [] v *
        (quiver R).whisker k (p'.map pos ++ q'.map neg) [] b}

/-- An upward letter of a sorted sequence splits the upward part. -/
lemma posNeg_eq_append_pos {p q : List I} {r d : SignedSequence I} {i : I}
    (h : p.map pos ++ q.map neg = r ++ [pos i] ++ d) :
    ∃ r₁ d₁, p = r₁ ++ i :: d₁ ∧ r = r₁.map pos ∧ d = d₁.map pos ++ q.map neg := by
  rw [List.append_assoc, List.singleton_append] at h
  rcases List.append_eq_append_iff.1 h with ⟨f, rfl, hf⟩ | ⟨f, hf, hd⟩
  · obtain ⟨_, q₁, -, -, hq₁⟩ := List.map_eq_append_iff.1 hf
    cases q₁ <;> simp at hq₁
  · cases f with
    | nil =>
      cases q <;> simp at hd
    | cons t f =>
      obtain ⟨rfl, rfl⟩ : pos i = t ∧ d = f ++ q.map neg := by simpa using hd
      obtain ⟨r₁, d₁, rfl, rfl, hd₁⟩ := List.map_eq_append_iff.1 hf
      cases d₁ with
      | nil => simp at hd₁
      | cons i' d₁ =>
        obtain ⟨rfl, rfl⟩ : i' = i ∧ d₁.map pos = f := by simpa using hd₁
        exact ⟨r₁, d₁, rfl, rfl, rfl⟩

/-- A downward letter of a sorted sequence splits the downward part. -/
lemma posNeg_eq_append_neg {p q : List I} {r d : SignedSequence I} {i : I}
    (h : p.map pos ++ q.map neg = r ++ [neg i] ++ d) :
    ∃ r₁ d₁, q = r₁ ++ i :: d₁ ∧ r = p.map pos ++ r₁.map neg ∧ d = d₁.map neg := by
  rw [List.append_assoc, List.singleton_append] at h
  rcases List.append_eq_append_iff.1 h with ⟨f, rfl, hf⟩ | ⟨f, hf, hd⟩
  · obtain ⟨r₁, q₁, rfl, rfl, hq₁⟩ := List.map_eq_append_iff.1 hf
    cases q₁ with
    | nil => simp at hq₁
    | cons i' d₁ =>
      obtain ⟨rfl, rfl⟩ : i' = i ∧ d₁.map neg = d := by simpa using hq₁
      exact ⟨r₁, d₁, rfl, rfl, rfl⟩
  · cases f with
    | nil =>
      cases q with
      | nil => simp at hd
      | cons i' q =>
        obtain ⟨rfl, rfl⟩ : i = i' ∧ d = q.map neg := by simpa using hd
        exact ⟨[], q, rfl, by simpa using hf.symm, rfl⟩
    | cons t f =>
      obtain ⟨rfl, -⟩ : neg i = t ∧ d = f ++ q.map neg := by simpa using hd
      obtain ⟨_, d₁, -, -, hd₁⟩ := List.map_eq_append_iff.1 hf
      cases d₁ <;> simp at hd₁

/-- Level diagrams join sequences of the same length. -/
lemma levelDiagrams_eq_bot (h : x.length ≠ y.length) : levelDiagrams k R x y = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨p, hp, hp', rfl⟩
  refine absurd ?_ h
  clear h
  induction p generalizing x with
  | nil => cases hp; rfl
  | cons s p ih =>
    obtain ⟨rfl, hp⟩ := hp
    rw [← ih hp fun t ht => hp' t (List.mem_cons_of_mem _ ht)]
    have := hp' s List.mem_cons_self
    simp only [Slice.source, Slice.target, List.length_append]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl this) rfl

variable [P.IsCyclic]

variable (R P) in
/-- A combination of circles slides to the right of a strand, leaving dots on it. -/
lemma whisker_circles_mem (lam : X) (s : SignedIndex I) (hb : b ∈ circles k R) :
    (quiver R).whisker k [] [s] b ∈
      Submodule.span k {e | ∃ (i : ℕ), ∃ b ∈ circles k R,
          e = dotAt k R [] s [] ^ i * (quiver R).whisker k [s] [] b} ⊔
        (presentation R P).relations lam [s] [s] := by
  set G := {e : (quiver R).DiagramAlgebra k | ∃ (i : ℕ), ∃ b ∈ circles k R,
    e = dotAt k R [] s [] ^ i * (quiver R).whisker k [s] [] b} with hG
  have hGd : Submodule.span k G ≤ (quiver R).diagrams k [s] [s] := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, b, hb, rfl⟩
    refine mul_mem_diagrams (by simpa using pow_dotAt_mem_diagrams [] s [] i) ?_
    simpa using whisker_mem_diagrams [s] []
      (crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hb))
  induction hb using Algebra.adjoin_induction with
  | mem e he =>
    obtain ⟨⟨t, m⟩, rfl⟩ := he
    exact circle_slide_mem R P lam s t m
  | algebraMap c =>
    refine Submodule.mem_sup_left (Submodule.subset_span ⟨0, algebraMap k _ c,
      Subalgebra.algebraMap_mem _ c, ?_⟩)
    rw [pow_zero, one_mul, AlgHom.commutes, AlgHom.commutes]
  | add e e' _ _ he he' => rw [map_add]; exact add_mem he he'
  | mul e e' _ _ he he' =>
    rw [map_mul]
    obtain ⟨g, hg, r, hr, er⟩ := Submodule.mem_sup.1 he
    obtain ⟨g', hg', r', hr', er'⟩ := Submodule.mem_sup.1 he'
    rw [← er, ← er', add_mul, mul_add, add_assoc]
    refine add_mem ?_ (Submodule.mem_sup_right (add_mem (mul_mem_relations_left (hGd hg) hr')
      (mul_mem_relations_right hr (add_mem (hGd hg') (relations_le_diagrams lam _ _ hr')))))
    have hgg := Submodule.mul_mem_mul hg hg'
    rw [Submodule.span_mul_span] at hgg
    refine (Submodule.span_le.2 ?_) hgg
    rintro _ ⟨_, ⟨i, b, hb, rfl⟩, _, ⟨i', b', hb', rfl⟩, rfl⟩
    have hbd := crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hb)
    have hi : dotAt k R [] s [] ^ i ∈ (quiver R).diagrams k [s] [s] := by
      simpa using pow_dotAt_mem_diagrams [] s [] i
    have hi' : dotAt k R [] s [] ^ i' ∈ (quiver R).diagrams k [s] [s] := by
      simpa using pow_dotAt_mem_diagrams [] s [] i'
    have hb'' : (quiver R).whisker k [s] [] b' ∈ (quiver R).diagrams k [s] [s] := by
      simpa using whisker_mem_diagrams [s] []
        (crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hb'))
    have hs : (presentation R P).Congr lam [s] [s]
        ((quiver R).whisker k [s] [] b * dotAt k R [] s [] ^ i')
        (dotAt k R [] s [] ^ i' * (quiver R).whisker k [s] [] b) := by
      simpa [whisker_nil] using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
        (v := []) hi' hbd).symm
    have h := (Congr.mul_left (S := presentation R P) hi hs).mul_right hb''
    have hcalc : dotAt k R [] s [] ^ i * (quiver R).whisker k [s] [] b *
        (dotAt k R [] s [] ^ i' * (quiver R).whisker k [s] [] b') =
          (dotAt k R [] s [] ^ i * ((quiver R).whisker k [s] [] b * dotAt k R [] s [] ^ i') *
            (quiver R).whisker k [s] [] b' -
          dotAt k R [] s [] ^ i * (dotAt k R [] s [] ^ i' * (quiver R).whisker k [s] [] b) *
            (quiver R).whisker k [s] [] b') +
          dotAt k R [] s [] ^ (i + i') * (quiver R).whisker k [s] [] (b * b') := by
      simp [pow_add, mul_assoc]
    show dotAt k R [] s [] ^ i * (quiver R).whisker k [s] [] b *
        (dotAt k R [] s [] ^ i' * (quiver R).whisker k [s] [] b') ∈ _
    rw [hcalc]
    exact add_mem (Submodule.mem_sup_right h)
      (Submodule.mem_sup_left (Submodule.subset_span ⟨i + i', _, mul_mem hb hb', rfl⟩))

/-- To place a combination with circles to the left of its last strand in a submodule it suffices
to do so with dots on that strand and circles at the right. -/
lemma mul_circles_mul_mem {M : Submodule k ((quiver R).DiagramAlgebra k)} {s : SignedIndex I}
    (hM : (presentation R P).relations lam x y ≤ M)
    (hF : F ∈ (quiver R).diagrams k x (yy ++ [s])) (hL : L ∈ (quiver R).diagrams k (yy ++ [s]) y)
    (hb : b ∈ circles k R)
    (h : ∀ i, ∀ b ∈ circles k R,
      F * dotAt k R yy s [] ^ i * L * (quiver R).whisker k y [] b ∈ M) :
    F * (quiver R).whisker k yy [s] b * L ∈ M := by
  obtain ⟨g, hg, r, hr, e⟩ := Submodule.mem_sup.1 (whisker_circles_mem R P lam s hb)
  have e' : (quiver R).whisker k yy [s] b =
      (quiver R).whisker k yy [] g + (quiver R).whisker k yy [] r := by
    rw [← map_add, e]
    simp [whisker_whisker]
  rw [e', mul_add, add_mul]
  refine add_mem ?_ (hM (mul_mem_relations_right (mul_mem_relations_left hF ?_) hL))
  · clear e e'
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨i, b', hb', rfl⟩ := hg
      have hbd := crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hb')
      have hs : (presentation R P).Congr lam (yy ++ [s]) y
          ((quiver R).whisker k (yy ++ [s]) [] b' * L) (L * (quiver R).whisker k y [] b') := by
        simpa [whisker_nil] using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
          (v := []) hL hbd).symm
      have hd : F * dotAt k R yy s [] ^ i ∈ (quiver R).diagrams k x (yy ++ [s]) :=
        mul_mem_diagrams hF (by simpa using pow_dotAt_mem_diagrams yy s [] i)
      have h₁ := hM (Congr.mul_left (S := presentation R P) hd hs)
      have h₂ := add_mem h₁ (h i b' hb')
      simpa [dotAt, whisker_slice, whisker_whisker, map_pow, mul_assoc] using h₂
    | zero => simp
    | add g g' _ _ h h' => rw [map_add, mul_add, add_mul]; exact add_mem h h'
    | smul c g _ h => rw [map_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c h
  · simpa [Congr] using congr_whiskerLeft (R := R) (P := P) (a := r) (b := 0) yy (by simpa [Congr]
      using hr)

/-- A downward strand across level diagrams gives sorted diagrams. -/
lemma neg_straddle_mem {p p' r₁ d₁ u₁ c₁ : List I} {i : I} (j : ℕ) {n : ℕ}
    (ha : a ∈ sortedSpan k R p (r₁ ++ d₁) p' (u₁ ++ c₁)) :
    (quiver R).whisker k (p.map pos ++ r₁.map neg) [] (chain k R (neg i) (d₁.map neg)) *
        (quiver R).whisker k [] [neg i] a *
        ((quiver R).whisker k (p'.map pos ++ u₁.map neg) []
          (chainLeft k R (neg i) (c₁.map neg)) *
          dotAt k R (p'.map pos ++ u₁.map neg) (neg i) (c₁.map neg) ^ j) ∈
      sortedSpan k R p (r₁ ++ i :: d₁) p' (u₁ ++ i :: c₁) ⊔
        shortSpan R P lam n (p.map pos ++ (r₁ ++ i :: d₁).map neg)
          (p'.map pos ++ (u₁ ++ i :: c₁).map neg) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨U, hU, V, hV, β, hβ, rfl⟩ := ha
    set Q : SignedSequence I := (r₁ ++ i :: d₁).map neg with hQ
    set qq : SignedSequence I := (r₁ ++ d₁).map neg with hqq
    set qq' : SignedSequence I := (u₁ ++ c₁).map neg with hqq'
    set C := (quiver R).whisker k (r₁.map neg) [] (chain k R (neg i) (d₁.map neg)) with hC
    set L := (quiver R).whisker k (u₁.map neg) [] (chainLeft k R (neg i) (c₁.map neg)) *
      dotAt k R (u₁.map neg) (neg i) (c₁.map neg) ^ j with hL
    have hCl : C ∈ levelDiagrams k R Q (qq ++ [neg i]) := by
      simpa [hC, hQ, hqq] using whisker_mem_levelDiagrams (r₁.map neg) []
        (chain_mem_levelDiagrams (k := k) (R := R) (neg i) (c := d₁.map neg) (by
          intro q hq
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 hq
          rfl))
    have hLl : L ∈ levelDiagrams k R (qq' ++ [neg i]) ((u₁ ++ i :: c₁).map neg) := by
      have h₁ : (quiver R).whisker k (u₁.map neg) [] (chainLeft k R (neg i) (c₁.map neg)) ∈
          levelDiagrams k R (qq' ++ [neg i]) ((u₁ ++ i :: c₁).map neg) := by
        simpa [hqq'] using whisker_mem_levelDiagrams (u₁.map neg) []
          (chainLeft_mem_levelDiagrams (k := k) (R := R) (neg i) (c := c₁.map neg) (by
            intro q hq
            obtain ⟨l, -, rfl⟩ := List.mem_map.1 hq
            rfl))
      refine mul_mem_levelDiagrams h₁ (pow_mem_levelDiagrams ?_ j)
      simpa using dotAt_mem_levelDiagrams (k := k) (R := R) (u₁.map neg) (neg i) (c₁.map neg)
    have hUd := levelDiagrams_le_diagrams hU
    have hVd := levelDiagrams_le_diagrams hV
    have hCd := levelDiagrams_le_diagrams hCl
    have hF : (quiver R).whisker k [] Q U * (quiver R).whisker k (p'.map pos) [] C *
        (quiver R).whisker k (p'.map pos) [neg i] V ∈ (quiver R).diagrams k
          (p.map pos ++ Q) (p'.map pos ++ qq' ++ [neg i]) := by
      refine mul_mem_diagrams (y := p'.map pos ++ qq ++ [neg i])
        (mul_mem_diagrams (y := p'.map pos ++ Q) ?_ ?_) ?_
      · simpa using whisker_mem_diagrams [] Q hUd
      · simpa using whisker_mem_diagrams (p'.map pos) [] hCd
      · simpa using whisker_mem_diagrams (p'.map pos) [neg i] hVd
    have hL' : (quiver R).whisker k (p'.map pos) [] L ∈ (quiver R).diagrams k
        (p'.map pos ++ qq' ++ [neg i]) (p'.map pos ++ (u₁ ++ i :: c₁).map neg) := by
      simpa using whisker_mem_diagrams (p'.map pos) [] (levelDiagrams_le_diagrams hLl)
    have hmain := mul_circles_mul_mem (R := R) (P := P) (lam := lam) (yy := p'.map pos ++ qq')
      (M := sortedSpan k R p (r₁ ++ i :: d₁) p' (u₁ ++ i :: c₁) ⊔
        shortSpan R P lam n (p.map pos ++ Q) (p'.map pos ++ (u₁ ++ i :: c₁).map neg))
      (relations_le_shortSpan.trans le_sup_right) hF hL' hβ fun i' b hb => ?_
    · have hs : (presentation R P).Congr lam (p.map pos ++ Q) (p'.map pos ++ qq ++ [neg i])
          ((quiver R).whisker k (p.map pos) [] C * (quiver R).whisker k [] (qq ++ [neg i]) U)
          ((quiver R).whisker k [] Q U * (quiver R).whisker k (p'.map pos) [] C) := by
        simpa using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
          hUd hCd).symm
      have hR : (quiver R).whisker k (p'.map pos) [neg i] V *
          (quiver R).whisker k (p'.map pos ++ qq') [neg i] β *
          (quiver R).whisker k (p'.map pos) [] L ∈ (quiver R).diagrams k
            (p'.map pos ++ qq ++ [neg i]) (p'.map pos ++ (u₁ ++ i :: c₁).map neg) := by
        refine mul_mem_diagrams (mul_mem_diagrams (y := p'.map pos ++ qq' ++ [neg i]) ?_ ?_) hL'
        · simpa using whisker_mem_diagrams (p'.map pos) [neg i] hVd
        · simpa using whisker_mem_diagrams (p'.map pos ++ qq') [neg i]
            (crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hβ))
      have h₁ := add_mem (show _ ∈ sortedSpan k R p (r₁ ++ i :: d₁) p' (u₁ ++ i :: c₁) ⊔
        shortSpan R P lam n (p.map pos ++ Q) (p'.map pos ++ (u₁ ++ i :: c₁).map neg) from
          Submodule.mem_sup_right (relations_le_shortSpan (hs.mul_right hR))) hmain
      simpa [hC, hL, hQ, hqq, hqq', dotAt, whisker_slice, whisker_whisker, map_pow, mul_assoc]
        using h₁
    · refine Submodule.mem_sup_left (Submodule.subset_span ⟨U, hU,
        C * (quiver R).whisker k [] [neg i] V * dotAt k R qq' (neg i) [] ^ i' * L,
        mul_mem_levelDiagrams (y := qq' ++ [neg i]) (mul_mem_levelDiagrams (y := qq' ++ [neg i])
          (mul_mem_levelDiagrams hCl ?_) ?_) hLl,
        b, hb, ?_⟩)
      · simpa using whisker_mem_levelDiagrams [] [neg i] hV
      · simpa using pow_mem_levelDiagrams (dotAt_mem_levelDiagrams qq' (neg i) []) i'
      · simp [hQ, dotAt, whisker_slice, whisker_whisker, map_pow, mul_assoc]
  | zero => simp
  | add a a' _ _ h h' => rw [map_add, mul_add, add_mul]; exact add_mem h h'
  | smul c a _ h => rw [map_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c h

/-- An upward strand across level diagrams gives sorted diagrams modulo shorter sequences. -/
lemma pos_straddle_mem {r₁ d₁ u₁ c₁ q q' : List I} {i : I} (j : ℕ) {n : ℕ}
    (hn : (u₁ ++ c₁).length + q.length + 1 ≤ n)
    (ha : a ∈ sortedSpan k R (r₁ ++ d₁) q (u₁ ++ c₁) q') :
    (quiver R).whisker k (r₁.map pos) [] (chain k R (pos i) (d₁.map pos ++ q.map neg)) *
        (quiver R).whisker k [] [pos i] a *
        ((quiver R).whisker k (u₁.map pos) []
          (chainLeft k R (pos i) (c₁.map pos ++ q'.map neg)) *
          dotAt k R (u₁.map pos) (pos i) (c₁.map pos ++ q'.map neg) ^ j) ∈
      sortedSpan k R (r₁ ++ i :: d₁) q (u₁ ++ i :: c₁) q' ⊔
        shortSpan R P lam n ((r₁ ++ i :: d₁).map pos ++ q.map neg)
          ((u₁ ++ i :: c₁).map pos ++ q'.map neg) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨U, hU, V, hV, β, hβ, rfl⟩ := ha
    by_cases hlen : q.length = q'.length
    swap
    · have : levelDiagrams k R (q.map neg) (q'.map neg) = ⊥ :=
        levelDiagrams_eq_bot (by simpa using hlen)
      rw [this, Submodule.mem_bot] at hV
      simp [hV]
    set s : SignedIndex I := pos i with hs
    set N : SignedSequence I := q.map neg with hN
    set N' : SignedSequence I := q'.map neg with hN'
    set pp : SignedSequence I := (r₁ ++ d₁).map pos with hpp
    set pp' : SignedSequence I := (u₁ ++ c₁).map pos with hpp'
    set A := (quiver R).whisker k (r₁.map pos) [] (chain k R s (d₁.map pos)) with hA
    set E := (quiver R).whisker k (u₁.map pos) [] (chainLeft k R s (c₁.map pos)) *
      dotAt k R (u₁.map pos) s (c₁.map pos) ^ j with hE
    have hAl : A ∈ levelDiagrams k R ((r₁ ++ i :: d₁).map pos) (pp ++ [s]) := by
      simpa [hA, hpp, hs] using whisker_mem_levelDiagrams (r₁.map pos) []
        (chain_mem_levelDiagrams (k := k) (R := R) s (c := d₁.map pos) (by
          intro t ht
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
          rfl))
    have hEl : E ∈ levelDiagrams k R (pp' ++ [s]) ((u₁ ++ i :: c₁).map pos) := by
      have h₁ : (quiver R).whisker k (u₁.map pos) [] (chainLeft k R s (c₁.map pos)) ∈
          levelDiagrams k R (pp' ++ [s]) ((u₁ ++ i :: c₁).map pos) := by
        simpa [hpp', hs] using whisker_mem_levelDiagrams (u₁.map pos) []
          (chainLeft_mem_levelDiagrams (k := k) (R := R) s (c := c₁.map pos) (by
            intro t ht
            obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
            rfl))
      refine mul_mem_levelDiagrams h₁ (pow_mem_levelDiagrams ?_ j)
      simpa [hs] using dotAt_mem_levelDiagrams (k := k) (R := R) (u₁.map pos) s (c₁.map pos)
    set Y : SignedSequence I := (u₁ ++ i :: c₁).map pos ++ N' with hY
    set X₀ : SignedSequence I := (r₁ ++ i :: d₁).map pos ++ N with hX₀
    set C := chain k R s N with hC
    set C' := chainLeft k R s N' with hC'
    have hUd := levelDiagrams_le_diagrams hU
    have hVd := levelDiagrams_le_diagrams hV
    have hCd : C ∈ (quiver R).diagrams k ([s] ++ N) (N ++ [s]) := chain_mem s N
    have hC'd : C' ∈ (quiver R).diagrams k (N' ++ [s]) ([s] ++ N') := chainLeft_mem s N'
    have hAN : (quiver R).whisker k [] N (A * (quiver R).whisker k [] [s] U) ∈
        (quiver R).diagrams k X₀ (pp' ++ [s] ++ N) := by
      refine (whisker_mem_diagrams [] N (mul_mem_diagrams (levelDiagrams_le_diagrams hAl)
        (by simpa using whisker_mem_diagrams [] [s] hUd)) |> fun h => ?_)
      simpa [hX₀] using h
    have hF : (quiver R).whisker k [] N (A * (quiver R).whisker k [] [s] U) *
        (quiver R).whisker k pp' [] (C * (quiver R).whisker k [] [s] V) ∈
          (quiver R).diagrams k X₀ (pp' ++ N' ++ [s]) := by
      refine mul_mem_diagrams hAN ?_
      simpa using whisker_mem_diagrams pp' []
        (mul_mem_diagrams hCd (by simpa using whisker_mem_diagrams [] [s] hVd))
    have hL : (quiver R).whisker k pp' [] C' * (quiver R).whisker k [] N' E ∈
        (quiver R).diagrams k (pp' ++ N' ++ [s]) Y := by
      refine mul_mem_diagrams (y := pp' ++ [s] ++ N') ?_ ?_
      · simpa using whisker_mem_diagrams pp' [] hC'd
      · simpa [hY] using whisker_mem_diagrams [] N' (levelDiagrams_le_diagrams hEl)
    have hmain := mul_circles_mul_mem (R := R) (P := P) (lam := lam) (yy := pp' ++ N')
      (M := sortedSpan k R (r₁ ++ i :: d₁) q (u₁ ++ i :: c₁) q' ⊔ shortSpan R P lam n X₀ Y)
      (relations_le_shortSpan.trans le_sup_right) hF hL hβ fun i' b hb => ?_
    · have hsl : (presentation R P).Congr lam (pp ++ [s] ++ N) (pp' ++ N ++ [s])
          ((quiver R).whisker k pp [] C * (quiver R).whisker k [] (N ++ [s]) U)
          ((quiver R).whisker k [] ([s] ++ N) U * (quiver R).whisker k pp' [] C) := by
        simpa using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := []) (v := [])
          hUd hCd).symm
      have hAd : (quiver R).whisker k [] N A ∈ (quiver R).diagrams k X₀ (pp ++ [s] ++ N) := by
        simpa [hX₀] using whisker_mem_diagrams [] N (levelDiagrams_le_diagrams hAl)
      have hR : (quiver R).whisker k pp' [s] V *
          (quiver R).whisker k (pp' ++ N') [s] β *
          ((quiver R).whisker k pp' [] C' * (quiver R).whisker k [] N' E) ∈
            (quiver R).diagrams k (pp' ++ N ++ [s]) Y := by
        refine mul_mem_diagrams (mul_mem_diagrams (y := pp' ++ N' ++ [s]) ?_ ?_) hL
        · simpa using whisker_mem_diagrams pp' [s] hVd
        · simpa using whisker_mem_diagrams (pp' ++ N') [s]
            (crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hβ))
      have h₁ := add_mem (show _ ∈ sortedSpan k R (r₁ ++ i :: d₁) q (u₁ ++ i :: c₁) q' ⊔
          shortSpan R P lam n X₀ Y from Submodule.mem_sup_right (relations_le_shortSpan
            ((Congr.mul_left (S := presentation R P) hAd hsl).mul_right hR))) hmain
      simpa [hA, hE, hC, hC', hX₀, hY, hpp, hpp', chain_append, chainLeft_append, dotAt,
        whisker_slice, whisker_whisker, map_pow, mul_assoc] using h₁
    · obtain ⟨c, hc⟩ := chain_mul_chainLeft_short R P i lam q'
      have hd : dotAt k R N' s [] ^ i' ∈ (quiver R).diagrams k (N' ++ [s]) (N' ++ [s]) := by
        simpa using pow_dotAt_mem_diagrams N' s [] i'
      have hd₀ : dotAt k R [] s N' ^ i' ∈ (quiver R).diagrams k ([s] ++ N') ([s] ++ N') := by
        simpa using pow_dotAt_mem_diagrams [] s N' i'
      have hVs : (quiver R).whisker k [s] [] V ∈
          (quiver R).diagrams k ([s] ++ N) ([s] ++ N') := by
        simpa using whisker_mem_diagrams [s] [] hVd
      have hC0 : chain k R s N' ∈ (quiver R).diagrams k ([s] ++ N') (N' ++ [s]) := chain_mem s N'
      have hdots : ∀ m : ℕ, CongrShort R P lam (q'.length + 1) ([s] ++ N') (N' ++ [s])
          (chain k R s N' * dotAt k R N' s [] ^ m) (dotAt k R [] s N' ^ m * chain k R s N') := by
        intro m
        induction m with
        | zero => exact CongrShort.of_eq (by simp)
        | succ m ih =>
          have h₁ := ih.mul_right (show dotAt k R N' s [] ∈
            (quiver R).diagrams k (N' ++ [s]) (N' ++ [s]) by
              simpa using pow_dotAt_mem_diagrams N' s [] 1)
          have h₂ := CongrShort.mul_left (show dotAt k R [] s N' ^ m ∈
            (quiver R).diagrams k ([s] ++ N') ([s] ++ N') by
              simpa using pow_dotAt_mem_diagrams [] s N' m) (chain_mul_dot_short R P i lam q')
          simp only [mul_assoc] at h₁ h₂
          simp only [pow_succ, mul_assoc]
          exact h₁.trans h₂
      have k₁ : CongrShort R P lam (q.length + 1) ([s] ++ N) ([s] ++ N')
          (C * (quiver R).whisker k [] [s] V * dotAt k R N' s [] ^ i' * C')
          (c • ((quiver R).whisker k [s] [] V * dotAt k R [] s N' ^ i')) := by
        have h₁ := (chain_natural_level_short R P lam i q hV).mul_right (mul_mem_diagrams hd hC'd)
        have h₂ := (CongrShort.mul_left hVs (hdots i')).mul_right hC'd
        have h₃ := CongrShort.mul_left (mul_mem_diagrams hVs hd₀) hc
        rw [← hlen] at h₂ h₃
        simp only [mul_assoc, mul_smul_comm, mul_one, ← hs, ← hN, ← hN', ← hC, ← hC'] at h₁ h₂ h₃
        simp only [mul_assoc]
        exact h₁.trans (h₂.trans h₃)
      have k₂ : CongrShort R P lam n (pp' ++ [s] ++ N) (pp' ++ [s] ++ N')
          ((quiver R).whisker k pp' []
            (C * (quiver R).whisker k [] [s] V * dotAt k R N' s [] ^ i' * C'))
          ((quiver R).whisker k pp' []
            (c • ((quiver R).whisker k [s] [] V * dotAt k R [] s N' ^ i'))) := by
        simpa using k₁.whiskerLeft pp' (m := n) (by
          simp [hpp'] at hn ⊢
          omega)
      set D₀ := dotAt k R pp' s [] ^ i' * E with hD₀
      have hD₀l : D₀ ∈ levelDiagrams k R (pp' ++ [s]) ((u₁ ++ i :: c₁).map pos) :=
        mul_mem_levelDiagrams
          (by simpa using pow_mem_levelDiagrams (dotAt_mem_levelDiagrams pp' s []) i') hEl
      have hEN : (quiver R).whisker k [] N' E * (quiver R).whisker k Y [] b ∈
          (quiver R).diagrams k (pp' ++ [s] ++ N') Y := by
        refine mul_mem_diagrams (y := Y) ?_ ?_
        · simpa [hY] using whisker_mem_diagrams [] N' (levelDiagrams_le_diagrams hEl)
        · simpa using whisker_mem_diagrams Y []
            (crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hb))
      have hfin : (quiver R).whisker k [] N (A * (quiver R).whisker k [] [s] U * D₀) *
          (quiver R).whisker k ((u₁ ++ i :: c₁).map pos) [] V * (quiver R).whisker k Y [] b ∈
            sortedSpan k R (r₁ ++ i :: d₁) q (u₁ ++ i :: c₁) q' :=
        Submodule.subset_span ⟨_, mul_mem_levelDiagrams (mul_mem_levelDiagrams hAl
          (by simpa using whisker_mem_levelDiagrams [] [s] hU)) hD₀l, V, hV, b, hb, rfl⟩
      have hsV : (presentation R P).Congr lam (pp' ++ [s] ++ N) Y
          ((quiver R).whisker k (pp' ++ [s]) [] V * (quiver R).whisker k [] N' D₀)
          ((quiver R).whisker k [] N D₀ *
            (quiver R).whisker k ((u₁ ++ i :: c₁).map pos) [] V) := by
        simpa [hY] using (slide_strands (R := R) (P := P) (lam := lam) (u := []) (m := [])
          (v := []) (levelDiagrams_le_diagrams hD₀l) hVd).symm
      have hbY : (quiver R).whisker k Y [] b ∈ (quiver R).diagrams k Y Y := by
        simpa using whisker_mem_diagrams Y []
          (crossingLE_le_diagrams (circles_mem_crossingLE (R := R) (P := P) (lam := lam) hb))
      have g₁ := (CongrShort.mul_left hAN k₂).mul_right hEN
      have g₂ := CongrShort.of_congr (n := n)
        ((Congr.mul_left (S := presentation R P) hAN hsV).mul_right hbY)
      have g₂' := g₂.const_smul c
      have h₁ := add_mem (Submodule.mem_sup_right
        (S := sortedSpan k R (r₁ ++ i :: d₁) q (u₁ ++ i :: c₁) q') g₁)
        (add_mem (Submodule.mem_sup_right
          (S := sortedSpan k R (r₁ ++ i :: d₁) q (u₁ ++ i :: c₁) q') g₂')
          (Submodule.smul_mem _ c (Submodule.mem_sup_left (T := shortSpan R P lam n X₀ Y) hfin)))
      simpa [hD₀, dotAt, whisker_slice, whisker_whisker, map_pow, mul_assoc] using h₁
  | zero => simp
  | add a a' _ _ h h' => rw [map_add, mul_add, add_mul]; exact add_mem h h'
  | smul c a _ h => rw [map_smul, mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c h

variable (R P) in
/-- Modulo diagrams through shorter sequences the diagrams between sorted sequences are level
diagrams of the upward strands beside those of the downward strands, times circles. -/
theorem diagrams_le_sortedSpan (n : ℕ) :
    ∀ (lam : X) (p q p' q' : List I), p.length + q.length = n → p'.length + q'.length = n →
      (quiver R).diagrams k (p.map pos ++ q.map neg) (p'.map pos ++ q'.map neg) ≤
        sortedSpan k R p q p' q' ⊔
          shortSpan R P lam n (p.map pos ++ q.map neg) (p'.map pos ++ q'.map neg) := by
  induction n with
  | zero =>
    intro lam p q p' q' hn hn'
    obtain ⟨rfl, rfl⟩ : p = [] ∧ q = [] :=
      ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    obtain ⟨rfl, rfl⟩ : p' = [] ∧ q' = [] :=
      ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    refine (diagrams_nil_le R P lam).trans (sup_le_sup (Submodule.span_le.2 ?_)
      relations_le_shortSpan)
    rintro _ ⟨l, rfl⟩
    refine Submodule.subset_span ⟨1, one_mem_levelDiagrams _, 1, one_mem_levelDiagrams _,
      circleProd k R l, list_prod_mem fun b hb => ?_, by simp⟩
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hb
    exact circle_mem_circles _ _
  | succ n ih =>
    intro lam p q p' q' hn hn' a ha
    set x : SignedSequence I := p.map pos ++ q.map neg with hx
    set y : SignedSequence I := p'.map pos ++ q'.map neg with hy
    set M := sortedSpan k R p q p' q' ⊔ shortSpan R P lam (n + 1) x y with hMdef
    have hrel : (presentation R P).relations lam x y ≤ M :=
      relations_le_shortSpan.trans le_sup_right
    have hg : nestedCup k R x * (quiver R).whisker k [] (swapReverse x) a ∈
        (quiver R).diagrams k [] (y ++ swapReverse x) := by
      refine mul_mem_diagrams (nestedCup_mem x) ?_
      simpa using whisker_mem_diagrams [] (swapReverse x) ha
    have hne : y ++ swapReverse x ≠ [] := by
      intro h
      have hl := congrArg List.length h
      simp only [swapReverse, hy, hx, List.length_append, List.length_map, List.length_reverse,
        List.length_nil] at hl
      omega
    suffices hu : unbend k R x y (nestedCup k R x * (quiver R).whisker k [] (swapReverse x) a) ∈
        M by
      have h := sub_mem hu (hrel (unbend_bend R P lam ha))
      simpa using h
    obtain ⟨g, hg', r, hr, hgr⟩ :=
      Submodule.mem_sup.1 (diagrams_le_span_arc R P (lam + R.seqWeight x) hne hg)
    rw [← hgr, map_add]
    refine add_mem ?_ (hrel (unbend_mem_relations hr))
    clear hg hgr hr
    induction hg' using Submodule.span_induction with
    | zero => simp
    | add g g' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul c g _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
    | mem g hg =>
      obtain ⟨⟨⟨u, s, c, e⟩, hpos⟩, j, b, hb, rfl⟩ := hg
      refine unbend_arc_mem (n := n + 1) (by simp [hx]; omega) (by simp [hy]; omega) le_sup_right
        hpos hb fun r d c' hx' hy' hc he => ?_
      subst hc he
      have hb' : unbend k R (r ++ d) (u ++ c') b ∈ (quiver R).diagrams k (r ++ d) (u ++ c') :=
        unbend_mem (by simpa using hb)
      have hmap : ∀ {S : Submodule k ((quiver R).DiagramAlgebra k)},
          (∀ a' ∈ S, (quiver R).whisker k r [] (chain k R s d) *
            (quiver R).whisker k [] [s] a' *
            ((quiver R).whisker k u [] (chainLeft k R s c') * dotAt k R u s c' ^ j) ∈ M) →
          (∀ e, e ∈ S ⊔ shortSpan R P (lam + R.seqWeight [s]) n (r ++ d) (u ++ c') →
            (quiver R).whisker k r [] (chain k R s d) * (quiver R).whisker k [] [s] e *
            ((quiver R).whisker k u [] (chainLeft k R s c') * dotAt k R u s c' ^ j) ∈ M) := by
        intro S hS e he
        obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := Submodule.mem_sup.1 he
        rw [map_add, mul_add, add_mul]
        refine add_mem (hS _ hg₁) (Submodule.mem_sup_right ?_)
        refine shortSpan_mul_right (y := u ++ c' ++ [s])
          (shortSpan_mul_left (y := r ++ d ++ [s]) ?_ ?_) ?_
        · rw [hx']
          simpa using whisker_mem_diagrams r [] (chain_mem (k := k) (R := R) s d)
        · simpa using whisker_mem_shortSpan [] [s] hg₂
        · rw [hy']
          refine mul_mem_diagrams ?_ (pow_dotAt_mem_diagrams u s c' j)
          simpa using whisker_mem_diagrams u [] (chainLeft_mem (k := k) (R := R) s c')
      cases s with
      | pos i =>
        obtain ⟨r₁, d₁, rfl, rfl, rfl⟩ := posNeg_eq_append_pos hx'
        obtain ⟨u₁, c₁, rfl, rfl, rfl⟩ := posNeg_eq_append_pos hy'
        simp only [List.length_append, List.length_cons] at hn hn'
        refine hmap (S := sortedSpan k R (r₁ ++ d₁) q (u₁ ++ c₁) q') (fun a' ha' => ?_) _ ?_
        · by_cases hlen : q.length = q'.length
          · exact pos_straddle_mem j (by simp; omega) ha'
          · have hbot : sortedSpan k R (r₁ ++ d₁) q (u₁ ++ c₁) q' = ⊥ := by
              refine Submodule.span_eq_bot.2 ?_
              rintro _ ⟨U, -, V, hV, β, -, rfl⟩
              rw [levelDiagrams_eq_bot (by simpa using hlen), Submodule.mem_bot] at hV
              simp [hV]
            rw [hbot, Submodule.mem_bot] at ha'
            simp [ha']
        · simpa using ih (lam + R.seqWeight [pos i]) (r₁ ++ d₁) q (u₁ ++ c₁) q'
            (by simp; omega) (by simp; omega) (by simpa using hb')
      | neg i =>
        obtain ⟨r₁, d₁, rfl, rfl, rfl⟩ := posNeg_eq_append_neg hx'
        obtain ⟨u₁, c₁, rfl, rfl, rfl⟩ := posNeg_eq_append_neg hy'
        simp only [List.length_append, List.length_cons] at hn hn'
        refine hmap (S := sortedSpan k R p (r₁ ++ d₁) p' (u₁ ++ c₁))
          (fun a' ha' => neg_straddle_mem j ha') _ ?_
        simpa using ih (lam + R.seqWeight [neg i]) p (r₁ ++ d₁) p' (u₁ ++ c₁)
          (by simp; omega) (by simp; omega) (by simpa using hb')

end CategorifiedQuantumGroup

end Canon
