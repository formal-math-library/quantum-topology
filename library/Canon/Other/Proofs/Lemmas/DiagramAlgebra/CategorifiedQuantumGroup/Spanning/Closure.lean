import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Spanning.ArcCases

/-!
# Arc diagrams span

Every combination of diagrams from the empty sequence is, modulo the relations, a combination of
arc diagrams with no more crossings. The proof is by induction on the number of crossings, then on
the slices from the top, then on the length of the boundary: a piece on top of an arc either
slides below it or changes it by one of the moves on arcs.

## Main results

* `Canon.CategorifiedQuantumGroup.crossingLE_le_generated`.
* `Canon.CategorifiedQuantumGroup.exists_mem_generated`.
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

/-- An element of a split list lies before, at or after an element of another splitting of it. -/
lemma append_cons_eq_append_cons_cases {α : Type*} {l r u w : List α} {t s : α}
    (h : l ++ t :: r = u ++ s :: w) :
    (∃ d, u = l ++ t :: d ∧ r = d ++ s :: w) ∨ (l = u ∧ t = s ∧ r = w) ∨
      ∃ d, l = u ++ s :: d ∧ w = d ++ t :: r := by
  rcases List.append_eq_append_iff.1 h with ⟨d, rfl, h₂⟩ | ⟨d, rfl, h₂⟩
  · cases d with
    | nil => simp_all
    | cons t' d => left; refine ⟨d, ?_⟩; simp_all
  · cases d with
    | nil => simp_all
    | cons t' d => right; right; refine ⟨d, ?_⟩; simp_all

section Step

variable (hlow : ∀ N ≤ m, ∀ z, crossingBelow R P lam N [] z ≤ generated R P lam N z)
include hlow

/-- A dot on top of an arc diagram. -/
lemma mul_dot_mem_generated {z : SignedSequence I}
    (hrec : ∀ z', z'.length < z.length → PieceClosed R P lam m z')
    (hg : ArcDiagram k R z n g) {t : SignedIndex I} (hz : l ++ [t] ++ r = z) (hn : n ≤ m) :
    g * (quiver R).whisker k l r (dotAt k R [] t []) ∈ generated R P lam n (l ++ [t] ++ r) := by
  cases hg with
  | nil => simp at hz
  | @insert u c e n g s j hg =>
    have hgen := hg.mem_generated (R := R) (P := P) (lam := lam) (le_refl n)
    have hz' : l ++ t :: r = u ++ s :: (c ++ s.swap :: e) := by simpa using hz
    rcases append_cons_eq_append_cons_cases hz' with
      ⟨d, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨d, rfl, hd⟩
    · simpa using mul_piece_left_mem_generated (R := R) (P := P) (lam := lam) (m := m) (x := [t]) d
        s j
        (hrec _ (by simp)) (by simpa using hg) (.dot t) (by omega)
    · simpa [dotAt, whisker_slice] using mul_dot_leg_left_mem_generated t j hgen
    · rcases append_cons_eq_append_cons_cases hd.symm with
        ⟨d', rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨d', rfl, rfl⟩
      · simpa [Nat.add_assoc] using mul_piece_inside_mem_generated hlow (x := [t]) (y := [t]) d d'
          s j (hrec _ (by simp)) rfl (by simpa using hgen) (.dot t)
          (chain_natural_dot R P _ s.swap t d d') (by simpa [Nat.add_assoc] using hn)
      · simpa [dotAt, whisker_slice] using mul_dot_leg_right_mem_generated hlow s j hgen hn
      · simpa using mul_piece_right_mem_generated (R := R) (P := P) (lam := lam) (m := m)
          (x := [t]) d' s j
          (hrec _ (by simp)) (by simpa using hg) (.dot t) (by omega)

/-- A crossing on top of an arc diagram. -/
lemma mul_crossing_mem_generated {z : SignedSequence I}
    (hrec : ∀ z', z'.length < z.length → PieceClosed R P lam m z')
    (hg : ArcDiagram k R z n g) {p q : SignedIndex I} (hz : l ++ [p, q] ++ r = z)
    (hn : n + 1 ≤ m) :
    g * (quiver R).whisker k l r (crossing k R p q) ∈
      generated R P lam (n + 1) (l ++ [q, p] ++ r) := by
  cases hg with
  | nil => simp at hz
  | @insert u c e n g s j hg =>
    have hgen := hg.mem_generated (R := R) (P := P) (lam := lam) (le_refl n)
    have hz' : l ++ p :: (q :: r) = u ++ s :: (c ++ s.swap :: e) := by simpa using hz
    rcases append_cons_eq_append_cons_cases hz' with
      ⟨d, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨d, rfl, hd⟩
    · cases d with
      | nil =>
        obtain ⟨rfl, rfl⟩ : q = s ∧ r = c ++ s.swap :: e := by simpa using hd
        simpa using mul_crossing_outer_left_mem_generated hlow p q j (by simpa using hgen) hn
      | cons q' d =>
        obtain ⟨rfl, rfl⟩ : q = q' ∧ r = d ++ s :: (c ++ s.swap :: e) := by simpa using hd
        simpa using mul_piece_left_mem_generated (R := R) (P := P) (lam := lam) (m := m)
            (x := [p, q]) d s j
          (hrec _ (by simp)) (by simpa using hg) (.crossing p q) (by omega)
    · cases c with
      | nil =>
        obtain ⟨rfl, rfl⟩ : q = p.swap ∧ r = e := by simpa using hd
        simpa using mul_crossing_legs_mem_generated hlow p j (by simpa using hgen)
          (by simpa using hn)
      | cons q' c =>
        obtain ⟨rfl, rfl⟩ : q = q' ∧ r = c ++ p.swap :: e := by simpa using hd
        simpa using mul_crossing_head_mem_generated hlow p q j (by simpa using hgen) hn
    · rcases append_cons_eq_append_cons_cases hd.symm with
        ⟨d', rfl, hd'⟩ | ⟨rfl, rfl, rfl⟩ | ⟨d', rfl, rfl⟩
      · cases d' with
        | nil =>
          obtain ⟨rfl, rfl⟩ : q = s.swap ∧ r = e := by simpa using hd'
          simpa using mul_crossing_last_mem_generated hlow s p j hgen (by simpa using hn)
        | cons q' d' =>
          obtain ⟨rfl, rfl⟩ : q = q' ∧ r = d' ++ s.swap :: e := by simpa using hd'
          simpa [Nat.add_assoc] using mul_piece_inside_mem_generated hlow (x := [p, q])
            (y := [q, p]) d d' s j (hrec _ (by simp)) rfl (by simpa using hgen) (.crossing p q)
            (chain_natural_crossing R P _ s.swap p q d d') (by simpa [Nat.add_assoc] using hn)
      · simpa using mul_crossing_outer_right_mem_generated (R := R) (P := P) (lam := lam) s q j
          (by simpa using hgen)
      · simpa using mul_piece_right_mem_generated (R := R) (P := P) (lam := lam) (m := m)
          (x := [p, q]) d'
          s j (hrec _ (by simp)) (by simpa using hg) (.crossing p q) (by omega)

/-- A cap on top of an arc diagram. -/
lemma mul_cap_mem_generated {z : SignedSequence I}
    (hrec : ∀ z', z'.length < z.length → PieceClosed R P lam m z')
    (hg : ArcDiagram k R z n g) {t : SignedIndex I} (hz : l ++ [t, t.swap] ++ r = z)
    (hn : n ≤ m) :
    g * (quiver R).whisker k l r ((quiver R).slice k [] (Generator.cap t) []) ∈
      generated R P lam n (l ++ r) := by
  rw [whisker_slice, List.append_nil, List.nil_append]
  cases hg with
  | nil => simp at hz
  | @insert u c e n g s j hg =>
    have hgen := hg.mem_generated (R := R) (P := P) (lam := lam) (le_refl n)
    have hz' : l ++ t :: (t.swap :: r) = u ++ s :: (c ++ s.swap :: e) := by simpa using hz
    rcases append_cons_eq_append_cons_cases hz' with
      ⟨d, rfl, hd⟩ | ⟨rfl, rfl, hd⟩ | ⟨d, rfl, hd⟩
    · cases d with
      | nil =>
        obtain ⟨rfl, rfl⟩ : t.swap = s ∧ r = c ++ s.swap :: e := by simpa using hd
        simpa using mul_cap_outer_left_mem_generated (R := R) (P := P) (lam := lam) t j
          (fun z' hz' => hrec z' (by simp [hz'])) (by simpa using hgen) hn
      | cons q' d =>
        obtain ⟨rfl, rfl⟩ : t.swap = q' ∧ r = d ++ s :: (c ++ s.swap :: e) := by simpa using hd
        simpa [whisker_slice] using
          mul_piece_left_mem_generated (R := R) (P := P) (lam := lam) (m := m)
          (x := [t, t.swap]) d s j (hrec _ (by simp)) (by simpa using hg) (.cap t) (by omega)
    · cases c with
      | nil =>
        obtain rfl : r = e := by simpa using hd
        simpa using mul_cap_legs_mem_generated (R := R) (P := P) (lam := lam) t j
          (fun z' hz' => hrec z' (by simp [hz'])) (by simpa using hgen) (by simpa using hn)
      | cons q' c =>
        obtain ⟨rfl, rfl⟩ : t.swap = q' ∧ r = c ++ t.swap :: e := by simpa using hd
        simpa using mul_cap_head_mem_generated hlow t j (by simpa using hgen) hn
    · rcases append_cons_eq_append_cons_cases hd.symm with
        ⟨d', rfl, hd'⟩ | ⟨rfl, rfl, rfl⟩ | ⟨d', rfl, rfl⟩
      · cases d' with
        | nil =>
          obtain ⟨hts, rfl⟩ : t.swap = s.swap ∧ r = e := by simpa using hd'
          obtain rfl : t = s := by simpa using congrArg SignedIndex.swap hts
          simpa using mul_cap_last_mem_generated hlow t j hgen (by simpa using hn)
        | cons q' d' =>
          obtain ⟨rfl, rfl⟩ : t.swap = q' ∧ r = d' ++ s.swap :: e := by simpa using hd'
          simpa [Nat.add_assoc] using mul_cap_inside_mem_generated hlow d d' s t j
            (by simpa using hgen) (by simpa [Nat.add_assoc] using hn)
      · simpa using mul_cap_outer_right_mem_generated (R := R) (P := P) (lam := lam) s j
          (fun z' hz' => hrec z' (by simp [hz'])) (by simpa using hgen) hn
      · simpa [whisker_slice] using mul_piece_right_mem_generated (R := R) (P := P) (lam := lam)
          (m := m)
          (x := [t, t.swap]) d' s j (hrec _ (by simp)) (by simpa using hg) (.cap t)
          (by omega)

/-- Pieces on top of generated diagrams give generated diagrams. -/
lemma pieceClosed (z : SignedSequence I) : PieceClosed R P lam m z := by
  induction hl : z.length using Nat.strong_induction_on generalizing z with
  | _ L ih =>
    subst hl
    have hrec : ∀ z' : SignedSequence I, z'.length < z.length → PieceClosed R P lam m z' :=
      fun z' h => ih z'.length h z' rfl
    intro n g hg l x r y c p hp hz hn
    cases hp with
    | cup s =>
      have h := mul_arc_mem_generated (m := n) s 0 (u := l) (c := []) (e := r) (n := n)
        (by simpa [← hz] using hg) (by simp)
      simpa [arc, chain, whisker_slice] using h
    | dot s =>
      subst hz
      exact generated_le (M := (generated R P lam n (l ++ [s] ++ r)).comap
          (LinearMap.mulRight k ((quiver R).whisker k l r (dotAt k R [] s []))))
        (fun i a hi ha =>
          generated_mono hi (mul_dot_mem_generated hlow hrec ha rfl (by omega)))
        (fun a ha => relations_le_generated (mul_mem_relations_right ha
          (whisker_mem_diagrams l r (Piece.dot s).mem_diagrams))) hg
    | crossing s t =>
      subst hz
      exact generated_le (M := (generated R P lam (n + 1) (l ++ [t, s] ++ r)).comap
          (LinearMap.mulRight k ((quiver R).whisker k l r (crossing k R s t))))
        (fun i a hi ha => generated_mono (by omega : i + 1 ≤ n + 1)
          (mul_crossing_mem_generated hlow hrec ha rfl (by omega)))
        (fun a ha => relations_le_generated (mul_mem_relations_right ha
          (whisker_mem_diagrams l r (crossing_mem s t)))) hg
    | cap s =>
      subst hz
      exact generated_le (M := (generated R P lam n (l ++ [] ++ r)).comap
          (LinearMap.mulRight k ((quiver R).whisker k l r
            ((quiver R).slice k [] (Generator.cap s) []))))
        (fun i a hi ha => generated_mono hi
          (by simpa using mul_cap_mem_generated hlow hrec ha rfl (by omega)))
        (fun a ha => relations_le_generated (mul_mem_relations_right ha
          (whisker_mem_diagrams l r (Piece.cap s).mem_diagrams))) hg

end Step

/-- A diagram splits off its top slice. -/
lemma isDiagram_concat {p : List (quiver R).Slice} {s : (quiver R).Slice} :
    ∀ {x y : SignedSequence I}, IsDiagram x (p ++ [s]) y →
      IsDiagram x p s.source ∧ y = s.target := by
  induction p with
  | nil => intro x y h; exact ⟨h.1, h.2.symm⟩
  | cons t p ih => intro x y h; exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

variable (R P lam) in
/-- Arc diagrams with at most `m` crossings span, modulo the relations, the combinations of
diagrams from the empty sequence with at most `m` crossings. -/
theorem crossingLE_le_generated (m : ℕ) (z : SignedSequence I) :
    crossingLE R P lam m [] z ≤ generated R P lam m z := by
  induction m using Nat.strong_induction_on generalizing z with
  | _ m ih =>
    have hlow : ∀ N ≤ m, ∀ z, crossingBelow R P lam N [] z ≤ generated R P lam N z := by
      intro N hN z
      cases N with
      | zero => exact relations_le_generated
      | succ N => exact (ih N (by omega) z).trans (generated_mono N.le_succ)
    refine crossingLE_le ?_ relations_le_generated
    intro p hp hm
    induction p using List.reverseRecOn generalizing z m with
    | nil =>
      obtain rfl : [] = z := hp
      exact (ArcDiagram.nil (one_mem _)).mem_generated (Nat.zero_le _)
    | append_singleton p s hp' =>
      obtain ⟨h₁, rfl⟩ := isDiagram_concat hp
      have hc : diagramCrossings (p ++ [s]) = diagramCrossings p + s.gen.crossings := by
        simp [diagramCrossings]
      have h₂ := hp' m ih _ hlow h₁ (by omega)
      have h₃ : (MonoidAlgebra.single (FreeMonoid.ofList p) 1 : (quiver R).DiagramAlgebra k) ∈
          generated R P lam (diagramCrossings p) s.source := by
        by_cases h : diagramCrossings p = m
        · exact h ▸ h₂
        · exact ih _ (by omega) _ (single_mem_crossingLE h₁ le_rfl)
      have h₄ := pieceClosed hlow _ h₃ (l := s.left) (r := s.right) (piece_generator s.gen) rfl
        (by omega)
      refine generated_mono (m := diagramCrossings p + s.gen.crossings) (by omega) ?_
      rw [whisker_slice, List.append_nil, List.nil_append] at h₄
      simpa [FreeMonoid.ofList_append, GradedTwoQuiver.slice, Slice.target] using h₄

variable (R P lam) in
/-- Every combination of diagrams from the empty sequence is generated by arc diagrams. -/
theorem exists_mem_generated {z : SignedSequence I} (ha : a ∈ (quiver R).diagrams k [] z) :
    ∃ m, a ∈ generated R P lam m z :=
  (exists_mem_crossingLE (R := R) (P := P) (lam := lam) ha).imp fun m h =>
    crossingLE_le_generated R P lam m z h

end CategorifiedQuantumGroup

end Canon
