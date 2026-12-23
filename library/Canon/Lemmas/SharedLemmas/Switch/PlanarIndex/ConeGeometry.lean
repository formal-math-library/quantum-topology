/-
The blocks and the strips of two cuts of the square lattice by cones.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.Existence
import Canon.Lemmas.Quantum.Lattice.TwoDim.Cones

/-!
# The two cuts

For a slope `s` the cones of slopes `s/2` and `s` cut the lattice into the two halves of the inner
cone, four middle pieces and an upper and a lower outer piece.  Around each cut lie four strips,
one in each quadrant, between the slopes `s/4, 3s/4` and `7s/8, 2s`.

## Main definitions

* `SharedLemmas.Quantum.Lattice.conePiece`, `SharedLemmas.Quantum.Lattice.coneStrip`: the pieces and
  the strips.
* `SharedLemmas.Quantum.Lattice.coneBlocks`: the blocks they give.
-/

open SharedLemmas Quantum.Lattice

namespace SharedLemmas.Quantum.Lattice

/-- The sites with negative first coordinate. -/
def leftHalf : Set (Fin 2 → ℤ) := {p | p 0 < 0}

/-- The sites with first coordinate at least zero. -/
def rightHalf : Set (Fin 2 → ℤ) := {p | 0 ≤ p 0}

/-- The sites with second coordinate at least zero. -/
def upperHalf : Set (Fin 2 → ℤ) := {p | 0 ≤ p 1}

/-- The sites with negative second coordinate. -/
def lowerHalf : Set (Fin 2 → ℤ) := {p | p 1 < 0}

/-- The quadrants, numbered upper left, upper right, lower left and lower right. -/
def quadrant : Fin 4 → Set (Fin 2 → ℤ) :=
  ![upperHalf ∩ leftHalf, upperHalf ∩ rightHalf, lowerHalf ∩ leftHalf, lowerHalf ∩ rightHalf]

/-- The pieces of the two cuts at the slopes `s/2` and `s`. -/
def conePiece (s : ℝ) : Fin 2 ⊕ Fin 4 ⊕ Fin 2 → Set (Fin 2 → ℤ)
  | .inl i => slopeCone (s / 2) ∩ ![leftHalf, rightHalf] i
  | .inr (.inl i) => (slopeCone s \ slopeCone (s / 2)) ∩ quadrant i
  | .inr (.inr i) => (slopeCone s)ᶜ ∩ ![upperHalf, lowerHalf] i

/-- The strips around the two cuts and the sites outside them. -/
def coneStrip (s : ℝ) : Fin 4 ⊕ Fin 4 ⊕ Unit → Set (Fin 2 → ℤ)
  | .inl i => (slopeCone (3 * s / 4) \ slopeCone (s / 4)) ∩ quadrant i
  | .inr (.inl i) => (slopeCone (2 * s) \ slopeCone (7 * s / 8)) ∩ quadrant i
  | .inr (.inr _) => ((slopeCone (3 * s / 4) \ slopeCone (s / 4)) ∪
      (slopeCone (2 * s) \ slopeCone (7 * s / 8)))ᶜ

variable {s : ℝ}

/-- The blocks of the two cuts. -/
def coneBlocks (hs : 0 < s) : ConeBlocks (Fin 2 → ℤ) where
  U := upperHalf
  CL := slopeCone (s / 2) ∩ leftHalf
  CR := slopeCone (s / 2) ∩ rightHalf
  L := slopeCone (3 * s / 4) ∩ leftHalf
  R := slopeCone (3 * s / 4) ∩ rightHalf
  T := upperHalf \ slopeCone (s / 4)
  KL := slopeCone s ∩ leftHalf
  KR := slopeCone s ∩ rightHalf
  CL_subset := Set.inter_subset_inter_left _ (slopeCone_mono (by linarith))
  CR_subset := Set.inter_subset_inter_left _ (slopeCone_mono (by linarith))
  disjoint := Set.disjoint_left.2 fun p h h' => absurd (show p 0 < 0 from h.2) (not_lt.2 h'.2)
  outer_subset := fun p hp => ⟨hp.1, fun h => hp.2 ((lt_or_ge (p 0) 0).imp
    (fun h' => ⟨slopeCone_mono (by linarith) h, h'⟩)
    fun h' => ⟨slopeCone_mono (by linarith) h, h'⟩)⟩
  T_subset := Set.sdiff_subset
  CL_subset_K := Set.inter_subset_inter_left _ (slopeCone_mono (by linarith))
  CR_subset_K := Set.inter_subset_inter_left _ (slopeCone_mono (by linarith))
  stripL_subset := fun _ hp => ⟨slopeCone_mono (by linarith) hp.2.1, hp.2.2⟩
  stripR_subset := fun _ hp => ⟨slopeCone_mono (by linarith) hp.2.1, hp.2.2⟩

/-- Membership in the halves. -/
theorem mem_halves (p : Fin 2 → ℤ) :
    (p ∈ rightHalf ↔ p ∉ leftHalf) ∧ (p ∈ lowerHalf ↔ p ∉ upperHalf) := by
  simp only [rightHalf, leftHalf, lowerHalf, upperHalf, Set.mem_ofPred_eq, not_lt, not_le, iff_self,
    and_self]

/-- The quadrants cover the lattice. -/
theorem exists_mem_quadrant (p : Fin 2 → ℤ) : ∃ i, p ∈ quadrant i := by
  by_cases hx : p ∈ leftHalf <;> by_cases hy : p ∈ upperHalf
  · exact ⟨0, hy, hx⟩
  · exact ⟨2, (mem_halves p).2.2 hy, hx⟩
  · exact ⟨1, hy, (mem_halves p).1.2 hx⟩
  · exact ⟨3, (mem_halves p).2.2 hy, (mem_halves p).1.2 hx⟩

/-- The pieces cover the lattice. -/
theorem iUnion_conePiece : ⋃ i, conePiece s i = Set.univ := by
  refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
  by_cases h : p ∈ slopeCone (s / 2)
  · by_cases hx : p ∈ leftHalf
    · exact ⟨.inl 0, h, hx⟩
    · exact ⟨.inl 1, h, (mem_halves p).1.2 hx⟩
  by_cases h' : p ∈ slopeCone s
  · obtain ⟨i, hi⟩ := exists_mem_quadrant p
    exact ⟨.inr (.inl i), ⟨h', h⟩, hi⟩
  by_cases hy : p ∈ upperHalf
  · exact ⟨.inr (.inr 0), h', hy⟩
  · exact ⟨.inr (.inr 1), h', (mem_halves p).2.2 hy⟩

/-- The strips and their outside cover the lattice. -/
theorem iUnion_coneStrip : ⋃ i, coneStrip s i = Set.univ := by
  refine Set.eq_univ_of_forall fun p => Set.mem_iUnion.2 ?_
  obtain ⟨i, hi⟩ := exists_mem_quadrant p
  by_cases h : p ∈ slopeCone (3 * s / 4) \ slopeCone (s / 4)
  · exact ⟨.inl i, h, hi⟩
  by_cases h' : p ∈ slopeCone (2 * s) \ slopeCone (7 * s / 8)
  · exact ⟨.inr (.inl i), h', hi⟩
  · exact ⟨.inr (.inr ()), fun h'' => h''.elim h h'⟩

/-- A set that holds with a site of `P` all of it contains `P` or avoids it. -/
theorem subset_or_disjoint_of_forall {P S : Set (Fin 2 → ℤ)}
    (h : ∀ p ∈ P, ∀ q ∈ P, p ∈ S → q ∈ S) : P ⊆ S ∨ Disjoint P S := by
  by_cases hP : ∃ p ∈ P, p ∈ S
  · obtain ⟨p, hp, hpS⟩ := hP
    exact Or.inl fun q hq => h p hp q hq hpS
  · exact Or.inr (Set.disjoint_left.2 fun p hp hpS => hP ⟨p, hp, hpS⟩)

/-- Sites of one piece agree on what decides membership in the sets of the blocks. -/
theorem conePiece_agree (hs : 0 < s) {i : Fin 2 ⊕ Fin 4 ⊕ Fin 2} {p q : Fin 2 → ℤ}
    (hp : p ∈ conePiece s i) (hq : q ∈ conePiece s i) :
    (p ∈ slopeCone (s / 2) ↔ q ∈ slopeCone (s / 2)) ∧ (p ∈ slopeCone s ↔ q ∈ slopeCone s) ∧
      (p ∈ slopeCone s → (p ∈ leftHalf ↔ q ∈ leftHalf)) ∧
      (p ∉ slopeCone (s / 2) → (p ∈ upperHalf ↔ q ∈ upperHalf)) := by
  have hm : ∀ {p}, p ∈ slopeCone (s / 2) → p ∈ slopeCone s := fun h =>
    slopeCone_mono (by linarith) h
  rcases i with i | i | i
  · refine ⟨iff_of_true hp.1 hq.1, iff_of_true (hm hp.1) (hm hq.1), fun _ => ?_,
      fun h => absurd hp.1 h⟩
    fin_cases i
    · exact iff_of_true hp.2 hq.2
    · exact iff_of_false ((mem_halves p).1.1 hp.2) ((mem_halves q).1.1 hq.2)
  · refine ⟨iff_of_false hp.1.2 hq.1.2, iff_of_true hp.1.1 hq.1.1, fun _ => ?_, fun _ => ?_⟩ <;>
      fin_cases i
    · exact iff_of_true hp.2.2 hq.2.2
    · exact iff_of_false ((mem_halves p).1.1 hp.2.2) ((mem_halves q).1.1 hq.2.2)
    · exact iff_of_true hp.2.2 hq.2.2
    · exact iff_of_false ((mem_halves p).1.1 hp.2.2) ((mem_halves q).1.1 hq.2.2)
    · exact iff_of_true hp.2.1 hq.2.1
    · exact iff_of_true hp.2.1 hq.2.1
    · exact iff_of_false ((mem_halves p).2.1 hp.2.1) ((mem_halves q).2.1 hq.2.1)
    · exact iff_of_false ((mem_halves p).2.1 hp.2.1) ((mem_halves q).2.1 hq.2.1)
  · refine ⟨iff_of_false (fun h => hp.1 (hm h)) (fun h => hq.1 (hm h)),
      iff_of_false hp.1 hq.1, fun h => absurd h hp.1, fun _ => ?_⟩
    fin_cases i
    · exact iff_of_true hp.2 hq.2
    · exact iff_of_false ((mem_halves p).2.1 hp.2) ((mem_halves q).2.1 hq.2)

/-- Each piece lies inside or outside each of the sets of the blocks. -/
theorem conePiece_subset_or_disjoint (hs : 0 < s) (i : Fin 2 ⊕ Fin 4 ⊕ Fin 2) :
    ∀ S ∈ [(coneBlocks hs).CL, (coneBlocks hs).CR, (coneBlocks hs).outer,
      (coneBlocks hs).Uᶜ \ ((coneBlocks hs).CL ∪ (coneBlocks hs).CR), (coneBlocks hs).KL,
      (coneBlocks hs).KLᶜ, (coneBlocks hs).KR, (coneBlocks hs).KRᶜ, (slopeCone (s / 2))ᶜ],
      conePiece s i ⊆ S ∨ Disjoint (conePiece s i) S := by
  intro S hS
  refine subset_or_disjoint_of_forall fun p hp q hq => ?_
  obtain ⟨h1, h2, h3, h4⟩ := conePiece_agree hs hp hq
  have hm : ∀ {p}, p ∈ slopeCone (s / 2) → p ∈ slopeCone s := fun h =>
    slopeCone_mono (by linarith) h
  have hr := fun p => (mem_halves p).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [coneBlocks, ConeBlocks.outer, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
      Set.mem_union, hr] <;>
    by_cases hc : p ∈ slopeCone (s / 2) <;> by_cases hc' : p ∈ slopeCone s <;>
    simp_all

/-- Sites of one strip agree on what decides membership in the surroundings and the top. -/
theorem coneStrip_agree (hs : 0 < s) {i : Fin 4 ⊕ Fin 4} {p q : Fin 2 → ℤ}
    (hp : p ∈ coneStrip s (i.map id Sum.inl)) (hq : q ∈ coneStrip s (i.map id Sum.inl)) :
    (p ∈ slopeCone (3 * s / 4) ↔ q ∈ slopeCone (3 * s / 4)) ∧
      p ∉ slopeCone (s / 4) ∧ q ∉ slopeCone (s / 4) ∧
      (p ∈ leftHalf ↔ q ∈ leftHalf) ∧ (p ∈ upperHalf ↔ q ∈ upperHalf) := by
  have h1 : ∀ {p}, p ∈ slopeCone (s / 4) → p ∈ slopeCone (7 * s / 8) := fun h =>
    slopeCone_mono (by linarith) h
  have h2 : ∀ {p}, p ∈ slopeCone (3 * s / 4) → p ∈ slopeCone (7 * s / 8) := fun h =>
    slopeCone_mono (by linarith) h
  have hquad : ∀ {j p q}, p ∈ quadrant j → q ∈ quadrant j →
      (p ∈ leftHalf ↔ q ∈ leftHalf) ∧ (p ∈ upperHalf ↔ q ∈ upperHalf) := by
    intro j p q hp hq
    fin_cases j <;> constructor
    · exact iff_of_true hp.2 hq.2
    · exact iff_of_true hp.1 hq.1
    · exact iff_of_false ((mem_halves p).1.1 hp.2) ((mem_halves q).1.1 hq.2)
    · exact iff_of_true hp.1 hq.1
    · exact iff_of_true hp.2 hq.2
    · exact iff_of_false ((mem_halves p).2.1 hp.1) ((mem_halves q).2.1 hq.1)
    · exact iff_of_false ((mem_halves p).1.1 hp.2) ((mem_halves q).1.1 hq.2)
    · exact iff_of_false ((mem_halves p).2.1 hp.1) ((mem_halves q).2.1 hq.1)
  rcases i with i | i
  · exact ⟨iff_of_true hp.1.1 hq.1.1, hp.1.2, hq.1.2, hquad hp.2 hq.2⟩
  · exact ⟨iff_of_false (fun h => hp.1.2 (h2 h)) (fun h => hq.1.2 (h2 h)),
      fun h => hp.1.2 (h1 h), fun h => hq.1.2 (h1 h), hquad hp.2 hq.2⟩

/-- Each strip lies inside or outside the surroundings, the top and the left half, and avoids the
innermost cone. -/
theorem coneStrip_subset_or_disjoint (hs : 0 < s) (i : Fin 4 ⊕ Fin 4) :
    (∀ S ∈ [(coneBlocks hs).L, (coneBlocks hs).R, (coneBlocks hs).top, leftHalf, leftHalfᶜ],
      coneStrip s (i.map id Sum.inl) ⊆ S ∨ Disjoint (coneStrip s (i.map id Sum.inl)) S) ∧
      Disjoint (coneStrip s (i.map id Sum.inl)) (slopeCone (s / 4)) := by
  refine ⟨fun S hS => subset_or_disjoint_of_forall fun p hp q hq => ?_,
    Set.disjoint_left.2 fun p hp => (coneStrip_agree hs hp hp).2.1⟩
  obtain ⟨h1, h2, h2', h3, h4⟩ := coneStrip_agree hs hp hq
  have hr := fun p => (mem_halves p).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl <;>
    simp only [coneBlocks, ConeBlocks.top, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff,
      Set.mem_union, hr, h1, h3, h4] <;>
    tauto

end SharedLemmas.Quantum.Lattice
