/-
Certificates of moves for the symbolic chord diagrams of one and two handles.
-/
import Canon.Lemmas.StableMappingClass.Generation.Check

/-!
# Certificates

For each diagram of two and of four chords, sequences of moves that join the results of taking
out handles in different orders and those before and after each slide, found by a computer
search, and the verification of all of them by evaluation in the kernel.

## Main results

* `StableMappingClass.Generation.checkChains_two`, `StableMappingClass.Generation.checkLinks_true`
* `StableMappingClass.Generation.checkSlides_two`
-/

open FreeGroup

namespace StableMappingClass.Generation

/-- The moves between the ways of taking out one handle. -/
def chainCertsOne : List (List (List ℕ)) :=
  [[],
   [[]],
   []]

/-- The moves across the slides in one handle. -/
def slideCertsOne : List (List (List ℕ)) :=
  [[[],[],[]],
   [[2],[0],[1,3]],
   [[],[],[]]]

/-- The moves between the ways of taking out two handles. -/
def chainCertsTwo : List (List (List ℕ)) :=
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [[],[2,0,3,3,9,3,5,9,7,4,0,8,1,0,4,9,1,5,6,1,3]],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [[],[0,4,9,1,5,6,2],[2,0,0,6,4,4,8,5,1]],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [[],[8,2,6,8,0,4,8,5,7,1,3]],
   [],
   [],
   [],
   [],
   [],
   [],
   [[],[2,0,7,4,0,8,5,1],[0,2,8,4,0,8,7,5]],
   [[],[0,7,4,8,5,1],[2,0,0,4,8,5,7,1,3],[2,8,4,0,8,7]],
   [],
   [[],[0,6,4,4,8,5,1],[2,0,4,9,3,0,8,5,1,1],[9,1,2,5,6,8,4,0,8]],
   [[],[2,0,3,3,9,3,5,9,7,4,0,8,1],[2,0,0,4,8,1,5,7,1,3,1]],
   [],
   [],
   [[],[2,0,0,4,8,5,1],[2,6,4,7,4,0,0,8,5,1],[0,2,6,8,4,0,8,7,5,3]],
   [],
   [[],[0,4,8,5,1],[6,4,7,4,0,8,5,1],[2,0,4,3,0,8,5,1],[9,1,2,5,6,8,4,0,8],[2,6,8,4,0,8,7,3]],
   [],
   [[],[2,0,6,3,9,0,5,8,6,5,7,3],[2,0,4,9,3,0,8,5,1,1],[1,9,1,2,5,6,8,4,3,0,8]],
   [],
   [],
   [[],[2,0,0,6,4,4,8,5,1],[0,2,4,6,8,4,0,8,7,5,3,1]],
   [],
   [],
   [[],[0,6,4,4,8,5,1],[2,0,6,4,4,3,0,8,5,1],[2,4,6,8,4,0,8,7,3,1]],
   [],
   [],
   [],
   [[],[0,4,4,9,5,6,8,1,2,5,7,0,2,8,4,0,8,7,5]],
   [[],[0,4,4,9,5,6,8,1,2,5,7],[2,2,0,4,4,9,0,5,6,8,5,7,7]],
   [[],[0,4,9,1,2,5,6,5,7],[2,0,6,4,4,9,5,5,7,1],[2,2,0,6,9,0,5,8,5,7,7,3]],
   [[],[2,0,4,9,5,5,7,1],[2,2,0,5,9,0,5,8,5,7,7,3,1]],
   [[],[2,0,4,4,3,9,0,5,6,8,6,5,7,2,0,7,4,0,8,5,1]],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [[],[2,0,4,9,5,5,7,1],[2,0,6,4,4,9,3,0,8,5,1,1]],
   [],
   [],
   [],
   [],
   [[],[0,6,4,9,7,4,8,5,5,1],[9,1,2,5,6,8,4,0,8],[2,0,0,4,8,5,1]],
   [],
   [],
   [[],[2,0,6,4,4,9,3,0,8,5,1,1],[2,0,4,4,3,9,0,5,6,8,6,5,7]],
   [],
   [],
   [],
   [],
   [[],[0,6,4,4,8,5,5,7,1],[2,0,4,9,5,1],[2,0,6,4,4,3,0,8,5,1]],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   []]

/-- The moves across the slides in two handles. -/
def slideCertsTwo : List (List (List ℕ)) :=
  [[[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[6],[4],[5,7],[0,6,4,4,8,5,1,3],[0],[1,3]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[0,4,9,1,5,6,2],[],[2,0,4,9,3,0,8,5,1,1,0],[2,0,6,4,9,5,1,1,3],[6],[0,6,4,4,8,5,5,7,1],[0,6,4,
    4,9,5,5,7,1]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[2],[0],[1,3],[3,7,4,0,8,5,1],[6],[4],[5,7]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[2],[0],[2,0,7,4,0,8,5,1,0,9,1,5,6,8,4,2,8,2,2,1,3],[0,7,4,8,5,1],[6,4,3,0,9,7,4,8,5,5,1],[4],
    [5,7]],
   [[0,7,4,8,5,1],[],[0,7,4,8,5,1,0],[1,3],[6,4,7,4,3,0,8,5,1],[4],[5,7]],
   [[],[],[],[],[],[],[]],
   [[],[0,4,8,5,1],[0,4,9,5,1],[6,0,6,4,4,8,5,1,3],[0,6,4,4,8,5,1,0],[1,3],[]],
   [[],[4],[5,7],[0,6,4,4,8,5,1,3],[0,4,9,5,5,7,1],[2,0,3,3,9,3,5,9,7,4,0,8,1,0,4,9,1,5,6,1,3],[1,
    3]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[2],[0],[0,9,1,5,6,8,4,2,8,2,2,1,3],[6],[0,6,4,9,7,4,8,5,5,1],[0,4,9,5,6,1],[5,7]],
   [[],[],[],[],[],[],[]],
   [[0,4,8,5,1],[],[6],[6,4,7,4,0,8,5,1,0],[1,3],[],[5,7]],
   [[],[],[],[],[],[],[]],
   [[],[5,7],[0,6,4,4,8,5,1],[0,4,9,5,5,7,1],[6],[2,0,3,3,9,3,5,9,7,4,0,8,1],[1,3]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[2],[0],[0,0,4,9,1,2,8,5,1,3],[6],[4],[0,4,9,1,5,6,2],[0,4,4,9,5,6,8,5,7,1]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[0,6,4,4,8,5,1],[],[6],[4],[2,0,4,9,3,0,8,5,1,1],[1,3],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[2],[0],[0,0,4,9,1,2,8,5,5,7,1,3],[6],[4],[5,7],[0,4,4,9,5,6,8,1,2,5,7]],
   [[0,4,4,9,5,6,8,1,2,5,7],[],[2,0,6,4,4,9,3,0,8,5,1,1,0],[0,0,4,9,1,2,8,5,5,7,1,3],[6],[4],[0,4,
    9,1,2,5,6,5,7]],
   [[0,4,9,1,2,5,6,5,7],[],[5,7],[2,0,6,4,4,9,3,0,8,5,1,1,0],[9,1,5,9,7,4,3,0,8],[6],[2,0,4,9,5,5,
    7,1,7]],
   [[2,0,4,9,5,5,7,1],[],[4],[5,7],[2,0,6,4,4,9,3,0,8,5,1,1],[0,4,9,1,2,5,5,7,1,3],[2,0,4,9,5,5,7,
    1]],
   [[2],[],[6],[4],[5,7],[2,0,6,4,4,9,3,0,8,5,1,1],[1,3]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[0,6,4,4,8,5,5,7,1],[0,6,4,4,9,5,5,7,1],[2,0,4,9,5,5,7,1,0,4,8,5,1,3],[2,0,4,9,3,0,8,5,1,1,
    0],[0,4,9,1,2,5,5,7,1,3],[2,0,4,9,5,5,7,1]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[0,6,4,9,7,4,8,5,5,1],[],[0,6,4,9,7,4,8,5,5,1,0],[2,6,4,7,9,4,1,8,2,7,1,3],[0,4,8,5,1],[0,4,9,
    5,1],[5,7]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[0,6,4,4,8,5,1],[],[6],[4],[2,0,6,3,9,0,5,8,6,5,7,3],[1,3]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[0,6,4,4,8,5,5,7,1],[],[4],[2,0,4,9,3,0,8,5,1,1,0],[0,4,9,1,2,5,1,3],[0,6,4,4,8,5,1,5],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]],
   [[],[],[],[],[],[],[]]]

/-- Ways of taking out one handle agree up to moves. -/
theorem checkChains_one :
    ((matchings 2).zip chainCertsOne).all (fun p => checkChains 1 p.1 p.2) = true := by
  decide +kernel

/-- Slides keep the handle of two chords up to moves. -/
theorem checkSlides_one :
    ((matchings 2).zip slideCertsOne).all (fun p => checkSlides 1 p.1 p.2) = true := by
  decide +kernel

/-- A cut at chords leaves a cut at the same chords when letters that are no chords are dropped,
and dropping them commutes with what is left. -/
theorem exists_mem_cuts_filter {n : ℕ} {S : List (ℕ × Bool)} {e : Cut ℕ}
    (he : e ∈ cuts n S) :
    ∃ e' ∈ cuts n (S.filter fun z => decide (z.1 < n)),
      e'.rest = e.rest.filter fun z => decide (z.1 < n) := by
  obtain ⟨rfl, hx, hy⟩ := mem_cuts.1 he
  let p : ℕ × Bool → Bool := fun z => decide (z.1 < n)
  refine ⟨⟨e.x, e.y, e.P.filter p, e.A.filter p, e.B.filter p, e.C.filter p, e.D.filter p⟩,
    mem_cuts.2 ⟨?_, hx, hy⟩, ?_⟩
  · simp [p, Cut.word, flipLetter, hx, hy]
  · simp [p, Cut.rest]

/-- Without sequences of cuts of the chords alone there are none of a word with further letters. -/
theorem chains_eq_nil_of_filter {n : ℕ} : ∀ {j : ℕ} {S : List (ℕ × Bool)},
    chains n j (S.filter fun z => decide (z.1 < n)) = [] → chains n j S = []
  | 0, _, h => by simp [chains] at h
  | j + 1, S, h => by
    simp only [chains, List.flatMap_eq_nil_iff, List.map_eq_nil_iff] at h ⊢
    intro e he
    obtain ⟨e', he', hr⟩ := exists_mem_cuts_filter he
    exact chains_eq_nil_of_filter (hr ▸ h e' he')

/-- The chords of the symbolic word of a diagram are the diagram. -/
theorem filter_symWord {n : ℕ} :
    ∀ {T : List (ℕ × Bool)} {k : ℕ}, n ≤ k → (∀ z ∈ T, z.1 < n) →
    ((symWord k T).filter fun z => decide (z.1 < n)) = T
  | [], k, hk, _ => by simp [symWord, hk]
  | t :: T, k, hk, hT => by
    simp [symWord, hk, hT t (by simp),
      filter_symWord (T := T) (hk.trans (Nat.le_succ k))
        fun z hz => hT z (List.mem_cons_of_mem _ hz)]

/-- Diagrams without sequences of cuts of the chords alone pass the check of the sequences. -/
theorem checkChains_of_chains_eq_nil {j : ℕ} {T : List (ℕ × Bool)}
    (hT : ∀ z ∈ T, z.1 < 2 * j) (h : chains (2 * j) j T = []) (certs : List (List ℕ)) :
    checkChains j T certs = true := by
  have hS : chains (2 * j) j (symWord (2 * j) T) = [] :=
    chains_eq_nil_of_filter (by rwa [filter_symWord le_rfl hT])
  simp [checkChains, hS]

/-- Diagrams without sequences of cuts of the chords alone pass the check of the slides. -/
theorem checkSlides_of_chains_eq_nil {j : ℕ} {T : List (ℕ × Bool)}
    (hT : ∀ z ∈ T, z.1 < 2 * j) (h : chains (2 * j) j T = []) (certs : List (List ℕ)) :
    checkSlides j T certs = true := by
  simp only [checkSlides, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  rintro ⟨A, x, R⟩ hs ⟨B, y, C⟩ ht
  rw [mem_splits] at hs ht
  by_cases hg : (decide (x.1 < 2 * j) && decide (y.1 < 2 * j) && decide (x.1 ≠ y.1) &&
      B.all fun z => decide (2 * j ≤ z.1)) = true
  · right
    have hW : chains (2 * j) j (A ++ x :: y :: C) = [] := by
      refine chains_eq_nil_of_filter ?_
      have hB : ∀ z ∈ B, ¬z.1 < 2 * j := fun z hz =>
        not_lt.2 (of_decide_eq_true (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hg).2 z hz))
      have hfB : (B.filter fun z => decide (z.1 < 2 * j)) = [] := by simpa using hB
      have hxy : x.1 < 2 * j ∧ y.1 < 2 * j := by simp_all
      have := filter_symWord (n := 2 * j) le_rfl hT
      simp only at ht
      rw [← hs, ← ht] at this
      simp only [List.filter_append, List.filter_cons, hfB] at this ⊢
      simp only [hxy.1, hxy.2, decide_true, if_true, List.nil_append] at this ⊢
      rwa [this]
    simp [checkSlide, hW]
  · exact .inl (Bool.eq_false_iff.2 hg)

/-- The letters of the canonical diagrams of four chords are chords. -/
theorem lt_of_mem_matchings_four : ∀ T ∈ matchings 4, ∀ z ∈ T, z.1 < 2 * 2 := by
  decide +kernel

/-- Ways of taking out two handles agree up to moves. -/
theorem checkChains_two :
    ((matchings 4).zip chainCertsTwo).all (fun p => checkChains 2 p.1 p.2) = true := by
  have h : ((matchings 4).zip chainCertsTwo).all
      (fun p => (chains (2 * 2) 2 p.1).isEmpty || checkChains 2 p.1 p.2) = true := by
    decide +kernel
  refine List.all_eq_true.2 fun p hp => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 h p hp)).elim
    (fun h₀ => checkChains_of_chains_eq_nil
      (lt_of_mem_matchings_four _ (List.of_mem_zip hp).1) (List.isEmpty_iff.1 h₀) _) id

/-- Slides keep the handles of four chords up to moves. -/
theorem checkSlides_two :
    ((matchings 4).zip slideCertsTwo).all (fun p => checkSlides 2 p.1 p.2) = true := by
  have h : ((matchings 4).zip slideCertsTwo).all
      (fun p => (chains (2 * 2) 2 p.1).isEmpty || checkSlides 2 p.1 p.2) = true := by
    decide +kernel
  refine List.all_eq_true.2 fun p hp => (Bool.or_eq_true_iff.1 (List.all_eq_true.1 h p hp)).elim
    (fun h₀ => checkSlides_of_chains_eq_nil
      (lt_of_mem_matchings_four _ (List.of_mem_zip hp).1) (List.isEmpty_iff.1 h₀) _) id

/-- In every diagram of four chords the cuts are linked. -/
theorem checkLinks_true : (matchings 4).all checkLinks = true := by
  decide +kernel

/-- The certificates are as many as the diagrams. -/
theorem length_certs :
    chainCertsOne.length = (matchings 2).length ∧ slideCertsOne.length = (matchings 2).length ∧
      chainCertsTwo.length = (matchings 4).length ∧
      slideCertsTwo.length = (matchings 4).length := by
  decide +kernel

end StableMappingClass.Generation
