/-
Sliding and locality in algebras of chord diagrams on strands.
-/
import Canon.Lemmas.StrandChord.RawFourTerm
import Canon.Lemmas.StrandChord.Chords

/-!
# Sliding and locality in algebras of chord diagrams on strands

An element cabled along a map of strands commutes with every element placed on strands that lie
over one and the same strand (sliding), and two elements placed on disjoint sets of strands
commute (locality).

## Main results

* `GradedCompletion.commute_of_forall_component`: two elements of a graded completion commute
  when all their terms commute.
* `ChordAlgebra.sum_of_insert_eq_of_window`: the raw sliding lemma.  The end of a new chord,
  summed over a set of strands, moves across a window of heights on these strands that is filled
  by whole chords; this is a sum of four-term relations, one for each chord in the window.
* `ChordAlgebra.sum_of_ofRaw_mul_of_comm`: the sum of the liftings of a diagram along `f`
  commutes with every diagram placed on the strands over one strand.  The end points of the
  lifted diagram on these strands are moved across the other diagram one at a time, lowest
  first; `Diagram.slidePt` gives the heights at each stage.
* `ChordAlgebra.commute_pull_pull_of_fibre`, `ChordAlgebra.commute_pull_pull_of_disjoint` and
  their versions in `CompletedChordAlgebra`: sliding and locality for the cabling maps.
-/


namespace GradedCompletion

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- Two elements of a graded completion commute when all their terms commute. -/
theorem commute_of_forall_component {x y : GradedCompletion 𝒜}
    (h : ∀ i j, Commute (component 𝒜 i x) (component 𝒜 j y)) : Commute x y := by
  apply GradedCompletion.ext
  intro d
  rw [component_mul, component_mul, ← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun p _ => (h p.2 p.1).eq

end GradedCompletion

namespace StrandChord

namespace Raw

variable {ι : Type*} [DecidableEq ι]

/-- A subset of a valid raw chord set is valid. -/
theorem IsValid.subset {S T : Finset (Sym2 (ι × ℕ))} (hT : IsValid T) (h : S ⊆ T) : IsValid S :=
  ⟨fun c hc => hT.1 c (h hc), fun c hc c' hc' hne => hT.2 c (h hc) c' (h hc') hne⟩

end Raw

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- Two diagrams without end points on a common strand commute. -/
theorem mul_comm_of_count (D E : Diagram ι) (h : ∀ i, D.count i = 0 ∨ E.count i = 0) :
    D * E = E * D := by
  have key : ∀ A B : Diagram ι, (∀ i, A.count i = 0 ∨ B.count i = 0) →
      A.chords.image (Sym2.map (fun x : ι × ℕ => (x.1, x.2 + B.count x.1))) = A.chords := by
    intro A B hAB
    refine Raw.image_map_eq_self fun z hz => ?_
    have hz' : z.2 < A.count z.1 := (A.mem_points_iff z.1 z.2).mp hz
    have hB : B.count z.1 = 0 := by
      rcases hAB z.1 with h0 | h0
      · omega
      · exact h0
    rw [hB]
    rfl
  apply ext_chords
  rw [chords_mul, chords_mul, key D E h, key E D fun i => (h i).symm, Finset.union_comm]

/-- The diagram of a valid raw chord set has no end point on a strand that carries no end point
of the set. -/
theorem count_ofRaw_eq_zero {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) {a : ι}
    (h : ∀ z ∈ Raw.points T, z.1 ≠ a) : (ofRaw T).count a = 0 := by
  unfold count
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff, points_ofRaw hT]
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  exact h z hz

/-- Moving one end of a new chord along its strand, without passing an end point, does not
change the diagram. -/
theorem ofRaw_insert_move_end {V : Finset (Sym2 (ι × ℕ))} (hV : Raw.IsValid V) {X : ι × ℕ}
    {b : ι} {m m' : ℕ} (hX : X ∉ Raw.points V) (hm : (b, m) ∉ Raw.points V)
    (hm' : (b, m') ∉ Raw.points V) (hXm : X ≠ (b, m)) (hXm' : X ≠ (b, m'))
    (hbetween : ∀ z, z = X ∨ z ∈ Raw.points V → z.1 = b → (z.2 < m ↔ z.2 < m')) :
    ofRaw (insert s(X, (b, m)) V) = ofRaw (insert s(X, (b, m')) V) := by
  set φ : ι × ℕ → ι × ℕ := fun z => if z = (b, m) then (b, m') else z with hφ
  have hvalid : Raw.IsValid (insert s(X, (b, m)) V) := hV.insert hXm hX hm
  have hfix : ∀ z ∈ Raw.points V, φ z = z := by
    intro z hz
    simp only [hφ]
    rw [if_neg]
    rintro rfl
    exact hm hz
  have himage : (insert s(X, (b, m)) V).image (Sym2.map φ) = insert s(X, (b, m')) V := by
    have e1 : φ X = X := if_neg hXm
    have e2 : φ (b, m) = (b, m') := if_pos rfl
    rw [Finset.image_insert, Raw.image_map_eq_self hfix, Sym2.map_mk, e1, e2]
  have hpts : ∀ z ∈ Raw.points (insert s(X, (b, m)) V),
      z = (b, m) ∨ z = X ∨ z ∈ Raw.points V := by
    intro z hz
    rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
    tauto
  rw [← himage]
  symm
  refine ofRaw_image hvalid ?_ ?_
  · intro z _
    simp only [hφ]
    split_ifs with h
    · rw [h]
    · rfl
  · intro z hz z' hz' hzz' hlt
    by_cases hzb : z = (b, m)
    · have hz'b : z' ≠ (b, m) := by
        rintro rfl
        rw [hzb] at hlt
        exact lt_irrefl _ hlt
      have hz'' : z' = X ∨ z' ∈ Raw.points V := (hpts z' hz').resolve_left hz'b
      simp only [hφ]
      rw [if_pos hzb, if_neg hz'b]
      subst hzb
      have h1 := hbetween z' hz'' hzz'.symm
      have h2 : z' ≠ (b, m') := by
        rcases hz'' with h | h
        · rw [h]
          exact hXm'
        · rintro rfl
          exact hm' h
      have h3 : z'.2 ≠ m' := fun h => h2 (Prod.ext hzz'.symm h)
      simp only at hlt ⊢
      omega
    · by_cases hz'b : z' = (b, m)
      · have hz'' : z = X ∨ z ∈ Raw.points V := (hpts z hz).resolve_left hzb
        simp only [hφ]
        rw [if_neg hzb, if_pos hz'b]
        subst hz'b
        have h1 := hbetween z hz'' hzz'
        simp only at hlt ⊢
        omega
      · simp only [hφ]
        rw [if_neg hzb, if_neg hz'b]
        exact hlt

/-- Moving one end of a new chord along its strand across the other end of the same chord,
without passing any other end point, does not change the diagram. -/
theorem ofRaw_insert_move_end_self {V : Finset (Sym2 (ι × ℕ))} (hV : Raw.IsValid V) {X : ι × ℕ}
    {m m' : ℕ} (hX : X ∉ Raw.points V) (hm : (X.1, m) ∉ Raw.points V)
    (hm' : (X.1, m') ∉ Raw.points V) (hmX : m < X.2) (hXm' : X.2 < m')
    (hbetween : ∀ z ∈ Raw.points V, z.1 = X.1 → (z.2 < m ↔ z.2 < m')) :
    ofRaw (insert s(X, (X.1, m)) V) = ofRaw (insert s(X, (X.1, m')) V) := by
  set φ : ι × ℕ → ι × ℕ := fun z =>
    if z = (X.1, m) then X else if z = X then (X.1, m') else z with hφ
  have hXm : X ≠ (X.1, m) := by
    intro h
    have := congrArg Prod.snd h
    simp only at this
    omega
  have hvalid : Raw.IsValid (insert s(X, (X.1, m)) V) := hV.insert hXm hX hm
  have e1 : φ X = (X.1, m') := by
    show (if X = (X.1, m) then X else if X = X then (X.1, m') else X) = (X.1, m')
    rw [if_neg hXm, if_pos rfl]
  have e2 : φ (X.1, m) = X := if_pos rfl
  have hfix : ∀ z ∈ Raw.points V, φ z = z := by
    intro z hz
    show (if z = (X.1, m) then X else if z = X then (X.1, m') else z) = z
    rw [if_neg, if_neg]
    · rintro rfl
      exact hX hz
    · rintro rfl
      exact hm hz
  have himage : (insert s(X, (X.1, m)) V).image (Sym2.map φ) = insert s(X, (X.1, m')) V := by
    rw [Finset.image_insert, Raw.image_map_eq_self hfix, Sym2.map_mk, e1, e2, Sym2.eq_swap]
  have hpts : ∀ z ∈ Raw.points (insert s(X, (X.1, m)) V),
      z = (X.1, m) ∨ z = X ∨ z ∈ Raw.points V := by
    intro z hz
    rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
    tauto
  rw [← himage]
  symm
  refine ofRaw_image hvalid ?_ ?_
  · intro z hz
    rcases hpts z hz with rfl | rfl | hzV
    · rw [e2]
    · rw [e1]
    · rw [hfix z hzV]
  · intro z hz z' hz' hzz' hlt
    rcases hpts z hz with rfl | rfl | hzV <;> rcases hpts z' hz' with rfl | rfl | hz'V
    · exact absurd hlt (lt_irrefl _)
    · rw [e1, e2]
      exact hXm'
    · rw [e2, hfix z' hz'V]
      have := hbetween z' hz'V hzz'.symm
      simp only at hlt
      omega
    · simp only at hlt
      omega
    · exact absurd hlt (lt_irrefl _)
    · rw [e1, hfix z' hz'V]
      have := hbetween z' hz'V hzz'.symm
      have hne : z'.2 ≠ m' := fun h => hm' (by
        have e : (z.1, m') = z' := Prod.ext hzz' h.symm
        rw [e]
        exact hz'V)
      simp only
      omega
    · rw [e2, hfix z hzV]
      simp only at hlt
      omega
    · rw [e1, hfix z hzV]
      simp only
      omega
    · rw [hfix z hzV, hfix z' hz'V]
      exact hlt

/-- Lowering the two ends of a new chord by less than the distance to the next end point does
not change the diagram: here all heights are `2` modulo `4`, one end is lowered by `2` and the
other one by `1`. -/
theorem ofRaw_insert_sub {V : Finset (Sym2 (ι × ℕ))} (hV : Raw.IsValid V)
    (hmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2) {x y : ι × ℕ} (hx : x.2 % 4 = 2)
    (hy : y.2 % 4 = 2) (hxy : x ≠ y) (hxV : x ∉ Raw.points V) (hyV : y ∉ Raw.points V) :
    ofRaw (insert s(x, y) V) = ofRaw (insert s((x.1, x.2 - 2), (y.1, y.2 - 1)) V) := by
  have hnot : ∀ (b : ι) (k : ℕ), k % 4 ≠ 2 → (b, k) ∉ Raw.points V := by
    intro b k hk h
    exact hk (hmod _ h)
  have h1 : ofRaw (insert s(x, (y.1, y.2)) V) = ofRaw (insert s(x, (y.1, y.2 - 1)) V) := by
    refine ofRaw_insert_move_end hV hxV hyV (hnot y.1 (y.2 - 1) (by omega)) hxy ?_ ?_
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
    · rintro z (rfl | hz) -
      · omega
      · have := hmod z hz
        omega
  have h2 : ofRaw (insert s((y.1, y.2 - 1), (x.1, x.2)) V) =
      ofRaw (insert s((y.1, y.2 - 1), (x.1, x.2 - 2)) V) := by
    refine ofRaw_insert_move_end hV (hnot y.1 (y.2 - 1) (by omega)) hxV
      (hnot x.1 (x.2 - 2) (by omega)) ?_ ?_ ?_
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
    · intro h
      have := congrArg Prod.snd h
      simp only at this
      omega
    · rintro z (rfl | hz) hzx
      · simp only at hzx ⊢
        have hne : y.2 ≠ x.2 := fun h => hxy (Prod.ext hzx.symm h.symm)
        omega
      · have := hmod z hz
        omega
  calc ofRaw (insert s(x, y) V) = ofRaw (insert s(x, (y.1, y.2 - 1)) V) := h1
    _ = ofRaw (insert s((y.1, y.2 - 1), (x.1, x.2)) V) := by rw [Sym2.eq_swap]
    _ = ofRaw (insert s((y.1, y.2 - 1), (x.1, x.2 - 2)) V) := h2
    _ = ofRaw (insert s((x.1, x.2 - 2), (y.1, y.2 - 1)) V) := by rw [Sym2.eq_swap]

end Diagram

namespace Diagram

variable {ι μ : Type*} [DecidableEq ι]

/-- The heights used to slide a cabled diagram across a diagram on the strands over `j`: a point
over the strand `j` with height below the threshold `t` gets the low height `4 * h + 2`, every
other point the high height `4 * h + 2 + M`. -/
def slidePt (f : μ → Option ι) (j : ι) (M t : ℕ) (z : μ × ℕ) : μ × ℕ :=
  (z.1, if f z.1 = some j ∧ z.2 < t then 4 * z.2 + 2 else 4 * z.2 + 2 + M)

/-- The two cases for the height of a point after sliding. -/
theorem slidePt_snd_cases (f : μ → Option ι) (j : ι) (M t : ℕ) (z : μ × ℕ) :
    (f z.1 = some j ∧ z.2 < t ∧ (slidePt f j M t z).2 = 4 * z.2 + 2) ∨
      ((f z.1 = some j → t ≤ z.2) ∧ (slidePt f j M t z).2 = 4 * z.2 + 2 + M) := by
  by_cases h : f z.1 = some j ∧ z.2 < t
  · exact Or.inl ⟨h.1, h.2, if_pos h⟩
  · exact Or.inr ⟨fun hj => not_lt.mp fun hlt => h ⟨hj, hlt⟩, if_neg h⟩

/-- Raising the threshold by one changes nothing at a point that is not over `(j, t)`. -/
theorem slidePt_succ (f : μ → Option ι) (j : ι) (M t : ℕ) {z : μ × ℕ}
    (h : f z.1 = some j → z.2 ≠ t) : slidePt f j M (t + 1) z = slidePt f j M t z := by
  unfold slidePt
  congr 1
  by_cases hz : f z.1 = some j
  · have := h hz
    refine if_congr ⟨fun h' => ⟨h'.1, by omega⟩, fun h' => ⟨h'.1, by omega⟩⟩ rfl rfl
  · rw [if_neg (fun h' => hz h'.1), if_neg (fun h' => hz h'.1)]

/-- Sliding is one-to-one on the points of height below `N` when `M = 4 * (N + K)`. -/
theorem slidePt_injective_of_lt (f : μ → Option ι) (j : ι) {N K t : ℕ} {z w : μ × ℕ}
    (hz : z.2 < N) (hw : w.2 < N)
    (h : slidePt f j (4 * (N + K)) t z = slidePt f j (4 * (N + K)) t w) : z = w := by
  have h1 : (slidePt f j (4 * (N + K)) t z).1 = (slidePt f j (4 * (N + K)) t w).1 :=
    congrArg Prod.fst h
  have h2 : (slidePt f j (4 * (N + K)) t z).2 = (slidePt f j (4 * (N + K)) t w).2 :=
    congrArg Prod.snd h
  refine Prod.ext h1 ?_
  rcases slidePt_snd_cases f j (4 * (N + K)) t z with ⟨-, -, e1⟩ | ⟨-, e1⟩ <;>
    rcases slidePt_snd_cases f j (4 * (N + K)) t w with ⟨-, -, e2⟩ | ⟨-, e2⟩ <;> omega

variable [DecidableEq μ] [Fintype μ]

/-- Raising the threshold by one does not change the slid copy of a set of chords lying over a
raw chord set without the end point `(j, t)`. -/
theorem image_slidePt_succ (f : μ → Option ι) (j : ι) (M t : ℕ) {T : Finset (Sym2 (ι × ℕ))}
    {S : Finset (Sym2 (μ × ℕ))} (hS : S ∈ rawLifts f T) (hjt : (j, t) ∉ Raw.points T) :
    S.image (Sym2.map (slidePt f j M (t + 1))) = S.image (Sym2.map (slidePt f j M t)) := by
  refine Raw.image_map_congr fun z hz => slidePt_succ f j M t fun hzj hzt => ?_
  obtain ⟨i, hi, hiz⟩ := exists_of_mem_points_rawLifts f hS hz
  rw [hzj] at hi
  rw [← Option.some_injective _ hi, hzt] at hiz
  exact hjt hiz

end Diagram

namespace ChordAlgebra

open Diagram

section Raw

variable (R : Type*) [CommRing R] {μ : Type*} [DecidableEq μ]

/-- Moving the end of a new chord up a strand changes the class of the diagram by the sum, over
the end points that it passes, of the differences between the new end just above and just
below that end point.  Here the heights of the given end points are `2` modulo `4` and the
fixed end `X` of the new chord has a height divisible by `4`; it may lie on the way, since
passing the other end of the same chord does not change the diagram. -/
theorem of_insert_sub_of_insert {V : Finset (Sym2 (μ × ℕ))} (hV : Raw.IsValid V)
    (hmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2) {X : μ × ℕ} (hX : X.2 % 4 = 0) (a : μ) {lo : ℕ}
    (hlo : lo % 4 = 1) (n : ℕ) :
    of R μ (ofRaw (insert s(X, (a, lo + 4 * n)) V)) - of R μ (ofRaw (insert s(X, (a, lo)) V)) =
      ∑ p ∈ Raw.points V, if p.1 = a ∧ lo < p.2 ∧ p.2 < lo + 4 * n then
        of R μ (ofRaw (insert s(X, (p.1, p.2 + 1)) V)) -
          of R μ (ofRaw (insert s(X, (p.1, p.2 - 1)) V)) else 0 := by
  have hXV : X ∉ Raw.points V := by
    intro h
    have := hmod X h
    omega
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, sub_self]
    symm
    refine Finset.sum_eq_zero fun p _ => if_neg ?_
    rintro ⟨-, h1, h2⟩
    exact absurd h1 (lt_asymm h2)
  | succ n ih =>
    have ih' := ih
    have hnot : ∀ k, k % 4 ≠ 2 → (a, k) ∉ Raw.points V := by
      intro k hk h
      exact hk (hmod _ h)
    have hXne : ∀ k, k % 4 ≠ 0 → X ≠ (a, k) := by
      rintro k hk rfl
      exact hk hX
    -- the last step: from the height `lo + 4 * n` to `lo + 4 * n + 4`
    have step1 : ofRaw (insert s(X, (a, lo + 4 * n + 2)) V) =
        ofRaw (insert s(X, (a, lo + 4 * (n + 1))) V) := by
      by_cases hXa : X = (a, lo + 4 * n + 3)
      · subst hXa
        refine ofRaw_insert_move_end_self hV hXV (hnot (lo + 4 * n + 2) (by omega))
          (hnot (lo + 4 * (n + 1)) (by omega)) (by simp only; omega) (by simp only; omega) ?_
        intro z hz _
        have := hmod z hz
        omega
      · refine ofRaw_insert_move_end hV hXV (hnot (lo + 4 * n + 2) (by omega))
          (hnot (lo + 4 * (n + 1)) (by omega)) (hXne (lo + 4 * n + 2) (by omega))
          (hXne (lo + 4 * (n + 1)) (by omega)) ?_
        rintro z (rfl | hz) hza
        · have hne : z.2 ≠ lo + 4 * n + 3 := fun h => hXa (Prod.ext hza h)
          omega
        · have := hmod z hz
          omega
    have step2 : of R μ (ofRaw (insert s(X, (a, lo + 4 * n + 2)) V)) -
        of R μ (ofRaw (insert s(X, (a, lo + 4 * n)) V)) =
        ∑ p ∈ Raw.points V, if p = (a, lo + 4 * n + 1) then
          of R μ (ofRaw (insert s(X, (p.1, p.2 + 1)) V)) -
            of R μ (ofRaw (insert s(X, (p.1, p.2 - 1)) V)) else 0 := by
      rw [Finset.sum_ite_eq']
      split_ifs with hp
      · rfl
      · rw [sub_eq_zero]
        congr 1
        symm
        refine ofRaw_insert_move_end hV hXV (hnot (lo + 4 * n) (by omega))
          (hnot (lo + 4 * n + 2) (by omega)) (hXne (lo + 4 * n) (by omega))
          (hXne (lo + 4 * n + 2) (by omega)) ?_
        rintro z (rfl | hz) hza
        · omega
        · have := hmod z hz
          have hne : z.2 ≠ lo + 4 * n + 1 := by
            intro h
            apply hp
            have : z = (a, lo + 4 * n + 1) := Prod.ext hza h
            rw [← this]
            exact hz
          omega
    rw [← step1, ← sub_add_sub_cancel _ (of R μ (ofRaw (insert s(X, (a, lo + 4 * n)) V))) _,
      step2, ih', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpm := hmod p hp
    by_cases h1 : p = (a, lo + 4 * n + 1)
    · rw [if_pos h1, if_neg, if_pos, add_zero]
      · subst h1
        exact ⟨rfl, by simp only; omega, by simp only; omega⟩
      · subst h1
        rintro ⟨-, -, h⟩
        simp only at h
        omega
    · rw [if_neg h1, zero_add]
      by_cases h2 : p.1 = a ∧ lo < p.2 ∧ p.2 < lo + 4 * n
      · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, by omega⟩]
      · rw [if_neg h2, if_neg]
        rintro ⟨h3, h4, h5⟩
        apply h2
        refine ⟨h3, h4, ?_⟩
        have : p.2 ≠ lo + 4 * n + 1 := fun h => h1 (Prod.ext h3 h)
        omega

/-- The raw sliding lemma.  Let `V` be a valid raw chord set with heights `2` modulo `4`, and
consider on a set of strands the window of heights between `lo` and `lo + 4 * n`.  If every
chord of `V` with one end point in the window has both end points in it, then the sum over the
strands of the set of the diagrams with one more chord, from a fixed point `X` to that strand,
is the same with the moving end just above and just below the window.  The fixed point may lie
in the window. -/
theorem sum_of_insert_eq_of_window {V : Finset (Sym2 (μ × ℕ))} (hV : Raw.IsValid V)
    (hmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2) {X : μ × ℕ} (hX : X.2 % 4 = 0) (Fib : Finset μ)
    {lo : ℕ} (hlo : lo % 4 = 1) (n : ℕ)
    (hwin : ∀ c ∈ V, ∀ z ∈ c, ∀ w ∈ c, z.1 ∈ Fib ∧ lo < z.2 ∧ z.2 < lo + 4 * n →
      w.1 ∈ Fib ∧ lo < w.2 ∧ w.2 < lo + 4 * n) :
    ∑ a ∈ Fib, of R μ (ofRaw (insert s(X, (a, lo + 4 * n)) V)) =
      ∑ a ∈ Fib, of R μ (ofRaw (insert s(X, (a, lo)) V)) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h1 : ∀ a ∈ Fib, of R μ (ofRaw (insert s(X, (a, lo + 4 * n)) V)) -
      of R μ (ofRaw (insert s(X, (a, lo)) V)) =
      ∑ p ∈ Raw.points V, if p.1 = a ∧ lo < p.2 ∧ p.2 < lo + 4 * n then
        of R μ (ofRaw (insert s(X, (p.1, p.2 + 1)) V)) -
          of R μ (ofRaw (insert s(X, (p.1, p.2 - 1)) V)) else 0 :=
    fun a _ => of_insert_sub_of_insert R hV hmod hX a hlo n
  have h2 : ∀ p ∈ Raw.points V,
      (∑ a ∈ Fib, if p.1 = a ∧ lo < p.2 ∧ p.2 < lo + 4 * n then
        of R μ (ofRaw (insert s(X, (p.1, p.2 + 1)) V)) -
          of R μ (ofRaw (insert s(X, (p.1, p.2 - 1)) V)) else 0) =
      if p.1 ∈ Fib ∧ lo < p.2 ∧ p.2 < lo + 4 * n then
        of R μ (ofRaw (insert s(X, (p.1, p.2 + 1)) V)) -
          of R μ (ofRaw (insert s(X, (p.1, p.2 - 1)) V)) else 0 := by
    intro p _
    by_cases hW : lo < p.2 ∧ p.2 < lo + 4 * n
    · simp only [hW, and_true]
      exact Finset.sum_ite_eq Fib p.1 _
    · simp only [hW, and_false, if_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  unfold Raw.points
  rw [Finset.sum_biUnion (fun c hc c' hc' hne => hV.2 c hc c' hc' hne)]
  refine Finset.sum_eq_zero fun c hc => ?_
  induction c using Sym2.ind with
  | _ P Q =>
    have hPQ : P ≠ Q := fun h => hV.1 _ hc (Sym2.mk_isDiag_iff.mpr h)
    have hquad : of R μ (ofRaw (insert s(X, (P.1, P.2 - 1)) V)) +
        of R μ (ofRaw (insert s(X, (Q.1, Q.2 - 1)) V)) =
        of R μ (ofRaw (insert s(X, (P.1, P.2 + 1)) V)) +
          of R μ (ofRaw (insert s(X, (Q.1, Q.2 + 1)) V)) :=
      of_isFourTermQuad R (T := rawFourTerm V P Q X) ⟨V, P, Q, X, hV, hmod, hc, hX, rfl⟩
    rw [Sym2.toFinset_mk_eq, Finset.sum_pair hPQ]
    by_cases hP : P.1 ∈ Fib ∧ lo < P.2 ∧ P.2 < lo + 4 * n
    · have hQ := hwin _ hc P (Sym2.mem_mk_left P Q) Q (Sym2.mem_mk_right P Q) hP
      rw [if_pos hP, if_pos hQ, sub_add_sub_comm, sub_eq_zero]
      exact hquad.symm
    · have hQ : ¬ (Q.1 ∈ Fib ∧ lo < Q.2 ∧ Q.2 < lo + 4 * n) := fun hQ =>
        hP (hwin _ hc Q (Sym2.mem_mk_right P Q) P (Sym2.mem_mk_left P Q) hQ)
      rw [if_neg hP, if_neg hQ, add_zero]

/-- The raw sliding lemma for a new chord whose ends have heights `2` modulo `4`, like the
given end points: the fixed end `x` is not an end point of `V` and does not lie at the two
places of the moving end, which are free; it may lie in the window. -/
theorem sum_of_insert_eq_of_window' {V : Finset (Sym2 (μ × ℕ))} (hV : Raw.IsValid V)
    (hmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2) {x : μ × ℕ} (hx : x.2 % 4 = 2)
    (hxV : x ∉ Raw.points V) (Fib : Finset μ) {lo : ℕ} (hlo : lo % 4 = 1) (n : ℕ)
    (hlow : ∀ a ∈ Fib, (a, lo + 1) ∉ Raw.points V ∧ x ≠ (a, lo + 1))
    (hhigh : ∀ a ∈ Fib, (a, lo + 4 * n + 1) ∉ Raw.points V ∧ x ≠ (a, lo + 4 * n + 1))
    (hwin : ∀ c ∈ V, ∀ z ∈ c, ∀ w ∈ c, z.1 ∈ Fib ∧ lo < z.2 ∧ z.2 < lo + 4 * n →
      w.1 ∈ Fib ∧ lo < w.2 ∧ w.2 < lo + 4 * n) :
    ∑ a ∈ Fib, of R μ (ofRaw (insert s(x, (a, lo + 4 * n + 1)) V)) =
      ∑ a ∈ Fib, of R μ (ofRaw (insert s(x, (a, lo + 1)) V)) := by
  have key := sum_of_insert_eq_of_window R hV hmod (X := (x.1, x.2 - 2)) (by simp only; omega)
    Fib hlo n hwin
  have e1 : ∀ a ∈ Fib, ofRaw (insert s(x, (a, lo + 4 * n + 1)) V) =
      ofRaw (insert s((x.1, x.2 - 2), (a, lo + 4 * n)) V) := fun a ha =>
    ofRaw_insert_sub hV hmod hx (by simp only; omega) (hhigh a ha).2 hxV (hhigh a ha).1
  have e2 : ∀ a ∈ Fib, ofRaw (insert s(x, (a, lo + 1)) V) =
      ofRaw (insert s((x.1, x.2 - 2), (a, lo)) V) := fun a ha =>
    ofRaw_insert_sub hV hmod hx (by simp only; omega) (hlow a ha).2 hxV (hlow a ha).1
  calc ∑ a ∈ Fib, of R μ (ofRaw (insert s(x, (a, lo + 4 * n + 1)) V))
      = ∑ a ∈ Fib, of R μ (ofRaw (insert s((x.1, x.2 - 2), (a, lo + 4 * n)) V)) :=
        Finset.sum_congr rfl fun a ha => by rw [e1 a ha]
    _ = ∑ a ∈ Fib, of R μ (ofRaw (insert s((x.1, x.2 - 2), (a, lo)) V)) := key
    _ = ∑ a ∈ Fib, of R μ (ofRaw (insert s(x, (a, lo + 1)) V)) :=
        Finset.sum_congr rfl fun a ha => by rw [e2 a ha]

end Raw

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype μ]

/-- Two cabled elements commute as soon as the cablings of the classes of any two diagrams
commute. -/
theorem commute_pull_pull_of_forall_of (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ (D : Diagram ι) (E : Diagram κ),
      Commute (pull R f (of R ι D)) (pull R e (of R κ E)))
    (y : ChordAlgebra R ι) (x : ChordAlgebra R κ) : Commute (pull R f y) (pull R e x) := by
  have hy : y ∈ Submodule.span R (Set.range (of R ι)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  have hx : x ∈ Submodule.span R (Set.range (of R κ)) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨E, rfl⟩ := hx
      exact h D E
    | zero =>
      rw [map_zero]
      exact Commute.zero_right _
    | add x₁ x₂ _ _ h₁ h₂ =>
      rw [map_add]
      exact h₁.add_right h₂
    | smul r x _ hx =>
      rw [map_smul]
      exact hx.smul_right r
  | zero =>
    rw [map_zero]
    exact Commute.zero_left _
  | add y₁ y₂ _ _ h₁ h₂ =>
    rw [map_add]
    exact h₁.add_left h₂
  | smul r y _ hy =>
    rw [map_smul]
    exact hy.smul_left r

/-- The classes of the diagrams of two sets of chords lying over raw chord sets along maps of
strands with disjoint supports commute. -/
theorem commute_of_ofRaw_of_disjoint (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ a, f a = none ∨ e a = none) {T : Finset (Sym2 (ι × ℕ))} {T' : Finset (Sym2 (κ × ℕ))}
    (hT : Raw.IsValid T) (hT' : Raw.IsValid T') {S S' : Finset (Sym2 (μ × ℕ))}
    (hS : S ∈ rawLifts f T) (hS' : S' ∈ rawLifts e T') :
    Commute (of R μ (ofRaw S)) (of R μ (ofRaw S')) := by
  have hv : Raw.IsValid S := isValid_of_mem_rawLifts f hT hS
  have hv' : Raw.IsValid S' := isValid_of_mem_rawLifts e hT' hS'
  have key : ofRaw S * ofRaw S' = ofRaw S' * ofRaw S := by
    refine mul_comm_of_count _ _ fun a => ?_
    rcases h a with ha | ha
    · left
      refine count_ofRaw_eq_zero hv fun z hz hza => ?_
      obtain ⟨i, hi, -⟩ := exists_of_mem_points_rawLifts f hS hz
      rw [hza, ha] at hi
      exact absurd hi (Option.some_ne_none i).symm
    · right
      refine count_ofRaw_eq_zero hv' fun z hz hza => ?_
      obtain ⟨i, hi, -⟩ := exists_of_mem_points_rawLifts e hS' hz
      rw [hza, ha] at hi
      exact absurd hi (Option.some_ne_none i).symm
  unfold Commute SemiconjBy
  rw [← map_mul, ← map_mul, key]

/-- Locality: elements placed on disjoint sets of strands commute. -/
theorem commute_pull_pull_of_disjoint (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ a, f a = none ∨ e a = none) (y : ChordAlgebra R ι) (x : ChordAlgebra R κ) :
    Commute (pull R f y) (pull R e x) := by
  refine commute_pull_pull_of_forall_of R f e (fun D E => ?_) y x
  rw [pull_of, pull_of, sum_map_lifts, sum_map_lifts]
  exact Commute.sum_left _ _ _ fun S hS => Commute.sum_right _ _ _ fun S' hS' =>
    commute_of_ofRaw_of_disjoint R f e h D.isValid_chords E.isValid_chords hS hS'

/-- One step of sliding, for the chord of the cabled raw chord set `T₀ ∪ {s(v, (j, t))}` that
ends at `(j, t)`: summed over the strands `a` over `j`, the diagrams with the end of this chord
above the window of `B` and below it have the same class.  Here `S₂` lies over `T₀`, the other
end of the chord lies on the strand `b` over the strand of `v`, all heights of `T₀` and of `v`
are below `N`, and `B` has its end points on strands over `j`, at heights `2` modulo `4`
between `4 * N` and `4 * (N + K)`. -/
theorem sum_of_ofRaw_slide_insert (f : μ → Option ι) (j : ι) {T₀ : Finset (Sym2 (ι × ℕ))}
    (hT₀ : Raw.IsValid T₀) {N K t : ℕ} (hN : ∀ z ∈ Raw.points T₀, z.2 < N) (ht : t < N)
    {v : ι × ℕ} (hvN : v.2 < N) (hvt : v ≠ (j, t)) (hjt : (j, t) ∉ Raw.points T₀)
    (hv : v ∉ Raw.points T₀) {B : Finset (Sym2 (μ × ℕ))} (hB : Raw.IsValid B)
    (hBpts : ∀ z ∈ Raw.points B,
      f z.1 = some j ∧ z.2 % 4 = 2 ∧ 4 * N < z.2 ∧ z.2 < 4 * (N + K))
    {S₂ : Finset (Sym2 (μ × ℕ))} (hS₂ : S₂ ∈ rawLifts f T₀) {b : μ} (hb : f b = some v.1) :
    ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
        of R μ (ofRaw (B ∪ (insert s((b, v.2), (a, t)) S₂).image
          (Sym2.map (slidePt f j (4 * (N + K)) t)))) =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
        of R μ (ofRaw (B ∪ (insert s((b, v.2), (a, t)) S₂).image
          (Sym2.map (slidePt f j (4 * (N + K)) (t + 1))))) := by
  set M := 4 * (N + K) with hM
  set V := B ∪ S₂.image (Sym2.map (slidePt f j M t)) with hVdef
  set x := slidePt f j M t (b, v.2) with hxdef
  -- the end points of `S₂`
  have hS₂pts : ∀ w ∈ Raw.points S₂,
      w.2 < N ∧ (f w.1 = some j → w.2 ≠ t) ∧ ¬ (f w.1 = some v.1 ∧ w.2 = v.2) := by
    intro w hw
    obtain ⟨i, hi, hiw⟩ := exists_of_mem_points_rawLifts f hS₂ hw
    refine ⟨hN _ hiw, fun hj ht' => ?_, fun h => ?_⟩
    · rw [hj] at hi
      rw [← Option.some_injective _ hi, ht'] at hiw
      exact hjt hiw
    · rw [h.1] at hi
      rw [← Option.some_injective _ hi, h.2] at hiw
      exact hv hiw
  have hVpts : ∀ z ∈ Raw.points V,
      z ∈ Raw.points B ∨ ∃ w ∈ Raw.points S₂, slidePt f j M t w = z := by
    intro z hz
    rw [hVdef, Raw.points_union, Raw.points_image, Finset.mem_union, Finset.mem_image] at hz
    exact hz
  -- the fixed end of the chord
  have hbj : f b = some j → v.1 = j ∧ v.2 ≠ t := by
    intro h
    rw [hb] at h
    have h1 : v.1 = j := Option.some_injective _ h
    exact ⟨h1, fun h2 => hvt (Prod.ext h1 h2)⟩
  have hxcases := slidePt_snd_cases f j M t (b, v.2)
  have hx1 : x.1 = b := rfl
  have hxmod : x.2 % 4 = 2 := by
    rcases hxcases with ⟨-, -, e⟩ | ⟨-, e⟩ <;> · rw [hxdef, e]; omega
  have hxV : x ∉ Raw.points V := by
    intro hxV
    rcases hVpts x hxV with hxB | ⟨w, hw, hwx⟩
    · obtain ⟨h1, -, h3, h4⟩ := hBpts x hxB
      obtain ⟨-, h6⟩ := hbj h1
      rcases hxcases with ⟨-, h7, e⟩ | ⟨h7, e⟩
      · rw [hxdef, e] at h3
        simp only at h3 h7
        omega
      · rw [hxdef, e] at h4
        omega
    · obtain ⟨hw1, -, hw3⟩ := hS₂pts w hw
      have := slidePt_injective_of_lt f j hw1 (w := (b, v.2)) hvN hwx
      subst this
      exact hw3 ⟨hb, rfl⟩
  have hVvalid : Raw.IsValid V := by
    refine hB.union ((isValid_of_mem_rawLifts f hT₀ hS₂).image ?_) ?_
    · intro z hz w hw hzw
      exact slidePt_injective_of_lt f j (hS₂pts z hz).1 (hS₂pts w hw).1 hzw
    · rw [Finset.disjoint_left]
      intro z hzB hzS
      rw [Raw.points_image, Finset.mem_image] at hzS
      obtain ⟨w, hw, rfl⟩ := hzS
      obtain ⟨-, -, h3, h4⟩ := hBpts _ hzB
      obtain ⟨hw1, -, -⟩ := hS₂pts w hw
      rcases slidePt_snd_cases f j M t w with ⟨-, -, e⟩ | ⟨-, e⟩
      · rw [e] at h3
        omega
      · rw [e] at h4
        omega
  have hVmod : ∀ z ∈ Raw.points V, z.2 % 4 = 2 := by
    intro z hz
    rcases hVpts z hz with hzB | ⟨w, -, rfl⟩
    · exact (hBpts z hzB).2.1
    · rcases slidePt_snd_cases f j M t w with ⟨-, -, e⟩ | ⟨-, e⟩ <;> · rw [e]; omega
  -- the two places of the moving end
  have hlow : ∀ a ∈ Finset.univ.filter (fun a => f a = some j),
      (a, 4 * t + 1 + 1) ∉ Raw.points V ∧ x ≠ (a, 4 * t + 1 + 1) := by
    intro a ha
    have haj : f a = some j := (Finset.mem_filter.mp ha).2
    constructor
    · intro h
      rcases hVpts _ h with hzB | ⟨w, hw, hwz⟩
      · have := (hBpts _ hzB).2.2.1
        simp only at this
        omega
      · obtain ⟨hw1, hw2, -⟩ := hS₂pts w hw
        have e1 : w.1 = a := congrArg Prod.fst hwz
        have e2 : (slidePt f j M t w).2 = 4 * t + 1 + 1 := congrArg Prod.snd hwz
        rcases slidePt_snd_cases f j M t w with ⟨-, h3, e⟩ | ⟨-, e⟩ <;> omega
    · intro h
      have e1 : b = a := congrArg Prod.fst h
      have e2 : x.2 = 4 * t + 1 + 1 := congrArg Prod.snd h
      obtain ⟨-, h6⟩ := hbj (e1 ▸ haj)
      rcases hxcases with ⟨-, h7, e⟩ | ⟨-, e⟩
      · rw [hxdef, e] at e2
        simp only at e2 h7
        omega
      · rw [hxdef, e] at e2
        omega
  have hhigh : ∀ a ∈ Finset.univ.filter (fun a => f a = some j),
      (a, 4 * t + 1 + 4 * (N + K) + 1) ∉ Raw.points V ∧
        x ≠ (a, 4 * t + 1 + 4 * (N + K) + 1) := by
    intro a ha
    have haj : f a = some j := (Finset.mem_filter.mp ha).2
    constructor
    · intro h
      rcases hVpts _ h with hzB | ⟨w, hw, hwz⟩
      · have := (hBpts _ hzB).2.2.2
        simp only at this
        omega
      · obtain ⟨hw1, hw2, -⟩ := hS₂pts w hw
        have e1 : w.1 = a := congrArg Prod.fst hwz
        have e2 : (slidePt f j M t w).2 = 4 * t + 1 + 4 * (N + K) + 1 := congrArg Prod.snd hwz
        have hne := hw2 (e1 ▸ haj)
        rcases slidePt_snd_cases f j M t w with ⟨-, h3, e⟩ | ⟨-, e⟩ <;> omega
    · intro h
      have e1 : b = a := congrArg Prod.fst h
      have e2 : x.2 = 4 * t + 1 + 4 * (N + K) + 1 := congrArg Prod.snd h
      obtain ⟨-, h6⟩ := hbj (e1 ▸ haj)
      rcases hxcases with ⟨-, h7, e⟩ | ⟨-, e⟩
      · rw [hxdef, e] at e2
        simp only at e2 h7
        omega
      · rw [hxdef, e] at e2
        simp only at e2
        omega
  have hwin : ∀ c ∈ V, ∀ z ∈ c, ∀ w ∈ c,
      z.1 ∈ Finset.univ.filter (fun a => f a = some j) ∧ 4 * t + 1 < z.2 ∧
        z.2 < 4 * t + 1 + 4 * (N + K) →
      w.1 ∈ Finset.univ.filter (fun a => f a = some j) ∧ 4 * t + 1 < w.2 ∧
        w.2 < 4 * t + 1 + 4 * (N + K) := by
    intro c hc z hz w hw hzW
    rw [hVdef, Finset.mem_union] at hc
    rcases hc with hcB | hcS
    · obtain ⟨h1, -, h3, h4⟩ := hBpts w (Raw.mem_points.mpr ⟨c, hcB, hw⟩)
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, by omega, by omega⟩
    · exfalso
      have hzS : z ∈ Raw.points (S₂.image (Sym2.map (slidePt f j M t))) :=
        Raw.mem_points.mpr ⟨c, hcS, hz⟩
      rw [Raw.points_image, Finset.mem_image] at hzS
      obtain ⟨w', hw', rfl⟩ := hzS
      obtain ⟨hw1, hw2, -⟩ := hS₂pts w' hw'
      have hfw : f w'.1 = some j := (Finset.mem_filter.mp hzW.1).2
      have hne := hw2 hfw
      rcases slidePt_snd_cases f j M t w' with ⟨-, h3, e⟩ | ⟨h3, e⟩
      · have := hzW.2.1
        rw [e] at this
        omega
      · have h4 := h3 hfw
        have := hzW.2.2
        rw [e] at this
        omega
  have key := sum_of_insert_eq_of_window' R hVvalid hVmod hxmod hxV
    (Finset.univ.filter (fun a => f a = some j)) (lo := 4 * t + 1) (by omega) (N + K)
    hlow hhigh hwin
  -- the two sides are the two sides of the raw sliding lemma
  have eL : ∀ a ∈ Finset.univ.filter (fun a => f a = some j),
      B ∪ (insert s((b, v.2), (a, t)) S₂).image (Sym2.map (slidePt f j M t)) =
        insert s(x, (a, 4 * t + 1 + 4 * (N + K) + 1)) V := by
    intro a ha
    have e : slidePt f j M t (a, t) = (a, 4 * t + 1 + 4 * (N + K) + 1) := by
      unfold slidePt
      rw [if_neg (fun h => lt_irrefl _ h.2)]
      refine Prod.ext rfl ?_
      simp only
      omega
    rw [Finset.image_insert, Finset.union_insert, Sym2.map_mk, e]
  have eR : ∀ a ∈ Finset.univ.filter (fun a => f a = some j),
      B ∪ (insert s((b, v.2), (a, t)) S₂).image (Sym2.map (slidePt f j M (t + 1))) =
        insert s(x, (a, 4 * t + 1 + 1)) V := by
    intro a ha
    have haj : f a = some j := (Finset.mem_filter.mp ha).2
    have e : slidePt f j M (t + 1) (a, t) = (a, 4 * t + 1 + 1) := by
      unfold slidePt
      rw [if_pos ⟨haj, Nat.lt_succ_self t⟩]
    have e' : slidePt f j M (t + 1) (b, v.2) = x :=
      slidePt_succ f j M t fun h => (hbj h).2
    rw [Finset.image_insert, Finset.union_insert, Sym2.map_mk, e, e',
      image_slidePt_succ f j M t hS₂ hjt]
  calc ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
        of R μ (ofRaw (B ∪ (insert s((b, v.2), (a, t)) S₂).image
          (Sym2.map (slidePt f j M t))))
      = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
          of R μ (ofRaw (insert s(x, (a, 4 * t + 1 + 4 * (N + K) + 1)) V)) :=
        Finset.sum_congr rfl fun a ha => by rw [eL a ha]
    _ = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
          of R μ (ofRaw (insert s(x, (a, 4 * t + 1 + 1)) V)) := key
    _ = ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
          of R μ (ofRaw (B ∪ (insert s((b, v.2), (a, t)) S₂).image
            (Sym2.map (slidePt f j M (t + 1))))) :=
        Finset.sum_congr rfl fun a ha => by rw [eR a ha]

/-- One step of sliding: raising the threshold by one does not change the sum of the classes of
the diagrams of `B` together with the slid copies of the sets of chords lying over `T`.  Here
all heights of `T` are below `N`, and `B` has its end points on strands over `j`, at heights `2`
modulo `4` between `4 * N` and `4 * (N + K)`. -/
theorem sum_of_ofRaw_slide_succ (f : μ → Option ι) (j : ι) {T : Finset (Sym2 (ι × ℕ))}
    (hT : Raw.IsValid T) {N K : ℕ} (hN : ∀ z ∈ Raw.points T, z.2 < N)
    {B : Finset (Sym2 (μ × ℕ))} (hB : Raw.IsValid B)
    (hBpts : ∀ z ∈ Raw.points B,
      f z.1 = some j ∧ z.2 % 4 = 2 ∧ 4 * N < z.2 ∧ z.2 < 4 * (N + K)) (t : ℕ) :
    ∑ S ∈ rawLifts f T,
        of R μ (ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) t)))) =
      ∑ S ∈ rawLifts f T,
        of R μ (ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) (t + 1))))) := by
  by_cases hjt : (j, t) ∈ Raw.points T
  · obtain ⟨c, hc, hjc⟩ := Raw.mem_points.mp hjt
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hjc
    rw [Sym2.eq_swap] at hc
    have hvt : v ≠ (j, t) := fun h => hT.1 _ hc (Sym2.mk_isDiag_iff.mpr h)
    obtain ⟨T₀, hT₀def⟩ : ∃ T₀, T₀ = T.erase s(v, (j, t)) := ⟨_, rfl⟩
    have hsub : T₀ ⊆ T := hT₀def ▸ Finset.erase_subset _ _
    have hT₀ : Raw.IsValid T₀ := hT.subset hsub
    have hpts : ∀ z ∈ Raw.points T₀, z ∈ Raw.points T := by
      intro z hz
      obtain ⟨c', hc', hzc'⟩ := Raw.mem_points.mp hz
      exact Raw.mem_points.mpr ⟨c', hsub hc', hzc'⟩
    have hnot : ∀ z ∈ s(v, (j, t)), z ∉ Raw.points T₀ := by
      intro z hz h
      obtain ⟨c', hc', hzc'⟩ := Raw.mem_points.mp h
      rw [hT₀def] at hc'
      exact (Finset.ne_of_mem_erase hc')
        (hT.eq_of_mem (Finset.mem_of_mem_erase hc') hc hzc' hz)
    have hvN : v.2 < N := hN v (Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left _ _⟩)
    have htN : t < N := hN (j, t) hjt
    have hTeq : T = {s(v, (j, t))} ∪ T₀ := by
      rw [← Finset.insert_eq, hT₀def, Finset.insert_erase hc]
    have hdisj : Disjoint ({s(v, (j, t))} : Finset (Sym2 (ι × ℕ))) T₀ := by
      rw [hT₀def]
      exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
    have key : ∀ G : Finset (Sym2 (μ × ℕ)) → ChordAlgebra R μ,
        ∑ S ∈ rawLifts f T, G S =
          ∑ b ∈ Finset.univ.filter (fun b => f b = some v.1), ∑ S₂ ∈ rawLifts f T₀,
            ∑ a ∈ Finset.univ.filter (fun a => f a = some j),
              G (insert s((b, v.2), (a, t)) S₂) := by
      intro G
      rw [hTeq, sum_rawLifts_union f hdisj, sum_rawLifts_singleton f hvt]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S₂ _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.insert_eq]
    rw [key, key]
    exact Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun S₂ hS₂ =>
      sum_of_ofRaw_slide_insert R f j hT₀ (fun z hz => hN z (hpts z hz)) htN hvN hvt
        (hnot _ (Sym2.mem_mk_right _ _)) (hnot _ (Sym2.mem_mk_left _ _)) hB hBpts hS₂
        (Finset.mem_filter.mp hb).2
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [image_slidePt_succ f j _ t hS hjt]

/-- Sliding for diagrams: the sum of the classes of the liftings of a diagram along `f`
commutes with the class of every diagram all of whose end points lie on strands over the one
strand `j`. -/
theorem sum_of_ofRaw_mul_of_comm (f : μ → Option ι) (j : ι) (D : Diagram ι) (E : Diagram μ)
    (hE : ∀ z ∈ Raw.points E.chords, f z.1 = some j) :
    (∑ S ∈ rawLifts f D.chords, of R μ (ofRaw S)) * of R μ E =
      of R μ E * ∑ S ∈ rawLifts f D.chords, of R μ (ofRaw S) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ z ∈ Raw.points D.chords, z.2 < N :=
    ⟨(Raw.points D.chords).sup Prod.snd + 1, fun z hz => Nat.lt_succ_of_le (snd_le_sup hz)⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ z ∈ Raw.points E.chords, z.2 < K :=
    ⟨(Raw.points E.chords).sup Prod.snd + 1, fun z hz => Nat.lt_succ_of_le (snd_le_sup hz)⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = (E.chords.image (Sym2.map (fun z : μ × ℕ =>
      (z.1, 4 * z.2 + 2)))).image (Sym2.map (fun z : μ × ℕ => (z.1, z.2 + 4 * N))) := ⟨_, rfl⟩
  have hB : Raw.IsValid B := by
    rw [hBdef]
    exact E.scaled_isValid.image (shift_injective (4 * N)).injOn
  have hBE : ofRaw B = E := by
    rw [hBdef, ofRaw_image_add E.scaled_isValid (fun _ => 4 * N), ofRaw_scaled]
  have hBpts : ∀ z ∈ Raw.points B,
      f z.1 = some j ∧ z.2 % 4 = 2 ∧ 4 * N < z.2 ∧ z.2 < 4 * (N + K) := by
    intro z hz
    rw [hBdef, Raw.points_image, Raw.points_image, Finset.image_image] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have := hK w hw
    refine ⟨hE w hw, ?_, ?_, ?_⟩ <;> simp only [Function.comp_apply] <;> omega
  -- the lifted sets of chords
  have hSv : ∀ S ∈ rawLifts f D.chords, Raw.IsValid S := fun S hS =>
    isValid_of_mem_rawLifts f D.isValid_chords hS
  have hSN : ∀ S ∈ rawLifts f D.chords, ∀ z ∈ Raw.points S, z.2 < N := by
    intro S hS z hz
    obtain ⟨i, -, hiz⟩ := exists_of_mem_points_rawLifts f hS hz
    exact hN _ hiz
  have hscale : ∀ S ∈ rawLifts f D.chords,
      ofRaw (S.image (Sym2.map (fun z : μ × ℕ => (z.1, 4 * z.2 + 2)))) = ofRaw S := fun S hS =>
    ofRaw_image (hSv S hS) (fun _ _ => rfl) (fun x _ y _ _ h => by simp only; omega)
  have hscalev : ∀ S ∈ rawLifts f D.chords,
      Raw.IsValid (S.image (Sym2.map (fun z : μ × ℕ => (z.1, 4 * z.2 + 2)))) := fun S hS =>
    (hSv S hS).image (Raw.injOn_of_strictMono (fun _ _ => rfl)
      (fun x _ y _ _ h => by simp only; omega))
  -- the two ends of the sliding
  have h0 : ∀ S ∈ rawLifts f D.chords,
      ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) 0))) = ofRaw S * E := by
    intro S hS
    have e : S.image (Sym2.map (slidePt f j (4 * (N + K)) 0)) =
        (S.image (Sym2.map (fun z : μ × ℕ => (z.1, 4 * z.2 + 2)))).image
          (Sym2.map (fun z : μ × ℕ => (z.1, z.2 + 4 * (N + K)))) := by
      rw [Raw.image_image_map]
      refine Raw.image_map_congr fun z _ => ?_
      unfold slidePt
      rw [if_neg (fun h => Nat.not_lt_zero _ h.2)]
      rfl
    rw [e, ofRaw_union_image_add (hscalev S hS) hB (fun _ => 4 * (N + K))
      (fun z hz => (hBpts z hz).2.2.2), hscale S hS, hBE]
  have h1 : ∀ S ∈ rawLifts f D.chords,
      ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) N))) = E * ofRaw S := by
    intro S hS
    have hslv : Raw.IsValid (S.image (Sym2.map (slidePt f j (4 * (N + K)) N))) :=
      (hSv S hS).image fun z hz w hw hzw =>
        slidePt_injective_of_lt f j (hSN S hS z hz) (hSN S hS w hw) hzw
    have hsl : ofRaw (S.image (Sym2.map (slidePt f j (4 * (N + K)) N))) = ofRaw S := by
      refine ofRaw_image (hSv S hS) (fun _ _ => rfl) ?_
      intro z hz w hw hzw hlt
      have hz' := hSN S hS z hz
      have hw' := hSN S hS w hw
      rcases slidePt_snd_cases f j (4 * (N + K)) N z with ⟨h2, -, e1⟩ | ⟨h2, e1⟩ <;>
        rcases slidePt_snd_cases f j (4 * (N + K)) N w with ⟨h3, -, e2⟩ | ⟨h3, e2⟩
      · omega
      · have := h3 (hzw ▸ h2)
        omega
      · have := h2 (hzw ▸ h3)
        omega
      · omega
    have e : B = (E.chords.image (Sym2.map (fun z : μ × ℕ => (z.1, 4 * z.2 + 2)))).image
        (Sym2.map (fun z : μ × ℕ =>
          (z.1, z.2 + if f z.1 = some j then 4 * N else 4 * N + 4 * (N + K)))) := by
      rw [hBdef]
      refine Raw.image_map_congr fun z hz => ?_
      rw [Raw.points_image] at hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      simp only
      rw [if_pos (hE w hw)]
    rw [Finset.union_comm]
    conv_lhs => rw [e]
    rw [ofRaw_union_image_add E.scaled_isValid hslv
      (fun a => if f a = some j then 4 * N else 4 * N + 4 * (N + K)), ofRaw_scaled, hsl]
    intro z hz
    rw [Raw.points_image] at hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    have hw' := hSN S hS w hw
    rcases slidePt_snd_cases f j (4 * (N + K)) N w with ⟨h2, -, e1⟩ | ⟨h2, e1⟩
    · rw [e1]
      show 4 * w.2 + 2 < if f w.1 = some j then 4 * N else 4 * N + 4 * (N + K)
      rw [if_pos h2]
      omega
    · rw [e1]
      show 4 * w.2 + 2 + 4 * (N + K) <
        if f w.1 = some j then 4 * N else 4 * N + 4 * (N + K)
      rw [if_neg]
      · omega
      · intro h3
        have := h2 h3
        omega
  have hstep : ∀ t, ∑ S ∈ rawLifts f D.chords,
      of R μ (ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) t)))) =
      ∑ S ∈ rawLifts f D.chords,
        of R μ (ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) 0)))) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [← sum_of_ofRaw_slide_succ R f j D.isValid_chords hN hB hBpts t, ih]
  calc (∑ S ∈ rawLifts f D.chords, of R μ (ofRaw S)) * of R μ E
      = ∑ S ∈ rawLifts f D.chords,
          of R μ (ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) 0)))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun S hS => by rw [h0 S hS, map_mul]
    _ = ∑ S ∈ rawLifts f D.chords,
          of R μ (ofRaw (B ∪ S.image (Sym2.map (slidePt f j (4 * (N + K)) N)))) :=
        (hstep N).symm
    _ = of R μ E * ∑ S ∈ rawLifts f D.chords, of R μ (ofRaw S) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S hS => by rw [h1 S hS, map_mul]

/-- Sliding: an element cabled along `f` commutes with every element placed, along `e`, on
strands that all lie over the one strand `j`. -/
theorem commute_pull_pull_of_fibre (f : μ → Option ι) (e : μ → Option κ) (j : ι)
    (h : ∀ a, e a ≠ none → f a = some j) (y : ChordAlgebra R ι) (x : ChordAlgebra R κ) :
    Commute (pull R f y) (pull R e x) := by
  refine commute_pull_pull_of_forall_of R f e (fun D E => ?_) y x
  rw [pull_of, pull_of, sum_map_lifts, sum_map_lifts]
  refine Commute.sum_right _ _ _ fun S' hS' => ?_
  refine sum_of_ofRaw_mul_of_comm R f j D (ofRaw S') fun z hz => ?_
  rw [points_ofRaw (isValid_of_mem_rawLifts e E.isValid_chords hS')] at hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨i, hi, -⟩ := exists_of_mem_points_rawLifts e hS' hw
  refine h _ ?_
  rw [Raw.rank_fst, hi]
  exact Option.some_ne_none i

end ChordAlgebra

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ μ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
  [Fintype μ]

/-- Sliding in the completed algebras. -/
theorem commute_pull_pull_of_fibre (f : μ → Option ι) (e : μ → Option κ) (j : ι)
    (h : ∀ a, e a ≠ none → f a = some j) (y : CompletedChordAlgebra R ι)
    (x : CompletedChordAlgebra R κ) : Commute (pull R f y) (pull R e x) := by
  refine GradedCompletion.commute_of_forall_component fun i k => ?_
  rw [component_pull, component_pull]
  exact ChordAlgebra.commute_pull_pull_of_fibre R f e j h _ _

/-- Locality in the completed algebras. -/
theorem commute_pull_pull_of_disjoint (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ a, f a = none ∨ e a = none) (y : CompletedChordAlgebra R ι)
    (x : CompletedChordAlgebra R κ) : Commute (pull R f y) (pull R e x) := by
  refine GradedCompletion.commute_of_forall_component fun i k => ?_
  rw [component_pull, component_pull]
  exact ChordAlgebra.commute_pull_pull_of_disjoint R f e h _ _

end CompletedChordAlgebra

end StrandChord
