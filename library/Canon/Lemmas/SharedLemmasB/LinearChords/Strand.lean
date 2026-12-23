/-
Linear chord diagrams are the chord diagrams on one strand.
-/
import Canon.Lemmas.StrandChord.TurnLine
import Canon.Topology.Knot.FiniteType.Vassiliev

/-!
# Linear chord diagrams on one strand

A chord diagram on a line is given twice in the library: as a pairing of the numbers below twice
the number of its chords (`LinearChordDiagram`), and as a set of chords on one strand
(`StrandChord.Diagram (Fin 1)`).  The two are in bijection, and concatenation on the line is
stacking in the opposite order.

* `SharedLemmasB.LinearChords.toStrand`: the linear chord diagram as a diagram on one strand.
* `toStrand_injective`, `toStrand_surjective`, `toStrand_mul`, `toStrand_one`: it is an
  isomorphism to the opposite monoid.
-/

namespace SharedLemmasB

namespace LinearChords

open StrandChord StrandChord.Diagram

/-- The chords of a linear chord diagram drawn on one strand, the end point number `i` at the
height `θ i`. -/
def drawn (E : LinearChordDiagram) (θ : ℕ → ℕ) : Finset (Sym2 (Fin 1 × ℕ)) :=
  (Finset.range (2 * E.degree)).image fun i => s((0, θ i), (0, θ (E.pair i)))

variable {E : LinearChordDiagram} {θ : ℕ → ℕ}

/-- The partner of an end point is an end point. -/
theorem pair_lt {i : ℕ} (hi : i < 2 * E.degree) : E.pair i < 2 * E.degree := by
  by_contra h
  have h1 := (E.pair_eq_self (E.pair i)).2 (by omega)
  rw [E.pair_pair] at h1
  exact absurd ((E.pair_eq_self i).1 h1.symm) (by omega)

/-- The end points of the drawn chords. -/
theorem mem_points_drawn {x : Fin 1 × ℕ} :
    x ∈ Raw.points (drawn E θ) ↔ ∃ i < 2 * E.degree, x = (0, θ i) := by
  simp only [Raw.mem_points, drawn, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    exacts [⟨i, hi, rfl⟩, ⟨_, pair_lt hi, rfl⟩]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, Sym2.mem_mk_left _ _⟩

/-- The drawn chords are a valid chord set when different end points have different heights. -/
theorem isValid_drawn (hθ : Set.InjOn θ (Set.Iio (2 * E.degree))) : Raw.IsValid (drawn E θ) := by
  have key : ∀ i < 2 * E.degree, ∀ j < 2 * E.degree, ((0 : Fin 1), θ i) = (0, θ j) → i = j :=
    fun i hi j hj h => hθ hi hj (Prod.mk.inj h).2
  constructor
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    rw [Sym2.mk_isDiag_iff]
    intro h
    have := (E.pair_eq_self i).1 (key i (Finset.mem_range.mp hi) _
      (pair_lt (Finset.mem_range.mp hi)) h).symm
    have := Finset.mem_range.mp hi
    omega
  · intro c hc c' hc' hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc'
    rw [Finset.mem_range] at hi hj
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx hx'
    apply hne
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · rw [key _ hi _ hj h]
    · rw [key _ hi _ (pair_lt hj) h, E.pair_pair, Sym2.eq_swap]
    · rw [← key _ (pair_lt hi) _ hj h, E.pair_pair, Sym2.eq_swap]
    · have := congrArg E.pair (key _ (pair_lt hi) _ (pair_lt hj) h)
      rw [E.pair_pair, E.pair_pair] at this
      rw [this]

/-- The linear chord diagram as a diagram on one strand. -/
def toStrand (E : LinearChordDiagram) : Diagram (Fin 1) := ofRaw (drawn E id)

/-- The chords of the diagram on one strand join the end points with the numbers of the linear
diagram. -/
theorem chords_toStrand (E : LinearChordDiagram) : (toStrand E).chords = drawn E id := by
  refine chords_ofRaw (isValid_drawn Function.injective_id.injOn) fun x hx h hh => ?_
  obtain ⟨i, hi, rfl⟩ := mem_points_drawn.mp hx
  exact mem_points_drawn.mpr ⟨h, lt_trans hh hi, rfl⟩

/-- Only the order of the heights matters. -/
theorem ofRaw_drawn (hθ : StrictMonoOn θ (Set.Iio (2 * E.degree))) :
    ofRaw (drawn E θ) = toStrand E := by
  have h : drawn E θ = (drawn E id).image (Sym2.map fun x => (x.1, θ x.2)) := by
    simp only [drawn, Finset.image_image]
    rfl
  rw [h, toStrand]
  refine ofRaw_image (isValid_drawn Function.injective_id.injOn) (fun _ _ => rfl) ?_
  intro x hx y hy _ hxy
  obtain ⟨i, hi, rfl⟩ := mem_points_drawn.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_points_drawn.mp hy
  exact hθ hi hj hxy

/-- The end points `i` and `j` are joined by a drawn chord exactly when `j` is the partner of
`i`. -/
theorem mem_drawn_iff {i j : ℕ} :
    s(((0 : Fin 1), i), (0, j)) ∈ drawn E id ↔ i < 2 * E.degree ∧ E.pair i = j := by
  simp only [drawn, Finset.mem_image, Finset.mem_range, id]
  constructor
  · rintro ⟨l, hl, h⟩
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; exact ⟨hl, rfl⟩
    · cases h1; cases h2; exact ⟨pair_lt hl, E.pair_pair _⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Different linear chord diagrams give different diagrams on one strand. -/
theorem toStrand_injective : Function.Injective toStrand := by
  intro E F h
  have h0 : drawn E id = drawn F id := by
    rw [← chords_toStrand, h, chords_toStrand]
  have h1 : ∀ i j, (i < 2 * E.degree ∧ E.pair i = j) ↔ (i < 2 * F.degree ∧ F.pair i = j) :=
    fun i j => by rw [← mem_drawn_iff, h0, mem_drawn_iff]
  have h2 : E.degree = F.degree := by
    have a := h1 (2 * E.degree - 1)
    have b := h1 (2 * F.degree - 1)
    have := (a (E.pair (2 * E.degree - 1)))
    have := (b (F.pair (2 * F.degree - 1)))
    omega
  refine LinearChordDiagram.ext h2 (funext fun i => ?_)
  by_cases hi : i < 2 * E.degree
  · exact (((h1 i _).1 ⟨hi, rfl⟩).2).symm
  · rw [(E.pair_eq_self i).2 (by omega), (F.pair_eq_self i).2 (by omega)]

/-- On one strand the end points are two for each chord. -/
theorem count_eq (D : Diagram (Fin 1)) : D.count 0 = 2 * D.degree := by
  rw [← D.card_points_eq_two_mul_degree, count,
    Finset.filter_true_of_mem fun x _ => Subsingleton.elim _ _]

/-- Every diagram on one strand is a linear chord diagram. -/
theorem toStrand_surjective : Function.Surjective toStrand := by
  classical
  intro D
  have hpt : ∀ i : ℕ, ((0 : Fin 1), i) ∈ Raw.points D.chords ↔ i < 2 * D.degree := fun i => by
    rw [D.mem_points_iff, count_eq]
  have hex : ∀ i : ℕ, ∃ j : ℕ, if i < 2 * D.degree then
      s(((0 : Fin 1), i), (0, j)) ∈ D.chords else j = i := by
    intro i
    by_cases hi : i < 2 * D.degree
    · obtain ⟨c, hc, hic⟩ := Raw.mem_points.mp ((hpt i).2 hi)
      obtain ⟨⟨s, j⟩, rfl⟩ := Sym2.mem_iff_exists.mp hic
      obtain rfl : s = 0 := Subsingleton.elim _ _
      exact ⟨j, by rwa [if_pos hi]⟩
    · exact ⟨i, by rw [if_neg hi]⟩
  choose f hf using hex
  have hf1 : ∀ i < 2 * D.degree, s(((0 : Fin 1), i), (0, f i)) ∈ D.chords := fun i hi => by
    have := hf i; rwa [if_pos hi] at this
  have hf2 : ∀ i, ¬ i < 2 * D.degree → f i = i := fun i hi => by
    have := hf i; rwa [if_neg hi] at this
  have hlt : ∀ i < 2 * D.degree, f i < 2 * D.degree := fun i hi =>
    (hpt _).1 (Raw.mem_points.mpr ⟨_, hf1 i hi, Sym2.mem_mk_right _ _⟩)
  have hff : ∀ i < 2 * D.degree, f (f i) = i := by
    intro i hi
    have h := D.isValid_chords.eq_of_mem (hf1 i hi) (hf1 _ (hlt i hi)) (Sym2.mem_mk_right _ _)
      (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (Sym2.mk_isDiag_iff.mpr h1) (D.isValid_chords.1 _ (hf1 i hi))
    · exact (Prod.mk.inj h1).2.symm
  have hne : ∀ i < 2 * D.degree, f i ≠ i := fun i hi h =>
    D.isValid_chords.1 _ (hf1 i hi) (Sym2.mk_isDiag_iff.mpr (by rw [h]))
  refine ⟨⟨D.degree, f, fun i => ?_, fun i => ?_⟩, ext_chords ?_⟩
  · by_cases hi : i < 2 * D.degree
    · exact hff i hi
    · rw [hf2 i hi, hf2 i hi]
  · by_cases hi : i < 2 * D.degree
    · have := hne i hi
      constructor
      · intro h; exact absurd h this
      · intro h; omega
    · exact ⟨fun _ => by omega, fun _ => hf2 i hi⟩
  · rw [chords_toStrand]
    ext c
    constructor
    · intro hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact hf1 i (Finset.mem_range.mp hi)
    · intro hc
      induction c using Sym2.ind with
      | _ x y =>
        obtain ⟨s, i⟩ := x
        obtain ⟨t, j⟩ := y
        obtain rfl : s = 0 := Subsingleton.elim _ _
        obtain rfl : t = 0 := Subsingleton.elim _ _
        have hi := (hpt i).1 (Raw.mem_points.mpr ⟨_, hc, Sym2.mem_mk_left _ _⟩)
        have h := D.isValid_chords.eq_of_mem hc (hf1 i hi) (Sym2.mem_mk_left _ _)
          (Sym2.mem_mk_left _ _)
        rw [h]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

/-- The number of end points of the diagram on one strand. -/
theorem count_toStrand (E : LinearChordDiagram) : (toStrand E).count 0 = 2 * E.degree := by
  have h : ∀ h : ℕ, h < (toStrand E).count 0 ↔ h < 2 * E.degree := fun h => by
    rw [← mem_points_iff, chords_toStrand, mem_points_drawn]
    exact ⟨fun ⟨i, hi, e⟩ => (Prod.mk.inj e).2 ▸ hi, fun hh => ⟨h, hh, rfl⟩⟩
  have h1 := h ((toStrand E).count 0)
  have h2 := h (2 * E.degree)
  omega

/-- Concatenation of linear chord diagrams puts the second one on top of the first. -/
theorem toStrand_mul (D E : LinearChordDiagram) : toStrand (D * E) = toStrand E * toStrand D := by
  apply ext_chords
  rw [chords_mul, chords_toStrand, chords_toStrand, chords_toStrand, LinearChordDiagram.mul_def]
  have hs : (fun x : Fin 1 × ℕ => (x.1, x.2 + (toStrand D).count x.1)) =
      fun x => (x.1, x.2 + 2 * D.degree) := funext fun x => by
    rw [Subsingleton.elim x.1 0, count_toStrand]
  rw [hs]
  ext c
  simp only [drawn, Finset.mem_union, Finset.mem_image, Finset.mem_range, id,
    exists_exists_and_eq_and, Sym2.map_mk, LinearChordDiagram.concat]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < 2 * D.degree
    · exact .inl ⟨i, h, by rw [if_pos h]⟩
    · refine .inr ⟨i - 2 * D.degree, by omega, ?_⟩
      rw [if_neg h, Nat.sub_add_cancel (by omega)]
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by omega, by rw [if_pos hi]⟩
    · exact ⟨i + 2 * D.degree, by omega, by rw [if_neg (by omega), Nat.add_sub_cancel]⟩

/-- The diagram without chords. -/
theorem toStrand_one : toStrand 1 = 1 := by
  apply ext_chords
  rw [chords_toStrand, chords_one]
  rfl

/-- The diagram on one strand has as many chords as the linear diagram. -/
theorem degree_toStrand (E : LinearChordDiagram) : (toStrand E).degree = E.degree := by
  have h1 := count_toStrand E
  have h2 := count_eq (toStrand E)
  omega

end LinearChords

end SharedLemmasB
