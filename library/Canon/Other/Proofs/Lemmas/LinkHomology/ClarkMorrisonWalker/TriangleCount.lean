import Canon.Other.Proofs.Lemmas.Combinatorics.MatrixClasses
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.LocalTriangle

/-!
# Counting curves and regions at a triangle

A surface between local states of a triangle sees the rest of the diagram only through the pairs
of ways out that outer strands join; a strand that stops at an outer seam joins a way out to its
image. For each such pairing the regions and boundary curves at the triangle are counted, and a
finite check shows that the surfaces of a third move give the same Euler characteristic as the
cylinder on their first state.

## Main definitions

* `Triangle.Frame.bracket`: eight for each local region, less four for each local curve and one
  for each side of a mark at the triangle.

## Main results

* `Triangle.Frame.bracket_eq`: it is that of the cylinder.
* `Triangle.Frame.eqvGen_of_strand_eq`: the steps along local strands join each local strand.
-/

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

/-- All places. -/
def allPlaces : List Place :=
  [false, true].flatMap fun h =>
    (List.finRange 3).flatMap fun k => (List.finRange 4).map fun r => (h, k, r)

theorem mem_allPlaces : ∀ x, x ∈ allPlaces := by decide

theorem index_injective : Function.Injective Pair.index := by unfold Function.Injective; decide

/-- The six ways out, by the strand and whether they lead away from the triangle. -/
abbrev Way : Type := Fin 3 × Bool

/-- The list of ways out. -/
def allWays : List Way := (List.finRange 3).flatMap fun k => [(k, false), (k, true)]

theorem mem_allWays : ∀ y, y ∈ allWays := by decide

namespace Pair

variable (π : Pair)

/-- The cylinder on the first state. -/
def still : Pair := ⟨false, π.lower, π.lower⟩

/-- A slot in the numbering of the first triangle as one of the given triangle. -/
def acrossAt (h : Bool) (x : Slot) : Slot := if h then π.across x else x

theorem acrossAt_acrossAt (h : Bool) (x : Slot) : π.acrossAt h (π.acrossAt h x) = x := by
  unfold acrossAt across
  split_ifs <;> simp [slide_slide]

/-- The pairs of places that the links join: ways out, or all slots if `all` holds. -/
def joinPairs (all : Bool) : List (Fin 24 × Fin 24) :=
  (allPlaces.filter fun x => !x.1 && (all || decide (IsOut x.2))).map fun x =>
    (index x, index (true, π.across x.2))

end Pair

/-- The mark right across. -/
def vertical (m : Mark) : Mark := (!m.1, m.2)

/-- The strand pairings of the ways out: at most one incoming way for each outgoing one. -/
def matchings : List (Fin 3 → Option (Fin 3)) :=
  let os : List (Option (Fin 3)) := [none, some 0, some 1, some 2]
  os.flatMap fun a => os.flatMap fun b => (os.filter fun c =>
    (a == none || (a != b && a != c)) && (b == none || b != c)).map fun c => ![a, b, c]

theorem mem_matchings : ∀ g : Fin 3 → Option (Fin 3),
    (∀ j k, g j = g k → j = k ∨ g j = none) → g ∈ matchings := by
  decide +kernel

/-- The pairing of the ways out given by one incoming way for some outgoing ones. -/
def ofMatching (g : Fin 3 → Option (Fin 3)) : Way → Way
  | (k, true) => (g k).elim (k, true) fun l => (l, false)
  | (l, false) =>
    ((List.finRange 3).find? fun k => g k == some l).elim (l, false) fun k => (k, true)

theorem exists_ofMatching_eq {E : Way → Way} (hE : Function.Involutive E)
    (hflip : ∀ y, E y ≠ y → (E y).2 = !y.2) : ∃ g ∈ matchings, ofMatching g = E := by
  let g : Fin 3 → Option (Fin 3) := fun k =>
    if (E (k, true)).2 then none else some (E (k, true)).1
  have hg : ∀ k l, g k = some l ↔ E (k, true) = (l, false) := fun k l => by
    simp only [g]
    generalize E (k, true) = z
    obtain ⟨a, b⟩ := z
    cases b <;> simp
  refine ⟨g, mem_matchings g fun j k h => ?_, funext fun ⟨k, o⟩ => ?_⟩
  · rcases hj : g j with _ | l
    · exact .inr rfl
    · exact .inl (congrArg Prod.fst
        (hE.injective (((hg j l).1 hj).trans ((hg k l).1 (h ▸ hj)).symm)))
  · cases o
    · show ((List.finRange 3).find? fun j => g j == some k).elim (k, false) (fun j => (j, true)) = _
      rcases hf : (List.finRange 3).find? fun j => g j == some k with _ | j
      · by_contra hne
        have h2 := hflip _ (Ne.symm hne)
        have hex : E ((E (k, false)).1, true) = (k, false) := by
          rw [show (((E (k, false)).1, true) : Way) = E (k, false) from Prod.ext rfl h2.symm, hE]
        exact List.find?_eq_none.1 hf (E (k, false)).1 (List.mem_finRange _)
          (by simp [(hg _ _).2 hex])
      · have hj : g j = some k := by simpa using List.find?_some hf
        show (j, true) = _
        rw [← (hg j k).1 hj, hE]
    · show (g k).elim (k, true) (fun l => (l, false)) = _
      rcases hk : g k with _ | l
      · show (k, true) = _
        by_contra hne
        have h2 := hflip _ (Ne.symm hne)
        simp [g, h2] at hk
      · exact ((hg k l).1 hk).symm

namespace Frame

variable (F : Frame) (π : Pair)

/-- The slot of a way out. -/
def wayOut (y : Way) : Slot := if F.forward y.1 == y.2 then (y.1 + 1, 2) else (y.1, 3)

theorem wayOut_spec : ∀ (F : Frame) (y : Way),
    IsOut (F.wayOut y) ∧ F.outgoing (F.wayOut y) = y.2 := by
  decide

theorem wayOut_injective : ∀ (F : Frame), Function.Injective F.wayOut := by
  unfold Function.Injective; decide +kernel

theorem exists_wayOut_eq : ∀ (F : Frame) (x : Slot), IsOut x → ∃ y, F.wayOut y = x := by
  decide +kernel

/-- The mark and side at a slot of a corner with the disoriented resolution. -/
def sideMark (x : Place) : Option (Mark × Bool) :=
  [((x.1, x.2.1, false), false), ((x.1, x.2.1, false), true), ((x.1, x.2.1, true), false),
    ((x.1, x.2.1, true), true)].find? fun z => decide (F.markSide π z.1 z.2 = x)

variable (μ : Mark → Mark)

/-- The next point of a boundary curve: along an arc, or along a seam from the side of a mark. -/
def arc (x : Place) : Place :=
  if F.IsDisoriented π x.1 x.2.1 then
    (F.sideMark π x).elim x fun z => F.markSide π (μ z.1) z.2
  else (x.1, partner (π.state x.1) x.2)

/-- The pairs along boundary curves at the triangle. -/
def curvePairs : List (Fin 24 × Fin 24) :=
  (allPlaces.map fun x => (Pair.index x, Pair.index (F.arc π μ x))) ++
    allPlaces.map fun x => (Pair.index x, Pair.index (x.1, side x.2))

/-- The pairs along boundary curves outside, for a pairing of the ways out. -/
def wayPairs (E : Way → Way) : List (Fin 24 × Fin 24) :=
  allWays.flatMap fun y =>
    let l := fun z => Pair.index (false, F.wayOut z)
    let u := fun z => Pair.index (true, π.across (F.wayOut z))
    if E y = y then [(l y, u y)] else [(l y, l (E y)), (u y, u (E y))]

/-- The number of sides of marks at the triangle. -/
def numLocalSides : ℕ :=
  4 * (Finset.univ.filter fun k => F.IsDisoriented π false k).card +
    4 * (Finset.univ.filter fun k => F.IsDisoriented π true k).card

/-- Eight for each local region, less four for each local curve and one for each side of a mark
at the triangle. -/
def bracket (all : Bool) (E : Way → Way) : ℤ :=
  let val := List.map (Prod.map Fin.val Fin.val)
  8 * countClasses 24
      (classMatrix 24 (val (F.curvePairs π μ ++ π.joinPairs all ++ F.wayPairs π E))) -
    4 * countClasses 24 (classMatrix 24 (val (F.curvePairs π μ ++ F.wayPairs π E))) -
      F.numLocalSides π

/-- The same for several pairings at once, the classes at the triangle computed once. -/
def brackets (all : Bool) (Es : List (Way → Way)) : List ℤ :=
  let val := List.map (Prod.map Fin.val Fin.val)
  let cs := classMatrix 24 (val (F.curvePairs π μ))
  let rs := linkPairs 24 cs (val (π.joinPairs all))
  Es.map fun E =>
    8 * (countClasses 24 (linkPairs 24 rs (val (F.wayPairs π E))) : ℤ) -
      4 * countClasses 24 (linkPairs 24 cs (val (F.wayPairs π E))) - F.numLocalSides π

theorem brackets_eq_map (all : Bool) (Es : List (Way → Way)) :
    F.brackets π μ all Es = Es.map (F.bracket π μ all) := by
  refine List.map_congr_left fun E _ => ?_
  simp only [bracket, List.map_append, linkPairs_classMatrix]

/-- The table behind `bracket_eq` for one pair of states. -/
private def TableAgrees (i : Fin 7) : Prop :=
  ∀ F : Frame,
    F.brackets (Pair.ofMove i) (F.mate (Pair.ofMove i)) false (matchings.map ofMatching) =
      F.brackets (Pair.ofMove i).still vertical true (matchings.map ofMatching)

private theorem tableAgrees_zero : TableAgrees 0 := by
  unfold TableAgrees
  decide +kernel

private theorem tableAgrees_one : TableAgrees 1 := by
  unfold TableAgrees
  decide +kernel

private theorem tableAgrees_two : TableAgrees 2 := by
  unfold TableAgrees
  decide +kernel

private theorem tableAgrees_three : TableAgrees 3 := by
  unfold TableAgrees
  decide +kernel

private theorem tableAgrees_four : TableAgrees 4 := by
  unfold TableAgrees
  decide +kernel

private theorem tableAgrees_five : TableAgrees 5 := by
  unfold TableAgrees
  decide +kernel

private theorem tableAgrees_six : TableAgrees 6 := by
  unfold TableAgrees
  decide +kernel

private theorem tableAgrees : ∀ i, TableAgrees i
  | 0 => tableAgrees_zero
  | 1 => tableAgrees_one
  | 2 => tableAgrees_two
  | 3 => tableAgrees_three
  | 4 => tableAgrees_four
  | 5 => tableAgrees_five
  | 6 => tableAgrees_six

/-- For the seams of a third move the count is that of the cylinder on the first state. -/
theorem bracket_eq (i : Fin 7) {E : Way → Way} (hE : Function.Involutive E)
    (hflip : ∀ y, E y ≠ y → (E y).2 = !y.2) :
    F.bracket (Pair.ofMove i) (F.mate (Pair.ofMove i)) false E =
      F.bracket (Pair.ofMove i).still vertical true E := by
  obtain ⟨g, hg, rfl⟩ := exists_ofMatching_eq hE hflip
  have h := tableAgrees i F
  rw [brackets_eq_map, brackets_eq_map] at h
  exact List.map_inj_left.1 h _ (List.mem_map_of_mem hg)

/-- The steps along local strands. -/
def stepPairs : List (Fin 24 × Fin 24) :=
  (allPlaces.map fun x => (Pair.index x, Pair.index (x.1, partner (π.state x.1) x.2))) ++
    (allPlaces.map fun x => (Pair.index x, Pair.index (x.1, side x.2))) ++ π.joinPairs false

/-- Places of one local strand are joined by the steps along local strands. -/
theorem eqvGen_of_strand_eq (i : Fin 7) {x y : Place}
    (h : (Pair.ofMove i).strand x = (Pair.ofMove i).strand y) :
    Relation.EqvGen (fun a b => (a, b) ∈ stepPairs (Pair.ofMove i)) (Pair.index x)
      (Pair.index y) := by
  have key : ∀ i : Fin 7,
      let cs := classMatrix 24 ((stepPairs (Pair.ofMove i)).map (Prod.map Fin.val Fin.val))
      ∀ x y, (Pair.ofMove i).strand x = (Pair.ofMove i).strand y →
        cs.testBit (24 * (Pair.index x).val + (Pair.index y).val) = true := by
    decide +kernel
  exact eqvGen_of_testBit (key i x y h)

end Frame

end Canon.UnorientedVirtualTangleDiagram.Triangle
