/-
The boundary surface on tables.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.EndComplete
import Canon.Lemmas.NormalSurfaces.Knottedness.Table

/-!
# The boundary on tables

The other dart of an edge in the boundary, the turn round a vertex and the classes of the boundary
are found on a table by labelling orbits. The counts of the Euler characteristic of a boundary
component become numbers of different labels on a list.

## Main definitions

* `DartTable.mateAt`, `DartTable.turnAt`, `DartTable.turnLabels`, `DartTable.boundaryLabels`.
* `DartTable.endTest`: the final test on a table.

## Main results

* `PatternedComplex.mateAt_table`, `PatternedComplex.turnAt_table`.
* `PatternedComplex.isSphereAt_table`: the sphere test of a component.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Complexity FlagSurface

/-- A function kept by a permutation is constant on its cycles. -/
theorem eq_of_sameCycle {A B : Type*} [Finite A] {σ : Perm A} {g : A → B}
    (h : ∀ x, g (σ x) = g x) {x y : A} (hxy : σ.SameCycle x y) : g y = g x := by
  obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih ⟨n, by simp⟩]

/-- A type of the members of a list without repetition has as many members as the list. -/
theorem card_eq_length_of_injective {A B : Type*} [DecidableEq B] {g : A → B} {l : List B}
    (hg : Function.Injective g) (hnd : l.Nodup) (hl : ∀ v, v ∈ l ↔ ∃ x, g x = v) :
    Nat.card A = l.length := by
  rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_eq_of_bijective (fun x => ⟨g x, List.mem_toFinset.2 ((hl _).2 ⟨x, rfl⟩)⟩)
    ⟨fun x y e => hg (congrArg Subtype.val e), fun v => ?_⟩
  obtain ⟨x, hx⟩ := (hl v.1).1 (List.mem_toFinset.1 v.2)
  exact ⟨x, Subtype.ext hx⟩

/-- The classes of a relation are counted by the different values of a function telling them
apart. -/
theorem card_quotient_eq_length_dedup {A B : Type*} [DecidableEq B] {s : Setoid A} {g : A → B}
    {l : List B} (hs : ∀ x y, s x y ↔ g x = g y) (hl : ∀ v, v ∈ l ↔ ∃ x, g x = v) :
    Nat.card (Quotient s) = l.dedup.length := by
  refine card_eq_length_of_injective
    (g := Quotient.lift g fun x y h => (hs x y).1 h) ?_ (List.nodup_dedup l) fun v => ?_
  · intro p q e
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact Quotient.sound ((hs _ _).2 e)
  · rw [List.mem_dedup, hl]
    exact ⟨fun ⟨x, hx⟩ => ⟨Quotient.mk s x, hx⟩,
      fun ⟨q, hq⟩ => ⟨q.out, by
        rw [← hq]
        conv_rhs => rw [← Quotient.out_eq q]
        rfl⟩⟩

namespace DartTable

variable (t : DartTable)

/-- The other dart without gluing at the same edge; darts without such a dart are kept. -/
def mateAt (d : ℕ) : ℕ :=
  bif decide (t.kindAt d = 0) then d else
    ((List.range t.length).filter fun e => !decide (t.kindAt e = 0) && !decide (e = d) &&
      decide (t.edgeLabels.getD e 0 = t.edgeLabels.getD d 0)).head?.getD d

/-- The next corner round a vertex in the boundary. -/
def turnAt (d : ℕ) : ℕ := t.nextAt (t.mateAt d)

/-- Whether a dart is of a lake on a marked edge. -/
def isLineAt (d : ℕ) : Bool := t.markAt d && decide (t.kindAt d = 1)

/-- The least dart of the turn of each dart. -/
def turnLabels : List ℕ := orbitLabels [t.valueList turnAt] t.length

/-- The least dart of the boundary component of each dart. -/
def boundaryLabels : List ℕ := orbitLabels [t.valueList nextAt, t.valueList mateAt] t.length

/-- Whether a dart is of one of the edges of a list. -/
def isCutAt (X : List ℕ) (d : ℕ) : Bool :=
  !X.all fun a => !(decide (d = a) || decide (d = t.mateAt a))

/-- Going along a marked edge that is not cut. -/
def cutMateAt (X : List ℕ) (d : ℕ) : ℕ :=
  bif t.isLineAt d && !t.isCutAt X d then t.mateAt d else d

/-- The least dart of the part of the pattern of each dart, off the edges of a list. -/
def lineLabels (X : List ℕ) : List ℕ :=
  orbitLabels [t.valueList turnAt, t.valueList fun t d => t.cutMateAt X d] t.length

/-- Whether at least three marked edges meet at a tail. -/
def isBranchAt (d : ℕ) : Bool :=
  decide (3 ≤ ((List.range t.length).filter fun e =>
    t.isLineAt e && decide (t.turnLabels.getD e 0 = t.turnLabels.getD d 0)).length)

/-- Whether no line ends loosely. -/
def hasClosedMarks : Bool :=
  (List.range t.length).all fun d => !t.isLineAt d ||
    !(List.range t.length).all fun e => decide (e = d) || !t.isLineAt e ||
      !decide (t.turnLabels.getD e 0 = t.turnLabels.getD d 0)

/-- Whether the boundary component of a dart has the counts of a sphere. -/
def isSphereAt (d : ℕ) : Bool :=
  let l := (List.range t.length).filter fun e =>
    decide (t.boundaryLabels.getD e 0 = t.boundaryLabels.getD d 0)
  decide (2 * ((l.map fun e => t.turnLabels.getD e 0).dedup.length +
    (l.map fun e => t.regionLabels.getD e 0).dedup.length) = 4 + l.length)

/-- Whether two marked darts are in one part, when they are of one boundary component. -/
def isJoinedAt (d e : ℕ) : Bool :=
  !t.isLineAt d || !t.isLineAt e ||
    !decide (t.boundaryLabels.getD d 0 = t.boundaryLabels.getD e 0) ||
      decide ((t.lineLabels []).getD d 0 = (t.lineLabels []).getD e 0)

/-- The darts of the part of a marked dart. -/
def partList (X : List ℕ) (d : ℕ) : List ℕ :=
  (List.range t.length).filter fun e =>
    t.isLineAt e && decide ((t.lineLabels X).getD e 0 = (t.lineLabels X).getD d 0)

/-- Whether the part of a marked dart is small. -/
def isSmallAt (X : List ℕ) (d : ℕ) : Bool :=
  decide (((t.partList X d).filter fun e => !t.isCutAt X e).length <
      2 * ((t.partList X d).map fun e => t.turnLabels.getD e 0).dedup.length) &&
    (t.partList X d).all fun e => (t.partList X d).all fun f =>
      !t.isBranchAt e || !t.isBranchAt f ||
        decide (t.turnLabels.getD e 0 = t.turnLabels.getD f 0)

/-- Whether a dart runs between the parts at the two ends of another one. -/
def isParallelAt (X : List ℕ) (a x : ℕ) : Bool :=
  (decide ((t.lineLabels X).getD x 0 = (t.lineLabels X).getD a 0) &&
      decide ((t.lineLabels X).getD (t.mateAt x) 0 = (t.lineLabels X).getD (t.mateAt a) 0)) ||
    (decide ((t.lineLabels X).getD x 0 = (t.lineLabels X).getD (t.mateAt a) 0) &&
      decide ((t.lineLabels X).getD (t.mateAt x) 0 = (t.lineLabels X).getD a 0))

/-- Whether three edges do not cut the pattern in two, or leave a small part. -/
def isGoodCut (a b c : ℕ) : Bool :=
  !t.isLineAt a || !t.isLineAt b || !t.isLineAt c ||
    decide ((t.lineLabels [a, b, c]).getD a 0 =
      (t.lineLabels [a, b, c]).getD (t.mateAt a) 0) ||
    !t.isParallelAt [a, b, c] a b || !t.isParallelAt [a, b, c] a c ||
    t.isSmallAt [a, b, c] a || t.isSmallAt [a, b, c] (t.mateAt a)

/-- The final test. -/
def endTest : Bool :=
  t.hasClosedMarks &&
    ((List.range t.length).all fun d => !decide (t.kindAt d = 1) || t.isSphereAt d) &&
    ((List.range t.length).all fun d => (List.range t.length).all fun e => t.isJoinedAt d e) &&
    (List.range t.length).all fun a => (List.range t.length).all fun b =>
      (List.range t.length).all fun c => t.isGoodCut a b c

end DartTable

namespace PatternedComplex

variable (C : PatternedComplex)

/-- A test of all numbers of a table is one of all darts. -/
theorem all_range_table {p : ℕ → Bool} :
    (List.range C.table.length).all p = true ↔ ∀ d : Fin C.size, p d = true := by
  simp [List.all_eq_true, Fin.forall_iff]

/-- The kinds that are glued are those with code zero. -/
theorem kindAt_table_eq_zero (d : Fin C.size) :
    C.table.kindAt d = 0 ↔ C.kind d = .glued := by
  rw [kindAt_table]
  cases C.kind d <;> simp [RegionKind.code]

/-- The lakes are the kinds with code one. -/
theorem kindAt_table_eq_one (d : Fin C.size) : C.table.kindAt d = 1 ↔ C.kind d = .lake := by
  rw [kindAt_table]
  cases C.kind d <;> simp [RegionKind.code]

/-- The other dart of an edge, read off the table. -/
@[simp]
theorem mateAt_table (d : Fin C.size) : C.table.mateAt d = C.boundaryMate d := by
  rw [DartTable.mateAt]
  by_cases hd : C.kind d = .glued
  · rw [decide_eq_true ((kindAt_table_eq_zero C d).2 hd), cond_true, boundaryMate_of_glued hd]
  rw [decide_eq_false fun h => hd ((kindAt_table_eq_zero C d).1 h), cond_false]
  set l := (List.range C.table.length).filter fun e => !decide (C.table.kindAt e = 0) &&
    !decide (e = (d : ℕ)) &&
      decide (C.table.edgeLabels.getD e 0 = C.table.edgeLabels.getD d 0) with hl
  have hmem : ∀ v : ℕ, v ∈ l ↔ v = (C.boundaryMate d : ℕ) := by
    intro v
    simp only [hl, List.mem_filter, List.mem_range, length_table, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, ⟨hk, hne⟩, hlab⟩
      lift v to Fin C.size using hv
      rw [kindAt_table_eq_zero] at hk
      rw [edgeLabels_table_eq_iff] at hlab
      rcases eq_or_eq_boundaryMate hd hk (Setoid.symm' _ hlab) with rfl | rfl
      · exact absurd rfl hne
      · rfl
    · rintro rfl
      refine ⟨Fin.isLt _, ⟨?_, ?_⟩, ?_⟩
      · rw [kindAt_table_eq_zero]
        exact kind_boundaryMate_ne hd
      · exact fun h => boundaryMate_ne hd (Fin.ext h)
      · rw [edgeLabels_table_eq_iff]
        exact Setoid.symm' _ (circleSetoid_boundaryMate d)
  cases h : l with
  | nil => exact absurd ((hmem _).2 rfl) (by rw [h]; exact List.not_mem_nil)
  | cons v l' => simpa using (hmem v).1 (by simp [h])

/-- The next corner round a vertex, read off the table. -/
@[simp]
theorem turnAt_table (d : Fin C.size) : C.table.turnAt d = C.turn d := by
  rw [DartTable.turnAt, mateAt_table, nextAt_table, turn_apply]

/-- The marked darts of lakes, read off the table. -/
theorem isLineAt_table (d : Fin C.size) : C.table.isLineAt d = true ↔ C.IsLineDart d := by
  simp [DartTable.isLineAt, IsLineDart, kindAt_table_eq_one, -kindAt_table]

/-- The labels of turns tell their cycles. -/
theorem turnLabels_table_eq_iff (d e : Fin C.size) :
    C.table.turnLabels.getD d 0 = C.table.turnLabels.getD e 0 ↔ C.turn.SameCycle d e := by
  have h := getD_orbitLabels_eq_iff (Equiv.refl (Fin C.size)) [C.turn] d e
  simp only [List.map_cons, List.map_nil, Equiv.refl_apply] at h
  rw [DartTable.turnLabels, valueList_table C DartTable.turnAt C.turn (by simp), length_table, h,
    reflTransGen_singleton_iff]

/-- The labels of boundary components tell their classes. -/
theorem boundaryLabels_table_eq_iff (d e : Fin C.size) :
    C.table.boundaryLabels.getD d 0 = C.table.boundaryLabels.getD e 0 ↔
      circleSetoid C.next C.boundaryMate d e := by
  rw [DartTable.boundaryLabels, valueList_table C DartTable.nextAt C.next (by simp),
    valueList_table C DartTable.mateAt C.boundaryMate (by simp), length_table,
    getD_orbitLabels_pair_iff]

/-! ### The boundary components -/

variable {C}

/-- Flags are in one component exactly when their darts are joined along rims and across edges. -/
theorem flagSetoid_boundary_iff (φ ψ : C.BoundaryFlag) :
    flagSetoid C.endPerm C.cornerPerm C.matePerm φ ψ ↔
      circleSetoid C.next C.boundaryMate φ.1.1 ψ.1.1 := by
  constructor
  · refine fun h => (flagSetoid_le (r := (circleSetoid C.next C.boundaryMate).comap
      fun φ : C.BoundaryFlag => φ.1.1) (fun φ => Setoid.refl' (circleSetoid _ _) φ.1.1)
      (fun φ => ?_) (fun φ => ?_)) h
    · obtain ⟨⟨d, hd⟩, _ | _⟩ := φ
      · refine Setoid.symm' _ ?_
        have := circleSetoid_left C.next C.boundaryMate (C.next.symm d)
        rwa [Equiv.apply_symm_apply] at this
      · exact circleSetoid_left _ _ d
    · exact circleSetoid_right C.next C.boundaryMate φ.1.1
  · intro h
    classical
    set s := flagSetoid C.endPerm C.cornerPerm C.matePerm
    let g : Fin C.size → Option (Quotient s) := fun u =>
      if hu : C.kind u ≠ .glued then some (Quotient.mk s (⟨u, hu⟩, false)) else none
    have hend : ∀ u : {u // C.kind u ≠ .glued},
        s (u, false) (u, true) := fun u =>
      flagSetoid_apply₀ C.endPerm C.cornerPerm C.matePerm (u, false)
    have key : g φ.1.1 = g ψ.1.1 := by
      refine (circleSetoid_le (r := Setoid.ker g) (fun u => ?_) fun u => ?_) h
      · change g u = g (C.next u)
        by_cases hu : C.kind u ≠ .glued
        · simp only [g, dif_pos hu, dif_pos ((kind_next_ne_iff u).2 hu)]
          refine congrArg some (Quotient.sound (Setoid.trans' s (hend ⟨u, hu⟩) ?_))
          exact flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm (⟨u, hu⟩, true)
        · simp only [g, dif_neg hu, dif_neg fun h' => hu ((kind_next_ne_iff u).1 h')]
      · change g u = g (C.boundaryMate u)
        by_cases hu : C.kind u ≠ .glued
        · simp only [g, dif_pos hu, dif_pos (kind_boundaryMate_ne hu)]
          refine congrArg some (Quotient.sound (Setoid.trans' s
            (flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm (⟨u, hu⟩, false))
            (Setoid.symm' s (hend ⟨_, kind_boundaryMate_ne hu⟩))))
        · rw [boundaryMate_of_glued (not_not.1 hu)]
    simp only [g, dif_pos φ.1.2, dif_pos ψ.1.2] at key
    have hk : s (φ.1, false) (ψ.1, false) := Quotient.exact (Option.some.inj key)
    have hto : ∀ φ : C.BoundaryFlag, s φ (φ.1, false) := by
      rintro ⟨u, _ | _⟩
      exacts [Setoid.refl' _ _, Setoid.symm' s (hend u)]
    exact Setoid.trans' s (hto φ) (Setoid.trans' s hk (Setoid.symm' s (hto ψ)))

/-- The points of the boundary surface are the cycles of the turn. -/
theorem circleSetoid_corner_mate_iff (φ ψ : C.BoundaryFlag) :
    circleSetoid C.cornerPerm C.matePerm φ ψ ↔
      C.turn.SameCycle (C.tailDart φ) (C.tailDart ψ) := by
  constructor
  · refine fun h => (circleSetoid_le (r := (Perm.SameCycle.setoid C.turn).comap C.tailDart)
      (fun φ => ?_) fun φ => ?_) h
    · rw [Setoid.comap_rel, tailDart_cornerPerm]
    · obtain ⟨d, _ | _⟩ := φ
      · exact ⟨1, by simp [tailDart, turn_apply, -next_apply]⟩
      · exact Perm.SameCycle.symm
          ⟨1, by simp [tailDart, turn_apply, boundaryMate_boundaryMate, -next_apply]⟩
  · intro h
    classical
    set s := circleSetoid C.cornerPerm C.matePerm
    let g : Fin C.size → Option (Quotient s) := fun u =>
      if hu : C.kind u ≠ .glued then some (Quotient.mk s (⟨u, hu⟩, false)) else none
    have hturn : ∀ u, g (C.turn u) = g u := fun u => by
      by_cases hu : C.kind u ≠ .glued
      · have hm := (kind_next_ne_iff _).2 (kind_boundaryMate_ne hu)
        simp only [g, turn_apply, dif_pos hu, dif_pos hm]
        exact congrArg some (Quotient.sound (Setoid.symm' s (Setoid.trans' s
          (circleSetoid_right C.cornerPerm C.matePerm (⟨u, hu⟩, false))
          (circleSetoid_left C.cornerPerm C.matePerm
            (⟨C.boundaryMate u, kind_boundaryMate_ne hu⟩, true)))))
      · have hm : ¬ C.kind (C.next (C.boundaryMate u)) ≠ .glued := by
          rw [boundaryMate_of_glued (not_not.1 hu)]
          exact fun h' => hu ((kind_next_ne_iff u).1 h')
        simp only [g, turn_apply, dif_neg hu, dif_neg hm]
    have hto : ∀ φ : C.BoundaryFlag,
        g (C.tailDart φ) = some (Quotient.mk s φ) := by
      rintro ⟨u, _ | _⟩
      · exact dif_pos u.2
      · exact (dif_pos ((kind_next_ne_iff u.1).2 u.2)).trans (congrArg some (Quotient.sound
          (Setoid.symm' s (circleSetoid_left C.cornerPerm C.matePerm (u, true)))))
    have := eq_of_sameCycle hturn h
    rw [hto, hto] at this
    exact Quotient.exact (Option.some.inj this.symm)

/-- The polygons of the boundary surface are the regions. -/
theorem circleSetoid_end_corner_iff (φ ψ : C.BoundaryFlag) :
    circleSetoid C.endPerm C.cornerPerm φ ψ ↔ C.SameRegion φ.1.1 ψ.1.1 := by
  constructor
  · refine fun h => (circleSetoid_le (r := (Perm.SameCycle.setoid C.next).comap
      fun φ : C.BoundaryFlag => φ.1.1) (fun φ => ?_) fun φ => ?_) h
    · exact Perm.SameCycle.refl C.next φ.1.1
    obtain ⟨⟨d, hd⟩, _ | _⟩ := φ
    · exact Perm.SameCycle.symm ⟨1, by simp [cornerPerm_tail, -next_apply]⟩
    · exact ⟨1, by simp [cornerPerm_head, -next_apply]⟩
  · intro h
    classical
    set s := circleSetoid C.endPerm C.cornerPerm
    let g : Fin C.size → Option (Quotient s) := fun u =>
      if hu : C.kind u ≠ .glued then some (Quotient.mk s (⟨u, hu⟩, false)) else none
    have hnext : ∀ u, g (C.next u) = g u := fun u => by
      by_cases hu : C.kind u ≠ .glued
      · simp only [g, dif_pos hu, dif_pos ((kind_next_ne_iff u).2 hu)]
        exact congrArg some (Quotient.sound (Setoid.symm' s (Setoid.trans' s
          (circleSetoid_left C.endPerm C.cornerPerm (⟨u, hu⟩, false))
          (circleSetoid_right C.endPerm C.cornerPerm (⟨u, hu⟩, true)))))
      · simp only [g, dif_neg hu, dif_neg fun h' => hu ((kind_next_ne_iff u).1 h')]
    have hto : ∀ φ : C.BoundaryFlag, g φ.1.1 = some (Quotient.mk s φ) := by
      rintro ⟨u, _ | _⟩
      · exact dif_pos u.2
      · exact (dif_pos u.2).trans (congrArg some (Quotient.sound
          (circleSetoid_left C.endPerm C.cornerPerm (u, false))))
    have := eq_of_sameCycle hnext h
    rw [hto, hto] at this
    exact Quotient.exact (Option.some.inj this.symm)

/-- The test of the counts of a sphere is that of its Euler characteristic. -/
theorem isSphereAt_table (φ : C.BoundaryFlag) :
    C.table.isSphereAt φ.1.1 = true ↔ C.IsSphereAt φ := by
  set l := (List.range C.table.length).filter fun e =>
    decide (C.table.boundaryLabels.getD e 0 = C.table.boundaryLabels.getD φ.1.1 0)
  have hmem : ∀ v : ℕ, v ∈ l ↔ ∃ ψ : FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ,
      ψ.1.2 = false ∧ (ψ.1.1.1 : ℕ) = v := by
    intro v
    simp only [l, List.mem_filter, List.mem_range, length_table, decide_eq_true_eq]
    constructor
    · rintro ⟨hv, hlab⟩
      lift v to Fin C.size using hv
      rw [boundaryLabels_table_eq_iff] at hlab
      have hk : C.kind v ≠ .glued := fun hk => by
        have hle : circleSetoid C.next C.boundaryMate ≤
            Setoid.ker fun u => (C.kind u = .glued : Prop) := by
          refine circleSetoid_le (fun u => propext ?_) fun u => propext ?_
          · exact not_iff_not.1 (kind_next_ne_iff u).symm
          · exact ⟨fun h => by rw [boundaryMate_of_glued h]; exact h, fun h =>
              by_contra fun h' => kind_boundaryMate_ne h' h⟩
        exact φ.1.2 ((hle hlab).mp hk)
      exact ⟨⟨(⟨v, hk⟩, false), (flagSetoid_boundary_iff φ _).2 (Setoid.symm' _ hlab)⟩, rfl, rfl⟩
    · rintro ⟨ψ, -, rfl⟩
      refine ⟨Fin.isLt _, ?_⟩
      rw [boundaryLabels_table_eq_iff]
      exact Setoid.symm' _ ((flagSetoid_boundary_iff φ _).1 ψ.2)
  have hsame : ∀ (ψ : FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ) (b : Bool),
      ((ψ.1.1, b) : C.BoundaryFlag) ∈ FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ :=
    fun ψ b => (flagSetoid_boundary_iff φ _).2 ((flagSetoid_boundary_iff φ ψ.1).1 ψ.2)
  have hflat : ∀ (ψ : FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ),
      ∃ ψ' : FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ,
        ψ'.1.2 = false ∧ C.tailDart ψ'.1 = C.tailDart ψ.1 := by
    rintro ⟨⟨u, _ | _⟩, hu⟩
    · exact ⟨⟨(u, false), hu⟩, rfl, rfl⟩
    · refine ⟨⟨C.cornerPerm (u, true), ?_⟩, rfl, ?_⟩
      · exact Setoid.trans' _ hu (flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm (u, true))
      · exact tailDart_cornerPerm _
  have hT : numCircles (FlagMove.componentPerm₁ C.endPerm C.cornerPerm C.matePerm φ)
      (FlagMove.componentPerm₂ C.endPerm C.cornerPerm C.matePerm φ) =
      (l.map fun e => C.table.turnLabels.getD e 0).dedup.length := by
    refine card_quotient_eq_length_dedup
      (g := fun ψ => C.table.turnLabels.getD (C.tailDart ψ.1) 0) (fun x y => ?_) fun v => ?_
    · rw [turnLabels_table_eq_iff, ← circleSetoid_corner_mate_iff]
      unfold FlagMove.componentPerm₁ FlagMove.componentPerm₂
      rw [FlagMove.circleSetoid_subtypePerm]
      rfl
    · simp only [List.mem_map, hmem]
      constructor
      · rintro ⟨e, ⟨ψ, hb, rfl⟩, rfl⟩
        exact ⟨ψ, by simp [tailDart, hb]⟩
      · rintro ⟨ψ, rfl⟩
        obtain ⟨ψ', hb, ht⟩ := hflat ψ
        exact ⟨_, ⟨ψ', hb, rfl⟩, by rw [← ht]; simp [tailDart, hb]⟩
  have hR : numCircles (FlagMove.componentPerm₀ C.endPerm C.cornerPerm C.matePerm φ)
      (FlagMove.componentPerm₁ C.endPerm C.cornerPerm C.matePerm φ) =
      (l.map fun e => C.table.regionLabels.getD e 0).dedup.length := by
    refine card_quotient_eq_length_dedup
      (g := fun ψ => C.table.regionLabels.getD ψ.1.1.1 0) (fun x y => ?_) fun v => ?_
    · rw [regionLabels_table_eq_iff, ← circleSetoid_end_corner_iff]
      unfold FlagMove.componentPerm₀ FlagMove.componentPerm₁
      rw [FlagMove.circleSetoid_subtypePerm]
      rfl
    · simp only [List.mem_map, hmem]
      constructor
      · rintro ⟨e, ⟨ψ, -, rfl⟩, rfl⟩
        exact ⟨ψ, rfl⟩
      · rintro ⟨ψ, rfl⟩
        exact ⟨_, ⟨⟨(ψ.1.1, false), hsame ψ false⟩, rfl, rfl⟩, rfl⟩
  have hD : Nat.card (FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ) = 2 * l.length := by
    rw [← card_eq_length_of_injective (A := {ψ : FlagMove.Component C.endPerm C.cornerPerm
      C.matePerm φ // ψ.1.2 = false}) (g := fun ψ => (ψ.1.1.1.1 : ℕ)) ?_ ?_ ?_]
    · rw [← Nat.card_eq_of_bijective (α := {ψ : FlagMove.Component C.endPerm C.cornerPerm
        C.matePerm φ // ψ.1.2 = false} × Bool)
        (fun p => (⟨(p.1.1.1.1, p.2), hsame p.1.1 p.2⟩ :
          FlagMove.Component C.endPerm C.cornerPerm C.matePerm φ)) ⟨?_, ?_⟩,
        Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm]
      · rintro ⟨⟨⟨⟨u, a⟩, hu⟩, ha⟩, b⟩ ⟨⟨⟨⟨u', a'⟩, hu'⟩, ha'⟩, b'⟩ e
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at e ha ha'
        obtain ⟨rfl, rfl⟩ := e
        subst ha ha'
        rfl
      · intro ψ
        exact ⟨(⟨⟨(ψ.1.1, false), hsame ψ false⟩, rfl⟩, ψ.1.2), rfl⟩
    · rintro ⟨⟨⟨u, a⟩, hu⟩, ha⟩ ⟨⟨⟨u', a'⟩, hu'⟩, ha'⟩ e
      obtain rfl : u = u' := Subtype.ext (Fin.ext e)
      obtain rfl : a = a' := ha.trans ha'.symm
      rfl
    · exact List.nodup_range.filter _
    · intro v
      rw [hmem]
      exact ⟨fun ⟨ψ, hb, h⟩ => ⟨⟨ψ, hb⟩, h⟩, fun ⟨ψ, h⟩ => ⟨ψ.1, ψ.2, h⟩⟩
  have h4 := (FlagMove.isFlagSurface_component C.isFlagSurface_boundary φ).card_eq_four_mul
  change decide (2 * ((l.map fun e => C.table.turnLabels.getD e 0).dedup.length +
    (l.map fun e => C.table.regionLabels.getD e 0).dedup.length) = 4 + l.length) = true ↔ _
  simp only [decide_eq_true_eq, IsSphereAt, FlagSurface.eulerChar, hT, hR]
  rw [hD] at h4
  omega

/-! ### The parts of the pattern -/

end PatternedComplex

end NormalSurfaces.Knottedness
