/-
Patterned cell complexes written as tables of their darts.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Canon.Lemmas.Complexity.PolyTime.Orbits

/-!
# The table of a patterned cell complex

A patterned cell complex is handed to a machine as the list of the rows of its darts: the numbers
of the next dart at the tail, of the flipped dart, a code of the kind, the number of the glued dart
and the mark. The tables that arise and those with capped corners are recognised by functions
computed in polynomial time.

## Main definitions

* `Knottedness.DartTable`, `PatternedComplex.table`: the tables and the table of a complex.
* `DartTable.isComplex`, `DartTable.isVertexCapped`: the tests.

## Main results

* `PatternedComplex.table_injective`, `DartTable.isComplex_iff`.
* `PatternedComplex.isVertexCapped_table`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles Complexity

/-- The code of a kind of region. -/
def RegionKind.code : RegionKind → Fin 3
  | .glued => 0
  | .lake => 1
  | .cap => 2

/-- The kind of region with a given code. -/
def RegionKind.ofCode (i : Fin 3) : RegionKind :=
  ![.glued, .lake, .cap] i

/-- A kind is read back from its code. -/
@[simp]
theorem RegionKind.ofCode_code (k : RegionKind) : RegionKind.ofCode k.code = k := by
  cases k <;> rfl

/-- The kind with a code has that code. -/
@[simp]
theorem RegionKind.code_ofCode (i : Fin 3) : (RegionKind.ofCode i).code = i := by
  fin_cases i <;> rfl

/-- Kinds with one code are equal. -/
theorem RegionKind.code_injective : Function.Injective RegionKind.code :=
  Function.LeftInverse.injective RegionKind.ofCode_code

/-- A row for each dart: next dart at the tail, flipped dart, kind, glued dart and mark. -/
abbrev DartTable : Type := List (ℕ × ℕ × Fin 3 × ℕ × Bool)

namespace DartTable

variable (t : DartTable)

/-- The row of a dart, or zeros off the table. -/
def row (d : ℕ) : ℕ × ℕ × Fin 3 × ℕ × Bool := t.getD d (0, 0, 0, 0, false)

/-- The next dart at the tail of a dart. -/
def rotAt (d : ℕ) : ℕ := (t.row d).1

/-- The flipped dart. -/
def flipAt (d : ℕ) : ℕ := (t.row d).2.1

/-- The code of the kind of a dart. -/
def kindAt (d : ℕ) : Fin 3 := (t.row d).2.2.1

/-- The glued dart. -/
def glueAt (d : ℕ) : ℕ := (t.row d).2.2.2.1

/-- The mark of a dart. -/
def markAt (d : ℕ) : Bool := (t.row d).2.2.2.2

/-- The next dart along the rim of a region. -/
def nextAt (d : ℕ) : ℕ := t.rotAt (t.flipAt d)

/-- The values of a map of darts, as a list. -/
def valueList (f : DartTable → ℕ → ℕ) : List ℕ := (List.range t.length).map (f t)

/-- The least dart of the region of each dart. -/
def regionLabels : List ℕ := orbitLabels [t.valueList nextAt] t.length

/-- The least dart of the edge of the complex of each dart. -/
def edgeLabels : List ℕ := orbitLabels [t.valueList flipAt, t.valueList glueAt] t.length

/-- Whether the three maps of a dart stay in the table. -/
def isClosedAt (d : ℕ) : Bool :=
  decide (t.rotAt d < t.length) && decide (t.flipAt d < t.length) && decide (t.glueAt d < t.length)

/-- Whether the laws of a complex that are read at one dart hold there. -/
def lawsAt (d : ℕ) : Bool :=
  decide (t.rotAt (t.rotAt (t.rotAt d)) = d) && !decide (t.rotAt d = d) &&
    decide (t.flipAt (t.flipAt d) = d) && !decide (t.flipAt d = d) &&
    decide (t.kindAt (t.nextAt d) = t.kindAt d) &&
    decide (t.glueAt (t.glueAt d) = d) &&
    (decide (t.kindAt d = 0) == !decide (t.glueAt d = d)) &&
    decide (t.kindAt (t.glueAt d) = t.kindAt d) &&
    (!decide (t.kindAt d = 0) || decide (t.nextAt (t.glueAt (t.nextAt d)) = t.glueAt d)) &&
    (!decide (t.kindAt d = 0) ||
      !decide (t.regionLabels.getD d 0 = t.regionLabels.getD (t.glueAt d) 0)) &&
    decide (t.markAt (t.flipAt d) = t.markAt d) &&
    decide (t.markAt (t.glueAt d) = t.markAt d) &&
    (!t.markAt d || !decide (t.kindAt d = 2))

/-- Whether the rows are those of a patterned cell complex. -/
def isComplex : Bool :=
  (List.range t.length).all t.isClosedAt && (List.range t.length).all t.lawsAt

/-- Whether every corner is on a lake or a cap. -/
def isVertexCapped : Bool :=
  (List.range t.length).all fun d =>
    !decide (t.kindAt d = 0) || !decide (t.kindAt (t.rotAt d) = 0) ||
      !decide (t.kindAt (t.rotAt (t.rotAt d)) = 0)

end DartTable

namespace PatternedComplex

variable (C : PatternedComplex)

/-- The table of a complex. -/
def table : DartTable :=
  List.ofFn fun d =>
    ((C.rot d : ℕ), (C.flip d : ℕ), (C.kind d).code, (C.glue d : ℕ), C.mark d)

/-- The table has a row for each dart. -/
@[simp]
theorem length_table : C.table.length = C.size :=
  List.length_ofFn

/-- The row of a dart in the table of a complex. -/
theorem row_table (d : Fin C.size) : C.table.row d =
    ((C.rot d : ℕ), (C.flip d : ℕ), (C.kind d).code, (C.glue d : ℕ), C.mark d) := by
  rw [DartTable.row, List.getD_eq_getElem _ _ (by simp [d.isLt])]
  simp [table]

/-- The table gives the next dart at a tail. -/
@[simp]
theorem rotAt_table (d : Fin C.size) : C.table.rotAt d = C.rot d := by
  rw [DartTable.rotAt, row_table]

/-- The table gives the flipped dart. -/
@[simp]
theorem flipAt_table (d : Fin C.size) : C.table.flipAt d = C.flip d := by
  rw [DartTable.flipAt, row_table]

/-- The table gives the code of the kind. -/
@[simp]
theorem kindAt_table (d : Fin C.size) : C.table.kindAt d = (C.kind d).code := by
  rw [DartTable.kindAt, row_table]

/-- The table gives the glued dart. -/
@[simp]
theorem glueAt_table (d : Fin C.size) : C.table.glueAt d = C.glue d := by
  rw [DartTable.glueAt, row_table]

/-- The table gives the mark. -/
@[simp]
theorem markAt_table (d : Fin C.size) : C.table.markAt d = C.mark d := by
  rw [DartTable.markAt, row_table]

/-- The table gives the next dart along a rim. -/
@[simp]
theorem nextAt_table (d : Fin C.size) : C.table.nextAt d = C.next d := by
  simp [DartTable.nextAt]

/-- The list of values of a map of darts is the table of the permutation that it reads. -/
theorem valueList_table (f : DartTable → ℕ → ℕ) (σ : Perm (Fin C.size))
    (h : ∀ d : Fin C.size, f C.table d = σ d) :
    C.table.valueList f = permTable (Equiv.refl _) σ :=
  eq_permTable_of_getD (Equiv.refl _) σ (by simp [DartTable.valueList]) fun d => by
    rw [List.getD_eq_getElem _ _ (by simp [DartTable.valueList, d.isLt])]
    simp [DartTable.valueList, h]

/-- The labels of regions tell when two darts are of one region. -/
theorem regionLabels_table_eq_iff (d e : Fin C.size) :
    C.table.regionLabels.getD d 0 = C.table.regionLabels.getD e 0 ↔ C.SameRegion d e := by
  have h := getD_orbitLabels_eq_iff (Equiv.refl (Fin C.size)) [C.next] d e
  simp only [List.map_cons, List.map_nil, Equiv.refl_apply] at h
  rw [DartTable.regionLabels, valueList_table C DartTable.nextAt C.next (by simp), length_table, h,
    reflTransGen_singleton_iff, SameRegion]

/-- Steps along two permutations generate their circles. -/
theorem circleSetoid_iff_reflTransGen {n : ℕ} (σ τ : Perm (Fin n)) (a b : Fin n) :
    circleSetoid σ τ a b ↔
      Relation.ReflTransGen (fun x y => ∃ ρ ∈ [σ, τ], ρ x = y) a b := by
  rw [← eqvGen_perm_iff]
  have h : (fun x y => y = σ x ∨ y = τ x) = fun x y => ∃ ρ ∈ [σ, τ], ρ x = y := by
    ext x y
    simp [eq_comm]
  rw [← h]
  rfl

/-- The labels of two permutations tell their circles apart. -/
theorem getD_orbitLabels_pair_iff {n : ℕ} (σ τ : Perm (Fin n)) (d e : Fin n) :
    (orbitLabels [permTable (Equiv.refl _) σ, permTable (Equiv.refl _) τ] n).getD d 0 =
      (orbitLabels [permTable (Equiv.refl _) σ, permTable (Equiv.refl _) τ] n).getD e 0 ↔
      circleSetoid σ τ d e := by
  have h := getD_orbitLabels_eq_iff (Equiv.refl (Fin n)) [σ, τ] d e
  simp only [List.map_cons, List.map_nil, Equiv.refl_apply] at h
  rw [h, circleSetoid_iff_reflTransGen]

/-- The labels of edges tell when two darts are of one edge. -/
theorem edgeLabels_table_eq_iff (d e : Fin C.size) :
    C.table.edgeLabels.getD d 0 = C.table.edgeLabels.getD e 0 ↔
      circleSetoid C.flip C.glue d e := by
  rw [DartTable.edgeLabels, valueList_table C DartTable.flipAt C.flip (by simp),
    valueList_table C DartTable.glueAt C.glue (by simp), length_table, getD_orbitLabels_pair_iff]

/-- The test of capped corners on the table of a complex. -/
theorem isVertexCapped_table : C.table.isVertexCapped = true ↔ C.IsVertexCapped := by
  have hk : ∀ k : RegionKind, k.code = 0 ↔ k = .glued := fun k => by cases k <;> decide
  simp only [DartTable.isVertexCapped, List.all_eq_true, List.mem_range, length_table,
    IsVertexCapped]
  refine ⟨fun h d => ?_, fun h i hi => ?_⟩
  · simpa [hk, or_assoc] using h d d.isLt
  · obtain ⟨d, rfl⟩ : ∃ d : Fin C.size, (d : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    simpa [hk, or_assoc] using h d

/-- The table of a complex passes the test. -/
theorem isComplex_table : C.table.isComplex = true := by
  have hk : ∀ k : RegionKind, k.code = 0 ↔ k = .glued := fun k => by cases k <;> decide
  simp only [DartTable.isComplex, Bool.and_eq_true, List.all_eq_true, List.mem_range, length_table]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;>
    obtain ⟨d, rfl⟩ : ∃ d : Fin C.size, (d : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
  · simp [DartTable.isClosedAt]
  · have hmark : C.mark d = true → ¬(C.kind d).code = 2 := fun h e =>
      C.kind_ne_cap_of_mark d h (RegionKind.code_injective e)
    have hglue := C.glue_ne_iff d
    have hnext : C.kind d = .glued → C.next (C.glue (C.next d)) = C.glue d := C.next_glue_next d
    have hcirc : C.kind d = .glued → ¬C.SameRegion d (C.glue d) := C.glue_not_sameCycle d
    simp only [DartTable.lawsAt, rotAt_table, flipAt_table, glueAt_table, nextAt_table,
      kindAt_table, markAt_table, regionLabels_table_eq_iff, Fin.val_inj, C.rot_rot_rot,
      C.flip_flip, C.glue_glue, C.rot_ne, C.flip_ne, C.kind_glue, C.mark_flip, C.mark_glue,
      next_apply,
      C.kind_next, decide_true, decide_false, Bool.true_and, Bool.not_false, Bool.and_true]
    simp only [next_apply] at hnext
    by_cases hg : C.kind d = .glued
    · have hne := hglue.2 hg
      have hlab := mt (C.regionLabels_table_eq_iff d (C.glue d)).1 (hcirc hg)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD] at hlab
      cases hm : C.mark d <;> simp_all
    · have he := C.glue_eq_self hg
      cases hm : C.mark d <;> simp_all

/-- Complexes with one table are equal. -/
theorem table_injective : Function.Injective table := by
  intro C D h
  have hn : C.size = D.size := by simpa using congrArg List.length h
  obtain ⟨n, r, f, k, g, m, _, _, _, _, _, _, _, _, _, _, _, _⟩ := C
  obtain ⟨n', r', f', k', g', m', _, _, _, _, _, _, _, _, _, _, _, _⟩ := D
  obtain rfl : n = n' := hn
  simp only [table, List.ofFn_inj, funext_iff, Prod.mk.injEq, Fin.val_inj] at h
  obtain rfl : r = r' := Equiv.ext fun d => (h d).1
  obtain rfl : f = f' := Equiv.ext fun d => (h d).2.1
  obtain rfl : k = k' := funext fun d => RegionKind.code_injective (h d).2.2.1
  obtain rfl : g = g' := Equiv.ext fun d => (h d).2.2.2.1
  obtain rfl : m = m' := funext fun d => (h d).2.2.2.2
  rfl

end PatternedComplex

namespace DartTable

variable {t : DartTable}

/-- The tables that pass the test are those of complexes. -/
theorem isComplex_iff : t.isComplex = true ↔ ∃ C : PatternedComplex, C.table = t := by
  refine ⟨fun h => ?_, fun ⟨C, hC⟩ => hC ▸ C.isComplex_table⟩
  simp only [isComplex, isClosedAt, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨hin, hlaw⟩ := h
  simp only [lawsAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, beq_iff_eq, and_assoc] at hlaw
  let m := t.length
  let r : Fin m → Fin m := fun d => ⟨t.rotAt d, (hin d d.isLt).1.1⟩
  let f : Fin m → Fin m := fun d => ⟨t.flipAt d, (hin d d.isLt).1.2⟩
  let g : Fin m → Fin m := fun d => ⟨t.glueAt d, (hin d d.isLt).2⟩
  have law := fun d : Fin m => hlaw d d.isLt
  have hr : ∀ d, r (r (r d)) = d := fun d => Fin.ext (law d).1
  have hf : ∀ d, f (f d) = d := fun d => Fin.ext (law d).2.2.1
  have hg : ∀ d, g (g d) = d := fun d => Fin.ext (law d).2.2.2.2.2.1
  let rot : Perm (Fin m) := ⟨r, fun d => r (r d), fun d => hr d, fun d => hr d⟩
  let flip : Perm (Fin m) := Function.Involutive.toPerm f hf
  let glue : Perm (Fin m) := Function.Involutive.toPerm g hg
  have hkind : ∀ d : Fin m, RegionKind.ofCode (t.kindAt d) = .glued ↔ t.kindAt d = 0 := fun d => by
    generalize t.kindAt d = i
    fin_cases i <;> decide
  have hregion : ∀ d e : Fin m, (rot * flip).SameCycle d e →
      t.regionLabels.getD d 0 = t.regionLabels.getD e 0 := fun d e hde => by
    have hv : t.valueList nextAt = permTable (Equiv.refl _) (rot * flip) :=
      eq_permTable_of_getD _ _ (by simp [valueList, m]) fun a => by
        rw [List.getD_eq_getElem _ _ ((List.length_map ..).trans List.length_range ▸ a.isLt)]
        simp [valueList, nextAt, rot, flip, r]
        rfl
    rw [regionLabels, hv]
    have := (getD_orbitLabels_eq_iff (Equiv.refl _) [rot * flip] d e).2
      ((reflTransGen_singleton_iff _ d e).2 hde)
    simpa [m] using this
  refine ⟨{
    size := m
    rot := rot
    flip := flip
    kind := fun d => RegionKind.ofCode (t.kindAt d)
    glue := glue
    mark := fun d => t.markAt d
    rot_rot_rot := hr
    rot_ne := fun d e => ?_
    flip_flip := hf
    flip_ne := fun d e => ?_
    kind_next := fun d => ?_
    glue_glue := hg
    glue_ne_iff := fun d => ?_
    kind_glue := fun d => ?_
    next_glue_next := fun d hd => ?_
    glue_not_sameCycle := fun d hd hc => ?_
    mark_flip := fun d => ?_
    mark_glue := fun d => ?_
    kind_ne_cap_of_mark := fun d hd => ?_ }, ?_⟩
  · exact (law d).2.1 (congrArg Fin.val e)
  · exact (law d).2.2.2.1 (congrArg Fin.val e)
  · exact congrArg RegionKind.ofCode (law d).2.2.2.2.1
  · have l₇ := (law d).2.2.2.2.2.2.1
    rw [hkind, ne_eq, Fin.ext_iff]
    change ¬t.glueAt d = d ↔ _
    by_cases hk : t.kindAt d = 0 <;> by_cases he : t.glueAt d = d <;> simp_all
  · exact congrArg RegionKind.ofCode (law d).2.2.2.2.2.2.2.1
  · have l₉ := (law d).2.2.2.2.2.2.2.2.1
    exact Fin.ext (l₉.resolve_left (not_not.2 ((hkind d).1 hd)))
  · have l₁₀ := (law d).2.2.2.2.2.2.2.2.2.1
    exact (l₁₀.resolve_left (not_not.2 ((hkind d).1 hd))) (hregion _ _ hc)
  · exact (law d).2.2.2.2.2.2.2.2.2.2.1
  · exact (law d).2.2.2.2.2.2.2.2.2.2.2.1
  · intro hcap
    rcases (law d).2.2.2.2.2.2.2.2.2.2.2.2 with l | l
    · exact absurd hd (by simp [l])
    · exact l ((RegionKind.code_ofCode _).symm.trans (congrArg RegionKind.code hcap))
  · refine List.ext_getElem (by simp [PatternedComplex.table, m]) fun i h₁ h₂ => ?_
    simp [PatternedComplex.table, rot, flip, glue, r, f, g, rotAt, flipAt, glueAt, kindAt, markAt,
      row, List.getElem?_eq_getElem h₂]

end DartTable

namespace DartTable

open Complexity.PCode

variable {γ : Type} [PCode γ]

/-- The row of a dart is found in polynomial time. -/
theorem polyTime_row {t : γ → DartTable} {d : γ → ℕ} (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).row (d c) :=
  PolyTime.listGetD_nat ht hd (polyTime_const _)

/-- The next dart at a tail is found in polynomial time. -/
theorem polyTime_rotAt {t : γ → DartTable} {d : γ → ℕ} (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).rotAt (d c) :=
  (polyTime_row ht hd).fst

/-- The flipped dart is found in polynomial time. -/
theorem polyTime_flipAt {t : γ → DartTable} {d : γ → ℕ} (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).flipAt (d c) :=
  (polyTime_row ht hd).snd.fst

/-- The kind of a dart is found in polynomial time. -/
theorem polyTime_kindAt {t : γ → DartTable} {d : γ → ℕ} (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).kindAt (d c) :=
  (polyTime_row ht hd).snd.snd.fst

/-- The glued dart is found in polynomial time. -/
theorem polyTime_glueAt {t : γ → DartTable} {d : γ → ℕ} (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).glueAt (d c) :=
  (polyTime_row ht hd).snd.snd.snd.fst

/-- The mark of a dart is found in polynomial time. -/
theorem polyTime_markAt {t : γ → DartTable} {d : γ → ℕ} (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).markAt (d c) :=
  (polyTime_row ht hd).snd.snd.snd.snd

/-- The next dart along a rim is found in polynomial time. -/
theorem polyTime_nextAt {t : γ → DartTable} {d : γ → ℕ} (ht : PolyTime t) (hd : PolyTime d) :
    PolyTime fun c => (t c).nextAt (d c) :=
  polyTime_rotAt ht (polyTime_flipAt ht hd)

/-- A map of darts computed in polynomial time has its list of values computed so. -/
theorem polyTime_valueList {t : γ → DartTable} {f : DartTable → ℕ → ℕ} (ht : PolyTime t)
    (hf : PolyTime fun p : DartTable × ℕ => f p.1 p.2) :
    PolyTime fun c => (t c).valueList f :=
  PolyTime.map (g := fun c d => f (t c) d)
    (hf.comp ((ht.comp PolyTime.fst').prodMk PolyTime.snd')) (PolyTime.listRange ht.length)

/-- The labels of regions are computed in polynomial time. -/
theorem polyTime_regionLabels {t : γ → DartTable} (ht : PolyTime t) :
    PolyTime fun c => (t c).regionLabels :=
  PolyTime.orbitLabels ((polyTime_valueList ht
    (polyTime_nextAt PolyTime.fst' PolyTime.snd')).cons (polyTime_const [])) ht.length

/-- The labels of edges are computed in polynomial time. -/
theorem polyTime_edgeLabels {t : γ → DartTable} (ht : PolyTime t) :
    PolyTime fun c => (t c).edgeLabels :=
  PolyTime.orbitLabels ((polyTime_valueList ht
    (polyTime_flipAt PolyTime.fst' PolyTime.snd')).cons ((polyTime_valueList ht
    (polyTime_glueAt PolyTime.fst' PolyTime.snd')).cons (polyTime_const []))) ht.length

/-- A property of the kind of a dart is tested in polynomial time. -/
theorem polyTime_decide_kindAt {t : γ → DartTable} {d : γ → ℕ} (i : Fin 3) (ht : PolyTime t)
    (hd : PolyTime d) : PolyTime fun c => decide ((t c).kindAt (d c) = i) :=
  (PolyTime.of_fin fun k => decide (k = i)).comp (polyTime_kindAt ht hd)

/-- The test of the tables of complexes runs in polynomial time. -/
theorem polyTime_isComplex : PolyTime isComplex := by
  have hr := fun {f : DartTable × ℕ → ℕ} (hf : PolyTime f) => polyTime_rotAt PolyTime.fst' hf
  have hfl := fun {f : DartTable × ℕ → ℕ} (hf : PolyTime f) => polyTime_flipAt PolyTime.fst' hf
  have hg := fun {f : DartTable × ℕ → ℕ} (hf : PolyTime f) => polyTime_glueAt PolyTime.fst' hf
  have hn := fun {f : DartTable × ℕ → ℕ} (hf : PolyTime f) => polyTime_nextAt PolyTime.fst' hf
  have hk := fun {f : DartTable × ℕ → ℕ} (hf : PolyTime f) => polyTime_kindAt PolyTime.fst' hf
  have hm := fun {f : DartTable × ℕ → ℕ} (hf : PolyTime f) => polyTime_markAt PolyTime.fst' hf
  have hd : PolyTime fun p : DartTable × ℕ => p.2 := PolyTime.snd'
  have hlen : PolyTime fun p : DartTable × ℕ => p.1.length := PolyTime.fst'.natLength
  have hclosed : PolyTime fun p : DartTable × ℕ => p.1.isClosedAt p.2 :=
    ((PolyTime.natLT (hr hd) hlen).band (PolyTime.natLT (hfl hd) hlen)).band
      (PolyTime.natLT (hg hd) hlen)
  have hglued := polyTime_decide_kindAt 0 PolyTime.fst' hd
  have hcap := polyTime_decide_kindAt 2 PolyTime.fst' hd
  have hkeq := fun {f g : DartTable × ℕ → Fin 3} (hf : PolyTime f) (hg : PolyTime g) =>
    (PolyTime.of_finite fun x : Fin 3 × Fin 3 => decide (x.1 = x.2)).comp (hf.prodMk hg)
  have hor := fun {f g : DartTable × ℕ → Bool} (hf : PolyTime f) (hg : PolyTime g) =>
    (PolyTime.of_finite fun x : Bool × Bool => x.1 || x.2).comp (hf.prodMk hg)
  have hbeq := fun {f g : DartTable × ℕ → Bool} (hf : PolyTime f) (hg : PolyTime g) =>
    (PolyTime.of_finite fun x : Bool × Bool => x.1 == x.2).comp (hf.prodMk hg)
  have hmeq := fun {f g : DartTable × ℕ → Bool} (hf : PolyTime f) (hg : PolyTime g) =>
    (PolyTime.of_finite fun x : Bool × Bool => decide (x.1 = x.2)).comp (hf.prodMk hg)
  have hlab := fun {f : DartTable × ℕ → ℕ} (hf : PolyTime f) =>
    PolyTime.listGetD_nat (polyTime_regionLabels (γ := DartTable × ℕ) PolyTime.fst') hf
      (polyTime_const 0)
  have hlaws : PolyTime fun p : DartTable × ℕ => p.1.lawsAt p.2 :=
    (((((((((((((PolyTime.natEq (hr (hr (hr hd))) hd).band
      (PolyTime.natEq (hr hd) hd).bnot).band (PolyTime.natEq (hfl (hfl hd)) hd)).band
      (PolyTime.natEq (hfl hd) hd).bnot).band (hkeq (hk (hn hd)) (hk hd))).band
      (PolyTime.natEq (hg (hg hd)) hd)).band (hbeq hglued (PolyTime.natEq (hg hd) hd).bnot)).band
      (hkeq (hk (hg hd)) (hk hd))).band
      (hor hglued.bnot (PolyTime.natEq (hn (hg (hn hd))) (hg hd)))).band
      (hor hglued.bnot (PolyTime.natEq (hlab hd) (hlab (hg hd))).bnot)).band
      (hmeq (hm (hfl hd)) (hm hd))).band (hmeq (hm (hg hd)) (hm hd))).band
      (hor (hm hd).bnot hcap.bnot))
  exact PolyTime.band
    (PolyTime.all (p := fun t d => isClosedAt t d) hclosed (PolyTime.listRange polyTime_id.length))
    (PolyTime.all (p := fun t d => lawsAt t d) hlaws (PolyTime.listRange polyTime_id.length))

/-- The test of capped corners runs in polynomial time. -/
theorem polyTime_isVertexCapped : PolyTime isVertexCapped := by
  have hd : PolyTime fun p : DartTable × ℕ => p.2 := PolyTime.snd'
  have hr := polyTime_rotAt PolyTime.fst' hd
  have hor := fun {f g : DartTable × ℕ → Bool} (hf : PolyTime f) (hg : PolyTime g) =>
    (PolyTime.of_finite fun x : Bool × Bool => x.1 || x.2).comp (hf.prodMk hg)
  exact PolyTime.all (p := fun (t : DartTable) d => !decide (t.kindAt d = 0) ||
      !decide (t.kindAt (t.rotAt d) = 0) || !decide (t.kindAt (t.rotAt (t.rotAt d)) = 0))
    (hor (hor (polyTime_decide_kindAt 0 PolyTime.fst' hd).bnot
      (polyTime_decide_kindAt 0 PolyTime.fst' hr).bnot)
      (polyTime_decide_kindAt 0 PolyTime.fst' (polyTime_rotAt PolyTime.fst' hr)).bnot)
    (PolyTime.listRange polyTime_id.length)

end DartTable

end NormalSurfaces.Knottedness
