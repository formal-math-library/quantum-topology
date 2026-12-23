/-
The choices for two numbered graphs and their systems.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Systems
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers

/-!
# Choices and their systems

The numbers of a code are the ends at its vertices, the vertices whose ends absorb every matrix,
and the glues in both directions.  A choice for two codes is a bijection of the vertices and, for
each vertex, the position of a member in the list for the vertex and its image.  The glues at
absorbing vertices are left out of the system of a choice, but the ends at their other sides must
go to ends glued to the images of those vertices.

## Main definitions

* `LowDimensionalTopology.GraphSystems.EndsCode`, `LowDimensionalTopology.GraphSystems.Choice`.
* `LowDimensionalTopology.GraphSystems.choices`, `LowDimensionalTopology.GraphSystems.choiceSystem`.

## Main results

* `LowDimensionalTopology.GraphSystems.mem_choices`.
* `LowDimensionalTopology.GraphSystems.primrec_choices`, `LowDimensionalTopology.GraphSystems.primrec_choiceSystem`.
-/

open Computability Computability.IntegerSystem LowDimensionalTopology.AffineGluing

namespace LowDimensionalTopology.GraphSystems

/-- The ends at the vertices, the absorbing vertices and the glues in both directions. -/
abbrev EndsCode : Type := List (List ℕ) × List ℕ × List Glue

/-- The images of the vertices and the positions of the members. -/
abbrev Choice : Type := List ℕ × List ℕ

/-- The lists of members by pairs of vertices. -/
abbrev MemberTable : Type := List (List (List Member))

/-- The ends at a vertex. -/
def endsAt (T : EndsCode) (v : ℕ) : List ℕ := T.1.getD v []

/-- The vertex is absorbing. -/
def isAbsorbing (T : EndsCode) (v : ℕ) : Bool := decide (∃ w ∈ T.2.1, w = v)

/-- The end is at the vertex. -/
def isEndAt (T : EndsCode) (v e : ℕ) : Bool := decide (∃ a ∈ endsAt T v, a = e)

/-- The glues away from the absorbing vertices. -/
def keptGlues (T : EndsCode) : List Glue :=
  T.2.2.filter fun d => T.2.1.all fun v => !isEndAt T v d.1.1 && !isEndAt T v d.1.2

/-- The member of a choice at a vertex. -/
def memberAt (table : MemberTable) (c : Choice) (v : ℕ) : Member :=
  ((table.getD v []).getD (c.1.getD v 0) []).getD (c.2.getD v 0) (((0, []), []), [])

/-- The family of a choice at a vertex, none at an absorbing one. -/
def familyAt (T : EndsCode) (table : MemberTable) (c : Choice) (v : ℕ) : Family :=
  bif isAbsorbing T v then ((0, []), []) else (memberAt table c v).1

/-- The families of a choice. -/
def familiesOf (T : EndsCode) (table : MemberTable) (c : Choice) : List Family :=
  (List.range T.1.length).map (familyAt T table c)

/-- The other side of a left out glue goes to an end glued to the image of the absorbing vertex. -/
def keepsDropped (T T' : EndsCode) (table : MemberTable) (c : Choice) : Bool :=
  T.2.1.all fun v => T.2.2.all fun d => !isEndAt T v d.1.2 || T'.2.2.any fun f =>
    decide ((actionAt (familiesOf T table c) d.1.1).map (fun p => p.2.1.2) = some f.1.1) &&
      isEndAt T' (c.1.getD v 0) f.1.2

/-- The lists of positions that a bijection allows. -/
def positions (T : EndsCode) (table : MemberTable) (l : List ℕ) : List (List ℕ) :=
  selections ((List.range T.1.length).map fun v =>
    List.range (bif isAbsorbing T v then 1 else ((table.getD v []).getD (l.getD v 0) []).length))

/-- **The choices**: bijections that keep absorbing vertices, with positions of members, for
codes with as many vertices and glues. -/
def choices (T T' : EndsCode) (table : MemberTable) : List Choice :=
  ((vertexMaps T.1.length).flatMap fun l => (positions T table l).map (Prod.mk l)).filter fun c =>
    decide (T.1.length = T'.1.length) && decide (T.2.2.length = T'.2.2.length) &&
      ((List.range T.1.length).all fun v => isAbsorbing T v == isAbsorbing T' (c.1.getD v 0)) &&
      keepsDropped T T' table c

/-- **The system of a choice**, without solution when a glue has no partner. -/
def choiceSystem (T T' : EndsCode) (table : MemberTable) (c : Choice) : List (List ℤ × ℤ) :=
  ((choiceSystems (keptGlues T) T'.2.2 (familiesOf T table c)).head?).getD [([], 1)]

variable {T T' : EndsCode} {table : MemberTable} {c : Choice}

/-- The vertices given by `isAbsorbing` are the listed ones. -/
theorem isAbsorbing_iff {v : ℕ} : isAbsorbing T v = true ↔ v ∈ T.2.1 := by simp [isAbsorbing]

/-- The ends given by `isEndAt` are the listed ones. -/
theorem isEndAt_iff {v e : ℕ} : isEndAt T v e = true ↔ e ∈ endsAt T v := by simp [isEndAt]

/-- The family of a vertex among the families of a choice. -/
theorem getD_familiesOf {v : ℕ} (hv : v < T.1.length) :
    (familiesOf T table c).getD v ((0, []), []) = familyAt T table c v := by
  simp [familiesOf, hv]

/-- The system of a choice is solvable exactly when some system of the gluing is. -/
theorem isSolvable_choiceSystem_iff :
    IntegerSystem.IsSolvable (choiceSystem T T' table c) ↔
      ∃ s ∈ choiceSystems (keptGlues T) T'.2.2 (familiesOf T table c),
        IntegerSystem.IsSolvable s := by
  unfold choiceSystem choiceSystems
  cases (keptGlues T).all fun d => (glueData T'.2.2 (familiesOf T table c) d).isSome
  · simp [IntegerSystem.IsSolvable, eval]
  · simp

/-- **The members of the list of choices.** -/
theorem mem_choices : c ∈ choices T T' table ↔
    (∃ π : Equiv.Perm (Fin T.1.length), c.1 = List.ofFn fun v => (π v : ℕ)) ∧
      c.2.length = T.1.length ∧
      (∀ v < T.1.length, c.2.getD v 0 <
        bif isAbsorbing T v then 1 else ((table.getD v []).getD (c.1.getD v 0) []).length) ∧
      T.1.length = T'.1.length ∧ T.2.2.length = T'.2.2.length ∧
      (∀ v < T.1.length, v ∈ T.2.1 ↔ c.1.getD v 0 ∈ T'.2.1) ∧
      keepsDropped T T' table c = true := by
  obtain ⟨l, ks⟩ := c
  have hb : ∀ v w, (isAbsorbing T v == isAbsorbing T' w) = true ↔ (v ∈ T.2.1 ↔ w ∈ T'.2.1) :=
    fun v w => by rw [beq_iff_eq, Bool.eq_iff_iff, isAbsorbing_iff, isAbsorbing_iff]
  simp only [choices, List.mem_filter, List.mem_flatMap, mem_vertexMaps, List.mem_map,
    Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    hb, positions, mem_selections]
  constructor
  · rintro ⟨⟨l', hl', ks', hks, rfl, rfl⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hlen : ks'.length = T.1.length := by simpa using hks.length_eq
    refine ⟨hl', hlen, fun v hv => ?_, h1, h2, h3, h4⟩
    have h := hks.get (i := v) (hlen.symm ▸ hv) (by simpa using hv)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.mem_range] at h
    rwa [List.getD_eq_getElem _ _ (hlen.symm ▸ hv)]
  · rintro ⟨hl, hlen, hpos, h1, h2, h3, h4⟩
    refine ⟨⟨l, hl, ks, List.forall₂_iff_get.2 ⟨by simpa using hlen, fun i hi _ => ?_⟩, rfl, rfl⟩,
      ⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h := hpos i (hlen ▸ hi)
    rw [List.getD_eq_getElem _ _ hi] at h
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.mem_range]
    exact h

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 1024

/-- The ends at a vertex are primitive recursive. -/
theorem primrec_endsAt : Primrec₂ endsAt :=
  ((list_getD ([] : List ℕ)).comp (fst.comp fst) Primrec.snd).to₂

/-- The test for an absorbing vertex is primitive recursive. -/
theorem primrec_isAbsorbing : Primrec₂ isAbsorbing := by
  have h : PrimrecRel fun (l : List ℕ) (v : ℕ) => ∃ a ∈ l, a = v :=
    PrimrecRel.exists_mem_list (R := fun a w : ℕ => a = w) Primrec.eq
  exact (h.decide.comp (fst.comp (snd.comp fst)) Primrec.snd).to₂

/-- The test for an end at a vertex is primitive recursive. -/
theorem primrec_isEndAt : Primrec fun p : (EndsCode × ℕ) × ℕ => isEndAt p.1.1 p.1.2 p.2 := by
  have h : PrimrecRel fun (l : List ℕ) (v : ℕ) => ∃ a ∈ l, a = v :=
    PrimrecRel.exists_mem_list (R := fun a w : ℕ => a = w) Primrec.eq
  exact h.decide.comp (primrec_endsAt.comp (fst.comp fst) (snd.comp fst)) Primrec.snd

/-- The kept glues are primitive recursive. -/
theorem primrec_keptGlues : Primrec keptGlues := by
  have hend : Primrec₂ fun (z : EndsCode × Glue) (v : ℕ) =>
      !isEndAt z.1 v z.2.1.1 && !isEndAt z.1 v z.2.1.2 :=
    (Primrec.and.comp
      (Primrec.not.comp (primrec_isEndAt.comp (Primrec.pair
        (Primrec.pair (fst.comp fst) Primrec.snd) (fst.comp (fst.comp (snd.comp fst))))))
      (Primrec.not.comp (primrec_isEndAt.comp (Primrec.pair
        (Primrec.pair (fst.comp fst) Primrec.snd) (snd.comp (fst.comp (snd.comp fst))))))).to₂
  exact NormalSurfaces.primrec_list_filter (snd.comp Primrec.snd)
    (NormalSurfaces.primrec_list_all (fst.comp (snd.comp fst)) hend).to₂

/-- The families of a choice are primitive recursive. -/
theorem primrec_familiesOf :
    Primrec fun p : (EndsCode × MemberTable) × Choice => familiesOf p.1.1 p.1.2 p.2 := by
  have hmem : Primrec₂ fun (p : (EndsCode × MemberTable) × Choice) (v : ℕ) =>
      memberAt p.1.2 p.2 v :=
    ((list_getD ((((0, []), []), []) : Member)).comp
      ((list_getD ([] : List Member)).comp
        ((list_getD ([] : List (List Member))).comp (snd.comp (fst.comp fst)) Primrec.snd)
        ((list_getD 0).comp (fst.comp (snd.comp fst)) Primrec.snd))
      ((list_getD 0).comp (snd.comp (snd.comp fst)) Primrec.snd)).to₂
  have hfam : Primrec₂ fun (p : (EndsCode × MemberTable) × Choice) (v : ℕ) =>
      familyAt p.1.1 p.1.2 p.2 v :=
    (Primrec.cond (primrec_isAbsorbing.comp (fst.comp (fst.comp fst)) Primrec.snd)
      (Primrec.const _) (fst.comp hmem)).to₂
  exact list_map (list_range.comp (list_length.comp (fst.comp (fst.comp fst)))) hfam

/-- The test of the left out glues is primitive recursive. -/
theorem primrec_keepsDropped : Primrec fun p : (EndsCode × EndsCode) × MemberTable × Choice =>
    keepsDropped p.1.1 p.1.2 p.2.1 p.2.2 := by
  have himage : Primrec₂ fun (z : (((EndsCode × EndsCode) × MemberTable × Choice) × ℕ) × Glue)
      (f : Glue) =>
      decide ((actionAt (familiesOf z.1.1.1.1 z.1.1.2.1 z.1.1.2.2) z.2.1.1).map
        (fun p => p.2.1.2) = some f.1.1) &&
      isEndAt z.1.1.1.2 (z.1.1.2.2.1.getD z.1.2 0) f.1.2 :=
    (Primrec.and.comp
      (Primrec.eq.decide.comp
        (option_map
          (primrec_actionAt.comp
            (primrec_familiesOf.comp (Primrec.pair
              (Primrec.pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
                (fst.comp (snd.comp (fst.comp (fst.comp fst)))))
              (snd.comp (snd.comp (fst.comp (fst.comp fst))))))
            (fst.comp (fst.comp (snd.comp fst))))
          (snd.comp (fst.comp (snd.comp Primrec.snd))).to₂)
        (option_some.comp (fst.comp (fst.comp Primrec.snd))))
      (primrec_isEndAt.comp (Primrec.pair
        (Primrec.pair (snd.comp (fst.comp (fst.comp (fst.comp fst))))
          ((list_getD 0).comp (fst.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))
            (snd.comp (fst.comp fst))))
        (snd.comp (fst.comp Primrec.snd))))).to₂
  have hglue : Primrec₂ fun (z : ((EndsCode × EndsCode) × MemberTable × Choice) × ℕ)
      (d : Glue) => !isEndAt z.1.1.1 z.2 d.1.2 || z.1.1.2.2.2.any fun f =>
        decide ((actionAt (familiesOf z.1.1.1 z.1.2.1 z.1.2.2) d.1.1).map (fun p => p.2.1.2) =
          some f.1.1) && isEndAt z.1.1.2 (z.1.2.2.1.getD z.2 0) f.1.2 :=
    (Primrec.or.comp
      (Primrec.not.comp (primrec_isEndAt.comp (Primrec.pair
        (Primrec.pair (fst.comp (fst.comp (fst.comp fst))) (snd.comp fst))
        (snd.comp (fst.comp Primrec.snd)))))
      (NormalSurfaces.primrec_list_any
        (snd.comp (snd.comp (snd.comp (fst.comp (fst.comp fst))))) himage)).to₂
  exact NormalSurfaces.primrec_list_all (fst.comp (snd.comp (fst.comp fst)))
    (NormalSurfaces.primrec_list_all (snd.comp (snd.comp (fst.comp (fst.comp fst)))) hglue).to₂

/-- **The choices are primitive recursive.** -/
theorem primrec_choices :
    Primrec fun p : (EndsCode × EndsCode) × MemberTable => choices p.1.1 p.1.2 p.2 := by
  have hpos : Primrec₂ fun (p : (EndsCode × EndsCode) × MemberTable) (l : List ℕ) =>
      (positions p.1.1 p.2 l).map (Prod.mk l) := by
    have hrange : Primrec₂ fun (z : ((EndsCode × EndsCode) × MemberTable) × List ℕ) (v : ℕ) =>
        List.range (bif isAbsorbing z.1.1.1 v then 1
          else ((z.1.2.getD v []).getD (z.2.getD v 0) []).length) :=
      (list_range.comp (Primrec.cond
        (primrec_isAbsorbing.comp (fst.comp (fst.comp (fst.comp fst))) Primrec.snd)
        (Primrec.const 1)
        (list_length.comp ((list_getD ([] : List Member)).comp
          ((list_getD ([] : List (List Member))).comp (snd.comp (fst.comp fst)) Primrec.snd)
          ((list_getD 0).comp (snd.comp fst) Primrec.snd))))).to₂
    exact (list_map (primrec_selections.comp
      (list_map (list_range.comp (list_length.comp (fst.comp (fst.comp (fst.comp fst))))) hrange))
      (Primrec.pair (snd.comp fst) Primrec.snd).to₂).to₂
  have hsame : Primrec₂ fun (z : ((EndsCode × EndsCode) × MemberTable) × Choice) (v : ℕ) =>
      isAbsorbing z.1.1.1 v == isAbsorbing z.1.1.2 (z.2.1.getD v 0) :=
    (Primrec.beq.comp (primrec_isAbsorbing.comp (fst.comp (fst.comp (fst.comp fst))) Primrec.snd)
      (primrec_isAbsorbing.comp (snd.comp (fst.comp (fst.comp fst)))
        ((list_getD 0).comp (fst.comp (snd.comp fst)) Primrec.snd))).to₂
  refine NormalSurfaces.primrec_list_filter
    (list_flatMap (primrec_vertexMaps.comp (list_length.comp (fst.comp (fst.comp fst)))) hpos) ?_
  exact (Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.eq.decide.comp (list_length.comp (fst.comp (fst.comp (fst.comp fst))))
          (list_length.comp (fst.comp (snd.comp (fst.comp fst)))))
        (Primrec.eq.decide.comp (list_length.comp (snd.comp (snd.comp (fst.comp (fst.comp fst)))))
          (list_length.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))
      (NormalSurfaces.primrec_list_all
        (list_range.comp (list_length.comp (fst.comp (fst.comp (fst.comp fst))))) hsame))
    (primrec_keepsDropped.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair (snd.comp fst) Primrec.snd)))).to₂

/-- **The systems of the choices are primitive recursive.** -/
theorem primrec_choiceSystem : Primrec fun p : (EndsCode × EndsCode) × MemberTable × Choice =>
    choiceSystem p.1.1 p.1.2 p.2.1 p.2.2 :=
  option_getD.comp (list_head?.comp (primrec_choiceSystems.comp (Primrec.pair
    (Primrec.pair (primrec_keptGlues.comp (fst.comp fst)) (snd.comp (snd.comp (snd.comp fst))))
    (primrec_familiesOf.comp (Primrec.pair (Primrec.pair (fst.comp fst) (fst.comp Primrec.snd))
      (snd.comp Primrec.snd)))))) (Primrec.const _)

end Computability

end LowDimensionalTopology.GraphSystems
