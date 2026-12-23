/-
The table of the first stage, from listed tetrahedra and a choice of orientations.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start
import Canon.Lemmas.NormalSurfaces.Knottedness.StageTable
import Canon.Lemmas.NormalSurfaces.Knottedness.TruncateTable

/-!
# The table of the start

The boundary bridges of the stage of listed tetrahedra are listed and truncated. Tetrahedra given
without coherent orders get them from one number each: a non-zero number interchanges the first
two vertices.

## Main definitions

* `StageList.startTable`: the table of the first stage.
* `StageList.oriented`, `StageList.orientedStart`: the lists after the interchanges and their start.

## Main results

* `StageList.startTable_eq`, `StageList.orientedStart_eq_some_iff`.
* `StageList.polyTime_startTable`, `StageList.polyTime_orientedStart`.
-/

namespace NormalSurfaces.Knottedness.StageList

open Equiv Stage TruncatedTetrahedron Complexity Complexity.PCode

/-- Whether the edge at a dart lies in a face without partner. -/
def onBoundaryEdgeAt (ts : List (List ℕ)) (i : ℕ) (x : Dart) : Bool :=
  !(faces ts).all fun p => !((partnerAt ts p).isNone &&
    (faceHas ts p (vertexAt ts i x.1) && faceHas ts p (vertexAt ts i (farEnd x))))

/-- For each dart of the stage, whether it is a boundary bridge. -/
def boundaryBridgeList (ts : List (List ℕ)) : List Bool :=
  (List.range (ts.length * 36)).map fun m =>
    decide ((stageTable ts).kindAt m = 0) &&
      (decide ((stageTable ts).kindAt ((stageTable ts).flipAt m) = 0) &&
        onBoundaryEdgeAt ts (m / 36) (dartAt (m % 36)))

/-- The table of the first stage of listed tetrahedra. -/
def startTable (ts : List (List ℕ)) : DartTable :=
  (stageTable ts).truncate (boundaryBridgeList ts)

/-- The listed tetrahedra with the first two vertices interchanged where the number is not
zero. -/
def oriented (ts : List (List ℕ)) (v : List ℕ) : List (List ℕ) :=
  (List.range ts.length).map fun i =>
    if v.getD i 0 = 0 then ts.getD i []
    else [vertexAt ts i 1, vertexAt ts i 0, vertexAt ts i 2, vertexAt ts i 3]

/-- The table of the first stage of the reordered tetrahedra, when they are coherent. -/
def orientedStart (ts : List (List ℕ)) (v : List ℕ) : Option DartTable :=
  if isStageList (oriented ts v) then some (startTable (oriented ts v)) else none

variable {ts : List (List ℕ)}

/-- The numbered test of an edge in the boundary. -/
theorem onBoundaryEdgeAt_eq (d : Fin ts.length × Dart) :
    onBoundaryEdgeAt ts d.1 d.2 = decide (OnBoundaryEdge (vertices ts) d) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [onBoundaryEdgeAt, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true,
    Bool.and_eq_true, not_forall, not_not, mem_faces_iff, OnBoundaryEdge]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, h₁, h₂, h₃⟩
    rw [partnerAt_numbered] at h₁
    rw [faceHas_numbered, decide_eq_true_iff] at h₂ h₃
    exact ⟨p, by simpa using h₁, h₂, h₃⟩
  · rintro ⟨p, h₁, h₂, h₃⟩
    exact ⟨_, ⟨p, rfl⟩, by simp [partnerAt_numbered, h₁],
      (faceHas_numbered p _).trans (decide_eq_true h₂),
      (faceHas_numbered p _).trans (decide_eq_true h₃)⟩

/-- The list of boundary bridges. -/
theorem boundaryBridgeList_eq (h : IsStageData (vertices ts)) :
    boundaryBridgeList ts = List.ofFn (boundaryBridge (vertices ts)) := by
  refine List.ext_getElem (by simp [boundaryBridgeList]) fun m h₁ h₂ => ?_
  have hm : m < ts.length * 36 := by simpa [boundaryBridgeList] using h₁
  let d : Fin (stage (vertices ts) h).size := ⟨m, hm⟩
  have hdec : ∀ x : RegionKind, decide (x.code = 0) = decide (x = .glued) := fun x => by
    cases x <;> decide
  have hd : (m / 36, dartAt (m % 36)) =
      ((((dartEquiv ts.length) ⟨m, hm⟩).1 : ℕ), ((dartEquiv ts.length) ⟨m, hm⟩).2) := by
    have hval := val_dartEquiv_symm ((dartEquiv ts.length) ⟨m, hm⟩).1
      ((dartEquiv ts.length) ⟨m, hm⟩).2
    rw [Prod.mk.eta, symm_apply_apply] at hval
    have := code_lt ((dartEquiv ts.length) ⟨m, hm⟩).2
    simp only [dartNumber] at hval
    refine Prod.ext (show m / 36 = _ by omega) ?_
    show dartAt (m % 36) = _
    rw [show m % 36 = code ((dartEquiv ts.length) ⟨m, hm⟩).2 by omega, dartAt_code]
  obtain ⟨hd₁, hd₂⟩ := Prod.mk.inj hd
  simp only [boundaryBridgeList, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    stageTable_eq h, hd₁, hd₂, onBoundaryEdgeAt_eq, boundaryBridge, Bool.decide_and]
  have e₁ : (stage (vertices ts) h).table.kindAt m = ((stage (vertices ts) h).kind d).code :=
    PatternedComplex.kindAt_table _ d
  have e₂ : (stage (vertices ts) h).table.flipAt m = ((stage (vertices ts) h).flip d : ℕ) :=
    PatternedComplex.flipAt_table _ d
  rw [e₁, e₂, PatternedComplex.kindAt_table, hdec, hdec]
  rfl

/-- **The table written from the lists is that of the first stage.** -/
theorem startTable_eq (h : IsStageData (vertices ts)) : startTable ts = h.start.table := by
  rw [startTable, boundaryBridgeList_eq h, stageTable_eq h]
  exact (PatternedComplex.table_truncate (isTruncatable_boundaryBridge h)).symm

/-- The start exists just for coherent choices, and is then their first stage. -/
theorem orientedStart_eq_some_iff {v : List ℕ} {t : DartTable} :
    orientedStart ts v = some t ↔
      ∃ h : IsStageData (vertices (oriented ts v)), h.start.table = t := by
  unfold orientedStart
  by_cases h : isStageList (oriented ts v) = true
  · rw [if_pos h, Option.some.injEq, startTable_eq (isStageList_iff.1 h)]
    exact ⟨fun e => ⟨_, e⟩, fun ⟨_, e⟩ => e⟩
  · rw [if_neg h]
    exact ⟨fun e => (Option.some_ne_none t e.symm).elim,
      fun ⟨h', _⟩ => absurd (isStageList_iff.2 h') h⟩

section PolyTime

variable {γ : Type} [PCode γ] {t : γ → List (List ℕ)}

/-- An edge in the boundary is recognised in polynomial time. -/
theorem polyTime_onBoundaryEdgeAt {i : γ → ℕ} {x : γ → Dart} (ht : PolyTime t) (hi : PolyTime i)
    (hx : PolyTime x) : PolyTime fun c => onBoundaryEdgeAt (t c) (i c) (x c) :=
  have hv : ∀ (f : Dart → Fin 4), PolyTime fun w : γ × (ℕ × Fin 4) =>
      faceHas (t w.1) w.2 (vertexAt (t w.1) (i w.1) (f (x w.1))) := fun f =>
    polyTime_faceHas (ht.comp PolyTime.fst') PolyTime.snd' (polyTime_vertexAt
      (ht.comp PolyTime.fst') (hi.comp PolyTime.fst')
      ((PolyTime.of_finite f).comp (hx.comp PolyTime.fst')))
  (PolyTime.all
    (p := fun c q => !((partnerAt (t c) q).isNone &&
      (faceHas (t c) q (vertexAt (t c) (i c) (x c).1) &&
        faceHas (t c) q (vertexAt (t c) (i c) (farEnd (x c))))))
    ((polyTime_isNone_partnerAt (ht.comp PolyTime.fst') PolyTime.snd').band
      ((hv Prod.fst).band (hv farEnd))).bnot (polyTime_faces ht)).bnot

/-- The boundary bridges are listed in polynomial time. -/
theorem polyTime_boundaryBridgeList : PolyTime boundaryBridgeList := by
  have hm : PolyTime fun p : List (List ℕ) × ℕ => p.2 := PolyTime.snd'
  have hs : PolyTime fun p : List (List ℕ) × ℕ => stageTable p.1 :=
    polyTime_stageTable.comp PolyTime.fst'
  have hk : ∀ {f : List (List ℕ) × ℕ → ℕ}, PolyTime f →
      PolyTime fun p => decide ((stageTable p.1).kindAt (f p) = 0) := fun hf =>
    (PolyTime.of_finite fun k : Fin 3 => decide (k = 0)).comp (DartTable.polyTime_kindAt hs hf)
  refine PolyTime.map (g := fun ts m => decide ((stageTable ts).kindAt m = 0) &&
      (decide ((stageTable ts).kindAt ((stageTable ts).flipAt m) = 0) &&
        onBoundaryEdgeAt ts (m / 36) (dartAt (m % 36))))
    ((hk hm).band ((hk (DartTable.polyTime_flipAt hs hm)).band
      (polyTime_onBoundaryEdgeAt PolyTime.fst' (hm.natDiv (polyTime_const 36))
        (PolyTime.listGetD_nat (polyTime_const dartList) (hm.natMod (polyTime_const 36))
          (polyTime_const _)))))
    (PolyTime.listRange ?_)
  exact polyTime_stageTable.length.congr fun ts => by simp [stageTable]

/-- The table of the first stage is written in polynomial time. -/
theorem polyTime_startTable : PolyTime startTable :=
  DartTable.polyTime_truncate polyTime_stageTable polyTime_boundaryBridgeList

/-- The reordered lists are written in polynomial time. -/
theorem polyTime_oriented {v : γ → List ℕ} (ht : PolyTime t) (hv : PolyTime v) :
    PolyTime fun c => oriented (t c) (v c) := by
  have ht' : PolyTime fun p : γ × ℕ => t p.1 := ht.comp PolyTime.fst'
  have hi : PolyTime fun p : γ × ℕ => p.2 := PolyTime.snd'
  have ha : ∀ a : Fin 4, PolyTime fun p : γ × ℕ => vertexAt (t p.1) p.2 a := fun a =>
    polyTime_vertexAt ht' hi (polyTime_const a)
  exact PolyTime.map
    (g := fun c i => if (v c).getD i 0 = 0 then (t c).getD i []
      else [vertexAt (t c) i 1, vertexAt (t c) i 0, vertexAt (t c) i 2, vertexAt (t c) i 3])
    (PolyTime.ite
      (PolyTime.natEq (PolyTime.listGetD_nat (hv.comp PolyTime.fst') hi (polyTime_const 0))
        (polyTime_const 0))
      (PolyTime.listGetD_nat ht' hi (polyTime_const []))
      (PolyTime.cons (ha 1) (PolyTime.cons (ha 0) (PolyTime.cons (ha 2)
        (PolyTime.cons (ha 3) (polyTime_const []))))))
    (PolyTime.listRange ht.length)

/-- The start is computed in polynomial time. -/
theorem polyTime_orientedStart {v : γ → List ℕ} (ht : PolyTime t) (hv : PolyTime v) :
    PolyTime fun c => orientedStart (t c) (v c) :=
  PolyTime.ite
    ((polyTime_isStageList.comp (polyTime_oriented ht hv)).congr fun c => (by simp))
    (((polyTime_startTable.comp (polyTime_oriented ht hv)).cons (polyTime_const [])).head?)
    (polyTime_const none)

end PolyTime

end NormalSurfaces.Knottedness.StageList
