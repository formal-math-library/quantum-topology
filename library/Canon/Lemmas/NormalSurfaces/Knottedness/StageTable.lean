/-
The first stage written as a table, from lists of numbered vertices.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Stage
import Canon.Lemmas.NormalSurfaces.Knottedness.Table
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.JonesCounting.RecordCode
import Canon.Lemmas.NormalSurfaces.PolyTimeTools

/-!
# The table of the first stage

Tetrahedra given as lists of vertex numbers, in order, are checked to be stage data and turned
into the table of the truncated complex, in polynomial time.

## Main definitions

* `StageList.isStageList`, `StageList.stageTable`.

## Main results

* `StageList.isStageList_iff`, `StageList.stageTable_eq`.
* `StageList.polyTime_isStageList`, `StageList.polyTime_stageTable`.
-/

namespace NormalSurfaces.Knottedness.StageList

open Equiv Stage TruncatedTetrahedron Complexity Complexity.PCode

/-- The vertex number of a corner of a listed tetrahedron. -/
def vertexAt (ts : List (List ℕ)) (i : ℕ) (a : Fin 4) : ℕ := (ts.getD i []).getD a 0

/-- Listed tetrahedra as ordered tetrahedra. -/
def vertices (ts : List (List ℕ)) : Fin ts.length → Fin 4 → ℕ := fun i => vertexAt ts i

/-- All faces of the listed tetrahedra. -/
def faces (ts : List (List ℕ)) : List (ℕ × Fin 4) :=
  (List.range ts.length).flatMap fun i => (List.finRange 4).map fun a => (i, a)

/-- Whether a vertex number is on a face. -/
def faceHas (ts : List (List ℕ)) (p : ℕ × Fin 4) (x : ℕ) : Bool :=
  !(List.finRange 4).all fun a => decide (a = p.2) || !decide (vertexAt ts p.1 a = x)

/-- Whether the face `p` lies inside the face `q`. -/
def faceInside (ts : List (List ℕ)) (p q : ℕ × Fin 4) : Bool :=
  (List.finRange 4).all fun a => decide (a = p.2) || faceHas ts q (vertexAt ts p.1 a)

/-- Whether two faces of different tetrahedra have the same vertices. -/
def matchedAt (ts : List (List ℕ)) (p q : ℕ × Fin 4) : Bool :=
  !decide (q.1 = p.1) && (faceInside ts p q && faceInside ts q p)

/-- The face glued to a face. -/
def partnerAt (ts : List (List ℕ)) (p : ℕ × Fin 4) : Option (ℕ × Fin 4) :=
  ((faces ts).filter (matchedAt ts p)).head?

/-- Whether a vertex number is on a face without partner. -/
def onBoundaryAt (ts : List (List ℕ)) (x : ℕ) : Bool :=
  !(faces ts).all fun p => !((partnerAt ts p).isNone && faceHas ts p x)

/-- The corners of one tetrahedron by those of another with a common face. -/
def matchAt (ts : List (List ℕ)) (p q : ℕ × Fin 4) (x : Fin 4) : Fin 4 :=
  if x = p.2 then q.2
  else
    (((List.finRange 4).filter fun y =>
      decide (vertexAt ts q.1 y = vertexAt ts p.1 x)).head?).getD 0

/-- Whether four images are those of an odd permutation. -/
def isOddMap (f : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  decide (∃ π : Perm (Fin 4), Perm.sign π = -1 ∧ ∀ x, π x = ![f.1, f.2.1, f.2.2.1, f.2.2.2] x)

/-- The four images of the relabelling between two faces. -/
def matchImages (ts : List (List ℕ)) (p q : ℕ × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (matchAt ts p q 0, matchAt ts p q 1, matchAt ts p q 2, matchAt ts p q 3)

/-- Whether the lists are stage data. -/
def isStageList (ts : List (List ℕ)) : Bool :=
  ((faces ts).all fun p => (List.finRange 4).all fun a =>
    decide (a = p.2) || !decide (vertexAt ts p.1 a = vertexAt ts p.1 p.2)) &&
  (faces ts).all fun p => decide (((faces ts).filter (matchedAt ts p)).length ≤ 1) &&
    ((faces ts).filter (matchedAt ts p)).all fun q => isOddMap (matchImages ts p q)

/-- The darts of a truncated tetrahedron in the order of their numbers. -/
def dartList : List Dart :=
  (List.finRange 4).flatMap fun a =>
    (List.finRange 3).flatMap fun b => (List.finRange 3).map fun c => (a, b, c)

/-- The dart with a given number. -/
def dartAt (k : ℕ) : Dart := dartList.getD k (0, 0, 0)

/-- The number of a dart of the complex. -/
def dartNumber (d : ℕ × Dart) : ℕ := code d.2 + 36 * d.1

/-- Whether the region of a dart is a triangle, and the vertex that names it. -/
def regionCode (x : Dart) : Bool × Fin 4 :=
  match region x with
  | .triangle a => (true, a)
  | .hexagon a => (false, a)

/-- The row of a dart of the truncated complex. -/
def rowAt (ts : List (List ℕ)) (d : ℕ × Dart) : ℕ × ℕ × Fin 3 × ℕ × Bool :=
  (dartNumber (d.1, TruncatedTetrahedron.rot d.2), dartNumber (d.1, TruncatedTetrahedron.flip d.2),
    bif (regionCode d.2).1 then
      bif onBoundaryAt ts (vertexAt ts d.1 (regionCode d.2).2) then 1 else 2
    else bif (partnerAt ts (d.1, (regionCode d.2).2)).isNone then 1 else 0,
    bif (regionCode d.2).1 then dartNumber d
    else (partnerAt ts (d.1, (regionCode d.2).2)).elim (dartNumber d) fun q =>
      dartNumber (q.1, mapDart (matchAt ts (d.1, (regionCode d.2).2) q)
        (TruncatedTetrahedron.flip d.2)),
    false)

/-- The table of the truncated complex of listed tetrahedra. -/
def stageTable (ts : List (List ℕ)) : DartTable :=
  (List.range (ts.length * 36)).map fun m => rowAt ts (m / 36, dartAt (m % 36))

variable {ts : List (List ℕ)}

/-- A face of the ordered tetrahedra as a numbered face. -/
def numbered (p : Fin ts.length × Fin 4) : ℕ × Fin 4 := (p.1, p.2)

/-- Numbering the faces loses nothing. -/
theorem numbered_injective : Function.Injective (numbered (ts := ts)) := fun p q h => by
  simpa [numbered, Prod.ext_iff, Fin.val_inj] using h

/-- The numbered faces are all faces. -/
theorem faces_eq : faces ts =
    ((List.finRange ts.length).flatMap fun i => (List.finRange 4).map fun a => (i, a)).map
      numbered := by
  rw [faces, ← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun i _ => by rw [List.map_map]; rfl

/-- Faces and numbered faces. -/
theorem mem_faces_iff {p : ℕ × Fin 4} : p ∈ faces ts ↔ ∃ p', numbered (ts := ts) p' = p := by
  simp [faces_eq]

/-- The numbered test of a vertex on a face. -/
theorem faceHas_numbered (p : Fin ts.length × Fin 4) (x : ℕ) :
    faceHas ts (numbered p) x = decide (x ∈ faceSet (vertices ts) p) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp [faceHas, numbered, faceSet, vertices]
  exact exists_congr fun a => and_congr decide_eq_false_iff_not decide_eq_true_iff

/-- The numbered inclusion of faces. -/
theorem faceInside_numbered (p q : Fin ts.length × Fin 4) :
    faceInside ts (numbered p) (numbered q) =
      decide (faceSet (vertices ts) p ⊆ faceSet (vertices ts) q) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, faceSet, Finset.image_subset_iff]
  simp [faceInside, faceHas_numbered, vertices, or_iff_not_imp_left]
  simp [numbered]

/-- The numbered matching. -/
theorem matchedAt_numbered (p q : Fin ts.length × Fin 4) :
    matchedAt ts (numbered p) (numbered q) = decide (Matched (vertices ts) p q) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, matchedAt, faceInside_numbered, faceInside_numbered]
  simp [Matched, numbered, Fin.val_inj, Finset.Subset.antisymm_iff, and_comm]

/-- The numbered partners. -/
theorem partnerAt_numbered (p : Fin ts.length × Fin 4) :
    partnerAt ts (numbered p) = (partner (vertices ts) p).map numbered := by
  rw [partnerAt, List.head?_filter, faces_eq, List.find?_map, partner]
  congr 2
  funext q
  exact matchedAt_numbered p q

/-- The numbered boundary vertices. -/
theorem onBoundaryAt_eq (x : ℕ) : onBoundaryAt ts x = decide (OnBoundary (vertices ts) x) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [onBoundaryAt, Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true,
    Bool.and_eq_true, not_forall, not_not, mem_faces_iff, OnBoundary]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, h₁, h₂⟩
    exact ⟨p, by simpa [partnerAt_numbered] using h₁, by simpa [faceHas_numbered] using h₂⟩
  · rintro ⟨p, h₁, h₂⟩
    exact ⟨_, ⟨p, rfl⟩, by simp [partnerAt_numbered, h₁], by simp [faceHas_numbered, h₂]⟩

/-- The numbered relabelling. -/
theorem matchAt_numbered (p q : Fin ts.length × Fin 4) :
    matchAt ts (numbered p) (numbered q) = matchFun (vertices ts) p q := by
  funext x
  simp only [matchAt, numbered, matchFun, List.head?_filter, vertices]
  congr

/-- The four images give back the relabelling. -/
theorem matchImages_numbered (p q : Fin ts.length × Fin 4) (x : Fin 4) :
    ![(matchImages ts (numbered p) (numbered q)).1, (matchImages ts (numbered p) (numbered q)).2.1,
      (matchImages ts (numbered p) (numbered q)).2.2.1,
      (matchImages ts (numbered p) (numbered q)).2.2.2] x = matchFun (vertices ts) p q x := by
  simp only [matchImages, matchAt_numbered]
  fin_cases x <;> rfl

/-- The test recognises stage data. -/
theorem isStageList_iff : isStageList ts = true ↔ IsStageData (vertices ts) := by
  have hfilter : ∀ p q : Fin ts.length × Fin 4,
      numbered q ∈ (faces ts).filter (matchedAt ts (numbered p)) ↔ Matched (vertices ts) p q := by
    intro p q
    rw [List.mem_filter, matchedAt_numbered, mem_faces_iff, decide_eq_true_iff]
    exact ⟨fun h => h.2, fun h => ⟨⟨q, rfl⟩, h⟩⟩
  have hnodup : (faces ts).Nodup := by
    rw [faces_eq]
    refine List.Nodup.map numbered_injective ?_
    refine List.nodup_flatMap.2 ⟨fun i _ => (List.nodup_finRange 4).map fun a b h =>
      (Prod.mk.inj h).2, (List.nodup_finRange _).imp fun {i j} hij => ?_⟩
    simp [Function.onFun, List.disjoint_left, Ne.symm hij]
  simp only [isStageList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨hinj, hm⟩
    have hinj' : ∀ i, Function.Injective (vertices ts i) := fun i a b hab => by
      rcases hinj (numbered (i, b)) (mem_faces_iff.2 ⟨_, rfl⟩) a (List.mem_finRange a) with h | h
      · exact h
      · exact absurd hab h
    refine ⟨hinj', fun p q q' hq hq' => ?_, fun p q e π hπ hπv => ?_⟩
    · obtain ⟨hlen, -⟩ := hm _ (mem_faces_iff.2 ⟨p, rfl⟩)
      refine numbered_injective ?_
      have a := (hfilter p q).2 hq
      have b := (hfilter p q').2 hq'
      match hl : (faces ts).filter (matchedAt ts (numbered p)), a, b, hlen with
      | [], a, _, _ => simp at a
      | [z], a, b, _ => rw [List.mem_singleton.1 a, List.mem_singleton.1 b]
      | _ :: _ :: _, _, _, hlen => simp at hlen
    · have hodd := (hm _ (mem_faces_iff.2 ⟨p, rfl⟩)).2 _ ((hfilter p q).2 e)
      simp only [isOddMap, decide_eq_true_iff, matchImages_numbered] at hodd
      obtain ⟨σ, hσ, hσx⟩ := hodd
      suffices π = σ by rw [this, hσ]
      refine Equiv.ext fun x => ?_
      rw [hσx, matchFun]
      split_ifs with hx
      · rw [hx, hπ]
      · cases e' : (List.finRange 4).find? fun y =>
            decide (vertices ts q.1 y = vertices ts p.1 x) with
        | none => exact absurd (hπv x hx) (by
            simpa using List.find?_eq_none.1 e' (π x) (List.mem_finRange _))
        | some z =>
          have hz : vertices ts q.1 z = vertices ts p.1 x := by simpa using List.find?_some e'
          exact (hinj' q.1 (hz.trans (hπv x hx).symm)).symm
  · intro h
    refine ⟨fun p' hp' a _ => ?_, fun p' hp' => ⟨?_, fun q' hq' => ?_⟩⟩
    · obtain ⟨p, rfl⟩ := mem_faces_iff.1 hp'
      exact or_iff_not_imp_left.2 fun ha hv => ha (h.injective p.1 hv)
    · obtain ⟨p, rfl⟩ := mem_faces_iff.1 hp'
      match hl : (faces ts).filter (matchedAt ts (numbered p)) with
      | [] => simp
      | [_] => simp
      | a :: b :: l =>
        have hn := hnodup.filter (matchedAt ts (numbered p))
        rw [hl] at hn
        have ha : a ∈ (faces ts).filter (matchedAt ts (numbered p)) := by simp [hl]
        have hb : b ∈ (faces ts).filter (matchedAt ts (numbered p)) := by simp [hl]
        obtain ⟨a', rfl⟩ := mem_faces_iff.1 (List.mem_filter.1 ha).1
        obtain ⟨b', rfl⟩ := mem_faces_iff.1 (List.mem_filter.1 hb).1
        obtain rfl := h.matched_unique p a' b' ((hfilter p a').1 ha) ((hfilter p b').1 hb)
        simp at hn
    · obtain ⟨p, rfl⟩ := mem_faces_iff.1 hp'
      obtain ⟨q, rfl⟩ := mem_faces_iff.1 (List.mem_filter.1 hq').1
      have e := (hfilter p q).1 hq'
      simp only [isOddMap, decide_eq_true_iff, matchImages_numbered]
      exact ⟨matchPerm h e, sign_matchPerm h e, fun x => rfl⟩

/-- The dart with the number of a dart is that dart. -/
theorem dartAt_code : ∀ x : Dart, dartAt (code x) = x := by decide +kernel

/-- A number of a dart of one tetrahedron is below thirty-six. -/
theorem code_lt : ∀ x : Dart, code x < 36 := by decide +kernel

/-- The number of a dart of the complex in coordinates. -/
theorem val_dartEquiv_symm {n : ℕ} (i : Fin n) (x : Dart) :
    ((dartEquiv n).symm (i, x) : ℕ) = dartNumber (i.1, x) := by
  simp [dartEquiv, dartNumber, code, finProdFinEquiv]
  omega

/-- The table written from the lists is that of the stage. -/
theorem stageTable_eq (h : IsStageData (vertices ts)) :
    stageTable ts = (stage (vertices ts) h).table := by
  refine List.ext_getElem (by simp [stageTable, PatternedComplex.table, stage]) fun m h₁ h₂ => ?_
  have hm : m < ts.length * 36 := by simpa [stageTable] using h₁
  obtain ⟨⟨i, x⟩, hix⟩ : ∃ y, (dartEquiv ts.length).symm y = ⟨m, hm⟩ :=
    ⟨_, (dartEquiv ts.length).symm_apply_apply _⟩
  have hval : dartNumber (i.1, x) = m := by rw [← val_dartEquiv_symm i x, hix]
  have hd : dartEquiv ts.length ⟨m, hm⟩ = (i, x) := by rw [← hix, apply_symm_apply]
  have hdiv : m / 36 = i := by
    have := code_lt x
    simp only [dartNumber] at hval
    omega
  have hmod : dartAt (m % 36) = x := by
    have := code_lt x
    simp only [dartNumber] at hval
    rw [show m % 36 = code x by omega, dartAt_code]
  have hpos : ∀ d : Fin (ts.length * 36),
      (d : ℕ) = dartNumber ((dartEquiv ts.length d).1.1, (dartEquiv ts.length d).2) := fun d => by
    conv_lhs => rw [← (dartEquiv ts.length).symm_apply_apply d]
    exact val_dartEquiv_symm _ _
  simp only [stageTable, PatternedComplex.table, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, hdiv, hmod, rowAt, stage]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · show _ = ((turn _ ⟨m, hm⟩ : Fin (ts.length * 36)) : ℕ)
    rw [hpos (turn _ ⟨m, hm⟩), dartEquiv_lift, hd]
  · show _ = ((reverse _ ⟨m, hm⟩ : Fin (ts.length * 36)) : ℕ)
    rw [hpos (reverse _ ⟨m, hm⟩), dartEquiv_lift, hd]
  · show _ = (kindOf (vertices ts) (dartEquiv ts.length ⟨m, hm⟩)).code
    rw [hd]
    cases hr : region x with
    | triangle a =>
      simp only [kindOf, regionCode, hr, onBoundaryAt_eq, cond_true]
      by_cases hb : OnBoundary (vertices ts) (vertices ts i a) <;>
        simp [vertices, RegionKind.code] <;> simp [vertices] at hb <;> simp [hb]
    | hexagon a =>
      have hp := partnerAt_numbered (ts := ts) (i, a)
      simp only [numbered] at hp
      simp only [kindOf, regionCode, hr, hp, cond_false]
      cases partner (vertices ts) (i, a) <;> simp [RegionKind.code]
  · show _ = ((gluePerm h ⟨m, hm⟩ : Fin _) : ℕ)
    rw [hpos (gluePerm h ⟨m, hm⟩), dartEquiv_gluePerm, hd]
    cases hr : region x with
    | triangle a => simp [glueFun, regionCode, hr]
    | hexagon a =>
      have hp := partnerAt_numbered (ts := ts) (i, a)
      simp only [numbered] at hp
      simp only [glueFun, regionCode, hr, hp, cond_false]
      cases partner (vertices ts) (i, a) with
      | none => simp
      | some q =>
        have hmf := matchAt_numbered (ts := ts) (i, a) q
        simp only [numbered] at hmf
        simp [numbered, hmf]

section PolyTime

variable {γ : Type} [PCode γ]

/-- A vertex number is found in polynomial time. -/
theorem polyTime_vertexAt {t : γ → List (List ℕ)} {i : γ → ℕ} {a : γ → Fin 4} (ht : PolyTime t)
    (hi : PolyTime i) (ha : PolyTime a) : PolyTime fun c => vertexAt (t c) (i c) (a c) :=
  PolyTime.listGetD_nat (PolyTime.listGetD_nat ht hi (polyTime_const []))
    ((PolyTime.of_fin fun k : Fin 4 => (k : ℕ)).comp ha) (polyTime_const 0)

/-- The list of faces is written in polynomial time. -/
theorem polyTime_faces {t : γ → List (List ℕ)} (ht : PolyTime t) :
    PolyTime fun c => faces (t c) :=
  PolyTime.flatMap (g := fun _ i => (List.finRange 4).map fun a => (i, a))
    (PolyTime.map (g := fun (p : γ × ℕ) (a : Fin 4) => (p.2, a))
      ((PolyTime.snd'.comp PolyTime.fst').prodMk PolyTime.snd') (polyTime_const _))
    (PolyTime.listRange ht.length)

/-- Equality of two corners is decided in polynomial time. -/
theorem polyTime_eqFin {f g : γ → Fin 4} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun c => decide (f c = g c) :=
  (PolyTime.of_finite fun x : Fin 4 × Fin 4 => decide (x.1 = x.2)).comp (hf.prodMk hg)

/-- A vertex on a face is recognised in polynomial time. -/
theorem polyTime_faceHas {t : γ → List (List ℕ)} {p : γ → ℕ × Fin 4} {x : γ → ℕ}
    (ht : PolyTime t) (hp : PolyTime p) (hx : PolyTime x) :
    PolyTime fun c => faceHas (t c) (p c) (x c) :=
  (PolyTime.all (p := fun c a => decide (a = (p c).2) || !decide (vertexAt (t c) (p c).1 a = x c))
    (PolyTime.bor (polyTime_eqFin PolyTime.snd' (hp.snd.comp PolyTime.fst'))
      (PolyTime.natEq (polyTime_vertexAt (ht.comp PolyTime.fst') (hp.fst.comp PolyTime.fst')
        PolyTime.snd') (hx.comp PolyTime.fst')).bnot) (polyTime_const _)).bnot

/-- Inclusion of faces is decided in polynomial time. -/
theorem polyTime_faceInside {t : γ → List (List ℕ)} {p q : γ → ℕ × Fin 4} (ht : PolyTime t)
    (hp : PolyTime p) (hq : PolyTime q) : PolyTime fun c => faceInside (t c) (p c) (q c) :=
  PolyTime.all
    (p := fun c a => decide (a = (p c).2) || faceHas (t c) (q c) (vertexAt (t c) (p c).1 a))
    (PolyTime.bor (polyTime_eqFin PolyTime.snd' (hp.snd.comp PolyTime.fst'))
      (polyTime_faceHas (ht.comp PolyTime.fst') (hq.comp PolyTime.fst')
        (polyTime_vertexAt (ht.comp PolyTime.fst') (hp.fst.comp PolyTime.fst') PolyTime.snd')))
    (polyTime_const _)

/-- Matching of faces is decided in polynomial time. -/
theorem polyTime_matchedAt {t : γ → List (List ℕ)} {p q : γ → ℕ × Fin 4} (ht : PolyTime t)
    (hp : PolyTime p) (hq : PolyTime q) : PolyTime fun c => matchedAt (t c) (p c) (q c) :=
  (PolyTime.natEq hq.fst hp.fst).bnot.band
    ((polyTime_faceInside ht hp hq).band (polyTime_faceInside ht hq hp))

/-- The faces matched to a face are listed in polynomial time. -/
theorem polyTime_matches {t : γ → List (List ℕ)} {p : γ → ℕ × Fin 4} (ht : PolyTime t)
    (hp : PolyTime p) : PolyTime fun c => (faces (t c)).filter (matchedAt (t c) (p c)) :=
  PolyTime.filter (p := fun c q => matchedAt (t c) (p c) q)
    (polyTime_matchedAt (ht.comp PolyTime.fst') (hp.comp PolyTime.fst') PolyTime.snd')
    (polyTime_faces ht)

/-- The partner of a face is found in polynomial time. -/
theorem polyTime_partnerAt {t : γ → List (List ℕ)} {p : γ → ℕ × Fin 4} (ht : PolyTime t)
    (hp : PolyTime p) : PolyTime fun c => partnerAt (t c) (p c) :=
  (polyTime_matches ht hp).head?

/-- Whether a partner is missing is decided in polynomial time. -/
theorem polyTime_isNone_partnerAt {t : γ → List (List ℕ)} {p : γ → ℕ × Fin 4} (ht : PolyTime t)
    (hp : PolyTime p) : PolyTime fun c => (partnerAt (t c) (p c)).isNone :=
  (polyTime_optionElim (g := fun _ _ => false) (polyTime_const false)
    (polyTime_partnerAt ht hp) (polyTime_const true)).congr fun c => by
      cases partnerAt (t c) (p c) <;> rfl

/-- A boundary vertex is recognised in polynomial time. -/
theorem polyTime_onBoundaryAt {t : γ → List (List ℕ)} {x : γ → ℕ} (ht : PolyTime t)
    (hx : PolyTime x) : PolyTime fun c => onBoundaryAt (t c) (x c) :=
  (PolyTime.all (p := fun c q => !((partnerAt (t c) q).isNone && faceHas (t c) q (x c)))
    ((polyTime_isNone_partnerAt (ht.comp PolyTime.fst') PolyTime.snd').band
      (polyTime_faceHas (ht.comp PolyTime.fst') PolyTime.snd' (hx.comp PolyTime.fst'))).bnot
    (polyTime_faces ht)).bnot

/-- The relabelling between two faces is computed in polynomial time. -/
theorem polyTime_matchAt {t : γ → List (List ℕ)} {p q : γ → ℕ × Fin 4} {x : γ → Fin 4}
    (ht : PolyTime t) (hp : PolyTime p) (hq : PolyTime q) (hx : PolyTime x) :
    PolyTime fun c => matchAt (t c) (p c) (q c) (x c) :=
  PolyTime.ite (polyTime_eqFin hx hp.snd) hq.snd
    (polyTime_getD.comp (((PolyTime.filter
      (p := fun c y => decide (vertexAt (t c) (q c).1 y = vertexAt (t c) (p c).1 (x c)))
      (PolyTime.natEq
        (polyTime_vertexAt (ht.comp PolyTime.fst') (hq.fst.comp PolyTime.fst') PolyTime.snd')
        (polyTime_vertexAt (ht.comp PolyTime.fst') (hp.fst.comp PolyTime.fst')
          (hx.comp PolyTime.fst'))) (polyTime_const _)).head?).prodMk (polyTime_const 0)))

/-- The four images of a relabelling are computed in polynomial time. -/
theorem polyTime_matchImages {t : γ → List (List ℕ)} {p q : γ → ℕ × Fin 4} (ht : PolyTime t)
    (hp : PolyTime p) (hq : PolyTime q) : PolyTime fun c => matchImages (t c) (p c) (q c) :=
  (polyTime_matchAt ht hp hq (polyTime_const 0)).prodMk
    ((polyTime_matchAt ht hp hq (polyTime_const 1)).prodMk
      ((polyTime_matchAt ht hp hq (polyTime_const 2)).prodMk
        (polyTime_matchAt ht hp hq (polyTime_const 3))))

/-- Stage data are recognised in polynomial time. -/
theorem polyTime_isStageList : PolyTime isStageList := by
  have ht : PolyTime fun z : List (List ℕ) × (ℕ × Fin 4) => z.1 := PolyTime.fst'
  refine (PolyTime.all (p := fun (ts : List (List ℕ)) p => (List.finRange 4).all fun a =>
      decide (a = p.2) || !decide (vertexAt ts p.1 a = vertexAt ts p.1 p.2)) ?_
    (polyTime_faces polyTime_id)).band
    (PolyTime.all (p := fun (ts : List (List ℕ)) p =>
      decide (((faces ts).filter (matchedAt ts p)).length ≤ 1) &&
        ((faces ts).filter (matchedAt ts p)).all fun q => isOddMap (matchImages ts p q)) ?_
      (polyTime_faces polyTime_id))
  · exact PolyTime.all
      (p := fun (z : List (List ℕ) × (ℕ × Fin 4)) a => decide (a = z.2.2) ||
        !decide (vertexAt z.1 z.2.1 a = vertexAt z.1 z.2.1 z.2.2))
      (PolyTime.bor (polyTime_eqFin PolyTime.snd' PolyTime.fst'.snd.snd)
        (PolyTime.natEq (polyTime_vertexAt PolyTime.fst'.fst PolyTime.fst'.snd.fst PolyTime.snd')
          (polyTime_vertexAt PolyTime.fst'.fst PolyTime.fst'.snd.fst
            PolyTime.fst'.snd.snd)).bnot) (polyTime_const _)
  · exact (PolyTime.natLE (polyTime_matches ht PolyTime.snd').natLength (polyTime_const 1)).band
      (PolyTime.all (p := fun (z : List (List ℕ) × (ℕ × Fin 4)) q =>
          isOddMap (matchImages z.1 z.2 q))
        ((PolyTime.of_finite isOddMap).comp
          (polyTime_matchImages PolyTime.fst'.fst PolyTime.fst'.snd PolyTime.snd'))
        (polyTime_matches ht PolyTime.snd'))

/-- Numbers of darts are computed in polynomial time. -/
theorem polyTime_dartNumber {i : γ → ℕ} {x : γ → Dart} (hi : PolyTime i) (hx : PolyTime x) :
    PolyTime fun c => dartNumber (i c, x c) :=
  ((PolyTime.of_finite code).comp hx).add ((polyTime_const 36).mul hi)

/-- The image of a dart in the glued face is numbered in polynomial time. -/
theorem polyTime_gluedNumber {t : γ → List (List ℕ)} {p q : γ → ℕ × Fin 4} {x : γ → Dart}
    (ht : PolyTime t) (hp : PolyTime p) (hq : PolyTime q) (hx : PolyTime x) :
    PolyTime fun c => dartNumber ((q c).1,
      mapDart (matchAt (t c) (p c) (q c)) (TruncatedTetrahedron.flip (x c))) := by
  refine polyTime_dartNumber hq.fst
    (((PolyTime.of_finite fun z : (Fin 4 × Fin 4 × Fin 4 × Fin 4) × Dart =>
      mapDart ![z.1.1, z.1.2.1, z.1.2.2.1, z.1.2.2.2] (TruncatedTetrahedron.flip z.2)).comp
      ((polyTime_matchImages ht hp hq).prodMk hx)).congr fun c => ?_)
  simp only [matchImages]
  congr 1
  funext a
  fin_cases a <;> rfl

/-- A row of the table is written in polynomial time. -/
theorem polyTime_rowAt {t : γ → List (List ℕ)} {i : γ → ℕ} {x : γ → Dart} (ht : PolyTime t)
    (hi : PolyTime i) (hx : PolyTime x) : PolyTime fun c => rowAt (t c) (i c, x c) := by
  have hrc : PolyTime fun c => regionCode (x c) := (PolyTime.of_finite regionCode).comp hx
  have hpart : PolyTime fun c => partnerAt (t c) (i c, (regionCode (x c)).2) :=
    polyTime_partnerAt ht (hi.prodMk hrc.snd)
  have hkind : PolyTime fun c => bif (regionCode (x c)).1 then
      bif onBoundaryAt (t c) (vertexAt (t c) (i c) (regionCode (x c)).2) then (1 : Fin 3) else 2
      else bif (partnerAt (t c) (i c, (regionCode (x c)).2)).isNone then 1 else 0 :=
    PolyTime.bif hrc.fst
      (PolyTime.bif (polyTime_onBoundaryAt ht (polyTime_vertexAt ht hi hrc.snd))
        (polyTime_const 1) (polyTime_const 2))
      (PolyTime.bif (polyTime_isNone_partnerAt ht (hi.prodMk hrc.snd))
        (polyTime_const 1) (polyTime_const 0))
  have hmap : PolyTime fun w : γ × (ℕ × Fin 4) => dartNumber (w.2.1,
      mapDart (matchAt (t w.1) (i w.1, (regionCode (x w.1)).2) w.2)
        (TruncatedTetrahedron.flip (x w.1))) :=
    polyTime_gluedNumber (ht.comp PolyTime.fst') ((hi.prodMk hrc.snd).comp PolyTime.fst')
      PolyTime.snd' (hx.comp PolyTime.fst')
  exact (polyTime_dartNumber hi ((PolyTime.of_finite TruncatedTetrahedron.rot).comp hx)).prodMk
    ((polyTime_dartNumber hi ((PolyTime.of_finite TruncatedTetrahedron.flip).comp hx)).prodMk
    (hkind.prodMk
    ((PolyTime.bif hrc.fst (polyTime_dartNumber hi hx)
      (polyTime_optionElim hmap hpart (polyTime_dartNumber hi hx))).prodMk
      (polyTime_const false))))

/-- The table of the first stage is written in polynomial time. -/
theorem polyTime_stageTable : PolyTime stageTable :=
  PolyTime.map (g := fun ts m => rowAt ts (m / 36, dartAt (m % 36)))
    (polyTime_rowAt PolyTime.fst'
      (PolyTime.natDiv (PolyTime.snd' (α := List (List ℕ)) (β := ℕ)) (polyTime_const 36))
      (PolyTime.listGetD_nat (polyTime_const dartList)
        (PolyTime.natMod PolyTime.snd' (polyTime_const 36)) (polyTime_const _)))
    (PolyTime.listRange ((PolyTime.flatMap
      (g := fun (_ : List (List ℕ)) (_ : List ℕ) => List.replicate 36 ())
      (polyTime_const _) polyTime_id).congr fun ts => by
        induction ts with
        | nil => rfl
        | cons a l ih =>
          rw [List.flatMap_cons, ih, List.replicate_append_replicate, List.length_cons]
          congr 1
          omega))

end PolyTime

end NormalSurfaces.Knottedness.StageList
