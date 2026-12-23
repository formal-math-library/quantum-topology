/-
The vertices of the tetrahedra at the corners of the first stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start
import Canon.Lemmas.NormalSurfaces.Knottedness.Useful
import Canon.Lemmas.StateCircles.ThreeTransitions

/-!
# The vertices at the corners of the first stage

A corner of the first stage lies at one vertex of its tetrahedron, the one that is cut off there.
Sending each corner to this vertex collapses the first stage to the tetrahedra: cells go to
tetrahedra and lakes to faces without partner or into them.

## Main definitions

* `IsStageData.cellIndex`, `IsStageData.cornerVertex`.

## Main results

* `IsStageData.cornerVertex_rot`, `IsStageData.cornerVertex_next_glue`: a vertex of the complex
  has one vertex of the tetrahedra.
* `IsStageData.exists_face_of_lake`: a lake lies over a face without partner.
-/

namespace NormalSurfaces.Knottedness

open Equiv TruncatedTetrahedron PatternedComplex Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V}

namespace TruncatedTetrahedron

/-- The corners of a triangle are at its vertex, and at the far end of each edge of the
tetrahedron the flip starts. -/
theorem rim_vertices : ∀ x : Dart, (rot (flip x)).1 = (flip x).1 ∧
    (x.2.1 = x.2.2 → (flip x).1 = farEnd x) := by
  decide +kernel

end TruncatedTetrahedron

namespace Stage

variable (v) in
/-- The vertex at the tail of a named dart after truncation. -/
def truncVertex (h : IsStageData v) : (stage v h).TruncDart (boundaryBridge v) → Fin n × V
  | .old (d : Fin (n * 36)) => ((dartEquiv n d).1, v (dartEquiv n d).1 (dartEquiv n d).2.1)
  | .side e => let d : Fin (n * 36) := e.1
    ((dartEquiv n d).1, v (dartEquiv n d).1 (farEnd (dartEquiv n d).2))
  | .across e => let d : Fin (n * 36) := e.1
    ((dartEquiv n d).1, v (dartEquiv n d).1 (dartEquiv n d).2.1)
  | .back e => let d : Fin (n * 36) := e.1
    ((dartEquiv n d).1, v (dartEquiv n d).1 (dartEquiv n d).2.1)

/-- The tetrahedron and vertex of an old dart. -/
def oldVertex (v : Fin n → Fin 4 → V) (d : Fin (n * 36)) : Fin n × V :=
  ((dartEquiv n d).1, v (dartEquiv n d).1 (dartEquiv n d).2.1)

omit [DecidableEq V] in
/-- The turn keeps the vertex. -/
theorem oldVertex_turn (d : Fin (n * 36)) : oldVertex v (turn n d) = oldVertex v d := by
  simp only [oldVertex, dartEquiv_lift]
  exact Prod.ext rfl (congrArg (v _) (Prod.ext_iff.1 (tail_rot (dartEquiv n d).2)).1)

/-- The flip of a bridge starts at the far end of its edge. -/
theorem oldVertex_reverse_of_bridge (h : IsStageData v) {d : Fin (n * 36)}
    (hd : boundaryBridge v d = true) :
    oldVertex v (reverse n d) =
      ((dartEquiv n d).1, v (dartEquiv n d).1 (farEnd (dartEquiv n d).2)) := by
  simp only [boundaryBridge, decide_eq_true_eq, dartEquiv_lift] at hd
  simp only [oldVertex, dartEquiv_lift]
  exact Prod.ext rfl
    (congrArg (v _) ((rim_vertices _).2 (long_of_glued_glued h hd.1 hd.2.1).1))

/-- The three darts at a tail after truncation have one vertex. -/
theorem truncVertex_truncNext_truncFlip (h : IsStageData v)
    (u : (stage v h).TruncDart (boundaryBridge v)) :
    truncVertex v h (truncNext (isTruncatable_boundaryBridge h) (truncFlip u)) =
      truncVertex v h u := by
  have hE := isTruncatable_boundaryBridge h
  rcases u with d | e | e | e
  · by_cases hd : boundaryBridge v d = true
    · simp only [truncFlip, hd, dite_true, truncNext, truncVertex]
    · rw [truncNext_truncFlip_old hE hd]
      have ht : ∀ d : Fin (n * 36), (stage v h).rot d = turn n d := fun _ => rfl
      revert d
      show ∀ d : Fin (n * 36), _
      intro d hd
      split
      · show oldVertex v ((stage v h).rot ((stage v h).rot d)) = oldVertex v d
        rw [ht, ht, oldVertex_turn, oldVertex_turn]
      · show oldVertex v ((stage v h).rot d) = oldVertex v d
        rw [ht, oldVertex_turn]
  · obtain ⟨e, he⟩ := e
    revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    simp only [truncFlip, truncNext]
    have hn : (stage v h).next e = turn n (reverse n e) := rfl
    split
    · show oldVertex v ((stage v h).rot ((stage v h).next e)) = _
      rw [hn]
      show oldVertex v (turn n (turn n (reverse n e))) = _
      rw [oldVertex_turn, oldVertex_turn, oldVertex_reverse_of_bridge h he]
      rfl
    · show oldVertex v ((stage v h).next e) = _
      rw [hn, oldVertex_turn, oldVertex_reverse_of_bridge h he]
      rfl
  · obtain ⟨e, he⟩ := e
    revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    show oldVertex v (turn n (turn n e)) = oldVertex v e
    rw [oldVertex_turn, oldVertex_turn]
  · obtain ⟨e, he⟩ := e
    revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    have hff : reverse n (reverse n e) = e := (stage v h).flip_flip e
    have := oldVertex_reverse_of_bridge h (d := reverse n e)
      (((isTruncatable_boundaryBridge h).flip e).trans he)
    rw [hff] at this
    exact this.symm

variable (v) in
/-- The vertices met along the rim of the region of a named dart after truncation. -/
def rimVertices (h : IsStageData v) :
    (stage v h).TruncDart (boundaryBridge v) → Finset V
  | .old (d : Fin (n * 36)) => regionVertices d
  | .side e => edgeVertices e.1
  | .across e => edgeVertices e.1
  | .back e => regionVertices (turn n (turn n e.1))
where
  /-- The vertices of the region of an old dart. -/
  regionVertices (d : Fin (n * 36)) : Finset V :=
    match region (dartEquiv n d).2 with
    | .triangle a => {v (dartEquiv n d).1 a}
    | .hexagon a => faceSet v ((dartEquiv n d).1, a)
  /-- The ends of the edge of an old dart. -/
  edgeVertices (d : Fin (n * 36)) : Finset V :=
    {v (dartEquiv n d).1 (dartEquiv n d).2.1, v (dartEquiv n d).1 (farEnd (dartEquiv n d).2)}

/-- The vertices along a rim are the same from each of its darts. -/
theorem rimVertices_truncNext (h : IsStageData v)
    (u : (stage v h).TruncDart (boundaryBridge v)) :
    rimVertices v h (truncNext (isTruncatable_boundaryBridge h) u) = rimVertices v h u := by
  have hnext : ∀ d : Fin (n * 36), rimVertices.regionVertices v (turn n (reverse n d)) =
      rimVertices.regionVertices v d := fun d => by
    simp only [rimVertices.regionVertices, dartEquiv_lift, region_rot_flip]
  rcases u with d | e | e | e
  · revert d
    show ∀ d : Fin (n * 36), _
    intro d
    simp only [truncNext]
    split
    · show rimVertices.regionVertices v (turn n (turn n (turn n (turn n (reverse n d))))) = _
      rw [show turn n (turn n (turn n (turn n (reverse n d)))) = turn n (reverse n d) from
        (stage v h).rot_rot_rot _]
      exact hnext d
    · exact hnext d
  · rfl
  · obtain ⟨e, he⟩ := e
    revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    show rimVertices.edgeVertices v (reverse n e) = rimVertices.edgeVertices v e
    simp only [boundaryBridge, decide_eq_true_eq, dartEquiv_lift] at he
    obtain ⟨f₁, f₂, -⟩ := flip_of_long _ (long_of_glued_glued h he.1 he.2.1).1
    simp only [rimVertices.edgeVertices, dartEquiv_lift, f₁, f₂, Finset.pair_comm]
  · rfl

/-- The tail of a dart is among the vertices of its rim. -/
theorem truncVertex_mem_rimVertices (h : IsStageData v)
    (u : (stage v h).TruncDart (boundaryBridge v)) :
    (truncVertex v h u).2 ∈ rimVertices v h u := by
  have hold : ∀ d : Fin (n * 36), (oldVertex v d).2 ∈ rimVertices.regionVertices v d := by
    intro d
    simp only [oldVertex, rimVertices.regionVertices]
    cases hr : region (dartEquiv n d).2 with
    | triangle a => simp [fst_eq_of_region_eq_triangle _ _ hr]
    | hexagon a =>
      exact Finset.mem_image_of_mem _
        (Finset.mem_erase.2 ⟨(ne_of_region_eq_hexagon _ _ hr).1, Finset.mem_univ _⟩)
  rcases u with d | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact hold d
  · simp [truncVertex, rimVertices, rimVertices.edgeVertices]
  · simp [truncVertex, rimVertices, rimVertices.edgeVertices]
  · revert e
    show ∀ (e : Fin (n * 36)) (_ : boundaryBridge v e = true), _
    intro e he
    have := hold (turn n (turn n e))
    rw [oldVertex_turn, oldVertex_turn] at this
    exact this

/-- The vertices along the rim of a lake lie in a face without partner. -/
theorem exists_face_of_truncKind (h : IsStageData v)
    {u : (stage v h).TruncDart (boundaryBridge v)} (hu : truncKind u = .lake) :
    ∃ p, partner v p = none ∧ rimVertices v h u ⊆ faceSet v p := by
  have hold : ∀ d : Fin (n * 36), kindOf v (dartEquiv n d) = .lake →
      ∃ p, partner v p = none ∧ rimVertices.regionVertices v d ⊆ faceSet v p := by
    intro d hd
    simp only [rimVertices.regionVertices]
    cases hr : region (dartEquiv n d).2 with
    | triangle a =>
      simp only [kindOf, hr] at hd
      split at hd
      · next hb =>
        obtain ⟨p, hp, hm⟩ := hb
        exact ⟨p, hp, Finset.singleton_subset_iff.2 hm⟩
      · exact absurd hd (by simp)
    | hexagon a =>
      refine ⟨_, ?_, subset_rfl⟩
      simp only [kindOf, hr] at hd
      split at hd
      · exact absurd hd (by simp)
      · next hp => simpa using hp
  have hedge : ∀ d : Fin (n * 36), boundaryBridge v d = true →
      ∃ p, partner v p = none ∧ rimVertices.edgeVertices v d ⊆ faceSet v p := by
    intro d hd
    simp only [boundaryBridge, decide_eq_true_eq] at hd
    obtain ⟨p, hp, h₁, h₂⟩ := hd.2.2
    exact ⟨p, hp, Finset.insert_subset_iff.2 ⟨h₁, Finset.singleton_subset_iff.2 h₂⟩⟩
  rcases u with d | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact hold d hu
  · exact hedge e he
  · exact hedge e he
  · exact hold _ hu

end Stage

namespace IsStageData

variable (h : IsStageData v)

/-- The tetrahedron of a dart. -/
def cellIndex (u : Fin h.start.size) : Fin n :=
  (truncVertex v h ((truncEquiv (C := stage v h) (boundaryBridge v)).symm u)).1

/-- The vertex of the tetrahedra at the tail of a dart. -/
def cornerVertex (u : Fin h.start.size) : V :=
  (truncVertex v h ((truncEquiv (C := stage v h) (boundaryBridge v)).symm u)).2

/-- The corner vertex is a vertex of the tetrahedron. -/
theorem exists_cornerVertex_eq (u : Fin h.start.size) :
    ∃ a, h.cornerVertex u = v (h.cellIndex u) a := by
  unfold cornerVertex cellIndex
  rcases (truncEquiv (C := stage v h) (boundaryBridge v)).symm u with d | e | e | e <;>
    exact ⟨_, rfl⟩

/-- The darts at a tail have one tetrahedron and one vertex. -/
theorem truncVertex_rot (u : Fin h.start.size) :
    h.cornerVertex (h.start.rot u) = h.cornerVertex u ∧
      h.cellIndex (h.start.rot u) = h.cellIndex u := by
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  have e := truncVertex_truncNext_truncFlip h w
  unfold cornerVertex cellIndex
  rw [show h.start.rot (truncEquiv _ w) = _ from truncate_rot _ w]
  simp only [symm_apply_apply, e, and_self]

/-- The vertex is that of the whole corner. -/
theorem cornerVertex_rot (u : Fin h.start.size) :
    h.cornerVertex (h.start.rot u) = h.cornerVertex u :=
  (h.truncVertex_rot u).1

/-- The tetrahedron is that of the whole cell. -/
theorem cellIndex_eq_of_cellSetoid {u u' : Fin h.start.size} (hu : h.start.cellSetoid u u') :
    h.cellIndex u' = h.cellIndex u := by
  refine ((StateCircles.circleSetoid_le (r := Setoid.ker h.cellIndex)
    (fun x => (h.truncVertex_rot x).2.symm) fun x => ?_) hu).symm
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective x
  show h.cellIndex _ = h.cellIndex _
  unfold cellIndex
  rw [show h.start.flip (truncEquiv _ w) = _ from truncate_flip _ w]
  simp only [symm_apply_apply]
  rcases w with d | e | e | e
  · by_cases hd : boundaryBridge v d = true
    · simp only [truncFlip, hd, dite_true]; rfl
    · simp only [truncFlip, hd]
      revert d
      show ∀ d : Fin (n * 36), _
      exact fun d _ => (congrArg Prod.fst (dartEquiv_lift TruncatedTetrahedron.flip d)).symm
  · rfl
  · rfl
  · rfl

/-- After the reversed dart of a glued region comes the same vertex. -/
theorem cornerVertex_next_glue {u : Fin h.start.size} (hu : h.start.kind u = .glued) :
    h.cornerVertex (h.start.next (h.start.glue u)) = h.cornerVertex u := by
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  rw [show h.start.kind (truncEquiv _ w) = _ from truncate_kind _ w] at hu
  have hE := isTruncatable_boundaryBridge h
  rcases w with d | e | e | e
  · have hg := truncNext_old_of_glued hE
      (show (stage v h).kind ((stage v h).glue d) = .glued from ((stage v h).kind_glue d).trans hu)
    unfold cornerVertex
    rw [show h.start.glue (truncEquiv _ (TruncDart.old d)) = _ from truncate_glue _ _,
      show h.start.next (truncEquiv _ _) = _ from truncate_next _ _]
    simp only [symm_apply_apply, truncGlue, hg]
    revert d
    show ∀ d : Fin (n * 36), _
    intro d hd _
    show (oldVertex v (turn n (reverse n (gluePerm h d)))).2 = (oldVertex v d).2
    rw [oldVertex_turn]
    simp only [truncKind] at hd
    obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hd
    simp only [oldVertex, dartEquiv_lift, dartEquiv_gluePerm,
      (glueFun_of_matched h hr e).2.1, ← mapDart_flip]
    rw [show TruncatedTetrahedron.flip (TruncatedTetrahedron.flip _) = _ from
      flipFun_flipFun _, (ends_mapDart (matchPerm h e) _).1]
    exact (matchFun_spec h e (ne_of_region_eq_hexagon _ _ hr).1).2
  · simp [truncKind] at hu
  · simp [truncKind] at hu
  · exact absurd hu (hE.third e.1 e.2)

/-- The corner vertex is constant on the vertices of the complex. -/
theorem cornerVertex_eq_of_vertexSetoid {u u' : Fin h.start.size}
    (hu : h.start.vertexSetoid u u') : h.cornerVertex u' = h.cornerVertex u := by
  induction hu with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨hk, rfl⟩
    · exact h.cornerVertex_rot x
    · exact h.cornerVertex_next_glue hk
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- A lake lies over a face without partner. -/
theorem exists_face_of_lake {u : Fin h.start.size} (hu : h.start.kind u = .lake) :
    ∃ p, partner v p = none ∧
      ∀ e, h.start.SameRegion u e → h.cornerVertex e ∈ faceSet v p := by
  obtain ⟨p, hp, hsub⟩ := exists_face_of_truncKind h
    (u := (truncEquiv (C := stage v h) (boundaryBridge v)).symm u) hu
  refine ⟨p, hp, fun e he => hsub ?_⟩
  obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
  have key : rimVertices v h ((truncEquiv (C := stage v h) (boundaryBridge v)).symm
      ((h.start.next ^ k) u)) =
        rimVertices v h ((truncEquiv (C := stage v h) (boundaryBridge v)).symm u) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨w, hw⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective
        ((h.start.next ^ k) u)
      rw [← ih ⟨k, by simp⟩, pow_succ', Perm.mul_apply, ← hw,
        show h.start.next (truncEquiv _ w) = _ from truncate_next _ w]
      simp only [symm_apply_apply, rimVertices_truncNext]
  rw [← key]
  exact truncVertex_mem_rimVertices h _

end IsStageData

end NormalSurfaces.Knottedness
