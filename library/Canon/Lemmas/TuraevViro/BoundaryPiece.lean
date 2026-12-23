import Canon.Lemmas.StringNet.Mirror
import Canon.TuraevViro.StateSumInvariant

/-!
# A surface as a part of the boundary of a 3-manifold

A combinatorial map whose darts are free sides of a combinatorial 3-manifold, compatibly with the
steps along the 2-cells, has its faces, first sides and words of labels among those of the
boundary.

## Main definitions

* `TuraevViro.BoundaryPiece`: such an embedding, with `face`, `base` and `orientation`.

## Main results

* `TuraevViro.BoundaryPiece.word_eq`: the words of labels agree.
-/

universe v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet Function

/-- A combinatorial map `N` drawn as a part of the boundary of `M`: an injection of the darts into
the free sides that keeps the steps along 2-cells and, up to the oriented edge, the flips. -/
def BoundaryPiece (M : CombinatorialThreeManifold) {D V E F : Type} [Finite D]
    (N : CombinatorialMapB D V E F) : Type :=
  {side : D → M.FreeDart // Injective side ∧
    (∀ d, (side ((N.rot⁻¹ * N.flip) d)).1 = M.toCellGluing.step (side d).1) ∧
    ∀ d, Relation.EqvGen M.toCellGluing.SameDirection (side (N.flip d)).1
      (M.toCellGluing.flip (side d).1)}

namespace CombinatorialThreeManifold

variable (M : CombinatorialThreeManifold)

/-- An orientation is constant along oriented edges. -/
theorem EdgeOrientation.eq_of_eqvGen {M : CombinatorialThreeManifold} (o : M.EdgeOrientation)
    {d d' : Σ p, M.Dart p} (h : Relation.EqvGen M.toCellGluing.SameDirection d d') :
    o.1 d = o.1 d' := by
  induction h with
  | rel x y h =>
    obtain ⟨hx, rfl⟩ := h
    rw [o.2.1, o.2.2 x hx, Bool.not_not]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- An oriented edge lies over one edge. -/
theorem edgeOf_eq_of_eqvGen {d d' : Σ p, M.Dart p}
    (h : Relation.EqvGen M.toCellGluing.SameDirection d d') :
    M.toCellGluing.edgeOf d = M.toCellGluing.edgeOf d' := by
  induction h with
  | rel x y h =>
    obtain ⟨hx, rfl⟩ := h
    rw [M.edgeOf_flip, M.edgeOf_glue hx]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Every free 2-cell is the cell of a free side. -/
theorem exists_base_dart (t : M.BoundaryFace) :
    ∃ x : M.FreeDart, M.toCellGluing.faceOf x.1 = t.1 := by
  obtain ⟨d, hd⟩ := (M.sphere t.1.1).face_surjective t.1.2
  exact ⟨⟨⟨t.1.1, d⟩, t.2 _ (congrArg (Sigma.mk t.1.1) hd)⟩, congrArg (Sigma.mk t.1.1) hd⟩

end CombinatorialThreeManifold

namespace BoundaryPiece

variable {M : CombinatorialThreeManifold} {D V E F : Type} [Finite D]
  {N : CombinatorialMapB D V E F} (P : BoundaryPiece M N)

/-- The free side on which a dart lies. -/
def side : D → M.FreeDart :=
  P.1

/-- Distinct darts lie on distinct sides. -/
theorem injective : Injective P.side :=
  P.2.1

/-- Steps along faces are steps along free 2-cells. -/
theorem step : ∀ d, (P.side ((N.rot⁻¹ * N.flip) d)).1 = M.toCellGluing.step (P.side d).1 :=
  P.2.2.1

/-- The two darts of an edge run along one edge of the manifold in opposite directions. -/
theorem flip_class : ∀ d, Relation.EqvGen M.toCellGluing.SameDirection (P.side (N.flip d)).1
    (M.toCellGluing.flip (P.side d).1) :=
  P.2.2.2

/-- Steps agree. -/
theorem step_iterate (j : ℕ) (d : D) :
    (⇑M.toCellGluing.step)^[j] (P.side d).1 = (P.side ((⇑(N.rot⁻¹ * N.flip))^[j] d)).1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', ih, P.step]

/-- Two darts have one face exactly when their sides have one free 2-cell. -/
theorem faceOf_eq_iff (d d' : D) :
    M.toCellGluing.faceOf (P.side d).1 = M.toCellGluing.faceOf (P.side d').1 ↔
      N.face d = N.face d' := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := M.exists_step_iterate_of_faceOf_eq h
    rw [P.step_iterate] at hj
    rw [← P.injective (Subtype.ext hj), N.face_eq_iff, Equiv.Perm.iterate_eq_pow]
    exact Equiv.Perm.sameCycle_pow_right.2 .rfl
  · intro h
    obtain ⟨j, hj⟩ := ((N.face_eq_iff d d').1 h).exists_nat_pow_eq
    rw [← hj, ← Equiv.Perm.iterate_eq_pow, ← P.step_iterate, M.faceOf_step_iterate]

/-- The free 2-cell of a face. -/
noncomputable def face (f : F) : M.BoundaryFace :=
  ⟨M.toCellGluing.faceOf (P.side (surjInv N.face_surjective f)).1, fun _ hd =>
    mt (M.isInterior_congr hd).1 (P.side _).2⟩

/-- The free 2-cell of the face of a dart. -/
theorem face_apply (d : D) : (P.face (N.face d)).1 = M.toCellGluing.faceOf (P.side d).1 :=
  (P.faceOf_eq_iff _ d).2 (surjInv_eq N.face_surjective _)

/-- Distinct faces are distinct free 2-cells. -/
theorem face_injective : Injective P.face := fun f f' h => by
  have h' := (P.faceOf_eq_iff _ _).1 (congrArg Subtype.val h)
  rwa [surjInv_eq N.face_surjective, surjInv_eq N.face_surjective] at h'

/-- Every face has a dart on the first side of its free 2-cell. -/
theorem exists_base (b : M.FirstSides) (f : F) :
    ∃ d, N.face d = f ∧ (P.side d).1 = M.firstSide b (P.face f).1 := by
  obtain ⟨d₀, rfl⟩ := N.face_surjective f
  obtain ⟨j, hj⟩ := M.exists_step_iterate_of_faceOf_eq
    ((P.face_apply d₀).symm.trans (M.faceOf_firstSide b (P.face (N.face d₀)).1).symm)
  rw [P.step_iterate] at hj
  refine ⟨_, ?_, hj⟩
  rw [Equiv.Perm.iterate_eq_pow]
  exact (N.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_pow_left.2 .rfl)

/-- The first side of every face, on the first side of its free 2-cell. -/
noncomputable def base (b : M.FirstSides) : {s : F → D // ∀ f, N.face (s f) = f} :=
  ⟨fun f => (P.exists_base b f).choose, fun f => (P.exists_base b f).choose_spec.1⟩

/-- The orientation of the edges that an orientation of the edges of the manifold gives. -/
def orientation (o : M.EdgeOrientation) : Orientation N :=
  ⟨fun d => o.1 (P.side d).1, fun d =>
    (o.eq_of_eqvGen (P.flip_class d)).trans (o.2.1 (P.side d).1)⟩

/-- The boundary edge of an edge. -/
noncomputable def edge (e : E) : M.BoundaryEdge :=
  M.boundaryEdgeOf (P.side (surjInv N.edge_surjective e))

/-- The boundary edge of the edge of a dart. -/
theorem edge_apply (d : D) : P.edge (N.edge d) = M.boundaryEdgeOf (P.side d) := by
  refine Subtype.ext ?_
  rcases (N.edge_eq_iff _ d).1 (surjInv_eq N.edge_surjective (N.edge d)) with h | h
  · exact congrArg (fun x => M.toCellGluing.edgeOf (P.side x).1) h.symm
  · change M.toCellGluing.edgeOf _ = M.toCellGluing.edgeOf (P.side d).1
    nth_rw 2 [h]
    rw [M.edgeOf_eq_of_eqvGen (P.flip_class _), M.edgeOf_flip]

/-- The sides of the free 2-cell of a face are the walk along the face. -/
theorem freeSides_face (b : M.FirstSides) (f : F) :
    M.freeSides b (P.face f) = (walk N ((P.base b).1 f)).map P.side := by
  have hb : (P.side ((P.base b).1 f)).1 = M.firstSide b (P.face f).1 :=
    (P.exists_base b f).choose_spec.2
  generalize (P.base b).1 f = d at hb ⊢
  refine (List.map_injective_iff.2 Subtype.val_injective) ?_
  have h : (M.freeSides b (P.face f)).map (fun d : M.FreeDart => d.1) = M.sides b (P.face f).1 := by
    simp [CombinatorialThreeManifold.freeSides, Function.comp_def]
  refine h.trans ?_
  have hp : minimalPeriod (⇑M.toCellGluing.step) (P.side d).1 =
      minimalPeriod (⇑(N.rot⁻¹ * N.flip)) d :=
    minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
      rw [IsPeriodicPt, IsFixedPt, IsPeriodicPt, IsFixedPt, P.step_iterate]
      exact ⟨fun h => P.injective (Subtype.ext h), fun h => by rw [h]⟩
  unfold CombinatorialThreeManifold.sides
  rw [← hb, hp]
  rw [List.map_map]
  refine List.ext_getElem (by simp [walk]) fun j h₁ h₂ => ?_
  rw [List.getElem_iterate, List.getElem_map]
  simp only [Function.comp_apply, List.getElem_iterate]
  exact P.step_iterate j d

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The word of a face is the word of its free 2-cell. -/
theorem word_eq [Limits.HasZeroMorphisms C] (o : M.EdgeOrientation) (b : M.FirstSides)
    (l : M.BoundaryEdge → SimpleClass C) (f : F) :
    listObj (M.freeLabel o l) (M.freeSides b (P.face f)) =
      boundaryWord N (P.orientation o) (P.base b).1 (fun e => (l (P.edge e)).out) f := by
  rw [P.freeSides_face b f, listObj_map]
  refine congrArg (fun g => listObj g _) (funext fun d => ?_)
  exact congrArg (fun e => signed (o.1 (P.side d).1) (l e).out) (P.edge_apply d).symm

end BoundaryPiece

end TuraevViro
