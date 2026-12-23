import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.InvolutionStages
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class
import Canon.Other.Proofs.FiniteType.Wheeling.LegGluing

/-!
# Diagrams presented by arcs and glueings

A diagram is presented by a set of points with arcs and glueings if its ends are the unglued
points, its edges the joined arcs, and its vertices a given relation on the points. Two diagrams
with one presentation are isomorphic; a glueing of legs to a presented diagram is presented by
adding the arcs of the glued diagram and glueing at both stages at once.

## Main definitions

* `Canon.FiniteType.JacobiDiagram.SameVertex`, `IsBoundary`: the vertices of a diagram and the
  ends off the internal vertices, as relations on its ends.
* `Canon.FiniteType.JacobiDiagram.Presents`: the property of being presented.
-/

namespace Canon.FiniteType.JacobiDiagram

variable {X : Skeleton} {C C' : Type*}

/-- Two ends lie at one internal vertex. -/
def SameVertex (D : JacobiDiagram X C) (a b : D.Ends) : Prop :=
  ∃ w i j, a = vertexEnd w i ∧ b = vertexEnd w j

/-- An end that is not at an internal vertex. -/
def IsBoundary (D : JacobiDiagram X C) (a : D.Ends) : Prop :=
  a.isRight

/-- A boundary end is a vertex on the skeleton or a leg. -/
theorem isBoundary_iff {D : JacobiDiagram X C} {a : D.Ends} :
    D.IsBoundary a ↔ ∃ b, a = .inr b :=
  Sum.isRight_iff

variable {α : Type*} [Fintype α] [DecidableEq α] {ι g : Equiv.Perm α}
  (hι : Function.Involutive ι) (hg : Function.Involutive g)

/-- The ends of `E` are the unglued points by `f`, its edges the joined arcs, its vertices the
relation `V`, and its other ends the unglued points of `B`. -/
structure Presents (V : α → α → Prop) (B : α → Prop) (E : JacobiDiagram X C) (f : E.Ends → α) :
    Prop where
  injective : Function.Injective f
  unglued : ∀ a, g (f a) = f a
  exists_end : ∀ x, g x = x → ∃ a, f a = x
  mate : ∀ a, f (E.mate a) = glueArcs hι hg ⟨f a, unglued a⟩
  vertex : ∀ a b, V (f a) (f b) ↔ E.SameVertex a b
  vertex_unglued : ∀ x y, V x y → g x = x ∧ g y = y
  boundary : ∀ a, B (f a) ↔ E.IsBoundary a

variable {V : α → α → Prop} {B : α → Prop}

/-- A presented diagram has no closed component, and no chain of glueings is closed, exactly if
every point reaches the boundary. -/
theorem Presents.glueReachesBoundary_iff {E : JacobiDiagram X C} {f : E.Ends → α}
    (hP : Presents hι hg V B E f) :
    GlueReachesBoundary ι g V B ↔
      E.HasNoClosedComponent ∧ ∀ x, ∃ y, g y = y ∧ GlueConn ι g x y := by
  constructor
  · intro H
    refine ⟨hasNoClosedComponent_iff.2 fun a ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨b, hb, hgb, hab⟩ := H (f a)
      obtain ⟨e, rfl⟩ := hP.exists_end b hgb
      obtain ⟨e', rfl⟩ := isBoundary_iff.1 ((hP.boundary e).1 hb)
      -- an unglued point in the component of `f c` is an end reached from `c`
      have ends : ∀ c d, GlueConn ι g (f c) (f d) → E.Reach c d := by
        intro c d hcd
        rcases GlueConn.eq_or_eq_glueEnd hι hg (a := ⟨f c, hP.unglued c⟩) hcd (hP.unglued d)
          with e | e
        · rw [hP.injective e]
          exact Relation.ReflTransGen.refl
        · rw [show d = E.mate c from hP.injective (e.trans (hP.mate c).symm)]
          exact reach_mate c
      refine ⟨e', ?_⟩
      suffices key : ∀ y, GlueReach ι g V y (f (.inr e')) → ∀ c, GlueConn ι g (f c) y →
          E.Reach c (.inr e') from key _ hab a Relation.ReflTransGen.refl
      intro y hy
      induction hy using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun c hc ↦ ends c _ hc
      | @head y z hyz _ ih =>
        intro c hc
        rcases hyz with hs | hv
        · exact ih c (hc.trans (GlueConn.step hs))
        · obtain ⟨hy, hz⟩ := hP.vertex_unglued _ _ hv
          obtain ⟨d, rfl⟩ := hP.exists_end y hy
          obtain ⟨d', rfl⟩ := hP.exists_end z hz
          exact (ends c d hc).trans (Relation.ReflTransGen.head (Or.inr ((hP.vertex d d').1 hv))
            (ih d' Relation.ReflTransGen.refl))
    · obtain ⟨b, -, hgb, hxb⟩ := H x
      induction hxb using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨b, hgb, Relation.ReflTransGen.refl⟩
      | @head y z hyz _ ih =>
        obtain ⟨w, hw, hzw⟩ := ih
        rcases hyz with hs | hv
        · exact ⟨w, hw, (GlueConn.step hs).trans hzw⟩
        · exact ⟨y, (hP.vertex_unglued _ _ hv).1, Relation.ReflTransGen.refl⟩
  · rintro ⟨hE, hx⟩ x
    obtain ⟨y, hy, hxy⟩ := hx x
    obtain ⟨a, rfl⟩ := hP.exists_end y hy
    obtain ⟨b, hab⟩ := hE.reachesBoundary a
    refine ⟨f (.inr b), (hP.boundary _).2 (isBoundary_iff.2 ⟨b, rfl⟩), hP.unglued _,
      GlueReach.trans hxy.reach ?_⟩
    refine Relation.ReflTransGen.rec ?_ (fun {c d} _ hcd ih ↦ ih.trans ?_) hab
    · exact Relation.ReflTransGen.refl
    · rcases hcd with rfl | hv
      · rw [hP.mate c]
        exact (glueConn_glueEnd hι hg ⟨f c, hP.unglued c⟩).reach
      · exact Relation.ReflTransGen.single (Or.inr ((hP.vertex c d).2 hv))

/-- Relabellings of vertices, rotations and legs that match two presentations give an
isomorphism. -/
def Presents.iso {E E' : JacobiDiagram X C} {f : E.Ends → α} {f' : E'.Ends → α}
    (hP : Presents hι hg V B E f) (hP' : Presents hι hg V B E' f')
    (σ : Fin E.numVertices ≃ Fin E'.numVertices) (r : Fin E.numVertices → Fin 3)
    (hk : E.numPoints = E'.numPoints) (τ : Fin E.numLegs ≃ Fin E'.numLegs)
    (hc : ∀ j, E'.colour (τ j) = E.colour j)
    (h : ∀ a, f' (relabelEnd σ r hk (fun x => (1 : Equiv.Perm (Fin (E.numPoints x)))) τ a) =
      f a) : E.Iso E' where
  vertexEquiv := σ
  rotation := r
  numPoints_eq := hk
  pointPerm _ := 1
  isRenumbering := X.isRenumbering_one
  legEquiv := τ
  colour_comp := hc
  mate_comm a := hP'.injective <| by
    rw [h, hP.mate, hP'.mate]
    exact congrArg (fun p ↦ (glueArcs hι hg p : α)) (Subtype.ext (h a).symm)

/-- A diagram presents itself, with its edges as arcs and nothing glued. -/
theorem presents_self (D : JacobiDiagram X C) :
    Presents (ι := Function.Involutive.toPerm D.mate D.mate_involutive)
      (Function.Involutive.toPerm_involutive _) (g := Equiv.refl _) (fun _ ↦ rfl)
      D.SameVertex D.IsBoundary D id where
  injective := Function.injective_id
  unglued _ := rfl
  exists_end x _ := ⟨x, rfl⟩
  mate a := by
    refine (congrArg Subtype.val (glueEnd_eq_of_forall
      (Function.Involutive.toPerm_involutive _) (fun _ ↦ rfl)
      (a := (⟨a, rfl⟩ : {x // Equiv.refl D.Ends x = x})) (k := 0) (b := D.mate a) rfl (by simp)
      fun j hj ↦ absurd hj (Nat.not_lt_zero j))).symm
  vertex _ _ := Iff.rfl
  vertex_unglued _ _ _ := ⟨rfl, rfl⟩
  boundary _ := Iff.rfl

variable {W : JacobiDiagram (Skeleton.circles 0) C'} {D : JacobiDiagram X C}
  (s : Fin W.numLegs ↪ Fin D.numLegs)

/-- The vertices of two diagrams side by side. -/
abbrev pairVertex (W : JacobiDiagram (Skeleton.circles 0) C') (D : JacobiDiagram X C) :
    W.Ends ⊕ D.Ends → W.Ends ⊕ D.Ends → Prop :=
  Sum.LiftRel W.SameVertex D.SameVertex

/-- The boundary of two diagrams side by side. -/
abbrev pairBoundary (W : JacobiDiagram (Skeleton.circles 0) C') (D : JacobiDiagram X C) :
    W.Ends ⊕ D.Ends → Prop :=
  Sum.elim W.IsBoundary D.IsBoundary

/-- A glued diagram is presented by its free ends among those of both diagrams. -/
theorem presents_glueLegs :
    Presents (arcs_involutive W D) (gluing_involutive W D s) (pairVertex W D) (pairBoundary W D)
      (glueLegs W D s) fun a ↦ (freeEnds W D s a : W.Ends ⊕ D.Ends) where
  injective := Subtype.val_injective.comp (freeEnds W D s).injective
  unglued a := (freeEnds W D s a).2
  exists_end x hx := ⟨(freeEnds W D s).symm ⟨x, hx⟩, by simp⟩
  mate a := congrArg Subtype.val ((freeEnds W D s).apply_symm_apply _)
  vertex a b := by
    constructor
    · intro h
      have key : ∀ (a : (glueLegs W D s).Ends) (w : Fin W.numVertices) (i : Fin 3),
          (freeEnds W D s a : W.Ends ⊕ D.Ends) = .inl (vertexEnd w i) →
          a = vertexEnd (w.castAdd D.numVertices) i := fun a w i e ↦ by
        refine (freeEnds W D s).injective (Subtype.ext (e.trans ?_))
        simp [freeEnds]
      have key' : ∀ (a : (glueLegs W D s).Ends) (w : Fin D.numVertices) (i : Fin 3),
          (freeEnds W D s a : W.Ends ⊕ D.Ends) = .inr (vertexEnd w i) →
          a = vertexEnd (w.natAdd W.numVertices) i := fun a w i e ↦ by
        refine (freeEnds W D s).injective (Subtype.ext (e.trans ?_))
        simp [freeEnds]
      generalize hx : (freeEnds W D s a : W.Ends ⊕ D.Ends) = x at h
      generalize hy : (freeEnds W D s b : W.Ends ⊕ D.Ends) = y at h
      cases h with
      | inl h =>
        obtain ⟨w, i, j, rfl, rfl⟩ := h
        exact ⟨_, i, j, key a w i hx, key b w j hy⟩
      | inr h =>
        obtain ⟨w, i, j, rfl, rfl⟩ := h
        exact ⟨_, i, j, key' a w i hx, key' b w j hy⟩
    · rintro ⟨w, i, j, rfl, rfl⟩
      refine Fin.addCases (fun w ↦ ?_) (fun w ↦ ?_) w
      · simp only [freeEnds, Equiv.coe_fn_mk, Fin.addCases_left]
        exact .inl ⟨w, i, j, rfl, rfl⟩
      · simp only [freeEnds, Equiv.coe_fn_mk, Fin.addCases_right]
        exact .inr ⟨w, i, j, rfl, rfl⟩
  vertex_unglued x y h := by
    cases h with
    | inl h => obtain ⟨w, i, j, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
    | inr h => obtain ⟨w, i, j, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  boundary a := by
    rcases a with ⟨w, i⟩ | p | j
    · refine Fin.addCases (fun w ↦ ?_) (fun w ↦ ?_) w <;>
        simp [freeEnds, IsBoundary]
    · exact Iff.rfl
    · exact Iff.rfl

/-- A glueing keeps a leg in every component exactly if every point of the two diagrams reaches
an unglued end off the vertices. -/
theorem isGluingWithLegs_iff :
    IsGluingWithLegs W D s ↔ GlueReachesBoundary (arcs W D) (gluing W D s) (pairVertex W D)
      (pairBoundary W D) := by
  rw [(presents_glueLegs s).glueReachesBoundary_iff]
  refine ⟨fun h ↦ ⟨h.2, fun x ↦ ?_⟩, fun h ↦ ⟨fun a _ ↦ ?_, h.1⟩⟩
  · by_cases hx : gluing W D s x = x
    · exact ⟨x, hx, Relation.ReflTransGen.refl⟩
    · obtain ⟨b, hb, hbx⟩ := h.1 x hx
      exact ⟨b, hb, GlueConn.symm (arcs_involutive W D) (gluing_involutive W D s) hbx⟩
  · obtain ⟨b, hb, hab⟩ := h.2 a
    exact ⟨b, hb, GlueConn.symm (arcs_involutive W D) (gluing_involutive W D s) hab⟩

section Stage

variable {f : D.Ends → α} (hP : Presents hι hg V B D f)

include hP in
/-- The ends of `W` and `D` are the points left unglued when `W` is put beside a presentation of
`D`. -/
theorem stageEnds_bijective : Function.Bijective
    (fun x : W.Ends ⊕ D.Ends ↦ (⟨Sum.map id f x, by
      rcases x with x | x
      · rfl
      · exact congrArg Sum.inr (hP.unglued x)⟩ :
      {y : W.Ends ⊕ α // Equiv.sumCongr (Equiv.refl W.Ends) g y = y})) := by
  refine ⟨fun x y h ↦ (Sum.map_injective.2 ⟨Function.injective_id, hP.injective⟩)
    (congrArg Subtype.val h), ?_⟩
  rintro ⟨x | x, hx⟩
  · exact ⟨.inl x, rfl⟩
  · obtain ⟨a, rfl⟩ := hP.exists_end x (Sum.inr_injective hx)
    exact ⟨.inr a, rfl⟩

/-- The arcs of `W` beside those of a presentation. -/
def stageArcs (W : JacobiDiagram (Skeleton.circles 0) C') (ι : Equiv.Perm α) :
    Equiv.Perm (W.Ends ⊕ α) :=
  Equiv.sumCongr (Function.Involutive.toPerm W.mate W.mate_involutive) ι

set_option synthInstance.maxSize 512 in
/-- Equality of ends beside the points of a presentation is decidable. -/
instance instDecidableEqStage : DecidableEq (W.Ends ⊕ α) :=
  inferInstanceAs (DecidableEq (W.Ends ⊕ α))

omit [Fintype α] [DecidableEq α] in
include hι in
/-- The arcs of both stages form an involution. -/
theorem stageArcs_involutive : Function.Involutive (stageArcs W ι) := by
  rintro (x | x)
  · exact congrArg Sum.inl (W.mate_involutive x)
  · exact congrArg Sum.inr (hι x)

omit [Fintype α] [DecidableEq α] in
include hg in
/-- A glueing with the identity beside it is an involution. -/
theorem sumCongr_refl_involutive :
    Function.Involutive (Equiv.sumCongr (Equiv.refl W.Ends) g) := by
  rintro (x | x)
  · rfl
  · exact congrArg Sum.inr (hg x)

/-- The glueing of legs of `W`, carried to the points left unglued by the presentation. -/
noncomputable def stageMid :
    Equiv.Perm {y : W.Ends ⊕ α // Equiv.sumCongr (Equiv.refl W.Ends) g y = y} :=
  (Equiv.ofBijective _ (stageEnds_bijective hι hg hP)).permCongr (gluing W D s)

/-- The carried glueing at the place of an end. -/
theorem stageMid_apply (x : W.Ends ⊕ D.Ends) :
    stageMid hι hg s hP (Equiv.ofBijective _ (stageEnds_bijective hι hg hP) x) =
      Equiv.ofBijective _ (stageEnds_bijective hι hg hP) (gluing W D s x) :=
  congrArg (fun y ↦ Equiv.ofBijective _ (stageEnds_bijective hι hg hP) (gluing W D s y))
    (Equiv.symm_apply_apply _ x)

/-- The carried glueing is an involution. -/
theorem stageMid_involutive : Function.Involutive (stageMid hι hg s hP) := fun x ↦ by
  simp only [stageMid, Equiv.permCongr_apply, Equiv.symm_apply_apply, gluing_involutive W D s _,
    Equiv.apply_symm_apply]

/-- The glueing of legs of `W` added to that of a presentation. -/
noncomputable def stageGluing : Equiv.Perm (W.Ends ⊕ α) :=
  extendGluing (sumCongr_refl_involutive hg) (stageMid_involutive hι hg s hP)

/-- The glueing of both stages is an involution. -/
theorem stageGluing_involutive : Function.Involutive (stageGluing hι hg s hP) :=
  extendGluing_involutive _ _

/-- On the places of ends the glueing of both stages is that of legs. -/
theorem stageGluing_map (x : W.Ends ⊕ D.Ends) :
    stageGluing hι hg s hP (Sum.map id f x) = Sum.map id f (gluing W D s x) := by
  refine (extendGluing_coe (sumCongr_refl_involutive hg) (stageMid_involutive hι hg s hP)
    (Equiv.ofBijective _ (stageEnds_bijective hι hg hP) x)).trans ?_
  rw [stageMid, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- Points glued by the presentation stay glued as before. -/
theorem stageGluing_inr {x : α} (hx : g x ≠ x) :
    stageGluing hι hg s hP (.inr x) = .inr (g x) :=
  extendGluing_of_ne _ _ fun e ↦ hx (Sum.inr_injective e)

variable (hne : ∀ x, ι x ≠ x)

include hP hne in
/-- Joining arcs beside `W` leaves the arcs of `W` and gives the edges of `D`. -/
theorem glueArcs_stageEnds (x : W.Ends ⊕ D.Ends) :
    Equiv.ofBijective _ (stageEnds_bijective (W := W) hι hg hP) (arcs W D x) =
      glueArcs (stageArcs_involutive (W := W) hι) (sumCongr_refl_involutive hg)
        (Equiv.ofBijective _ (stageEnds_bijective hι hg hP) x) := by
  refine Subtype.ext ?_
  rcases x with x | x
  · refine ((glueArcs_sum_inl (Function.Involutive.toPerm_involutive W.mate_involutive)
      (fun _ ↦ rfl) (stageArcs_involutive hι) (sumCongr_refl_involutive hg) W.mate_ne
      ⟨x, rfl⟩).trans ?_).symm
    exact congrArg Sum.inl ((presents_self W).mate x).symm
  · refine ((glueArcs_sum_inr hι hg (stageArcs_involutive hι) (sumCongr_refl_involutive hg) hne
      ⟨f x, hP.unglued x⟩).trans ?_).symm
    exact congrArg Sum.inr (hP.mate x).symm

include hP hne in
/-- Glueing legs to a presented diagram is presented by glueing at both stages at once. -/
theorem presents_stage :
    Presents (stageArcs_involutive (W := W) hι) (stageGluing_involutive hι hg s hP)
      (Sum.LiftRel W.SameVertex V) (Sum.elim W.IsBoundary B) (glueLegs W D s)
      (fun a ↦ Sum.map id f (freeEnds W D s a)) where
  injective := (Sum.map_injective.2 ⟨Function.injective_id, hP.injective⟩).comp
    (presents_glueLegs s).injective
  unglued a := (stageGluing_map hι hg s hP _).trans (congrArg _ (freeEnds W D s a).2)
  exists_end x hx := by
    have hx₁ : Equiv.sumCongr (Equiv.refl W.Ends) g x = x := by
      rcases x with x | x
      · rfl
      · by_contra e
        have hgx : g x ≠ x := fun e' ↦ e (congrArg Sum.inr e')
        exact hgx (Sum.inr_injective ((stageGluing_inr hι hg s hP hgx).symm.trans hx))
    obtain ⟨y, hy⟩ := (stageEnds_bijective hι hg hP).2 ⟨x, hx₁⟩
    have hy' : Sum.map id f y = x := congrArg Subtype.val hy
    subst hy'
    obtain ⟨a, ha⟩ := (presents_glueLegs s).exists_end y
      ((Sum.map_injective.2 ⟨Function.injective_id, hP.injective⟩)
        ((stageGluing_map hι hg s hP y).symm.trans hx))
    exact ⟨a, congrArg (Sum.map id f) ha⟩
  mate a := by
    let e := Equiv.ofBijective _ (stageEnds_bijective (W := W) hι hg hP)
    set y := freeEnds W D s a with hy
    have hfix : stageMid hι hg s hP (e y.1) = e y.1 :=
      (stageMid_apply hι hg s hP y.1).trans (congrArg e y.2)
    refine Eq.trans ?_ (glueArcs_stages (stageArcs_involutive hι)
      (stageGluing_involutive hι hg s hP) (sumCongr_refl_involutive hg)
      (stageMid_involutive hι hg s hP) (fun x hx ↦ extendGluing_of_ne _ _ hx)
      (fun x ↦ extendGluing_coe _ _ x) (fun x ↦ ?_) ⟨e y.1, hfix⟩).symm
    · refine Eq.trans ?_ (congrArg Subtype.val (glueArcs_map (arcs_involutive W D)
        (gluing_involutive W D s)
        (ι' := glueArcs (stageArcs_involutive hι) (sumCongr_refl_involutive hg))
        (glueEnd_involutive (stageArcs_involutive hι) (sumCongr_refl_involutive hg))
        (stageMid_involutive hι hg s hP) e (glueArcs_stageEnds hι hg hP hne)
        (fun z ↦ (stageMid_apply hι hg s hP z).symm) y)).symm
      exact congrArg (Sum.map id f) ((presents_glueLegs s).mate a)
    · rcases x with x | x
      · exact fun e ↦ W.mate_ne x (Sum.inl_injective e)
      · exact fun e ↦ hne x (Sum.inr_injective e)
  vertex a b := by
    rw [← (presents_glueLegs s).vertex]
    generalize (freeEnds W D s a : W.Ends ⊕ D.Ends) = x
    generalize (freeEnds W D s b : W.Ends ⊕ D.Ends) = y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [pairVertex, Sum.liftRel_inl_inl, Sum.liftRel_inr_inr, hP.vertex]
  vertex_unglued x y h := by
    cases h with
    | inl h =>
      obtain ⟨w, i, j, rfl, rfl⟩ := h
      exact ⟨stageGluing_map hι hg s hP (.inl (vertexEnd w i)),
        stageGluing_map hι hg s hP (.inl (vertexEnd w j))⟩
    | inr h =>
      obtain ⟨hx, hy⟩ := hP.vertex_unglued _ _ h
      obtain ⟨a, rfl⟩ := hP.exists_end _ hx
      obtain ⟨b, rfl⟩ := hP.exists_end _ hy
      obtain ⟨w, i, j, rfl, rfl⟩ := (hP.vertex a b).1 h
      exact ⟨stageGluing_map hι hg s hP (.inr (vertexEnd w i)),
        stageGluing_map hι hg s hP (.inr (vertexEnd w j))⟩
  boundary a := by
    rw [← (presents_glueLegs s).boundary]
    generalize (freeEnds W D s a : W.Ends ⊕ D.Ends) = x
    rcases x with x | x
    · exact Iff.rfl
    · exact hP.boundary x

include hP hne in
/-- After both stages every point reaches the boundary exactly if it does after the first and the
second keeps a leg in every component. -/
theorem glueReachesBoundary_stage :
    GlueReachesBoundary (stageArcs W ι) (stageGluing hι hg s hP)
        (Sum.LiftRel W.SameVertex V) (Sum.elim W.IsBoundary B) ↔
      GlueReachesBoundary ι g V B ∧ IsGluingWithLegs W D s := by
  rw [glueReachesBoundary_stages (g := stageGluing hι hg s hP) (stageArcs_involutive hι)
    (sumCongr_refl_involutive hg) (h := stageMid hι hg s hP)
    (fun x hx ↦ extendGluing_of_ne _ _ hx) (fun x ↦ extendGluing_coe _ _ x)]
  rotate_left
  · intro x y h
    cases h with
    | inl h => exact ⟨rfl, rfl⟩
    | inr h =>
      obtain ⟨hx, hy⟩ := hP.vertex_unglued _ _ h
      exact ⟨congrArg Sum.inr hx, congrArg Sum.inr hy⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := (Equiv.ofBijective _ (stageEnds_bijective hι hg hP)).surjective z
    have hx : gluing W D s x ≠ x := fun e ↦ hz ((stageMid_apply hι hg s hP x).trans (by rw [e]))
    rcases x with (w | b) | (w | b)
    · exact absurd rfl hx
    · exact rfl
    · exact absurd rfl hx
    · exact (hP.boundary _).2 rfl
  have hsecond := glueReachesBoundary_congr (Equiv.ofBijective _ (stageEnds_bijective hι hg hP))
    (ι' := glueArcs (stageArcs_involutive hι) (sumCongr_refl_involutive hg))
    (g' := stageMid hι hg s hP)
    (glueArcs_stageEnds (W := W) hι hg hP hne) (fun x ↦ (stageMid_apply hι hg s hP x).symm)
    (V := pairVertex W D) (B := pairBoundary W D)
    (V' := fun x y ↦ Sum.LiftRel W.SameVertex V x y) (B' := fun x ↦ Sum.elim W.IsBoundary B x)
    (fun x y ↦ by
      change Sum.LiftRel _ _ (Sum.map id f x) (Sum.map id f y) ↔ _
      rcases x with x | x <;> rcases y with y | y <;>
        simp [pairVertex, Sum.liftRel_inl_inl, Sum.liftRel_inr_inr, hP.vertex])
    (fun x ↦ by
      rcases x with x | x
      · exact Iff.rfl
      · exact hP.boundary x)
  rw [← hsecond, ← isGluingWithLegs_iff]
  refine ⟨fun h ↦ ⟨?_, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
  · exact (glueReachesBoundary_sum.1 h.1).2
  · refine glueReachesBoundary_sum.2 ⟨?_, h.1⟩
    -- in `W` alone every component has a leg when the glueing keeps one
    have hWD := (isGluingWithLegs_iff s).1 h.2
    intro x
    obtain ⟨b, hb, -, hr⟩ := hWD (.inl x)
    suffices ∀ u, GlueReach (arcs W D) (gluing W D s) (pairVertex W D) u b →
        ∀ x, u = .inl x → ∃ c, W.IsBoundary c ∧ GlueReach
          (Function.Involutive.toPerm W.mate W.mate_involutive) (Equiv.refl W.Ends) W.SameVertex
          x c by
      obtain ⟨c, hc, hxc⟩ := this _ hr x rfl
      exact ⟨c, hc, rfl, hxc⟩
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro x rfl
      exact ⟨x, hb, Relation.ReflTransGen.refl⟩
    | @head y z hyz _ ih =>
      rintro x rfl
      rcases hyz with (rfl | rfl) | hv
      · obtain ⟨c, hc, hr⟩ := ih _ rfl
        exact ⟨c, hc, .head (Or.inl (Or.inl rfl)) hr⟩
      · rcases x with x | x
        · exact ih _ rfl
        · exact ⟨.inr x, rfl, Relation.ReflTransGen.refl⟩
      · cases hv with
        | inl hv =>
          obtain ⟨c, hc, hr⟩ := ih _ rfl
          exact ⟨c, hc, .head (Or.inr hv) hr⟩

end Stage

end Canon.FiniteType.JacobiDiagram
