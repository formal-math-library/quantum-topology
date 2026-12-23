import Canon.Other.Proofs.Knot.Tangle.ArcDiagram
import Canon.Other.Proofs.Knot.Tangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.HoleGluing
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.InnerPartMoves
import Mathlib.Algebra.BigOperators.Fin

/-!
# The operations of planar arc diagrams

An arc diagram whose holes are filled with arc diagrams is an arc diagram, and one whose holes are
filled with tangle diagrams is a tangle diagram: the arcs inside and outside a hole are joined at
the marked points on its boundary, and strands that close up without meeting a crossing become
free circles. Filling keeps planarity and, for oriented diagrams, the directions of the strands.
-/

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The radial arc diagram on `n` points: one hole, each of its points joined to the same point of
the rim, the base points joined radially too, so that a point keeps its number. -/
def radial (n : ℕ) : ArcCode (fun _ : Fin 1 => n) n :=
  .mk
    (numFreeCircles := 0)
    (arc := Involutive.toPerm (Sum.elim (fun y => inr y.2) fun o => inl ⟨0, o⟩) fun x => by
      rcases x with ⟨i, j⟩ | o
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      · rfl)
    (arc_arc := fun x => by
      rcases x with ⟨i, j⟩ | o
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
      · rfl)
    (arc_ne := fun x => by rcases x with ⟨i, j⟩ | o <;> exact fun h => by cases h)
    (isPlanar := isPlanarPairing_of_faceFunction
      (fun x => by
        rcases x with ⟨i, j⟩ | o
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          rfl
        · rfl)
      (fun x => by rcases x with ⟨i, j⟩ | o <;> exact fun h => by cases h)
      fun g hg hhole _ => by
        classical
        -- add up the cycle from the base point
        let P : Fin n → ZMod 2 := fun j => ∑ a ∈ Finset.Iio j, g (inl ⟨0, a⟩)
        have hP : ∀ j, P (finRotate n j) = P j + g (inl ⟨0, j⟩) := by
          intro j
          rcases n with _ | n
          · exact j.elim0
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
          · rw [finRotate_apply, Fin.coeSucc_eq_succ]
            simp only [P]
            rw [show Finset.Iio j.succ = insert j.castSucc (Finset.Iio j.castSucc) from by
              ext a
              simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.val_succ, Fin.ext_iff,
                Fin.val_castSucc]
              omega, Finset.sum_insert (by simp), add_comm]
          · rw [finRotate_apply, Fin.last_add_one]
            simp only [P]
            rw [show Finset.Iio (0 : Fin (n + 1)) = ∅ by ext; simp, Finset.sum_empty]
            conv_rhs => rw [add_comm, ← Finset.sum_insert (f := fun a => g (inl ⟨0, a⟩))
              (show Fin.last n ∉ Finset.Iio (Fin.last n) by simp)]
            rw [show insert (Fin.last n) (Finset.Iio (Fin.last n)) = Finset.univ from by
                ext a
                simpa using
                  (Fin.eq_castSucc_or_eq_last a).symm.imp_right fun ⟨b, hb⟩ => ⟨b, hb.symm⟩]
            exact (hhole 0).symm
        refine ⟨Sum.elim (fun y => P y.2) fun o => P o + g (inl ⟨0, o⟩), fun x => ?_, fun x => ?_⟩
        · rcases x with ⟨i, j⟩ | o
          · obtain rfl : i = 0 := Subsingleton.elim _ _
            exact hP j
          · have hr : g (inr o) = g (inl ⟨0, o⟩) := (hg (inr o)).symm
            show P ((finRotate n).symm o) + g (inl ⟨0, (finRotate n).symm o⟩) =
              P o + g (inl ⟨0, o⟩) + g (inr o)
            rw [← hP, Equiv.apply_symm_apply, hr, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rcases x with ⟨i, j⟩ | o
          · obtain rfl : i = 0 := Subsingleton.elim _ _
            rfl
          · show P o = P o + g (inl ⟨0, o⟩) + g (inr o)
            rw [← hg (inr o), add_assoc]
            exact (add_eq_left.2 (CharTwo.add_self_eq_zero _)).symm)

section Substitution

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- The holes of a composite, numbered hole by hole. -/
abbrev compHoles (k' : ∀ i, Fin (d' i) → ℕ) : Fin (∑ i, d' i) → ℕ :=
  fun p => k' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2

/-- The marked points of a composite: those of the holes inside, and the rim. -/
def compPointEquiv (k' : ∀ i, Fin (d' i) → ℕ) (l : ℕ) :
    Remaining l (fun i => Σ j, Fin (k' i j)) ≃ Point (compHoles k') l :=
  ((Equiv.sigmaAssoc fun i j => Fin (k' i j)).symm.trans
    (Equiv.sigmaCongrLeft' finSigmaFinEquiv :
      (Σ q : Σ i, Fin (d' i), Fin (k' q.1 q.2)) ≃ Σ p, Fin (compHoles k' p))).sumCongr
    (Equiv.refl _)

variable (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))

/-- The arcs of a composite, through the boundaries that are glued. -/
def compArc : Equiv.Perm (Point (compHoles k') l) :=
  (compPointEquiv k' l).permCongr
    (D.pathPerm (e := fun i => (E i).arc) (fun i => (E i).arc_arc) fun i => (E i).arc_ne)

theorem compArc_apply (x : Remaining l fun i => Σ j, Fin (k' i j)) :
    D.compArc E (compPointEquiv k' l x) = compPointEquiv k' l
      (D.pathPartner (e := fun i => (E i).arc) (fun i => (E i).arc_arc)
        (fun i => (E i).arc_ne) x) := by
  simp [compArc, pathPerm, Involutive.toPerm]

/-- Substitution: each hole of `D` is filled with an arc diagram having as many points on its rim
as the hole, and the holes of the fillings become the holes of the composite.
All holes are filled at once, a radial diagram leaving one as it was; the new holes are numbered in the order of the holes of `D` and then in their own; closed curves formed by the arcs are counted with the closed arcs. -/
def comp : ArcCode (compHoles k') l :=
  .mk
    (numFreeCircles := D.numFreeCircles + ∑ i, (E i).numFreeCircles +
      (D.loops fun i => (E i).arc).card)
    (arc := D.compArc E)
    (arc_arc := fun x => by
      obtain ⟨y, rfl⟩ := (compPointEquiv k' l).surjective x
      rw [compArc_apply, compArc_apply, pathPartner_pathPartner])
    (arc_ne := fun x => by
      obtain ⟨y, rfl⟩ := (compPointEquiv k' l).surjective x
      rw [compArc_apply, ne_eq, (compPointEquiv k' l).apply_eq_iff_eq]
      exact pathPartner_ne _ _ _ _)
    (isPlanar := by
      refine isPlanarPairing_of_faceFunction
        (fun x => by
          obtain ⟨y, rfl⟩ := (compPointEquiv k' l).surjective x
          rw [compArc_apply, compArc_apply, pathPartner_pathPartner])
        (fun x => by
          obtain ⟨y, rfl⟩ := (compPointEquiv k' l).surjective x
          rw [compArc_apply, ne_eq, (compPointEquiv k' l).apply_eq_iff_eq]
          exact pathPartner_ne _ _ _ _) fun g hg hc hr => ?_
      let q := compPointEquiv k' l
      obtain ⟨F, hF₁, hF₂, hF₃⟩ := D.exists_faceFunction_pathPartner (e := fun i => (E i).arc)
        (fun i => (E i).arc_arc) (fun i => (E i).arc_ne) (fun i a => ⟨a.1, finRotate _ a.2⟩)
        (fun i f => ∀ j, ∑ r, f ⟨j, r⟩ = 0)
        (fun i f hf => by rw [Fintype.sum_sigma]; exact Finset.sum_eq_zero fun c _ => hf c)
        (fun i f hf hfc hfr => by
          obtain ⟨F, h₁, h₂⟩ := (E i).exists_faceFunction hf hfc hfr
          exact ⟨F, fun a => h₁ (inl a), fun j => h₁ (inr j), h₂⟩)
        (g := fun x => g (q x))
        (fun a => (congrArg g (D.compArc_apply E a)).symm.trans (hg _))
        (fun i j => by
          obtain ⟨p, hp⟩ := finSigmaFinEquiv.symm.surjective (⟨i, j⟩ : Σ i, Fin (d' i))
          have key : ∀ (z : Σ i, Fin (d' i)), z = finSigmaFinEquiv.symm p →
              ∑ r, g (q (inl ⟨z.1, ⟨z.2, r⟩⟩)) = 0 := by
            rintro _ rfl
            rw [← hc p]
            refine Finset.sum_congr rfl fun r _ => congrArg g ?_
            exact q.eq_symm_apply.1 (show _ = q.symm (inl ⟨p, r⟩) from rfl)
          exact key ⟨i, j⟩ hp.symm) hr
      refine ⟨fun x => F (q.symm x), fun x => ?_, fun x => ?_⟩
      · rcases x with ⟨p, r⟩ | o
        · have h := hF₁ (finSigmaFinEquiv.symm p).1 ⟨(finSigmaFinEquiv.symm p).2, r⟩
          rw [show q (inl ⟨(finSigmaFinEquiv.symm p).1, ⟨(finSigmaFinEquiv.symm p).2, r⟩⟩) =
            inl ⟨p, r⟩ from q.eq_symm_apply.1 (show _ = q.symm (inl ⟨p, r⟩) from rfl)] at h
          exact h
        · exact hF₂ o
      · obtain ⟨y, rfl⟩ := q.surjective x
        show F (q.symm (D.compArc E (q y))) = F (q.symm (q y)) + g (q y)
        rw [show D.compArc E (q y) = q _ from D.compArc_apply E y, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        exact hF₃ y)

end Substitution

end Canon.ArcCode

namespace Canon.ArcCode

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- The regions `t` of a composite are those of the parts mapped by `π` and `π'`: regions that meet
along a glued boundary have one image, and each boundary of the composite sees the image of what
it saw in its part. -/
def IsGluing {C : ArcCode (compHoles k') l} {D : ArcCode k l} {E : ∀ i, ArcCode (k' i) (k i)}
    (t : C.Regions) (u : D.Regions) (v : ∀ i, (E i).Regions)
    (π : Fin u.numRegions → Fin t.numRegions)
    (π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions) : Prop :=
  (∀ i j, π' i ((v i).region (.inr ((finRotate (k i)).symm j))) = π (u.region (.inl ⟨i, j⟩))) ∧
    (∀ i (h : k i = 0), π' i ((v i).emptyRegion ⟨none, h⟩) = π (u.emptyRegion ⟨some i, h⟩)) ∧
    (∀ i j r, t.region (compPointEquiv k' l (.inl ⟨i, ⟨j, r⟩⟩)) =
      π' i ((v i).region (.inl ⟨j, r⟩))) ∧
    (∀ o, t.region (.inr o) = π (u.region (.inr o))) ∧
    (∀ p (h : compHoles k' p = 0), t.emptyRegion ⟨some p, h⟩ =
      π' (finSigmaFinEquiv.symm p).1
        ((v _).emptyRegion ⟨some (finSigmaFinEquiv.symm p).2, h⟩)) ∧
    ∀ h : l = 0, t.emptyRegion ⟨none, h⟩ = π (u.emptyRegion ⟨none, h⟩)

end Canon.ArcCode

namespace Canon.PlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}
variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- `C` is what placing `E i` into hole `i` of `D` gives: its code is the composite code, and its
regions are those of the parts, joined where stretches of a glued boundary meet.



-/
def IsComposite (C : PlanarArcDiagram (ArcCode.compHoles k') l) (D : PlanarArcDiagram k l)
    (E : ∀ i, PlanarArcDiagram (k' i) (k i)) : Prop :=
  C.toArcCode = D.toArcCode.comp (fun i => (E i).toArcCode) ∧
  ∃ (t : C.toArcCode.Regions) (u : D.toArcCode.Regions) (v : ∀ i, (E i).toArcCode.Regions),
    C.IsDrawnWith t ∧ D.IsDrawnWith u ∧ (∀ i, (E i).IsDrawnWith (v i)) ∧
  ∃ (π : Fin u.numRegions → Fin t.numRegions) (π' : ∀ i, Fin (v i).numRegions → Fin t.numRegions)
    (e : Fin D.numFreeCircles ⊕ (Σ i, Fin (E i).numFreeCircles) ⊕
      {S // S ∈ D.toArcCode.loops fun i => (E i).arc} ≃ Fin C.numFreeCircles),
    ArcCode.IsGluing t u v π π' ∧
    (∀ i, t.circleSides (e (.inl i)) = (u.circleSides i).map π) ∧
    (∀ i c, t.circleSides (e (.inr (.inl ⟨i, c⟩))) = ((v i).circleSides c).map (π' i)) ∧
    ∀ S i j, .inr (.inl ⟨i, j⟩) ∈ S.1 → t.circleSides (e (.inr (.inr S))) =
      s(π (u.region (.inl ⟨i, j⟩)), π (u.region (.inl ⟨i, finRotate (k i) j⟩)))

end Canon.PlanarArcDiagram

namespace Canon.OrientedPlanarArcDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}
  {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool} {s' : ∀ i j, Fin (k' i j) → Bool}

/-- `C` is what placing `E i` into hole `i` of `D` gives, directions included: as without
orientations, and each closed arc keeps its left side or, if closed up on gluing, has on its left
what is to the left of its strand at any glued point.



-/
def IsComposite
    (C : OrientedPlanarArcDiagram (k := ArcCode.compHoles k')
      (fun p => s' (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) t)
    (D : OrientedPlanarArcDiagram s t) (E : ∀ i, OrientedPlanarArcDiagram (s' i) (s i)) : Prop :=
  C.toArcCode = D.toArcCode.comp (fun i => (E i).toArcCode) ∧
  ∃ (u : C.toArcCode.Regions) (v : D.toArcCode.Regions) (w : ∀ i, (E i).toArcCode.Regions),
    C.IsDrawnWith u ∧ D.IsDrawnWith v ∧ (∀ i, (E i).IsDrawnWith (w i)) ∧
  ∃ (π : Fin v.numRegions → Fin u.numRegions) (π' : ∀ i, Fin (w i).numRegions → Fin u.numRegions)
    (e : Fin D.toArcCode.numFreeCircles ⊕ (Σ i, Fin (E i).toArcCode.numFreeCircles) ⊕
      {S // S ∈ D.toArcCode.loops fun i => (E i).toArcCode.arc} ≃ Fin C.toArcCode.numFreeCircles),
    ArcCode.IsGluing u v w π π' ∧
    (∀ i b, u.circleRegion (e (.inl i)) b = π (v.circleRegion i b)) ∧
    (∀ i c b, u.circleRegion (e (.inr (.inl ⟨i, c⟩))) b = π' i ((w i).circleRegion c b)) ∧
    ∀ S i j b, .inr (.inl ⟨i, j⟩) ∈ S.1 → u.circleRegion (e (.inr (.inr S))) b =
      π (v.region (.inl ⟨i, if b = s i j then j else finRotate (k i) j⟩))

end Canon.OrientedPlanarArcDiagram

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

section Codes

variable (D : ArcCode k l) (T : ∀ i, UnorientedVirtualTangleDiagram (k i))

/-- The slots of the crossings inside the holes and the rim points, as places of one code. -/
def fillPlaceEquiv (n : Fin d → ℕ) (l : ℕ) :
    Remaining l (fun i => Fin (n i) × Fin 4) ≃ (Fin (∑ i, n i) × Fin 4) ⊕ Fin l :=
  ((Equiv.sigmaProdDistrib _ _).symm.trans
    (finSigmaFinEquiv.prodCongr (Equiv.refl _))).sumCongr (Equiv.refl _)

/-- The edges of a filled diagram. -/
def fillEdge : Equiv.Perm ((Fin (∑ i, (T i).numCrossings) × Fin 4) ⊕ Fin l) :=
  (fillPlaceEquiv _ l).permCongr
    (D.pathPerm (e := fun i => (T i).edge) (fun i => (T i).edge_edge) fun i => (T i).edge_ne)

theorem fillEdge_apply (x : Remaining l fun i => Fin (T i).numCrossings × Fin 4) :
    D.fillEdge T (fillPlaceEquiv _ l x) = fillPlaceEquiv _ l
      (D.pathPartner (e := fun i => (T i).edge) (fun i => (T i).edge_edge)
        (fun i => (T i).edge_ne) x) := by
  simp [fillEdge, pathPerm, Involutive.toPerm]

/-- The operation of an arc diagram on tangle diagrams: the `i`-th diagram is placed into the
`i`-th hole.
The crossings are numbered in the order of the holes; a closed curve without crossings is counted as a free circle. -/
def fill : UnorientedVirtualTangleDiagram l where
  numCrossings := ∑ i, (T i).numCrossings
  numFreeCircles := D.numFreeCircles + ∑ i, (T i).numFreeCircles +
    (D.loops fun i => (T i).edge).card
  edge := D.fillEdge T
  edge_edge x := by
    obtain ⟨y, rfl⟩ := (fillPlaceEquiv _ l).surjective x
    rw [fillEdge_apply, fillEdge_apply, pathPartner_pathPartner]
  edge_ne x := by
    obtain ⟨y, rfl⟩ := (fillPlaceEquiv _ l).surjective x
    rw [fillEdge_apply, ne_eq, (fillPlaceEquiv _ l).apply_eq_iff_eq]
    exact pathPartner_ne _ _ _ _

end Codes

section Planarity

variable (D : ArcCode k l)

/-- Filling the holes with planar diagrams gives a planar diagram. -/
theorem isPlanar_fill {T : ∀ i, UnorientedVirtualTangleDiagram (k i)} (hT : ∀ i, (T i).IsPlanar) :
    (D.fill T).IsPlanar := by
  refine UnorientedVirtualTangleDiagram.isPlanar_of_forall_exists_faceFunction fun g hg hc hr => ?_
  let q := fillPlaceEquiv (fun i => (T i).numCrossings) l
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := D.exists_faceFunction_pathPartner (e := fun i => (T i).edge)
    (fun i => (T i).edge_edge) (fun i => (T i).edge_ne) (fun i a => (a.1, a.2 + 1))
    (fun i f => ∀ c, ∑ s, f (c, s) = 0)
    (fun i f hf => by rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun c _ => hf c)
    (fun i f hf hfc hfr => by
      obtain ⟨F, h₁, h₂⟩ := (hT i).exists_faceFunction hf hfc hfr
      exact ⟨F, fun a => h₁ (inl a),
        fun j => by simpa only [UnorientedVirtualTangleDiagram.turn_inr] using h₁ (inr j), h₂⟩)
    (g := fun x => g (q x))
    (fun a => (congrArg g (D.fillEdge_apply T a)).symm.trans (hg _))
    (fun i c => hc (finSigmaFinEquiv ⟨i, c⟩)) hr
  refine ⟨fun x => F (q.symm x), fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := q.surjective x
    rcases y with ⟨i, c, s⟩ | o
    · show F (q.symm (q (inl ⟨i, (c, s + 1)⟩))) = F (q.symm (q (inl ⟨i, (c, s)⟩))) + g _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hF₁ i (c, s)
    · show F (q.symm ((D.fill T).turn (q (inr o)))) = F (q.symm (q (inr o))) + g _
      rw [show (D.fill T).turn (q (inr o)) = q (inr ((finRotate l).symm o)) from
        UnorientedVirtualTangleDiagram.turn_inr _ o, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hF₂ o
  · obtain ⟨y, rfl⟩ := q.surjective x
    show F (q.symm ((D.fill T).edge (q y))) = F (q.symm (q y)) + g _
    rw [show (D.fill T).edge (q y) = q _ from D.fillEdge_apply T y,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hF₃ y

end Planarity

end Canon.ArcCode

namespace Canon.ArcCode

open Function Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}

/-- The operation of a directed code on oriented tangle diagrams with the strings of in and out
symbols of its holes.
The crossings are numbered in the order of the holes; a closed curve without crossings is counted
as a free circle, without a direction. -/
def orientedFill (D : ArcCode k l) (hD : D.IsDirected s t) (T : ∀ i, VirtualTangleDiagram (k i))
    (h : ∀ i, (T i).isInward = s i) : VirtualTangleDiagram l where
  toUnorientedVirtualTangleDiagram := D.fill fun i => (T i).toUnorientedVirtualTangleDiagram
  isPositive c := (T (finSigmaFinEquiv.symm c).1).isPositive (finSigmaFinEquiv.symm c).2
  isInward := t
  edge_outgoing x := by
    let n := fun i => (T i).numCrossings
    let q := fillPlaceEquiv n l
    -- whether a strand leaves at a place
    let out : (i : Fin d) → (Fin (n i) × Fin 4) ⊕ Fin (k i) → Bool := fun i =>
      Sum.elim (fun y => ![false, (T i).isPositive y.1, true, !(T i).isPositive y.1] y.2)
        (T i).isInward
    let L : GluePlace k l (fun i => Fin (n i) × Fin 4) → ZMod 2 := fun z =>
      if Sum.elim (fun y => out y.1 y.2) (Sum.elim (fun y => !s y.1 y.2) t) z then 1 else 0
    have hbool : ∀ b : Bool, (if (!b) = true then (1 : ZMod 2) else 0) =
        (if b = true then 1 else 0) + 1 := by decide
    have hflip := D.apply_pathPartner (e := fun i => (T i).edge) (fun i => (T i).edge_edge)
      (fun i => (T i).edge_ne)
    obtain ⟨y, rfl⟩ := q.surjective x
    have key := hflip y L 1
      (fun z _ => by
        rcases z with ⟨i, z⟩ | z
        · show (if out i ((T i).edge z) then (1 : ZMod 2) else 0) = (if out i z then 1 else 0) + 1
          rw [show out i ((T i).edge z) = !out i z from (T i).edge_outgoing z, hbool]
        · show (if Sum.elim _ t (D.arc z) then (1 : ZMod 2) else 0) = (if _ then 1 else 0) + 1
          rw [hD z, hbool]
          rfl)
      (fun z _ hz => by
        rcases z with ⟨i, a | j⟩ | ⟨i, j⟩ | o
        · exact absurd rfl hz
        · show (if (!s i j) then (1 : ZMod 2) else 0) = (if (T i).isInward j then 1 else 0) + 1
          rw [h i, hbool]
        · show (if (T i).isInward j then (1 : ZMod 2) else 0) = (if (!s i j) then 1 else 0) + 1
          rw [h i, hbool, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · exact absurd rfl hz)
    have hout : ∀ y, Sum.elim (fun y => ![false, (T (finSigmaFinEquiv.symm y.1).1).isPositive
          (finSigmaFinEquiv.symm y.1).2, true, !(T (finSigmaFinEquiv.symm y.1).1).isPositive
          (finSigmaFinEquiv.symm y.1).2] y.2) t (q y) =
        Sum.elim (fun y => out y.1 y.2) (Sum.elim (fun y => !s y.1 y.2) t) (remainingIncl k y) := by
      rintro (⟨i, c, u⟩ | o)
      · have key : ∀ p : Σ i, Fin (n i), p = ⟨i, c⟩ →
            (T p.1).isPositive p.2 = (T i).isPositive c := by rintro _ rfl; rfl
        have := key _ (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩)
        simp [q, fillPlaceEquiv, remainingIncl, out, this]
      · rfl
    rw [show (D.fill fun i => (T i).toUnorientedVirtualTangleDiagram).edge (q y)
        = q _ from
      D.fillEdge_apply _ y]
    refine ((hout _).trans ?_).trans (congrArg not (hout y)).symm
    have hb : ∀ a b : Bool, (if a = true then (1 : ZMod 2) else 0) =
        (if b = true then 1 else 0) + 1 → a = !b := by decide
    exact hb _ _ key

theorem isInward_orientedFill (D : ArcCode k l) (hD : D.IsDirected s t)
    (T : ∀ i, VirtualTangleDiagram (k i)) (h : ∀ i, (T i).isInward = s i) :
    (D.orientedFill hD T h).isInward = t :=
  rfl

/-- Filling the holes with planar diagrams gives a planar diagram. -/
theorem isPlanar_orientedFill (D : ArcCode k l) (hD : D.IsDirected s t)
    (T : ∀ i, VirtualTangleDiagram (k i)) (h : ∀ i, (T i).isInward = s i)
    (hT : ∀ i, (T i).IsPlanar) : (D.orientedFill hD T h).IsPlanar :=
  D.isPlanar_fill hT

end Canon.ArcCode
