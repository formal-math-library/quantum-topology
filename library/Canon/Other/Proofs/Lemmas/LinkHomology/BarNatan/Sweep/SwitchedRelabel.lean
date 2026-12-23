import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.SwitchedDrawing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.Relabel

/-!
# Switched relabellings

A diagram with a set of crossings switched is a twin of the diagram, slot by slot after turning,
and a relabelling gives one of the switched diagrams that commutes with this. An isotopy of the
plane between drawings gives one between the switched drawings.

## Main definitions

* `LinkDiagram.Relabelling.switchSet`;
* `LinkHomology.Twin.switchSet`.

## Main results

* `LinkDiagram.Relabelling.point_switchPoint`;
* `LinkHomology.Twin.isTwinMap_relabel_switchSet`;
* `LinkCobordism.isPlanarIsotopyPiece_switched`.
-/

noncomputable section

namespace Canon

open Finset

namespace LinkDiagram

variable {D E : LinkDiagram}

namespace Relabelling

variable (M : D.Relabelling E) (T : Finset (Fin D.numCrossings))

/-- The turns of a switched relabelled diagram. -/
theorem switchTurn_map (c : Fin D.numCrossings) :
    E.switchTurn (T.map M.crossing.toEmbedding) (M.crossing c) = D.switchTurn T c := by
  simp [switchTurn, M.isPositive_eq]

/-- A relabelling carries turned slots to turned slots. -/
theorem map_rotateSlots (x : Fin D.numCrossings × Fin 4) :
    E.rotateSlots (E.switchTurn (T.map M.crossing.toEmbedding)) (Prod.map M.crossing id x) =
      Prod.map M.crossing id (D.rotateSlots (D.switchTurn T) x) :=
  Prod.ext rfl (congrArg (x.2 + ·) (M.switchTurn_map T x.1))

/-- The relabelling of the switched diagrams. -/
def switchSet : (D.switchSet T).Relabelling (E.switchSet (T.map M.crossing.toEmbedding)) where
  crossing := M.crossing
  circle := M.circle
  isPositive_eq (c : Fin D.numCrossings) := by
    show (if M.crossing c ∈ T.map M.crossing.toEmbedding then !E.isPositive (M.crossing c)
      else E.isPositive (M.crossing c)) = if c ∈ T then !D.isPositive c else D.isPositive c
    simp [M.isPositive_eq]
  edge_eq (x : Fin D.numCrossings × Fin 4) := by
    show Prod.map M.crossing id ((D.rotateSlots (D.switchTurn T)).symm
        (D.edge (D.rotateSlots (D.switchTurn T) x))) =
      (E.rotateSlots (E.switchTurn (T.map M.crossing.toEmbedding))).symm
        (E.edge (E.rotateSlots (E.switchTurn (T.map M.crossing.toEmbedding))
          (Prod.map M.crossing id x)))
    rw [Equiv.eq_symm_apply, M.map_rotateSlots, Equiv.apply_symm_apply, M.map_rotateSlots,
      M.edge_eq]

/-- The switched relabelling carries the switched points along. -/
theorem point_switchPoint (p : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles) :
    E.switchPoint (T.map M.crossing.toEmbedding) (M.point p) =
      (M.switchSet T).point (D.switchPoint T p) := by
  rcases p with x | k
  · refine congrArg Sum.inl ((E.rotateSlots _).symm_apply_eq.2 ?_)
    exact (congrArg (Prod.map M.crossing id)
      ((D.rotateSlots (D.switchTurn T)).apply_symm_apply x)).symm.trans
      (M.map_rotateSlots T _).symm
  · rfl

end Relabelling

variable (D) (T : Finset (Fin D.numCrossings))

/-- Turning exchanges the smoothings at the switched crossings and no others. -/
theorem rotateSlots_smoothPartner_switchSet (B : Finset (Fin D.numCrossings))
    (x : Fin D.numCrossings × Fin 4) :
    D.rotateSlots (D.switchTurn T) ((D.switchSet T).smoothPartner (symmDiff B T) x) =
      D.smoothPartner B (D.rotateSlots (D.switchTurn T) x) := by
  obtain ⟨c, s⟩ := x
  have key : ∀ (t p b : Bool) (v : Fin 4),
      let k : Fin 4 := if t then (if p then 3 else 1) else 0
      (if b != t then ![3, 2, 1, 0] v else ![1, 0, 3, 2] v) + k =
        if b then ![3, 2, 1, 0] (v + k) else ![1, 0, 3, 2] (v + k) := by decide
  refine Prod.ext rfl ?_
  change Fin D.numCrossings at c
  show (if c ∈ symmDiff B T then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s) + D.switchTurn T c =
    if c ∈ B then ![3, 2, 1, 0] (s + D.switchTurn T c) else ![1, 0, 3, 2] (s + D.switchTurn T c)
  have := key (decide (c ∈ T)) (D.isPositive c) (decide (c ∈ B)) s
  simp only [switchTurn, Finset.mem_symmDiff]
  by_cases hT : c ∈ T <;> by_cases hB : c ∈ B <;> simp_all

/-- **States of the switched diagram, complementary on the switched crossings, have the same
circles.** -/
theorem markedCircle_switchPoint (B : Finset (Fin D.numCrossings))
    (p q : LinkHomology.MarkedPoint D.toUnorientedDiagram) :
    LinkHomology.markedCircle (D := (D.switchSet T).toUnorientedDiagram) (D.switchPoint T p)
          (symmDiff B T) =
        LinkHomology.markedCircle (D := (D.switchSet T).toUnorientedDiagram) (D.switchPoint T q)
          (symmDiff B T) ↔
      LinkHomology.markedCircle p B = LinkHomology.markedCircle q B := by
  have key : ∀ x : Fin D.numCrossings × Fin 4,
      ((D.switchSet T).circleSlots (symmDiff B T) x).image (D.rotateSlots (D.switchTurn T)) =
        D.circleSlots B (D.rotateSlots (D.switchTurn T) x) :=
    closureUnder_map (D.rotateSlots (D.switchTurn T))
      (fun y => (D.rotateSlots (D.switchTurn T)).apply_symm_apply _)
      (D.rotateSlots_smoothPartner_switchSet T B)
  have inj := Finset.image_injective (D.rotateSlots (D.switchTurn T)).injective
  rcases p with x | i <;> rcases q with y | j
  · show (D.switchSet T).circleThrough (symmDiff B T) ((D.rotateSlots (D.switchTurn T)).symm x) =
        (D.switchSet T).circleThrough (symmDiff B T) ((D.rotateSlots (D.switchTurn T)).symm y) ↔
      D.circleThrough B x = D.circleThrough B y
    simp only [UnorientedDiagram.circleThrough, Sum.inl.injEq, Subtype.mk.injEq]
    refine inj.eq_iff.symm.trans (Iff.of_eq ?_)
    exact congrArg₂ Eq
      ((key _).trans (congrArg _ ((D.rotateSlots (D.switchTurn T)).apply_symm_apply x)))
      ((key _).trans (congrArg _ ((D.rotateSlots (D.switchTurn T)).apply_symm_apply y)))
  · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
  · exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
  · exact Sum.inr.inj_iff.trans Sum.inr.inj_iff.symm

end LinkDiagram

namespace LinkHomology.Twin

/-- A diagram and the diagram with the crossings in `T` switched are twins. -/
def switchSet (D : LinkDiagram) (T : Finset (Fin D.numCrossings))
    (odd : Fin D.numCrossings → Bool) : Twin D (D.switchSet T) where
  crossing := Equiv.refl _
  arc := T
  odd := odd
  point := D.switchPoint T
  isPositive_crossing _ := rfl
  markedCircle_point B p q := by
    have h : (symmDiff B T).map (Equiv.refl (Fin D.numCrossings)).toEmbedding = symmDiff B T :=
      Finset.map_refl
    exact (Iff.of_eq (congrArg (fun S : Finset (Fin D.numCrossings) =>
      markedCircle (D := (D.switchSet T).toUnorientedDiagram) (D.switchPoint T p) S =
        markedCircle (D := (D.switchSet T).toUnorientedDiagram) (D.switchPoint T q) S) h)).trans
      (D.markedCircle_switchPoint T B p q)

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

variable {k : Type*} [CommRing k] {D E : LinkDiagram}
  {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hE : (VirtualTangleDiagram.ofLinkDiagram E).IsPlanar}

/-- A relabelling and that of the switched diagrams have twin maps. -/
theorem isTwinMap_relabel_switchSet (M : D.Relabelling E) (T : Finset (Fin D.numCrossings))
    (odd : Fin D.numCrossings → Bool) (odd' : Fin E.numCrossings → Bool)
    (hodd : ∀ c ∈ T, odd' (M.crossing c) = odd c)
    {hD' : (VirtualTangleDiagram.ofLinkDiagram (D.switchSet T)).IsPlanar}
    {hE' : (VirtualTangleDiagram.ofLinkDiagram
      (E.switchSet (T.map M.crossing.toEmbedding))).IsPlanar} :
    IsTwinMap (switchSet D T odd) (switchSet E (T.map M.crossing.toEmbedding) odd') k
      (MovieStep.relabelEntry k hD hE M : allStates k hD ⟶ allStates k hE)
      (MovieStep.relabelEntry k hD' hE' (M.switchSet T)) :=
  isTwinMap_relabel _ _ M _ (fun _ => rfl) rfl hodd (M.point_switchPoint T)

end LinkHomology.Twin

namespace LinkCobordism

open LinkDiagram

variable {L₀ L₁ M₀ M₁ L L' N N' : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism M₀ M₁}
  {D D' : LinkDiagram}

/-- **An isotopy of the plane gives one of the switched drawings**: the surface `T'` has, at each
time, the slice of `T` with the heights reversed at the crossings in `U`. -/
theorem isPlanarIsotopyPiece_switched {a b : ℝ} {V : D.Drawing L} {V' : D'.Drawing L'}
    {R : D.Relabelling D'} {U : Finset (Fin D.numCrossings)} (γ : T.Sweep a b L L')
    (W : ∀ τ, D.Drawing (γ.link τ))
    (hW : ∀ c, ContinuousOn (fun τ => (W τ).crossingPoint c) (Set.Icc a b) ∧
      (W a).crossingPoint c = V.crossingPoint c ∧
      (W b).crossingPoint c = V'.crossingPoint (R.crossing c))
    (hk : ∀ k, (∀ τ ∈ Set.Icc a b, ((W τ).freeCircle k).1 = γ.component τ (V.freeCircle k).1) ∧
      ((V'.freeCircle (R.circle k)).1 : Fin L'.numComponents) = γ.final (V.freeCircle k).1)
    (S : V.Switching U N) (S' : V'.Switching (U.map R.crossing.toEmbedding) N')
    (γ' : T'.Sweep a b N N') (Sτ : ∀ τ, (W τ).Switching U (γ'.link τ))
    (hcomp : ∀ τ ∈ Set.Icc a b, ∀ i,
      (Sτ τ).component (γ.component τ i) = γ'.component τ (S.component i))
    (hfinal : ∀ i, S'.component (γ.final i) = γ'.final (S.component i)) :
    T'.IsPlanarIsotopyPiece a b S.drawing S'.drawing (R.switchSet U) := by
  refine ⟨γ', fun τ => (Sτ τ).drawing, fun (c : Fin D.numCrossings) => ?_,
    fun (k : Fin D.numFreeCircles) => ?_⟩
  · refine ⟨(hW c).1.congr fun τ _ => (Sτ τ).crossingPoint_drawing c, ?_, ?_⟩
    · exact ((Sτ a).crossingPoint_drawing c).trans
        ((hW c).2.1.trans (S.crossingPoint_drawing c).symm)
    · exact ((Sτ b).crossingPoint_drawing c).trans
        ((hW c).2.2.trans (S'.crossingPoint_drawing (R.crossing c)).symm)
  · refine ⟨fun τ hτ => ?_, ?_⟩
    · exact ((Sτ τ).drawing_freeCircle k).trans
        ((congrArg (Sτ τ).component ((hk k).1 τ hτ)).trans (hcomp τ hτ _))
    · exact (S'.drawing_freeCircle (R.circle k)).trans
        ((congrArg S'.component (hk k).2).trans (hfinal _))

end LinkCobordism

end Canon

end
