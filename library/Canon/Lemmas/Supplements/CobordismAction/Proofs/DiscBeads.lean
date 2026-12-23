import Canon.Lemmas.Supplements.CobordismAction.BeadDiscs
import Canon.Lemmas.Supplements.CobordismAction.FlatBalls
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BallElements
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BeadBoxes
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutBall
import Canon.Lemmas.Supplements.CobordismAction.Proofs.DiscChains

/-!
# Discs with a chain of beads

The parts of a disc with a chain of beads are discs with one bead.  What is cut out of them is
attached to the bordisms without beads: this is so for balls with a bead, because a ball becomes the
cone of its bead, and a ball may be replaced by a disc.

## Main results

* `Supplements.areAttached_cutBeads`: the beads of a chain that is cut out of a disc.
-/

open CategoryTheory Opposite HigherCat HigherBord HigherFusion CobordismSingularities
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {len k : Fin 3 → ℕ} {m l : ℕ}
  {c : Fin 2 → ℝ}

/-- Where the picture misses the beads, none is cut out. -/
theorem cutTuple_three_eq_empty {q : PictureTuple (Cell.standard len) m k l} {β : Fin m}
    (h : ∀ z ∈ q.1.2.2 β, ∀ e : GapBead len, z.2.1 ≠ beadPoint e) :
    ((cutModel len).cutTuple q).1.2 3 β = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨x, hx, y, hy, hI, -⟩
  obtain ⟨e, he, -⟩ := mem_cutGraphs_three_iff.1 hy
  have he' : beadPoint e = y.1.1.2.1 := congrArg Prod.snd he
  rw [← he'] at hI
  obtain ⟨B, p, hp, hpB⟩ | ⟨-, hI⟩ := hI
  · exact h p hp e (congrArg (fun z => z.2.1) hpB)
  · exact hI (beadPoint_mem_cutCore e)

/-- The cuts at an interval of the chain are those of a disc with a bead. -/
theorem isBeadSelection_chainSelection (e : GapBead len) :
    IsBeadSelection e.2 fun i => (chainSelection len i).comp (chainEdge e.2 i).toOrderHom :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The intervals of the chain of a disc are discs with a bead. -/
theorem boxPart_chainEdge_discChain (hc : IsInnerPlace c) (e : GapBead len) :
    boxPart (chainEdge e.2) (discChain hc e.1) = discStrand e.1.1.2 e.1.2.2
      (isBeadSelection_chainSelection e).isOuterSelection hc :=
  (boxPart_eq_reindex _ _).trans (FlatTuple.toTuple_reindex _ _).symm

/-- **The beads of a chain** that is cut out of a disc are attached to the bordisms without
beads. -/
theorem areAttached_cutBeads (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hc : IsInnerPlace c) :
    AreAttached C ((gapDatum len).strataUpTo 2).ι (part (boundary 1 fun _ => .mk 1)).ι
      fun e : GapBead len => elementMap (boxPart (chainEdge e.2) (cutChain hc e.1)) := by
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  let φ : pictureDiagram len ⟶ Functor.uncurry.obj (gapDatum len).bord :=
    Functor.uncurry.map (cutModel len).cut
  let f : (withoutBeads len).toDiagram ⟶ ((gapDatum len).strataUpTo 2).toDiagram :=
    Sub.lift ((withoutBeads len).ι ≫ φ) _ fun x i hi β => by
      obtain rfl : i = 3 := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.isLt) hi)
      exact cutTuple_three_eq_empty (x.2 β)
  have hball := areAttached_gapBeads hC hD (x := fun e => (φ.app (Index.mk 1 fun _ => .mk 1)).app
    (op (.mk 0)) (beadBall e)) fun e => by
      refine (congrArg (SSet.mapπ₀ (φ.app (Index.mk 1 fun _ => .mk 1)))
        (π₀_beadBall e (v := beadCube))).trans ?_
      refine Eq.trans ?_ (congrArg (SSet.mapπ₀ ((Functor.uncurry.obj (gapDatum len).bord).map
        (faceHom beadCube (.refl (Fin 1))))) (π₀_mk_cutTuple_flatBall e))
      refine (congrArg SSet.π₀.mk (congrArg ((φ.app (Index.mk 1 fun _ => .mk 1)).app (op (.mk 0)))
        (boxPart_eq_reindex beadCube (flatBall e).toTuple).symm)).trans ?_
      exact congrArg SSet.π₀.mk (app_boxPart φ _)
  have hdisc := (areAttached_ball_iff_disc (f := f) hC hD.2 rfl id).1 hball
  rw [← part_loopedFaces_univ] at hdisc ⊢
  refine (areAttached_iff_of_π₀ (r := ((gapDatum len).strataUpTo 2).ι) hT
    (fun p g hg => ⟨⟨_, (gapDatum len).mem_strataUpTo_map
      (fun i _ => Nat.le_of_lt_succ i.isLt) g hg p⟩, rfl⟩) fun e => ?_).1 hdisc
  have h : SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op fun _ => .mk 1))
      (beadDisc e) = SSet.π₀.mk (X := (pictureTuples (Cell.standard len) 1).obj (op fun _ => .mk 1))
        (boxPart (chainEdge e.2) (discChain hc e.1)) := by
    refine (π₀_beadDisc e (isBeadSelection_chainSelection e)).trans ?_
    refine (π₀_discStrand e.1.1.2 e.1.2.2 _ isInnerPlace_zero hc).trans (congrArg SSet.π₀.mk ?_)
    exact (boxPart_chainEdge_discChain hc e).symm
  rw [cutChain, ← app_boxPart]
  exact congrArg (SSet.mapπ₀ (φ.app (Index.mk 1 fun _ => .mk 1))) h

end Supplements

end
