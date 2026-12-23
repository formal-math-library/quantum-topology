import Canon.Lemmas.Supplements.CobordismAction.FlatDiscs
import Canon.Lemmas.Supplements.CobordismAction.Proofs.FlatDiscCone
import Canon.Lemmas.Supplements.CobordismAction.Proofs.GapStrips

/-!
# Discs with chains of strands and beads

The gaps of a standard cell in the first two directions give discs with a chain of strands and beads
in their middle.  The strands of the chain that is cut out of such a disc are the cones on their
links.

## Main definitions

* `Supplements.discChain hc g`: the disc with the chain of the gap `g`.
* `Supplements.cutChain hc g`: the strands and beads that are cut out of it.

## Main results

* `Supplements.areAttached_cutChain`: **the chains of strands and beads are attached to the framed
  bordisms as soon as their beads are.**
-/

open CategoryTheory Opposite HigherCat HigherBord HigherFusion CobordismSingularities
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {len : Fin 3 → ℕ} {c : Fin 2 → ℝ}

/-- The cuts of a disc with a chain of strands and beads: the whole disc in the first two
directions, and all standard intervals in the third one. -/
def chainSelection (len : Fin 3 → ℕ) :
    ∀ i, Fin ((chainIndex len i).len + 1) →o Fin (roundLength (len 2) i + 1)
  | 0 => ⟨(![0, 3] : Fin 2 → Fin 4), Fin.monotone_iff_le_succ.2 (by simp)⟩
  | 1 => ⟨(![0, 2] : Fin 2 → Fin 3), Fin.monotone_iff_le_succ.2 (by simp)⟩
  | 2 => .id

/-- No inner interval is selected. -/
theorem isOuterSelection_chainSelection : IsOuterSelection (chainSelection len) :=
  ⟨Fin.forall_fin_two.2 ⟨.inl rfl, .inr rfl⟩, Fin.forall_fin_two.2 ⟨.inl rfl, .inr rfl⟩⟩

/-- The disc with the chain of strands and beads of a gap in the first two directions, at the
place `c`. -/
def discChain (hc : IsInnerPlace c) (g : Fin (len 0) × Fin (len 1)) :
    ((Functor.uncurry.obj (pictureGamma (Cell.standard len))).obj
      (Index.mk 1 (chainIndex len))).obj (op (.mk 0)) :=
  discStrand g.1.2 g.2.2 isOuterSelection_chainSelection hc

/-- The strands and beads that are cut out of the disc. -/
def cutChain (hc : IsInnerPlace c) (g : Fin (len 0) × Fin (len 1)) :
    ((Functor.uncurry.obj (gapDatum len).bord).obj
      (Index.mk 1 (chainIndex len))).obj (op (.mk 0)) :=
  ((Functor.uncurry.map (cutModel len).cut).app _).app _ (discChain hc g)

/-- The cuts at a vertex of the chain are those of a disc with a strand. -/
theorem isDiscSelection_chainSelection (v : GapStrand len) :
    IsDiscSelection v.2 fun i => (chainSelection len i).comp (chainVertex v.2 i).toOrderHom where
  fst := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  snd := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  last _ := rfl

/-- The vertices of the chain of a disc are discs with a strand. -/
theorem boxPart_chainVertex_discChain (hc : IsInnerPlace c) (v : GapStrand len) :
    boxPart (chainVertex v.2) (discChain hc v.1) = discStrand v.1.1.2 v.1.2.2
      (isDiscSelection_chainSelection v).isOuterSelection hc :=
  (boxPart_eq_reindex _ _).trans (FlatTuple.toTuple_reindex _ _).symm

/-- **Chains of strands and beads** are attached to the framed bordisms as soon as their beads are
attached to the bordisms without beads. -/
theorem areAttached_cutChain (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hc : IsInnerPlace c)
    (he : AreAttached C ((gapDatum len).strataUpTo 2).ι (part (boundary 1 fun _ => .mk 1)).ι
      fun e : GapBead len => elementMap (boxPart (chainEdge e.2) (cutChain hc e.1))) :
    AreAttached C ((gapDatum len).strataUpTo 1).ι
      (part (loopedFaces (Set.Iic 1) (chainIndex len))).ι fun g => elementMap (cutChain hc g) := by
  refine areAttached_gapChains hC hD (fun v => ?_) he
  rw [cutChain, ← app_boxPart, boxPart_chainVertex_discChain]
  have hg := isDiscSelection_chainSelection v
  refine Eq.trans ?_ (π₀_mk_cutTuple_flatDisc v)
  exact congrArg (SSet.mapπ₀ ((Functor.uncurry.map (cutModel len).cut).app
    (Index.mk 1 (morphismIndex 3 2)))) ((π₀_discStrand v.1.1.2 v.1.2.2
      hg.isOuterSelection hc isInnerPlace_zero).trans (π₀_flatDisc hg))

end Supplements

end
