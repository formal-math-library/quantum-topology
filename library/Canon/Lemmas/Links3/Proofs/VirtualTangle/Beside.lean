import Canon.Lemmas.Links3.Proofs.VirtualTangle.Diagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BesideCode
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Published3.VirtualTangle.Operations

/-!
# Codes of two tangles in strips, side by side

The ends of a tangle in a strip are numbered counterclockwise round the strip: first the lower ones
from left to right, then the upper ones from right to left. When two such tangles are put side by
side in one strip, the ends get new numbers. A code is that of `D` with `E` on its right
(`Canon.UnorientedVirtualTangleDiagram.IsBeside`) exactly when its record is the juxtaposition
`Published3.VirtualTangleDiagram.juxtapose` of the two records, with the ends numbered in this way.

## Main results

* `Published3.Links.VirtualTangleCode.isBeside_iff`: the statement for one numbering of the
  crossings.
* `Published3.Links.VirtualTangleCode.isIso_beside_iff`: the statement for diagrams.
-/

namespace Published3.Links.VirtualTangleCode

open BarNatan BarNatan.TangleDiagram
open Canon.UnorientedVirtualTangleDiagram (IsBeside besideEnd besidePlace)

variable {n m n' m' : ℕ} (D : Canon.UnorientedVirtualTangleDiagram (n + m))
  (E : Canon.UnorientedVirtualTangleDiagram (n' + m'))
  {G : Canon.UnorientedVirtualTangleDiagram ((n + n') + (m + m'))}

/-- The juxtaposition of the records of two codes, with the ends numbered counterclockwise round the
strip that holds both tangles. -/
def beside : VirtualTangleDiagram ((n + n') + (m + m')) :=
  ((ofCode D).juxtapose (ofCode E)).renumber (finSumFinEquiv.symm.trans (besideEnd n m n' m'))

variable {D E}

/-- The places of two codes, as those of the juxtaposition of their records. -/
def besideMark (D : Canon.UnorientedVirtualTangleDiagram (n + m))
    (E : Canon.UnorientedVirtualTangleDiagram (n' + m')) :
    D.Place ⊕ E.Place ≃
      ArcEnd (Fin (D.numCrossings + E.numCrossings)) (fun _ => 4) ((n + n') + (m + m')) :=
  ((Equiv.sumCongr (slotEquiv _ _) (slotEquiv _ _)).trans (juxtaposeEnd _ _ _ _)).trans
    (Equiv.sumCongr (finSumFinEquiv.symm.trans (besideEnd n m n' m')) (Equiv.refl _))

/-- The arcs of the juxtaposition are the edges of the two codes. -/
theorem pair_besideMark (x : D.Place ⊕ E.Place) :
    (beside D E).arcs.pair (besideMark D E x) = besideMark D E (Sum.map D.edge E.edge x) := by
  have h : Sum.map (finSumFinEquiv.symm.trans (besideEnd n m n' m')).symm id (besideMark D E x) =
      juxtaposeEnd D.numCrossings E.numCrossings (n + m) (n' + m')
        (Sum.map (slotEquiv _ _) (slotEquiv _ _) x) :=
    (Equiv.sumCongr _ (Equiv.refl _)).symm_apply_apply _
  have h' : Sum.map (ofCode D).arcs.pair (ofCode E).arcs.pair
      (Sum.map (slotEquiv _ _) (slotEquiv _ _) x) =
      Sum.map (slotEquiv _ _) (slotEquiv _ _) (Sum.map D.edge E.edge x) := by
    rcases x with x | x
    · exact congrArg Sum.inl (pair_slotEquiv D x)
    · exact congrArg Sum.inr (pair_slotEquiv E x)
  refine congrArg (Sum.map (finSumFinEquiv.symm.trans (besideEnd n m n' m')) id) ?_
  refine (congrArg ((ofCode D).juxtapose (ofCode E)).arcs.pair h).trans
    (congrArg (juxtaposeEnd _ _ _ _) ?_)
  exact (congrArg (Sum.map _ _) ((juxtaposeEnd _ _ _ _).symm_apply_apply _)).trans h'

/-- The places of two tangles side by side, in the two forms. -/
theorem slotEquiv_besidePlace (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings)
    (x : D.Place ⊕ E.Place) :
    slotEquiv G.numCrossings _ (besidePlace D E e x) =
      relabel (finSumFinEquiv.symm.trans e) (fun _ => 0) (besideMark D E x) := by
  rcases x with (⟨c, s⟩ | i) | (⟨c, s⟩ | i) <;>
    simp [slotEquiv, besidePlace, besideMark, juxtaposeEnd, relabel, Equiv.sigmaCongr]

/-- **Codes side by side.** The code `G` is that of `D` with `E` on its right, with the crossings
numbered by `e`, exactly when the record of `G` is the juxtaposition of the two records with the
crossings numbered by `e`. -/
theorem isBeside_iff {e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G.numCrossings} :
    IsBeside D E G e ↔ (beside D E).arcs.loops = (ofCode G).arcs.loops ∧
      ∀ x, (ofCode G).arcs.pair (relabel (finSumFinEquiv.symm.trans e) (fun _ => 0) x) =
        relabel (finSumFinEquiv.symm.trans e) (fun _ => 0) ((beside D E).arcs.pair x) := by
  rw [(besideMark D E).forall_congr_right.symm]
  have key (x : D.Place ⊕ E.Place) :
      (ofCode G).arcs.pair (relabel (finSumFinEquiv.symm.trans e) (fun _ => 0)
          (besideMark D E x)) = relabel (finSumFinEquiv.symm.trans e) (fun _ => 0)
            ((beside D E).arcs.pair (besideMark D E x)) ↔
        G.edge (besidePlace D E e x) = besidePlace D E e (Sum.map D.edge E.edge x) :=
    (Eq.congr ((congrArg _ (slotEquiv_besidePlace e x).symm).trans (pair_slotEquiv G _))
      ((congrArg _ (pair_besideMark x)).trans (slotEquiv_besidePlace e _).symm)).trans
        (slotEquiv _ _).apply_eq_iff_eq
  exact ⟨fun h => ⟨h.numFreeCircles.symm, fun x => (key x).2 (h.edge x)⟩,
    fun h => ⟨fun x => (key x).1 (h.2 x), h.1.symm⟩⟩

/-- **Diagrams side by side.** The codes of the juxtaposition of two tangles in strips are the codes
of the diagrams that have a code with one of the tangles on the right of the other. -/
theorem isIso_beside_iff :
    (((ofCode D).juxtapose (ofCode E)).renumber
      (finSumFinEquiv.symm.trans (besideEnd n m n' m'))).IsIso (ofCode G) ↔
    ∃ (G' : Canon.UnorientedVirtualTangleDiagram ((n + n') + (m + m')))
      (e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin G'.numCrossings),
      IsBeside D E G' e ∧ G'.IsIso G := by
  change (beside D E).IsIso (ofCode G) ↔ _
  have hX : ∀ c, (beside D E).oddOver c = true := fun c => by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · exact Fin.append_left _ _ c
    · exact Fin.append_right _ _ c
  obtain ⟨F, hF⟩ : beside D E ∈ Set.range ofCode := by
    rw [range_ofCode]
    exact hX
  have hF' : ∃ e : Fin D.numCrossings ⊕ Fin E.numCrossings ≃ Fin F.numCrossings,
      IsBeside D E F e := by
    obtain ⟨e, h⟩ : ∃ e : Fin (beside D E).numCrossings ≃ Fin (ofCode F).numCrossings,
        (beside D E).arcs.loops = (ofCode F).arcs.loops ∧
          ∀ x, (ofCode F).arcs.pair (relabel e (fun _ => 0) x) =
            relabel e (fun _ => 0) ((beside D E).arcs.pair x) := by
      rw [hF]
      exact ⟨Equiv.refl _, rfl, fun x => by rw [relabel_refl_zero, relabel_refl_zero]⟩
    have he : finSumFinEquiv.symm.trans (finSumFinEquiv.trans e) = e :=
      Equiv.ext fun x => congrArg e (finSumFinEquiv.apply_symm_apply x)
    exact ⟨finSumFinEquiv.trans e, isBeside_iff.2 (he.symm ▸ h)⟩
  rw [← hF, isIso_ofCode_iff]
  constructor
  · intro h
    obtain ⟨e, he⟩ := hF'
    exact ⟨F, e, he, h⟩
  · rintro ⟨G', e, he, h⟩
    refine Canon.UnorientedVirtualTangleDiagram.IsIso.trans ?_ h
    rw [← isIso_ofCode_iff, hF]
    refine ⟨(isBeside_iff.1 he).1, _, _, (isBeside_iff.1 he).2, fun c => ?_⟩
    rw [hX]
    rfl

end Published3.Links.VirtualTangleCode
