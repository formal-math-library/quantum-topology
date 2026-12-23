import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.BowlValue
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.StrandDuality
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.TensorUnits
import Canon.Lemmas.Supplements.CobordismAction.Proofs.DiscChains

/-!
# Strips and discs with chains of strands and beads

In a target with duals a strip with a chain of strands and beads can be bent to a disc with the same
chain in its middle.  So the strips over the gaps of a standard cell are attached to the framed
bordisms when the discs are.

## Main results

* `Supplements.areAttached_strips_of_discs`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion
open HigherCat (SegalGamma NUpleSimplicialSpace IsSymmetricMonoidalComplete HasDuals)
open CobordismLow.Local
open CobordismLow.Slices (elementMap)
open CobordismSingularities

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {len : Fin 3 → ℕ} {c : Fin 2 → ℝ}

variable (len) in
/-- The vertices of a box with a chain are those of the chains of a standard cell. -/
def chainVertices : ∀ i, Fin ((boxIndex ⦋len 2⦌ i).len + 1) ↪o Fin ((chainIndex len i).len + 1) :=
  fun i => match i with
  | 0 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 1 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 2 => RelEmbedding.refl (α := Fin (len 2 + 1)) (· ≤ ·)

/-- Both have the same vertices. -/
theorem surjective_chainVertices (i : Fin 3) : Function.Surjective (chainVertices len i) :=
  match i with
  | 0 => Function.surjective_id
  | 1 => Function.surjective_id
  | 2 => Function.surjective_id

/-- **Discs at any place.**  The discs with chains are attached at one place if and only if they are
at the place of the round strand. -/
theorem areAttached_discChain_iff (hC : IsTarget C) (hc : IsInnerPlace c) :
    AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (chainIndex len))).ι
        (fun g => elementMap (discChain hc g)) ↔
      AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        (fun g => elementMap (d := Index.mk 1 (boxIndex ⦋len 2⦌))
          (roundCell isRoundPair_disc g)) := by
  have : Mono (emptyPictures len) := mono_emptyPicture _
  refine (areAttached_iff_of_π₀ (r := emptyPictures len) (y := discChain isInnerPlace_sidePlace) hC
    (fun p f hf => exists_emptyPicture_eq _ f hf p)
      fun g => π₀_discStrand g.1.2 g.2.2 isOuterSelection_chainSelection hc _).trans ?_
  refine (areAttached_iff_of_surjective (surjective_chainVertices (len := len))).symm.trans ?_
  refine iff_of_eq (congrArg (AreAttached C _ _) (funext fun g => congrArg elementMap ?_))
  refine (boxPart_eq_reindex _ _).trans ((roundStrand_reindex _ _ _ _).trans
    (roundStrand_congr _ _ _ _ (funext fun i => ?_)))
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- The strip depends only on the selected intervals. -/
theorem roundStrip_congr {k : Fin 3 → ℕ} {a b : ℕ} (ha : a < len 0) (hb : b < len 1)
    {f f' : ∀ i, Fin (k i + 1) →o Fin (roundLength (len 2) i + 1)} (hf : IsInnerSelection f)
    (hf' : IsInnerSelection f') (h : f = f') : roundStrip ha hb hf = roundStrip ha hb hf' := by
  subst h
  rfl

/-- The strips over the chains of a standard cell. -/
theorem areAttached_roundStrip_iff :
    AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (chainIndex len))).ι
        (fun g : Fin (len 0) × Fin (len 1) => elementMap (F := pictureDiagram len)
          (d := Index.mk 1 (chainIndex len))
            (roundStrip g.1.2 g.2.2 isInnerSelection_stripSelection)) ↔
      AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (boxIndex ⦋len 2⦌))).ι
        fun g : Fin (len 0) × Fin (len 1) => elementMap (F := pictureDiagram len)
          (d := Index.mk 1 (boxIndex ⦋len 2⦌))
            (roundStrip g.1.2 g.2.2 isInnerSelection_roundCuts) := by
  refine (areAttached_iff_of_surjective (surjective_chainVertices (len := len))).symm.trans ?_
  refine iff_of_eq (congrArg (AreAttached C _ _) (funext fun g => congrArg elementMap ?_))
  refine (boxPart_eq_reindex _ _).trans ((PictureTuple.gamma_reindex _ _ _).symm.trans
    ((congrArg (PictureTuple.gamma _) (roundSides_reindex _ _ _ _)).trans
      (roundStrip_congr _ _ _ _ (funext fun i => ?_))))
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- **Strips are bent to discs.**  For a target with duals the strips over the gaps of a standard
cell are attached to the framed bordisms when the discs with the same chains are. -/
theorem areAttached_strips_of_discs (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hc : IsInnerPlace c)
    (h : AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (chainIndex len))).ι
      fun g => elementMap (discChain hc g)) :
    AreAttached C (emptyPictures len) (part (loopedFaces (Set.Iic 1) (chainIndex len))).ι
      fun g : Fin (len 0) × Fin (len 1) => elementMap (F := pictureDiagram len)
        (d := Index.mk 1 (chainIndex len))
          (roundStrip g.1.2 g.2.2 isInnerSelection_stripSelection) :=
  areAttached_roundStrip_iff.2 ((areAttached_strip_iff_half hC
    (fun z => isUnitSquare_tensorCube hC hD z _ _ (by exact one_ne_zero (α := Fin 3))
      (by exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩) rfl rfl rfl)
        fun z => isIso_tensorCube hC z _ _).2
        ((areAttached_half_iff_disc_of_hasDuals hC hD).2 ((areAttached_discChain_iff
          (isTarget_of_isSymmetricMonoidalComplete hC) hc).1 h)))

end Supplements
