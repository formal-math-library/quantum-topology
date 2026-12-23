import Canon.Lemmas.Supplements.CobordismAction.Proofs.GapChains

/-!
# The gaps of a box

A box is attached along its faces with only one vertex in one of the first two directions exactly
when its parts over the gaps of these directions are.

## Main definitions

* `Supplements.gapVertices g`: the vertices of a part.

## Main results

* `Supplements.areAttached_iff_gaps`
-/

open CategoryTheory Opposite HigherCat CobordismSingularities
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {len : Fin 3 → ℕ} {S S' : Diagram 3}
  {r : S ⟶ S'}

/-- The gaps of a box in the first direction. -/
def firstGap (e : Fin (len 0)) : ∀ i, Fin ((SimplexCategory.mk (![1, len 1, len 2] i)).len + 1) ↪o
    Fin ((SimplexCategory.mk (len i)).len + 1)
  | 0 => intervalEnds e
  | 1 => RelEmbedding.refl (α := Fin (len 1 + 1)) (· ≤ ·)
  | 2 => RelEmbedding.refl (α := Fin (len 2 + 1)) (· ≤ ·)

/-- The gaps in the second direction of these parts. -/
def secondGap (e : Fin (len 1)) : ∀ i, Fin ((chainIndex len i).len + 1) ↪o
    Fin ((SimplexCategory.mk (![1, len 1, len 2] i)).len + 1)
  | 0 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 1 => intervalEnds e
  | 2 => RelEmbedding.refl (α := Fin (len 2 + 1)) (· ≤ ·)

/-- The part of a box over a gap in the first two directions. -/
def gapVertices (g : Fin (len 0) × Fin (len 1)) :
    ∀ i, Fin ((chainIndex len i).len + 1) ↪o Fin ((SimplexCategory.mk (len i)).len + 1)
  | 0 => intervalEnds g.1
  | 1 => intervalEnds g.2
  | 2 => RelEmbedding.refl (α := Fin (len 2 + 1)) (· ≤ ·)

/-- **A box** is attached exactly when its parts over the gaps of the first two directions are. -/
theorem areAttached_iff_gaps (hC : IsTarget C) [Mono r]
    {b : (S'.obj (Index.mk 1 fun i => .mk (len i))).obj (op (.mk 0))}
    {s : (part (loopedFaces (Set.Iic (1 : Fin 3)) fun i => .mk (len i))).toDiagram ⟶ S}
    (hs : s ≫ r =
      (part (loopedFaces (Set.Iic (1 : Fin 3)) fun i => .mk (len i))).ι ≫ elementMap b) :
    AreAttached C r (part (loopedFaces (Set.Iic (1 : Fin 3)) fun i => .mk (len i))).ι
        (fun _ : PUnit => elementMap b) ↔
      AreAttached C r (part (loopedFaces (Set.Iic (1 : Fin 3)) (chainIndex len))).ι
        fun g : Fin (len 0) × Fin (len 1) => elementMap (boxPart (gapVertices g) b) := by
  let t (p : PUnit × Fin (len 0)) := Sub.lift ((part (loopedFaces (Set.Iic (1 : Fin 3))
      fun i => .mk (![1, len 1, len 2] i))).ι ≫ faceMap (firstGap p.2) (.refl (Fin 1)))
    (part (loopedFaces (Set.Iic (1 : Fin 3)) fun i => .mk (len i))) fun {d _} z =>
      (congrArg (· ∈ loopedFaces _ _) (face_faceHom_comp (d := d) (firstGap p.2) (.refl (Fin 1))
        z.1)).mpr (embFace_mem_loopedFaces.2 z.2)
  refine (areAttached_iff_intervals (d := 0) hC (by decide) firstGap ?_ range_intervalEnds
    fun _ : PUnit => hs).trans ((areAttached_iff_intervals (d := 1) hC (by decide) secondGap ?_
      range_intervalEnds (s := fun p => t p ≫ s) fun p => ?_).trans ?_)
  · intro e i hi
    fin_cases i
    exacts [absurd rfl hi, Function.surjective_id, Function.surjective_id]
  · intro e i hi
    fin_cases i
    exacts [Function.surjective_id, absurd rfl hi, Function.surjective_id]
  · rw [Category.assoc, hs]
    rfl
  · refine Iff.trans (iff_of_eq (congrArg (AreAttached C r _) (funext fun p => ?_)))
      (areAttached_comp_equiv_iff hC ((Equiv.punitProd (Fin (len 0))).prodCongr (.refl _)))
    refine (congrArg (faceMap _ _ ≫ ·) (faceMap_elementMap _ b)).trans
      ((faceMap_elementMap _ _).trans (congrArg elementMap ((boxPart_boxPart _ _ _).trans
        (congrArg (boxPart · b) (funext fun i => ?_)))))
    fin_cases i <;> rfl

end Supplements

end
