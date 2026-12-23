import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Steps
import Canon.Lemmas.Supplements.CobordismAction.GapDatum
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedComponents
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedParts
import Canon.Lemmas.Supplements.CobordismAction.Proofs.AttachedStrands
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BendingChains

/-!
# Chains of strands and beads

Chains of strands and beads, one for every gap in the first two directions of a standard cell, are
attached to the bordisms without strands and beads.

## Main definitions

* `Supplements.chainIndex len`: the numbers of intervals of the chains.
* `Supplements.chainVertex x`, `Supplements.chainEdge e`: the strands and the beads of a chain.

## Main results

* `Supplements.areAttached_gapBeads`: the beads.
* `Supplements.areAttached_gapChains`: the chains.
-/

open CategoryTheory Opposite HigherCat CobordismSingularities
open CobordismLow.Local
open CobordismLow.Slices (elementMap)

noncomputable section

namespace Supplements

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {len : Fin 3 → ℕ}

/-- One interval in the first two directions and those of the cell in the third one. -/
def chainIndex (len : Fin 3 → ℕ) (i : Fin 3) : SimplexCategory := .mk (![1, 1, len 2] i)

/-- The vertices of a chain. -/
def chainVertex (x : Fin (len 2 + 1)) :
    ∀ i, Fin ((morphismIndex 3 2 i).len + 1) ↪o Fin ((chainIndex len i).len + 1)
  | 0 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 1 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 2 => OrderEmbedding.ofStrictMono (α := Fin 1) (fun _ => x) fun _ _ h => absurd h (by simp)

/-- The ends of an interval. -/
def intervalEnds {n : ℕ} (e : Fin n) : Fin 2 ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono ![e.castSucc, e.succ] (Fin.strictMono_iff_lt_succ.2 fun i => by
    obtain rfl := Fin.eq_zero i
    exact e.castSucc_lt_succ)

/-- The two ends. -/
theorem range_intervalEnds {n : ℕ} (e : Fin n) :
    Set.range (intervalEnds e) = {e.castSucc, e.succ} :=
  Matrix.range_cons_cons_empty _ _ _

/-- The intervals of a chain. -/
def chainEdge (e : Fin (len 2)) :
    ∀ i, Fin ((.mk 1 : SimplexCategory).len + 1) ↪o Fin ((chainIndex len i).len + 1)
  | 0 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 1 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 2 => intervalEnds e

/-- The index of the beads is that of a cube. -/
def beadCube : ∀ i, Fin ((.mk 1 : SimplexCategory).len + 1) ↪o Fin ((morphismIndex 3 3 i).len + 1)
  | 0 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 1 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)
  | 2 => RelEmbedding.refl (α := Fin 2) (· ≤ ·)

/-- **Beads.** Cubes in the components of the cones of the beads are attached to the bordisms
without beads. -/
theorem areAttached_gapBeads (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {x : GapBead len →
      ((Functor.uncurry.obj (gapDatum len).bord).obj (Index.mk 1 fun _ => .mk 1)).obj (op (.mk 0))}
    (h : ∀ e, SSet.π₀.mk (x e) = SSet.π₀.mk (boxPart beadCube ((gapDatum len).cone e))) :
    AreAttached C ((gapDatum len).strataUpTo 2).ι (part (boundary 1 fun _ => .mk 1)).ι
      fun e => elementMap (x e) := by
  have hA : Set.Iic (2 : Fin 3) = Set.univ := by
    ext i
    fin_cases i <;> simp
  have h' := (areAttached_iff_of_surjective (v := beadCube) fun i => by
    fin_cases i <;> exact Function.surjective_id).2 ((gapDatum len).areAttached_cones hC hD)
  rw [← part_loopedFaces_univ, ← hA]
  refine (areAttached_iff_of_π₀ (isTarget_of_isSymmetricMonoidalComplete hC) ?_ h).2 h'
  exact fun p f hf => ⟨⟨_, (gapDatum len).mem_strataUpTo_map
    (fun i _ => Nat.le_of_lt_succ i.isLt) f hf p⟩, rfl⟩

/-- **Chains of strands and beads.** When the strands of some chains are in the components of the
cones of the strands, and their beads are attached to the bordisms without beads, then the chains
are attached to the bordisms without strands and beads. -/
theorem areAttached_gapChains (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    {x : Fin (len 0) × Fin (len 1) →
      ((Functor.uncurry.obj (gapDatum len).bord).obj
        (Index.mk 1 (chainIndex len))).obj (op (.mk 0))}
    (hv : ∀ v : GapStrand len, SSet.π₀.mk (boxPart (chainVertex v.2) (x v.1)) =
      SSet.π₀.mk (((Functor.uncurry.map (gapDatum len).inclusion).app
        (Index.mk 1 (morphismIndex 3 2))).app _ ((gapDatum len).below.cone v)))
    (he : AreAttached C ((gapDatum len).strataUpTo 2).ι (part (boundary 1 fun _ => .mk 1)).ι
      fun e : GapBead len => elementMap (boxPart (chainEdge e.2) (x e.1))) :
    AreAttached C ((gapDatum len).strataUpTo 1).ι
      (part (loopedFaces (Set.Iic 1) (chainIndex len))).ι fun g => elementMap (x g) := by
  let X := gapDatum len
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have hA : insert (2 : Fin 3) (Set.Iic 1) = Set.univ := by
    ext i
    fin_cases i <;> simp
  have h₁ : ∀ i ∈ Set.Iic (1 : Fin 3), (i : ℕ) ≤ 1 := fun i hi => hi
  let t g := Sub.lift ((part (loopedFaces (insert (2 : Fin 3) (Set.Iic 1)) (chainIndex len))).ι ≫
    elementMap (x g)) (X.strataUpTo 2) fun {d _} z => X.mem_strataUpTo_map
      (fun i _ => Nat.le_of_lt_succ i.isLt) (d := d) z.1 z.2 _
  let s g := Sub.lift ((part (loopedFaces (Set.Iic (1 : Fin 3)) (chainIndex len))).ι ≫
    elementMap (x g)) (X.strataUpTo 1) fun {d _} z => X.mem_strataUpTo_map h₁ (d := d) z.1 z.2 _
  let q y := Sub.lift (faceMap (chainVertex (len := len) y) (.refl (Fin 1)))
    (part (loopedFaces (insert (2 : Fin 3) (Set.Iic 1)) (chainIndex len))) fun {d _} z _ =>
      ⟨2, Set.mem_insert _ _, (Finset.card_le_card ((face_comp_le (d' := d)
        (faceHom (chainVertex (len := len) y) (.refl (Fin 1))) z).1 2)).trans Finset.card_image_le⟩
  refine AreAttached.chains (r := Sub.homOfLE (X.strataUpTo_mono one_le_two))
    (r' := (X.strataUpTo 2).ι) (q := q) (t := t) (s := s) hT chainVertex ?_ ?_ (fun _ => rfl)
    chainEdge ?_ range_intervalEnds (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro y i hi
    fin_cases i
    exacts [Function.surjective_id, Function.surjective_id, absurd rfl hi]
  · exact fun y => show Set.range (fun _ : Fin 1 => y) = {y} from Set.range_const
  · intro e i hi
    fin_cases i
    exacts [Function.surjective_id, Function.surjective_id, absurd rfl hi]
  · let g : (Functor.uncurry.obj X.bord).obj (Index.mk 1 (morphismIndex 3 2)) ⟶
        (X.strataUpTo 2).toDiagram.obj (Index.mk 1 (morphismIndex 3 2)) :=
      { app l := TypeCat.ofHom fun (p : X.toShape.Tuple _ _ _) =>
          ⟨p, fun i hi β => p.eq_empty_of_lt (i := 2) rfl hi β⟩
        naturality l l' f := rfl }
    have hz : (fun p : (Fin (len 0) × Fin (len 1)) × Fin (len 2 + 1) => q p.2 ≫ t p.1) =
        fun v => elementMap (g.app _ (boxPart (chainVertex v.2) (x v.1))) := by
      funext v
      refine (cancel_mono (X.strataUpTo 2).ι).1 ?_
      rw [elementMap_comp]
      exact faceMap_elementMap _ _
    have h := X.areAttached_cones_below hC hD
    simp only [elementMap_comp] at h
    refine (congrArg (AreAttached C _ _) hz).mpr ((areAttached_iff_of_π₀ hT ?_
      fun v => congrArg (SSet.mapπ₀ g) (hv v)).2 h)
    exact fun p f hf => ⟨⟨_, X.mem_strataUpTo_map h₁ f hf p.1⟩, rfl⟩
  · rw [hA, part_loopedFaces_univ]
    exact (congrArg (AreAttached C _ _) (funext fun _ => faceMap_elementMap _ _)).mpr he

end Supplements

end
