import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.Monadicity.TopDelta

/-!
# The stage of the maps that keep the last vertex

In the stage of the subcategory of `Δ¹ᵒᵖ` of the maps that keep the last vertex, the part at
time `0` is coreflective: the coreflection of an interval at time `1` is that interval with a
further last vertex, and its counit leaves that vertex out.  The point is a zero object of the
part at time `0`.  Free modules are transports along the counit (compare Lurie, *Higher
algebra*, Corollary 4.2.4.8).
-/

universe u

open CategoryTheory Simplicial Opposite

namespace SatakeTheory.RankOne.InfinityCat.SectionKan.LastVertexStage

open _root_.InfinityCat

/-! ### Inert maps -/

/-- Leaving out the further last vertex is inert. -/
theorem isInert_skipMarked (X : DeltaN.{u} 1) : DeltaN.IsInert (DeltaN.skipMarked.app X) :=
  fun k i => by
    change (((Fin.last ((X.shape k).len + 1)).succAbove i : Fin _) : ℕ) =
      ((Fin.last ((X.shape k).len + 1)).succAbove 0 : Fin _) + i
    simp

/-- Adjoining a last vertex to a map that keeps the last vertex and is inert gives an inert
map. -/
theorem isInert_addMarked {X Y : DeltaN.{u} 1} (f : X ⟶ Y) (hf : DeltaN.IsInert f)
    (hl : (f 0).toOrderHom (Fin.last _) = Fin.last _) :
    DeltaN.IsInert (DeltaN.addMarked.map f) := fun k i => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have h₀ : (((SimplexCategory.addTop.map (f 0)).toOrderHom 0 : Fin _) : ℕ) =
      ((f 0).toOrderHom 0 : ℕ) :=
    congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f 0) 0)
  refine Eq.trans ?_ (congrArg (· + (i : ℕ)) h₀.symm)
  induction i using Fin.lastCases with
  | last =>
    refine (congrArg Fin.val (SimplexCategory.addTop_map_apply_last (f 0))).trans ?_
    have h : (Y.shape 0).len = ((f 0).toOrderHom 0 : ℕ) + (X.shape 0).len :=
      (congrArg Fin.val hl).symm.trans (hf 0 (Fin.last _))
    exact (congrArg (· + 1) h).trans (add_assoc _ _ _)
  | cast i =>
    exact (congrArg Fin.val (SimplexCategory.addTop_map_apply_castSucc (f 0) i)).trans (hf 0 i)

end SatakeTheory.RankOne.InfinityCat.SectionKan.LastVertexStage
