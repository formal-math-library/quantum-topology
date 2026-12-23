/-
Disjoint unions of unions of discs with values.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Dissection
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.UnionFillings
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.UnionChains
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.UnionLists

/-!
# Disjoint unions of discs with values

If two unions of discs have the expected values under a system of discs, so has their disjoint
union: its value is the product of the two cells.

## Main results

* `StatementNotions.OpenModuli.DiscCells.exists_union`
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli.DiscCells

open OrientedSimplicialSet SurfaceFamily

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}
  {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X X' Y Y' : Open K d L}
  (W : DiscCells D X Y) (W' : DiscCells D X' Y')

/-- The value of a disjoint union. -/
theorem exists_functor_map_disjointUnion
    {Z : SurfaceFamily (boundaryType (tensorObj X X')).1 (boundaryType (tensorObj Y Y')).1 0} {i j}
    (h : IsUnion W.surface W'.surface Z i j) {o : (orientationTheory L).Or Z}
    (ho : (orientationTheory L).Glues j i W'.orientation W.orientation o) :
    ∃ k : K, k ≠ 0 ∧ D.functor.map (ObjectProperty.homMk (chainClass K d
      (W.list.disjointUnion W'.list)) : tensorObj X X' ⟶ tensorObj Y Y') =
        k • (Z.allFillings o).chains (α := boundaryType (tensorObj X X'))
          (β := boundaryType (tensorObj Y Y')) K d
            ((nervePairing (uliftPair.{u} h.addFillings)).cross K 0 W.cell W'.cell) := by
  obtain ⟨dim, hdim⟩ := W'.surface.exists_dim K
  have h1 := FlaggedFamily.union_chains (α := boundaryType X) (α' := boundaryType Y)
    (β := boundaryType X') (β' := boundaryType Y') (x := W.surface.allFillings W.orientation)
    (y := W'.surface.allFillings W'.orientation) (z := Z.allFillings o) h ho (f := h.addFillings)
    (fun _ _ => rfl) K d W.cell (isCell_iff.1 (W'.isCell_cell dim W'.least hdim rfl)).2.2.2
  exact ⟨_, ((Int.negOnePow _).isUnit.map (Int.castRingHom K)).ne_zero,
    (congrArg D.functor.map (tensorHom_chainClass W.list W'.list).symm).trans
      ((D.value_tensorHom _ _).trans ((congrArg₂ (fun f g => tensorHom f g) W.functor_map
        W'.functor_map).trans h1))⟩

/-- **Disjoint unions** of unions of discs with values. -/
theorem exists_union : ∃ V : DiscCells D (tensorObj X X') (tensorObj Y Y'),
    V.free = W.free + W'.free ∧
      (∀ e, V.surface.next (Sum.map (Fin.castAdd _) (Fin.castAdd _) e) =
        Sum.map (Fin.castAdd _) (Fin.castAdd _) (W.surface.next e)) ∧
      ∀ e, V.surface.next (Sum.map (Fin.natAdd _) (Fin.natAdd _) e) =
        Sum.map (Fin.natAdd _) (Fin.natAdd _) (W'.surface.next e) := by
  obtain ⟨Z, i, j, h⟩ := exists_isUnion W.surface W'.surface
  obtain ⟨o, ho⟩ := (orientationTheory L).exists_glues_union h W.orientation W'.orientation
  obtain ⟨k, hk, hv⟩ := W.exists_functor_map_disjointUnion W' h ho
  let c := k • (nervePairing (uliftPair.{u} h.addFillings)).cross K 0 W.cell W'.cell
  refine ⟨{ list := W.list.disjointUnion W'.list
            surface := Z
            free := W.free + W'.free
            orientation := o
            cell := c
            isDiscs_list := isDiscs_disjointUnion W.isDiscs_list W'.isDiscs_list
              (fun e => Z.next.symm_apply_eq.2 ?_) fun e => Z.next.symm_apply_eq.2 ?_
            isDiscs_surface := h.isDiscs W.isDiscs_surface W'.isDiscs_surface
            isThick_surface := h.isThick W.isThick_surface W'.isThick_surface
            functor_map := hv.trans (map_smul _ _ _).symm
            isCell_cell := fun dim A hdim hA => ?_ }, rfl, h.next_left, h.next_right⟩
  · exact (congrArg _ (W.surface.next.apply_symm_apply e).symm).trans (h.next_left _).symm
  · exact (congrArg _ (W'.surface.next.apply_symm_apply e).symm).trans (h.next_right _).symm
  · obtain ⟨dim₁, hdim₁⟩ := W.surface.exists_dim K
    obtain ⟨dim₂, hdim₂⟩ := W'.surface.exists_dim K
    obtain rfl : h.addFillings (W.least, W'.least) = A := by
      obtain ⟨B, rfl⟩ := h.surjective_addFillings A
      exact le_antisymm (h.addFillings.monotone ⟨B.1.2.leastArcs_subset, B.2.2.leastArcs_subset⟩)
        (hA.trans_subset (h.addFillings _).2.leastArcs_subset)
    have h1 : Function.Surjective (uliftPair.{u} h.addFillings) := fun B => by
      obtain ⟨A, hA⟩ := h.surjective_addFillings B.down
      exact ⟨(⟨A.1⟩, ⟨A.2⟩), ULift.ext _ _ hA⟩
    exact ((W.isCell_cell dim₁ W.least hdim₁ rfl).cross (f := uliftPair.{u} h.addFillings)
      hdim₁ hdim₂ hdim (fun a b hab => h.le_of_addFillings_le hab)
        (h1.range_eq ▸ isUpperSet_univ) (W'.isCell_cell dim₂ W'.least hdim₂ rfl)).smul hk

end StatementNotions.OpenModuli.DiscCells

end
