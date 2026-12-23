import Canon.Lemmas.InfinityCat.Operators.TensorShift
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourInstances
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.UnitScalars

/-!
# Shifts are linear over the functions

The functions on a prestack, the endomorphisms of the unit of its sheaves, act on all sheaves.  As
the shift by `-1` is the tensor product with a sheaf, the shifts commute with this action.

## Main results

* `SatakeTheory.CoarseFunctor.map_unitScalar_of_iso`: monoidal categories where `⟦-1⟧` is a tensor
  product;
* `SatakeTheory.CoarseFunctor.map_unitScalar_shift`: sheaves.
-/

universe u

open CategoryTheory MonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral.RankOne

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The shifts of a monoidal category commute with the action of the endomorphisms of the unit if
the shift by `-1` is a tensor product. -/
theorem map_unitScalar_of_iso {D : Type*} [Category* D] [MonoidalCategory D] [HasShift D ℤ] {X : D}
    (e : tensorRight X ≅ shiftFunctor D (-1 : ℤ)) (a : End (𝟙_ D)) (n : ℤ) (M : D) :
    (shiftFunctor D n).map (unitScalar a M) = unitScalar a (M⟦n⟧) := by
  have key {F G : D ⥤ D} (i : F ≅ G) (h : ∀ M, F.map (unitScalar a M) = unitScalar a (F.obj M))
      (M : D) : G.map (unitScalar a M) = unitScalar a (G.obj M) := by
    rw [← cancel_epi (i.hom.app M), ← i.hom.naturality, h, comp_unitScalar]
  have h₁ (M : D) : (shiftFunctor D (-1 : ℤ)).map (unitScalar a M) = unitScalar a (M⟦(-1 : ℤ)⟧) :=
    key e (fun M => unitScalar_whiskerRight a M X) M
  have h₂ (M : D) : (shiftFunctor D (1 : ℤ)).map (unitScalar a M) = unitScalar a (M⟦(1 : ℤ)⟧) := by
    refine (shiftFunctor D (-1 : ℤ)).map_injective ?_
    rw [h₁]
    exact key (shiftFunctorCompIsoId D (1 : ℤ) (-1) (add_neg_cancel 1)).symm (fun _ => rfl) M
  have h₃ {m n : ℤ} (hm : ∀ M, (shiftFunctor D m).map (unitScalar a M) = unitScalar a (M⟦m⟧))
      (hn : ∀ M, (shiftFunctor D n).map (unitScalar a M) = unitScalar a (M⟦n⟧)) (M : D) :
      (shiftFunctor D (m + n)).map (unitScalar a M) = unitScalar a (M⟦m + n⟧) :=
    key (shiftFunctorAdd D m n).symm (fun M => (congrArg _ (hm M)).trans (hn _)) M
  induction n using Int.induction_on generalizing M with
  | zero => exact key (shiftFunctorZero D ℤ).symm (fun _ => rfl) M
  | succ n ih => exact h₃ ih h₂ M
  | pred n ih => exact h₃ ih h₁ M

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T : Prestack k}

attribute [local instance] hasShiftColours

/-- **The shifts are linear over the functions.** -/
theorem map_unitScalar_shift (a : End (𝟙_ (ColoursQCoh hm T))) (M : ColoursQCoh hm T) (n : ℤ) :
    (shiftFunctor _ n).map (unitScalar a M) = unitScalar a (M⟦n⟧) := by
  have := quasicategory_underlyingSSet_qcohMonoidal hm T
  let := hasShift_hoQCoh hm T
  let := (chosenColours hm T).commShift
  obtain ⟨e⟩ := nonempty_tensorRight_unit_shift_iso.{u} (C := qcohMonoidal hm T) (hoToColours hm T)
    rfl (suspensionHoQCoh hm T)
    (fun _ hT => preservesColimitsInEachVariable_qcoh_of_field hm T hT)
    (isStableCategory_qcoh T).exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh T) fun _ => inferInstance)
  exact map_unitScalar_of_iso e a n M

end SatakeTheory.CoarseFunctor

end
