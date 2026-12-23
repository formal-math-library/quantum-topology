import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.MainEquivalence.UnitCones.UnitCone
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# The cone of the unit along the empty prestack

If a functor on a prestack in groupoids has elements only over the zero algebra, there are no
crystals but zero on the prestack of its elements.  So the direct image of the structure sheaf is
zero, and the cone of the unit is a shift of the structure sheaf.

## Main results

* `SatakeTheory.MainEquivalence.isZero_of_isEmpty`: there are no crystals but zero.
* `SatakeTheory.MainEquivalence.isUnitCone_of_isEmpty`: the cone of the unit.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.ClassicalPrestack Limits Pretriangulated
open DerivedGeometry hiding unitObject
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (unitObject)
open scoped ZeroObject

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {F : X.obj ⥤ Type u}

/-- There are no crystals but zero over the zero algebra. -/
theorem isZero_of_isEmpty (hF : ∀ a, Nontrivial (X.p.obj a) → IsEmpty (F.obj a))
    (N : StableHomotopy (isStableCategory_qcoh (elementsPrestack X F).deRham)) : IsZero N :=
  isZero_iff_zeroOver_univ.2 fun y _ => zeroOver_subsingleton y
    (not_nontrivial_iff_subsingleton.1 fun hy => (hF _ hy).false (classicalPointAt y).2)

/-- **The cone of the unit along the empty prestack** is a shift of the structure sheaf. -/
theorem isUnitCone_of_isEmpty (hF : ∀ a, Nontrivial (X.p.obj a) → IsEmpty (F.obj a)) :
    IsUnitCone (pullbackCrystals (elementsProj X F)) (unitObject X.deRham)
      ((unitObject X.deRham)⟦(1 : ℤ)⟧) :=
  ⟨0, 0, 0, 0, 𝟙 _, fun N => ⟨fun _ _ _ => (isZero_zero _).eq_of_tgt _ _,
    fun f => ⟨0, (isZero_of_isEmpty hF _).eq_of_tgt _ _⟩⟩, (isZero_of_isEmpty hF _).eq_of_tgt _ _,
    contractible_distinguished₂ _⟩

end SatakeTheory.MainEquivalence

end
