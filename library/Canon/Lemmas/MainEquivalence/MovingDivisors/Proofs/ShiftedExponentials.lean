import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InvertibleNear
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExponentialProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ShiftedSheaves

/-!
# Exponentials in a degree

The exponential of a function on a smooth affine scheme can be shifted.  Products with it are, on
complexes, shifts of the twist by the function.

## Main definitions and results

* `SatakeTheory.MainEquivalence.shiftedExponential`: the exponential of a function in a degree.
* `SatakeTheory.MainEquivalence.nonempty_tensorLeft_shiftedExponential_iso`: products with it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial LanglandsSpectral
open DerivedGeometry (Prestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsStatement (IsExponentialCrystal)
open SatakeTheory.CoarseFunctor.Joint (exponentialTwist lineColour)
open SatakeTheory.Tori (nonempty_toSheafColours_comp_tensorRight_iso)

namespace SatakeTheory.MainEquivalence

/-- Composites of functors that commute with a functor up to endofunctors. -/
theorem nonempty_comp_square {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {T T' S : 𝒞 ⥤ 𝒞}
    {C : 𝒞 ⥤ 𝒟} {E σ : 𝒟 ⥤ 𝒟} (j : T' ≅ T ⋙ S) (t : T ⋙ C ≅ C ⋙ E) (s : S ⋙ C ≅ C ⋙ σ) :
    Nonempty (T' ⋙ C ≅ C ⋙ E ⋙ σ) :=
  ⟨Functor.isoWhiskerRight j C ≪≫ Functor.isoWhiskerLeft T s ≪≫ Functor.isoWhiskerRight t σ⟩

variable {k : Type u} [Field k] [CharZero k]

/-- Shifts of crystals and of sheaves. -/
theorem nonempty_toSheafColours_shift_iso (Y : Prestack k) (n : ℤ) :
    Nonempty (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ⋙ toSheafColours Y ≅
      toSheafColours Y ⋙ colourShift Y n) := by
  have := isEquivalence_toSheafColours Y
  exact ⟨Functor.isoWhiskerRight (toSheafColours Y).asEquivalence.unitIso
    (shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) n ⋙ toSheafColours Y)⟩

/-- Products with shifts are shifts of products. -/
theorem nonempty_tensorLeft_colourShift_iso {Y : Prestack k} (M : sheafColours Y) (n : ℤ) :
    Nonempty (tensorLeft ((colourShift Y n).obj M) ≅ tensorLeft M ⋙ colourShift Y n) := by
  have := isEquivalence_toSheafColours Y
  obtain ⟨u, ⟨i⟩⟩ := exists_units_shift_iso_tensorClass Y n
  let U : sheafColours Y := (fromSkeleton _).obj (Units.val u)
  obtain ⟨r⟩ := nonempty_toSheafColours_comp_tensorRight_iso U
  have hU : toSkeleton U = u := toSkeleton_fromSkeleton_obj _
  rw [hU] at r
  let τ := toSheafColours Y
  let s : colourShift Y n ≅ tensorLeft U :=
    Functor.isoWhiskerLeft τ.inv (Functor.isoWhiskerRight i τ ≪≫ r.symm) ≪≫
      Functor.isoWhiskerRight τ.asEquivalence.counitIso (tensorRight U) ≪≫
        (BraidedCategory.tensorLeftIsoTensorRight U).symm
  exact ⟨(curriedTensor _).mapIso (s.app M) ≪≫ tensorLeftTensor U M ≪≫
    Functor.isoWhiskerLeft (tensorLeft M) s.symm⟩

variable (e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) {A : CommAlgCat.{u} k}
  (ψ : A) (n : ℤ)

/-- The exponential of a function on an affine scheme, in a degree. -/
def shiftedExponential : sheafColours (affineBase A).deRham :=
  (colourPullback (deRhamMap (functionMap ψ))).obj
    ((toSheafColours _).obj ((shiftFunctor (StableHomotopy (isStableCategory_qcoh _)) n).obj
      (SSet.hoObj e)))

/-- The exponential in a degree is a shift of the exponential. -/
theorem nonempty_shiftedExponential_iso : Nonempty (shiftedExponential e ψ n ≅
    (colourShift _ n).obj (lineColour (functionMap ψ) e)) := by
  obtain ⟨i⟩ := nonempty_toSheafColours_shift_iso (affineLine k).deRham n
  obtain ⟨j⟩ := nonempty_colourShift_pullback (deRhamMap (functionMap ψ)) n
  exact ⟨(colourPullback (deRhamMap (functionMap ψ))).mapIso (i.app (SSet.hoObj e)) ≪≫ j.app _⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k A] {e}

/-- **Products with the exponential in a degree** are shifts of twists. -/
theorem nonempty_tensorLeft_shiftedExponential_iso (he : IsExponentialCrystal e) :
    Nonempty (tensorLeft (shiftedExponential e ψ n) ⋙ colourComplex (basePoint A) ≅
      colourComplex (basePoint A) ⋙ exponentialTwist ψ ⋙ shiftFunctor _ n) := by
  obtain ⟨i⟩ := nonempty_shiftedExponential_iso e ψ n
  obtain ⟨j⟩ := nonempty_tensorLeft_colourShift_iso (lineColour (functionMap ψ) e) n
  obtain ⟨s⟩ := nonempty_colourShift_complex (basePoint A) n
  obtain ⟨t⟩ := nonempty_tensorLeft_functionMap_iso he ψ
  exact nonempty_comp_square ((curriedTensor _).mapIso i ≪≫ j) t s

end SatakeTheory.MainEquivalence

end
