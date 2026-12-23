import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ExponentialCharacter
import Canon.Lemmas.MainEquivalence.MovingDivisors.PairsOver
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ColourCoefficient

/-!
# Products with exponentials at smooth points

The complex at a smooth point of the product of a sheaf with the exponential of a function is the
complex of the sheaf, twisted by the value of the function.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_tensorLeft_colourComplex_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (affineLine)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsStatement (IsExponentialCrystal lineValue)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- Functors that commute with an equivalence, followed by another functor. -/
theorem nonempty_inv_comp_iso {C D V : Type*} [Category* C] [Category* D] [Category* V] (τ : C ⥤ V)
    [τ.IsEquivalence] {c : C ⥤ D} {E : V ⥤ V} {S : D ⥤ D}
    (h : ∀ {T : C ⥤ C}, (T ⋙ τ ≅ τ ⋙ E) → Nonempty (T ⋙ c ≅ c ⋙ S)) :
    Nonempty (E ⋙ τ.inv ⋙ c ≅ (τ.inv ⋙ c) ⋙ S) := by
  let i := τ.asEquivalence.counitIso
  obtain ⟨t⟩ := h (T := τ ⋙ E ⋙ τ.inv) (Functor.isoWhiskerLeft (τ ⋙ E) i)
  exact ⟨Functor.isoWhiskerRight i.symm (E ⋙ τ.inv ⋙ c) ≪≫ Functor.isoWhiskerLeft τ.inv t⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (DerivedGeometry.Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e)

include he

/-- **Products with exponentials** are twists at smooth points. -/
theorem nonempty_tensorLeft_colourComplex_iso {X : ClassicalPrestack k}
    (G : X.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory)
    (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
    Nonempty (tensorLeft (lineColour G e) ⋙ colourComplex w ≅
      colourComplex w ⋙ exponentialTwist (lineValue G w)) := by
  let τ : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ sheafColours X.deRham :=
    toSheafColours _
  have : τ.IsEquivalence := isEquivalence_toSheafColours _
  exact nonempty_inv_comp_iso τ fun i => nonempty_tensorTwist_iso he G w i

/-- Products with the exponential of a function on an affine scheme. -/
theorem nonempty_tensorLeft_functionMap_iso {A : CommAlgCat.{u} k} [Algebra.Smooth k A] (a : A) :
    Nonempty (tensorLeft (lineColour (functionMap a) e) ⋙ colourComplex (basePoint A) ≅
      colourComplex (basePoint A) ⋙ exponentialTwist a) := by
  have h := nonempty_tensorLeft_colourComplex_iso he (functionMap a) (basePoint A)
  rwa [lineValue_functionMap] at h

end SatakeTheory.MainEquivalence

end
