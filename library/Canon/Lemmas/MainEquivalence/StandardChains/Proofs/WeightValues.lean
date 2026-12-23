import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ValuesAlong
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.LocalAgreement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingProducts

/-!
# Values of a weight at points of a curve

A sheaf on a curve has values at points of the curve over affine schemes.  The values of weight `κ`
are shifted by the degree `⟨2ρ, κ⟩`.

## Main definition and results

* `MainEquivalence.weightValue`: the values.
* `MainEquivalence.alongMap_weightValue`: they are natural.
* `MainEquivalence.isUnit_weightValue`: those of invertible sheaves are invertible.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
open ClassicalLanglands hiding schemePrestack
open LanglandsTheory.CrystalPoint (schemePrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses sheafClass pullbackClass)
open LanglandsSpectral
open SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor (unitObject)
open SSet

namespace MainEquivalence

variable {k H : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R S : CommAlgCat.{u} k}

/-- A point of a curve over an affine scheme. -/
@[reducible] def pointOnCurve (x : testScheme R ⟶ X) :
    (affineBase R).toBasedCategory ⥤ᵇ (schemePrestack X).toBasedCategory :=
  pointsTo (Z := schemePrestack X) ⟨R, x⟩

variable [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ) (κ : Λ →+ ℤ)
  (l : SheafClasses (schemePrestack X).deRham)

/-- **The value of weight `κ`** at a point of a curve of a sheaf on the curve. -/
def weightValue (x : testScheme R ⟶ X) : SheafClasses (affineBase R).deRham :=
  pullbackClass (deRhamMap (pointOnCurve x)) l *
    sheafClass ((unitObject (affineBase R).deRham)⟦-(κ T.twoRho)⟧).as.as

/-- Values of a weight are natural. -/
theorem alongMap_weightValue (f : R ⟶ S) (x : testScheme R ⟶ X) :
    alongMap f (weightValue T κ l x) = weightValue T κ l (testHom f ≫ x) := by
  refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
  · let a : (schemePrestack X).obj := ⟨R, x⟩
    let b : (schemePrestack X).obj := ⟨S, testHom f ≫ x⟩
    let m : a ⟶ b := CategoryOfElements.homMk a b f rfl
    exact alongMap_map m l
  · obtain ⟨i⟩ := RK1.nonempty_iso_hoPullback_shift
      (deRhamMap (ClassicalPrestack.ofFunctorMap (coyoneda.map f.op))) (-(κ T.twoRho))
    exact (Prestack.pullbackClass_sheafClass _ _).trans (Prestack.sheafClass_eq_iff.2 ⟨i⟩)

/-- Values of invertible sheaves are invertible. -/
theorem isUnit_weightValue {l : SheafClasses (schemePrestack X).deRham} (hl : IsUnit l)
    (x : testScheme R ⟶ X) : IsUnit (weightValue T κ l x) :=
  (hl.map _).mul (SatakeTheory.isUnit_sheafClass_of_isShift
    (SatakeTheory.CoarseFunctor.isShift_unitObject _))

end MainEquivalence

end
