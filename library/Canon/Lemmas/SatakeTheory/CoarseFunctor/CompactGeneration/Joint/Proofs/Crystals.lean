import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.CrystalEquivalences

/-!
# The crystal of a complex of modules over the operators

On a smooth affine scheme a complex of modules over the operators gives a crystal, by an
equivalence of the derived category with the homotopy category of crystals, under which the derived
inverse image is pullback.

## Main definitions

* `SatakeTheory.CoarseFunctor.Joint.crystal`: the crystal of a complex.
* `SatakeTheory.CoarseFunctor.Joint.derivedPullback`: the derived inverse image along a homomorphism.
* `SatakeTheory.CoarseFunctor.Joint.derivedPullbackCompCrystal`: it is pullback of crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

variable (k : Type u) [Field k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Crystal

variable [CharZero k] (R : Type u) [CommRing R] [Algebra k R]

/-- **The crystal of a complex of modules over the operators** on an affine scheme. -/
def crystal : DerivedCategory (ModuleCat.{u} (differentialOperators k R)) ⥤
    AlgSheaves (deRhamSpec k) R :=
  (exists_crystalEquivalences_of_smooth (isEquivalence_toAnimated k)).choose R

/-- On a smooth affine scheme it is an equivalence. -/
instance isEquivalence_crystal [Algebra.Smooth k R] : (crystal k R).IsEquivalence :=
  (exists_crystalEquivalences_of_smooth (isEquivalence_toAnimated k)).choose_spec.1 R

/-- It commutes with shifts. -/
theorem nonempty_crystal_shift_iso [Algebra.Smooth k R]
    (K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))) (n : ℤ) :
    Nonempty ((crystal k R).obj (K⟦n⟧) ≅ (shiftFunctor (StableHomotopy
      (Prestack.isStableCategory_qcoh _)) n).obj ((crystal k R).obj K)) :=
  (exists_crystalEquivalences_of_smooth (isEquivalence_toAnimated k)).choose_spec.2.2.1 R K n

/-- In coordinates it takes multiples of maps out of the free module to multiples of sheaves. -/
theorem crystal_map_smul [Algebra.Smooth k R] {n : ℕ} (c : CoordinateSystem k R (Fin n)) {m : ℤ}
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    (f : (DerivedCategory.singleFunctor _ m).obj
      (ModuleCat.of (differentialOperators k R) (differentialOperators k R)) ⟶ K) (a : k) :
    (crystal k R).map (a • f) = (crystal k R).map f ≫ sectionScalar _ a :=
  (exists_crystalEquivalences_of_smooth (isEquivalence_toAnimated k)).choose_spec.2.2.2.1 R c f a

/-- In coordinates it extends the crystals of the sections of complexes. -/
theorem extendsCrystalSections_crystal [Algebra.Smooth k R] {n : ℕ}
    (c : CoordinateSystem k R (Fin n)) : ExtendsCrystalSections (crystal k R) :=
  (exists_crystalEquivalences_of_smooth (isEquivalence_toAnimated k)).choose_spec.2.2.2.2 R c

end Crystal

variable {k} {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B]
  [Algebra k B] (f : A →ₐ[k] B)

/-- Derived inverse image exists along every homomorphism, exact and preserving sums. -/
theorem exists_exact_isInverseImageAlong :
    ∃ (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
        DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
      (_ : G.CommShift ℤ), G.IsTriangulated ∧
        (∀ J : Type u, Limits.PreservesColimitsOfShape (Discrete J) G) ∧
        IsInverseImageAlong f G := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨G, h, h', h'', -, -, hG⟩ := exists_derivedInverseImage (k := k) A B
  exact ⟨G, h, h', h'', hG⟩

/-- The derived inverse image of modules over the operators along a homomorphism. -/
def derivedPullback : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B)) :=
  (exists_exact_isInverseImageAlong f).choose

instance : (derivedPullback f).CommShift ℤ :=
  (exists_exact_isInverseImageAlong f).choose_spec.choose

/-- It is a derived inverse image. -/
theorem isInverseImageAlong_derivedPullback : IsInverseImageAlong f (derivedPullback f) :=
  (exists_exact_isInverseImageAlong f).choose_spec.choose_spec.2.2

/-- **Pullback of crystals is the derived inverse image.** -/
def derivedPullbackCompCrystal [CharZero k] [Algebra.Smooth k B] :
    derivedPullback f ⋙ crystal k B ≅ crystal k A ⋙ algHomPullback (deRhamSpec k) f :=
  ((exists_crystalEquivalences_of_smooth (isEquivalence_toAnimated k)).choose_spec.2.1 A B f _
    (isInverseImageAlong_derivedPullback f)).some

end SatakeTheory.CoarseFunctor.Joint

end
