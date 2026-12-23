import Canon.Lemmas.SatakeTheory.Existence.DirectImage.ProperSmooth
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SelfDualIntermediate
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.CommShift
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.DualityLinear
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.DualTransposition

/-!
# The transposition of D-modules

Duality is linear and fully faithful on holonomic complexes.  So classes of extensions between
holonomic modules with an isomorphism to their duals have transposes.  Intermediate extensions of
the structure sheaves of irreducible subvarieties are such modules.

## Main definitions and results

* `SatakeTheory.dualTransposition X`: the transposition.
* `SatakeTheory.nonempty_dual_of_isIntermediateExtension`: intermediate extensions.
-/

noncomputable section

universe w u

open CategoryTheory Opposite Pretriangulated.Opposite DerivedCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

section

variable (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Duality is bijective on classes between holonomic modules. -/
theorem bijective_duality_map_shift {A B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B) (n : ℤ) :
    Function.Bijective ((duality X).map : (op ((singleFunctor _ 0).obj B) ⟶
      (op ((singleFunctor _ 0).obj A))⟦n⟧) → _) := by
  have h : holonomicComplexes X (((singleFunctor _ 0).obj A)⟦-n⟧) :=
    (holonomicComplexes X).le_shift (-n) _ (LanglandsSatake.holonomicComplexes_of_module hA)
  have hB' := LanglandsSatake.holonomicComplexes_of_module hB
  exact (bijective_duality_map_of_holonomic h ⟨hB'.1, fun i => (hB'.2 i).1⟩).comp
    Quiver.Hom.opEquiv.symm.bijective

/-- **The transposition of D-modules**: holonomic modules with an isomorphism to their duals, and
the duals of classes. -/
def dualTransposition :
    Transposition.{u, w, u} k (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  have := isClosedUnderIsomorphisms_isHolonomicDModule (X := X)
  Transposition.ofDuality (duality X)
    (fun r A => (duality_map_smul_op X r (𝟙 A)).trans (congrArg (r • ·) ((duality X).map_id _)))
    IsHolonomicDModule fun _ _ hA hB n => bijective_duality_map_shift X hA hB n

end

/-- Intermediate extensions of irreducible subvarieties are self-dual. -/
theorem nonempty_dual_of_isIntermediateExtension [IsAlgClosed k]
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [CompactSpace X.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y : Set X.left}
    (hY : IsLocallyClosed Y) (hirr : IsIrreducible Y)
    (hM : IsIntermediateExtensionOfStructure X Y M) : Nonempty ((dualTransposition X).Dual M) :=
  (nonempty_duality_iso_of_isIntermediateExtension hY hirr hM).map fun e => ⟨e, hM.1⟩

end SatakeTheory

end
