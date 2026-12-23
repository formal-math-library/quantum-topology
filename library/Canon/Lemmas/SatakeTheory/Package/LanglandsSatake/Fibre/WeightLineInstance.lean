import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceGysinOfDim
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationLocal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightLineClasses

/-!
# Classes of one parity on the product with the punctured line

When a holonomic module on a smooth variety has no classes of degree `e - 1`, every class of degree
`e - 1` of its inverse image to the product with the line less the origin is an inverse image of
one of degree `e`.

## Main results

* `LanglandsSatake.exists_gradedMap_eq_of_puncturedLine`
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement Polynomial

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.Smooth k k[X]]
  (V : SmoothVariety k) [Smooth V.obj.hom] {R : Type u} [CommRing R] [Algebra k R] [Algebra k[X] R]
  [IsScalarTower k k[X] R] [IsLocalization.Away (X : k[X]) R]
  [Smooth (V.obj ⨯ baseOver k R).hom]
  [PreservesFiniteLimits (modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _))]
  [PreservesFiniteColimits (modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _))]

set_option maxHeartbeats 1000000 in
-- the products with the line are compared through their instances
/-- **Off the origin of the line the classes of one degree of an inverse image are inverse
images**, when the module has no classes of the degree below. -/
theorem exists_gradedMap_eq_of_puncturedLine
    {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} (hN : IsHolonomicDModule N) {e : ℤ}
    (hdeg : degreeClasses (e - 1) (structureModule V.obj) N = ⊥)
    {x : ∀ n, Ext ((modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _)).obj
        (structureModule V.obj))
      ((modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _)).obj N) n}
    (hx : x ∈ degreeClasses (e - 1) _ _) :
    ∃ y ∈ degreeClasses e (structureModule V.obj) N,
      LanglandsSatake.gradedMap (modulePullback (prod.fst : V.obj ⨯ baseOver k R ⟶ _)) y = x := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) (P := holonomicPreservation)
  obtain ⟨q, H⟩ := exists_isPullback_polynomialLine V
  let e₁ := MvPolynomial.uniqueAlgEquiv k (Fin 1)
  let φ : k[X] →ₐ[k] k := aeval 0
  have h1 : e₁ (MvPolynomial.X 0) = (Polynomial.X : k[X]) := by simp [e₁]
  have h0 : φ (e₁ (MvPolynomial.X 0)) = 0 := by simp [φ, h1]
  let Z := prodVariety V (parameterVariety k k[X])
  have : Smooth Z.obj.hom := Z.property.1
  have : Smooth (V.obj ⨯ baseOver k k[X]).hom := Z.property.1
  let p := prodVarietyFst V (parameterVariety k k[X])
  have : Smooth p.hom.left :=
    MorphismProperty.of_isPullback (P := @Smooth) H affineLineVariety.property.1
  have := preservesFiniteLimits_transferPullback p.hom
  have := preservesFiniteColimits_transferPullback p.hom
  let s := parameterFunction V.obj (e₁ (MvPolynomial.X 0))
  let i : V ⟶ Z := ObjectProperty.homMk (rationalSlice φ V.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  let ι : V.obj ⨯ baseOver k R ⟶ Z.obj :=
    parameterChange (IsScalarTower.toAlgHom k k[X] R) V.obj
  have : IsOpenImmersion ι.left := isOpenImmersion_parameterChange_away (R' := R) (X : k[X]) V.obj
  have hf : ι ≫ p.hom = prod.fst := (prod.map_fst _ _).trans (Category.comp_id _)
  have hι : ι.left.opensRange = Z.obj.left.basicOpen s := by
    refine (@opensRange_parameterChange_away _ _ k[X] R _ _ _ _ _ _ (X : k[X]) _ V.obj
      ‹IsOpenImmersion ι.left›).trans ?_
    ext z
    simp only [s, h1]
    exact (mem_basicOpen_parameterFunction (r := (X : k[X])) (X := V.obj) z).symm
  have key : ∀ (f : V.obj ⨯ baseOver k R ⟶ V.obj) [PreservesFiniteLimits (modulePullback f)]
      [PreservesFiniteColimits (modulePullback f)], ι ≫ p.hom = f →
      ∀ x : ∀ n, Ext ((modulePullback f).obj (structureModule V.obj)) ((modulePullback f).obj N) n,
        x ∈ degreeClasses (e - 1) _ _ →
          ∃ y ∈ degreeClasses e (structureModule V.obj) N, LanglandsSatake.gradedMap (modulePullback
              f) y = x := by
    intro f _ _ hf x hx
    subst hf
    exact exists_gradedMap_eq_of_line I H s
      (fun M hM m => bijective_comp_cut_pullback e₁ φ h0 V I hM m) i
      (ObjectProperty.hom_ext _ (prod.lift_fst _ _))
      (preimage_rationalSlice_basicOpen φ h0 V.obj)
      (exists_comp_rationalSlice_eq φ (fun φ' h' => algHom_eq_of_coordinate e₁ (h'.trans h0.symm))
        V)
      (fun z => .inr (exists_vectorField_apply_parameterFunction V.obj e₁ z)) ι hι hN hdeg hx
  exact key _ hf x hx

end SatakePackage.LanglandsSatake

end
