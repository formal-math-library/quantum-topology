import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutLineInstance

/-!
# The cut at the zeros of a coordinate

On a product with a line of parameters, a module with constant direct image to the line whose
fibre at the zeros of the coordinate is a module in degree one injects into its localisation, so
following by the cut is bijective on its classes. The product is used through an equal space, as
the categories of complexes behind the classes are dear to compare.

## Main results

* `LanglandsSatake.bijective_comp_cut_of_zeros`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  LanglandsStatement Abelian DerivedCategory MvPolynomial

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt

variable {k R : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.Smooth k R]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- **Following by the cut at the zeros of a coordinate is bijective**: on a product with the
parameters whose slice at the zero is the whole zero set. -/
theorem bijective_comp_cut_of_zeros (e : MvPolynomial (Fin 1) k ≃ₐ[k] R) (φ : R →ₐ[k] k)
    (h0 : φ (e (X 0)) = 0) {W Z : SmoothVariety k} [Smooth W.obj.hom] [Smooth Z.obj.hom]
    {p : Z ⟶ W} {π : Z ⟶ parameterVariety k R}
    (h : IsPullback (toSchemeHom p) (toSchemeHom π) (toSchemeHom (toPoint W))
      (toSchemeHom (toPoint (parameterVariety k R))))
    (i : W ⟶ Z) [IsClosedImmersion (toSchemeHom i)] {s : Γ(Z.obj.left, ⊤)}
    (hs : s = π.hom.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (e (X 0))))
    (hpre : toSchemeHom i ⁻¹ᵁ Z.obj.left.basicOpen s = ⊥)
    (hzero : ∀ x : point ⟶ Z, pointImage x ∉ Z.obj.left.basicOpen s → ∃ x', x' ≫ i = x)
    {K : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)} (hK : IsHolonomicDModule K)
    {N : SheafOfModules.{u} (differentialOperatorSheaf W.obj)}
    (a : (shriekPullback i.hom).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj N)
    (hc : constantObjects I.operations (parameterVariety k R) ((I.operations.push π).obj
      ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩))
    {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] (hY : Z.obj = Y)
    {s' : Γ(Y.left, ⊤)} (hs' : HEq s s')
    {K' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hK' : HEq K K') (m : ℕ) :
    Function.Bijective fun x : Ext.{u} (structureModule Y) K' m => x.comp (cut s' K') rfl := by
  subst hY
  obtain rfl := eq_of_heq hs'
  obtain rfl := eq_of_heq hK'
  have := mono_localisationUnit_of_shriekPullback I i s hpre hzero hK a
  exact bijective_comp_cut_of_isPullback e I h φ h0 hs hK hc m

end SatakePackage.LanglandsSatake

end
