import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LocalHomology
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading

/-!
# A family away from the fibre

Over an open where the roots of a family are distinct, let the direct image be `σ_* q^! K` with `σ`
a closed immersion, `q` smooth of relative dimension `d` and `K` a module `N` in degree `d`: the
projection from the product with the base.  Then it is in degree zero there, and the module it
gives on the whole restricts to the direct image of the inverse image of `N`.

## Main results

* `LanglandsSatake.isGE_isLE_pull_of_openChart`
* `LanglandsSatake.nonempty_restrictDModules_iso_of_openChart`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} {U T T₁ V : SmoothVariety k} (j : U ⟶ T)
  (σ : T₁ ⟶ U) [IsClosedImmersion (toSchemeHom σ)] (q : T₁ ⟶ V) (d : ℕ)
  [SmoothOfRelativeDimension d (toSchemeHom q)] {M : Hol.{w} T} {K : Hol.{w} V}
  {N : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  (eK : K.obj ≅ ((singleFunctor _ 0).obj N)⟦-(d : ℤ)⟧)
  (a : (P.holPull j).obj M ≅ (P.holPush σ).obj ((P.holPull q).obj K))

include eK a in
/-- The restriction is the module `σ_* q^* N` in degree zero. -/
theorem nonempty_pull_iso_of_openChart :
    Nonempty (((P.holPull j).obj M).obj ≅ (singleFunctor _ 0).obj ((pushforwardDModule σ.hom).obj
      ((transferBimodule q.hom).sheafTensorOnSheaves.obj N))) := by
  have := T₁.property.1
  have := U.property.1
  have := V.property.1
  have : IsClosedImmersion σ.hom.left := ‹IsClosedImmersion (toSchemeHom σ)›
  obtain ⟨e⟩ := nonempty_shriekPullback_single_shift_iso q d N
  let Q := (singleFunctor _ 0).obj ((transferBimodule q.hom).sheafTensorOnSheaves.obj N)
  let b : (shriekPullback q.hom).obj K.obj ≅ Q :=
    (shriekPullback q.hom).mapIso eK ≪≫ ((shriekPullback q.hom).commShiftIso (-(d : ℤ))).app _ ≪≫
      (shiftFunctor _ (-(d : ℤ))).mapIso e ≪≫ ((shiftEquiv _ (d : ℤ)).unitIso.symm.app Q)
  obtain ⟨s⟩ := nonempty_directImage_singleObj_iso σ.hom
    ((transferBimodule q.hom).sheafTensorOnSheaves.obj N)
  exact ⟨(holonomicComplexes U.obj).ι.mapIso a ≪≫ (directImage σ.hom).mapIso b ≪≫ s⟩

include eK a in
/-- **Degree zero away from the fibre.** -/
theorem isGE_isLE_pull_of_openChart :
    ((P.holPull j).obj M).obj.IsGE 0 ∧ ((P.holPull j).obj M).obj.IsLE 0 := by
  obtain ⟨e⟩ := nonempty_pull_iso_of_openChart j σ q d eK a
  exact ⟨TStructure.t.isGE_of_iso e.symm 0, TStructure.t.isLE_of_iso e.symm 0⟩

include eK a in
/-- **The module away from the fibre.** -/
theorem nonempty_restrictDModules_iso_of_openChart [IsOpenImmersion (toSchemeHom j)]
    {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (eM : M.obj ≅ (singleFunctor _ 0).obj L) :
    Nonempty ((restrictDModules j.hom).obj L ≅ (pushforwardDModule σ.hom).obj
      ((transferBimodule q.hom).sheafTensorOnSheaves.obj N)) := by
  have := T.property.1
  have := U.property.1
  have := U.property.2.2
  have : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  have : SmoothOfRelativeDimension 0 (toSchemeHom j) :=
    inferInstanceAs (SmoothOfRelativeDimension 0 j.hom.left)
  obtain ⟨e⟩ := nonempty_pull_iso_of_openChart j σ q d eK a
  obtain ⟨ej⟩ := nonempty_shriekPullback_single_shift_iso j 0 L
  exact ⟨(sheafTensorTransferIso j.hom).symm.app L ≪≫ (singleFunctor _ 0).preimageIso
    (((shiftFunctorZero _ ℤ).app _).symm ≪≫ ej.symm ≪≫ (shriekPullback j.hom).mapIso eM.symm ≪≫
      e)⟩

end SatakePackage.LanglandsSatake

end
