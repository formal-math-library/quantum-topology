import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LineCuts

/-!
# The cut at the origin of a direct image over the line

Let a module `L` on `V` times the line be the direct image of a complex with constant direct
image to the line, as the module of the family of pairs is, and let its fibre at the origin be a
module in degree one.  Then `L` has constant direct image to the line and the cut by the coordinate
is bijective on the classes out of the functions with values in `L`.

## Main results

* `LanglandsSatake.constant_push_of_push_iso`
* `LanglandsSatake.bijective_comp_cut_of_push_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

open scoped Polynomial

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- A module that is the direct image of a complex with constant direct image to a base has
constant direct image to that base. -/
theorem constant_push_of_push_iso
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T' T S : SmoothVariety k}
    (π : T' ⟶ T) (b : T ⟶ S) {L₂ : Hol.{w} T'}
    {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
    (hL : holonomicComplexes T.obj ((singleFunctor _ 0).obj L))
    (e : ((P.holPush π).obj L₂).obj ≅ (singleFunctor _ 0).obj L) {b' : T' ⟶ S} (hb : π ≫ b = b')
    (hc : constantObjects I.operations S ((P.holPush b').obj L₂)) :
    constantObjects I.operations S
      ((P.holPush b).obj ⟨(singleFunctor _ 0).obj L, hL⟩) := by
  subst hb
  obtain ⟨c⟩ := I.nonempty_pushComp π b
  exact (constantObjects I.operations S).prop_of_iso
    ((c.app L₂).symm ≪≫ (P.holPush b).mapIso ((holonomicComplexes T.obj).isoMk e)) hc

section Cut

attribute [local instance] standardDModuleDerived

variable {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)

include I in
/-- **The cut at the origin of a direct image over the line**: it is bijective on the classes out of
the functions when the complex has constant direct image to the line. -/
theorem bijective_comp_cut_of_push_iso (V : SmoothVariety k) [Smooth V.obj.hom]
    [Smooth (V.obj ⨯ baseOver k k[X]).hom]
    [Smooth (prodVariety V (parameterVariety k k[X])).obj.hom] {T' : SmoothVariety k}
    (π : T' ⟶ prodVariety V (parameterVariety k k[X])) {b' : T' ⟶ parameterVariety k k[X]}
    (hb : π ≫ prodVarietySnd V _ = b') {L₂ : Hol.{u + 1} T'}
    {L : SheafOfModules.{u}
      (differentialOperatorSheaf (prodVariety V (parameterVariety k k[X])).obj)}
    (hL : IsHolonomicDModule L)
    (e : ((P.holPush π).obj L₂).obj ≅ (singleFunctor _ 0).obj L)
    (hc : constantObjects I.operations (parameterVariety k k[X]) ((P.holPush b').obj L₂))
    {N₀ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    {i : V ⟶ prodVariety V (parameterVariety k k[X])}
    (hi : i = ObjectProperty.homMk (rationalSlice (R := k[X]) (Polynomial.aeval 0) V.obj))
    (e₀ : (shriekPullback i.hom).obj ((singleFunctor _ 0).obj L) ≅
      (singleFunctor _ (1 : ℤ)).obj N₀)
    {K : SheafOfModules.{u} (differentialOperatorSheaf (V.obj ⨯ baseOver k k[X]))} (hK : HEq L K)
    (m : ℕ) :
    Function.Bijective fun x : Abelian.Ext.{u} (structureModule (V.obj ⨯ baseOver k k[X])) K m =>
      x.comp (cut (parameterFunction V.obj (X : k[X])) K) rfl :=
  bijective_comp_cut_of_slice I V 0 (by simp) hi hL e₀
    (constant_push_of_push_iso I π (prodVarietySnd V (parameterVariety k k[X]))
      (holonomicComplexes_single _ hL) e hb hc) hK m

end Cut

end SatakePackage.LanglandsSatake

end
