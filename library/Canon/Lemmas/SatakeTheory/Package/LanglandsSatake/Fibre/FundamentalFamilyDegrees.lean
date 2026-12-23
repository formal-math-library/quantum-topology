import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericGysin

/-!
# Gysin maps of fundamental families keep degrees

A family `γ` into an exact functor which has degree `-m` on the part of dimension `m`, as a
fundamental family has, takes families of classes of degree `e` to families of degree `e`. So its
Gysin map commutes with the projections to the degrees and reaches each family of one degree from
one of that degree, also after an inverse image that reaches these.

## Main results

* `LanglandsSatake.degreeProjection_gradedComp_gradedMap`
* `LanglandsSatake.exists_gradedComp_gradedMap_comp_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [CompactSpace X.left] [Smooth Y.hom]
  (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {A M : SheafOfModules.{u} (differentialOperatorSheaf X)} (γ : ∀ c, Ext A' (F.obj A) c)
  (hγ : ∀ m : ℕ, gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf X)
    (isClosed_dimensionLocus' X m)).app A)) ∈ degreeClasses (-(m : ℤ)) A' (F.obj A))

include hγ

/-- **The Gysin map of a fundamental family commutes with the projections to the degrees.** -/
theorem degreeProjection_gradedComp_gradedMap (w : ∀ n, Ext A M n) (e : ℤ) :
    degreeProjection e A' (F.obj M) (gradedComp γ (LanglandsSatake.gradedMap F w)) =
      gradedComp γ (LanglandsSatake.gradedMap F (degreeProjection e A M w)) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  exact degreeComponent_gradedComp_gradedMap (isDegreeParts_degreePart X)
      (isDegreeParts_degreePart Y)
    (hasFiniteParts_degreePart A)
    (fun m => congrArg (fun p => NatTrans.app p A) (degreePart_neg X m))
    (fun m => mem_degreeClasses_iff_hasDegree.1 (hγ m)) w e

/-- **The Gysin map after an inverse image reaches a family of one degree** where it is bijective
and the inverse image `H` reaches the families of that degree. -/
theorem exists_gradedComp_gradedMap_comp_eq
    (hbij : Function.Surjective fun w : ∀ n, Ext A M n => gradedComp γ
        (LanglandsSatake.gradedMap F w))
    {Z : Type*} (H : Z → ∀ n, Ext A M n) {e : ℤ}
    (hH : ∀ w ∈ degreeClasses e A M, ∃ z, H z = w) {x : ∀ n, Ext A' (F.obj M) n}
    (hx : x ∈ degreeClasses e A' (F.obj M)) : ∃ z, gradedComp γ (LanglandsSatake.gradedMap F
        (H z)) = x := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y)
  obtain ⟨w, hw, rfl⟩ := exists_hasDegree_gradedComp_gradedMap_eq (isDegreeParts_degreePart X)
    (isDegreeParts_degreePart Y) (hasFiniteParts_degreePart A)
    (fun m => congrArg (fun p => NatTrans.app p A) (degreePart_neg X m))
    (fun m => mem_degreeClasses_iff_hasDegree.1 (hγ m)) (mem_degreeClasses_iff_hasDegree.1 hx)
    (hbij x)
  obtain ⟨z, rfl⟩ := hH w (mem_degreeClasses_iff_hasDegree.2 hw)
  exact ⟨z, rfl⟩

end SatakePackage.LanglandsSatake

end
