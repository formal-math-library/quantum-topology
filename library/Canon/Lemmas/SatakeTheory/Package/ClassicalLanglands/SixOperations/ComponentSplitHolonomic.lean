import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentSplitOpen
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.GeneralAdjunctionHolonomic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.OpenImmersionAdjunction

/-!
# Holonomic complexes split along a finite cover by disjoint open subvarieties

For finitely many open immersions `j_i : V_i ⟶ X` of smooth varieties with disjoint ranges
covering `X`, the bounded complexes with holonomic cohomology on `X` are split by `j_i^!` and
`j_{i*}`. Where duality commutes with `j_{i*}` it also commutes with `j_i^!`, the latter being
both the left and the right adjoint.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.holSplitFamily`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.holDualPullIso`
-/

universe w u t

open AlgebraicGeometry CategoryTheory SatakePackage.CategoryTheory Limits TopologicalSpace
  DerivedGeometry

noncomputable section

namespace SatakePackage.CategoryTheory

/-- A functor that is its own conjugate by two dualities commutes with them. -/
def Functor.commIsoOfConjugateIso {A : Type*} [Category A] {B : Type*} [Category B]
    {DA : Aᵒᵖ ⥤ A} {DB : Bᵒᵖ ⥤ B} (eA : 𝟭 A ≅ DA.rightOp ⋙ DA) {F : A ⥤ B}
    (h : DA.rightOp ⋙ F.op ⋙ DB ≅ F) : DA ⋙ F ≅ F.op ⋙ DB :=
  Functor.isoWhiskerLeft DA h.symm ≪≫
    Functor.isoWhiskerRight (DA.dualityEquivalence eA).counitIso (F.op ⋙ DB) ≪≫
      Functor.leftUnitor _

end SatakePackage.CategoryTheory

namespace SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X : SmoothVariety k} {ι : Type t} [Finite ι]
  {V : ι → SmoothVariety k} (j : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (toSchemeHom (j i))]
  (hdisj : Pairwise fun i i' =>
    (toSchemeHom (j i)).opensRange ⊓ (toSchemeHom (j i')).opensRange = ⊥)
  (hcov : ⨆ i, (toSchemeHom (j i)).opensRange = ⊤)

/-- **Holonomic complexes are split by `j_i^!` and `j_{i*}`** along a finite cover by disjoint
open subvarieties. -/
def holSplitFamily : SplitFamily (fun i => P.holPull (j i)) (fun i => P.holPush (j i)) :=
  haveI : ∀ i, IsOpenImmersion (j i).hom.left := fun i =>
    inferInstanceAs (IsOpenImmersion (toSchemeHom (j i)))
  haveI : ∀ i, QuasiCompact (V i).obj.hom := fun i => (V i).property.2.2
  (shriekPullbackSplitFamily (fun i => (j i).hom) hdisj hcov).restrict
    (holonomicComplexes X.obj) (fun i => holonomicComplexes (V i).obj)
    (fun i => P.pull (j i)) (fun i => P.push (j i))

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

include hdisj hcov in
/-- Along the members of a finite disjoint open cover `j_{i*}` is left adjoint to `j_i^!`. -/
def holClopenAdjunction (i : ι) : P.holPush (j i) ⊣ P.holPull (j i) :=
  (P.holSplitFamily j hdisj hcov).leftAdjunction i

include hdisj hcov in
/-- **Duality commutes with restriction to the members of a finite disjoint open cover** where it
commutes with the direct images from them. -/
def holDualPullIso (i : ι)
    (hdual : P.holDual (V i) ⋙ P.holPush (j i) ≅ (P.holPush (j i)).op ⋙ P.holDual X) :
    P.holDual X ⋙ P.holPull (j i) ≅ (P.holPull (j i)).op ⋙ P.holDual (V i) :=
  Functor.commIsoOfConjugateIso (P.holBiduality X)
    ((((P.holClopenAdjunction j hdisj hcov i).conjugateByDuality _ _ (P.holBiduality (V i))
        (P.holBiduality X)).ofNatIsoRight
      (Functor.conjugateIso (P.holBiduality (V i)) hdual)).leftAdjointUniq
        (P.holOpenAdjunction (j i)))

end SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation
