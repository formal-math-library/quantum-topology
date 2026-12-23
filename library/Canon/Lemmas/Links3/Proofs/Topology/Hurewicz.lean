import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Published2.Homology.HurewiczIso

/-!
# The Hurewicz homomorphism in the two parts of the library

The official first homology group has the coefficients `ULift ℤ` in place of `ℤ`.  Along the
isomorphism that this gives, the loop class of the proofs is the official Hurewicz homomorphism, and
the equivalence of the proofs is the official isomorphism.

## Main results

* `Published3.Links.Hurewicz.hurewiczMap_eq`: the homomorphisms.
* `Published3.Links.Hurewicz.hurewiczIso_eq`: the isomorphisms.
-/

noncomputable section

open CategoryTheory Limits Simplicial AlgebraicTopology
open Published2.Homology

universe w v u

namespace Published3.Links.Hurewicz

/-- A morphism of the coefficients acts on the summand of every simplex. -/
theorem ι_map_app_f {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
    (X : SSet.{w}) {A B : C} (i : A ⟶ B) {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (((SSet.chainComplexFunctor C).map i).app X).f n =
      i ≫ X.ιChainComplex x :=
  ι_colimMap _ _

/-- A morphism of the coefficient modules that respects the chosen generators takes the class of a
loop to its class. -/
theorem map_loopClass {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
    {A B : ModuleCat.{max u v} R} (φ : A ≃ₗ[R] R) (ψ : B ≃ₗ[R] R) (i : A ⟶ B)
    (hi : i.hom (φ.symm 1) = ψ.symm 1) (x : X) (p : Additive (FundamentalGroup X x)) :
    (((singularHomologyFunctor (ModuleCat.{max u v} R) 1).map i).app (TopCat.of X)).hom
      (_root_.Hurewicz.loopClass φ x p) = _root_.Hurewicz.loopClass ψ x p := by
  induction p using Additive.rec with | ofMul p
  induction p using Path.Homotopic.Quotient.ind with | mk γ
  apply (ModuleCat.mono_iff_injective ((_root_.Hurewicz.chains X B).homologyι 1)).1 inferInstance
  let f := ((SSet.chainComplexFunctor (ModuleCat.{max u v} R)).map i).app
    (TopCat.toSSet.obj (TopCat.of X))
  have h1 := congrArg ModuleCat.Hom.hom (HomologicalComplex.homologyι_naturality f 1)
  have h2 := congrArg ModuleCat.Hom.hom (HomologicalComplex.p_opcyclesMap f 1)
  have h3 := congrArg ModuleCat.Hom.hom (ι_map_app_f (TopCat.toSSet.obj (TopCat.of X)) i
    (_root_.Hurewicz.pathSimplex γ))
  refine (LinearMap.congr_fun h1 _).trans ?_
  refine (congrArg (HomologicalComplex.opcyclesMap f 1).hom
    (_root_.Hurewicz.homologyι_loopClass_mk φ γ)).trans ?_
  refine (LinearMap.congr_fun h2 _).trans ?_
  refine (congrArg ((_root_.Hurewicz.chains X B).pOpcycles 1).hom
    ((LinearMap.congr_fun h3 (φ.symm 1)).trans ?_)).trans
      (_root_.Hurewicz.homologyι_loopClass_mk ψ γ).symm
  exact congrArg _ hi

variable {X : Type} [TopologicalSpace X]

variable (X) in
/-- The first homology groups of the two parts of the library are isomorphic, by the isomorphism of their
coefficients. -/
def homologyEquiv :
    Canon.singularHomology 1 X ≃ₗ[ℤ] (singularHomologyB ℤ 1).obj (TopCat.of X) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
    (coeffEquiv ℤ).symm.toModuleIso).app (TopCat.of X)).toLinearEquiv

/-- The isomorphism of the first homology groups takes the class of a loop to its class. -/
theorem homologyEquiv_loopClassHom (x : X) (p : Additive (FundamentalGroup X x)) :
    homologyEquiv X (Canon.loopClassHom x p) = _root_.Hurewicz.loopClass (coeffEquiv ℤ) x p := by
  have h := map_loopClass (A := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) (coeffEquiv ℤ)
    (coeffEquiv.{0} ℤ).symm.toModuleIso.hom rfl x p
  exact h

/-- **The Hurewicz homomorphisms agree.** -/
theorem hurewiczMap_eq (x : X) (g : FundamentalGroup X x) :
    hurewiczMap x g = .ofAdd (homologyEquiv X (Canon.loopClassHom x (.ofMul g))) := by
  rw [homologyEquiv_loopClassHom]
  exact congrArg Multiplicative.ofAdd (toAdd_hurewiczMap x g)

/-- **The Hurewicz isomorphisms agree.** -/
theorem hurewiczIso_eq [PathConnectedSpace X] (x : X)
    (a : Abelianization (FundamentalGroup X x)) :
    hurewiczIso x a = .ofAdd (homologyEquiv X (Canon.loopClassEquiv x (.ofMul a))) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  exact (hurewiczMap_eq x g).trans (congrArg (fun c => Multiplicative.ofAdd (homologyEquiv X c))
    (Canon.loopClassEquiv_of x g).symm)

end Published3.Links.Hurewicz
