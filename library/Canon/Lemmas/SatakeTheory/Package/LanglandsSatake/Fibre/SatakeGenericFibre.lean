import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LevelClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFactorKunneth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapModule

/-!
# The fibre at a generic point of the family of the product of two objects

Off the origin the module of the family of a pair is the direct image by the sums of lattices of
the product of the members of the two objects. At a point `c` other than the origin its cut is then
the slice of the direct image of that product by the sum of lattices at `c`, following by this cut
is bijective on classes, and the classes of the fibre are the tensor product of the cohomology of
the two objects.

## Main results

* `LanglandsSatake.isClosedImmersion_sumFibre`: the sum of lattices at a point.
* `LanglandsSatake.exists_pairFactor_kunneth_of_eq`: the generic fibre of a product.
* `LanglandsSatake.exists_satakePairFactor_kunneth`: the fibre and its Künneth equivalence.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation

open scoped Polynomial TensorProduct

open Polynomial (X)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt standardDModuleDerived smooth_line smooth_baseOver
  smooth_prod smooth_smoothVariety MatrixRealisation.smooth_latticeAmbient

section General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R']
  (ι : k[X] →ₐ[k] R') (ψ : R' →ₐ[k] k) {c : k} (hψ : ψ (ι X) = c) (Y Z W : SmoothVariety k)
  [SmoothOfRelativeDimension 1
    (toSchemeHom (prodVarietyFst (prodVariety Y Z) (parameterVariety k R')))]
  {Y' Z' : Over (Spec (CommRingCat.of k))} [Smooth Y'.hom] [Smooth Z'.hom]
  (hY : Y.obj = Y') (hZ : Z.obj = Z')
  (σ : (Y' ⨯ Z') ⨯ baseOver k R' ⟶ W.obj ⨯ baseOver k R') [IsClosedImmersion σ.left]
  (hσ : σ ≫ prod.snd = prod.snd)
  [IsOpenImmersion (prod.map (𝟙 W.obj) (baseMap k ι)).left]
  {A : SheafOfModules.{u} (differentialOperatorSheaf Y')}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Z')}
  (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B)
  {L : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L)
  (e : (restrictDModules (prod.map (𝟙 W.obj) (baseMap k ι))).obj L ≅
    (pushforwardDModule σ).obj
      ((modulePullback (prod.fst : (Y' ⨯ Z') ⨯ baseOver k R' ⟶ _)).obj
        (((externalProduct Y' Z').obj A).obj B)))
  (hKc : constantObjects I.operations (parameterVariety k k[X])
    ((I.operations.push (prodVarietySnd W (parameterVariety k k[X]))).obj
      ⟨(singleFunctor (SheafOfModules.{u}
          (differentialOperatorSheaf (prodVariety W (parameterVariety k k[X])).obj)) 0).obj L,
        ClassicalLanglands.ProperComparison.holonomicComplexes_single _ hL⟩))
  {HA HB : Type u} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext.{u} (structureModule Y') A n) (hfA : Function.Bijective fA)
  (fB : HB →ₗ[k] ∀ n, Ext.{u} (structureModule Z') B n) (hfB : Function.Bijective fB)
  (σ₀ : Y' ⨯ Z' ⟶ W.obj) (hσ₀ : rationalSlice ψ (Y' ⨯ Z') ≫ σ ≫ prod.fst = σ₀)
  [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
  [PreservesFiniteColimits (pushforwardDModule σ₀)]

set_option maxHeartbeats 800000 in
-- the product of varieties is compared with that over the field by unfolding
include I hψ hY hZ hσ hA hB hL e hKc hfA hfB hσ₀ in
/-- The fibre at a generic point of the family of a product and its Künneth equivalence, the two
factors given over the field. -/
theorem exists_pairFactor_kunneth_of_eq :
    Nonempty ((cutTarget (parameterFunction W.obj (X - Polynomial.C c : k[X]))).obj L ≅
        (sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)
          (parameterFunction W.obj (X - Polynomial.C c : k[X]))).obj
            ((pushforwardDModule σ₀).obj (((externalProduct Y' Z').obj A).obj B))) ∧
      Mono ((localisationUnit (parameterFunction W.obj (X - Polynomial.C c : k[X]))).app L) ∧
      (∀ n, Function.Bijective fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k k[X])) L n =>
        x.comp (cut (parameterFunction W.obj (X - Polynomial.C c : k[X])) L) rfl) ∧
      ∃ v : structureModule (Y' ⨯ Z') ≅
          ((externalProduct Y' Z').obj (structureModule Y')).obj (structureModule Z'),
      ∃ G : ∀ m, Ext.{u} (structureModule W.obj)
          ((pushforwardDModule σ₀).obj (structureModule (Y' ⨯ Z'))) m,
        (∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule (Y' ⨯ Z')) M l =>
          gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x)) ∧
        (∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map (dimensionProjection (Y' ⨯ Z') m)) ∈
          degreeClasses (-(m : ℤ)) (structureModule W.obj)
            ((pushforwardDModule σ₀).obj (structureModule (Y' ⨯ Z')))) ∧
        ∃ κ : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule W.obj)
            ((pushforwardDModule σ₀).obj (((externalProduct Y' Z').obj A).obj B)) n,
          ∀ x y, κ (x ⊗ₜ y) = gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
              (gradedPre v.hom
            (productClasses.{u, u} k (externalProduct Y' Z') (structureModule Y') A
              (structureModule Z') B (fA x) (fB y)))) := by
  subst hY hZ
  have : QuasiCompact (Y.obj ⨯ Z.obj).hom := (prodVariety Y Z).property.2.2
  have : QuasiCompact W.obj.hom := W.property.2.2
  let σ' : prodVariety (prodVariety Y Z) (parameterVariety k R') ⟶
      prodVariety W (parameterVariety k R') := ObjectProperty.homMk σ
  have : IsClosedImmersion (toSchemeHom σ') := ‹IsClosedImmersion σ.left›
  exact exists_pairFactor_kunneth I ι ψ hψ Y Z W σ' hσ hA hB hL e hKc fA hfA fB hfB σ₀ hσ₀

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (N a : ℕ)
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q) (ψ : R' →ₐ[k] k)

/-- The sum of lattices at roots apart, over the parameters. -/
abbrev lineSum : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶
    ρ.latticeAmbient (N + a) k ⨯ baseOver k R' :=
  familySumAmbient ρ (slotRootSplit ρ N a (N + a) (IsScalarTower.toAlgHom k k[X] R' X) r q)
    fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1

omit [IsAlgClosed k] [CharZero k] [IsLocalization.Away (X : k[X]) R'] in
/-- **The sum of lattices at a point is a closed immersion.** -/
theorem isClosedImmersion_sumFibre : IsClosedImmersion
    (rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      lineSum ρ N a hs hq ≫ prod.fst).left := by
  let σ : prodVariety (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
      (parameterVariety k R') ⟶ prodVariety (ambientVariety ρ (N + a)) (parameterVariety k R') :=
    ObjectProperty.homMk (lineSum ρ N a hs hq)
  have : IsClosedImmersion (toSchemeHom σ) := isClosedImmersion_familySumAmbient ρ _
    fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1
  exact isClosedImmersion_pairFibre ψ (ambientVariety ρ N) (ambientVariety ρ a) _ σ
    (familySumAmbient_snd ρ _ fun j =>
      (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1)

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {B : HopfAlgebra.BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  {c : k} (hψ : ψ (IsScalarTower.toAlgHom k k[X] R' X) = c)
  (A C : ρ.SatakeCategory B) (hA : ρ.IsSatakeModule B N (StableSystem.obj A.obj N))
  (hC : ρ.IsSatakeModule B a (StableSystem.obj C.obj a))
  (hAN : StableSystem.start A.obj ≤ N) (hCa : StableSystem.start C.obj ≤ a)
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)
  {L : SheafOfModules.{u}
    (differentialOperatorSheaf ((ambientVariety ρ (N + a)).obj ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L)
  (e : haveI : IsOpenImmersion (prod.map (𝟙 (ambientVariety ρ (N + a)).obj)
        (baseMap k (IsScalarTower.toAlgHom k k[X] R'))).left :=
      isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
    (restrictDModules (prod.map (𝟙 (ambientVariety ρ (N + a)).obj)
      (baseMap k (IsScalarTower.toAlgHom k k[X] R')))).obj L ≅
    (pushforwardDModule (lineSum ρ N a hs hq)).obj
      ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
        baseOver k R' ⟶ _)).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))))
  (hKc : constantObjects I.operations (parameterVariety k k[X])
    ((I.operations.push
      (prodVarietySnd (ambientVariety ρ (N + a)) (parameterVariety k k[X]))).obj
      ⟨(singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
          (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj)) 0).obj L,
        ClassicalLanglands.ProperComparison.holonomicComplexes_single _ hL⟩))
  (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ (ambientVariety ρ (N + a)).obj)
  (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
    lineSum ρ N a hs hq ≫ prod.fst = σ₀)
  [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
  [PreservesFiniteColimits (pushforwardDModule σ₀)]

include hG hγ hψ hA hC hAN hCa I hL e hKc hσ₀ in
/-- **The fibre at a generic point of the family of the product of two objects**, with bijective
restriction, and the Künneth equivalence with the cohomology of the objects. -/
theorem exists_satakePairFactor_kunneth :
    Nonempty ((cutTarget
        (parameterFunction (ambientVariety ρ (N + a)).obj (X - Polynomial.C c : k[X]))).obj L ≅
        (sliceImage (prod.fst : (ambientVariety ρ (N + a)).obj ⨯ baseOver k k[X] ⟶ _)
          (parameterFunction (ambientVariety ρ (N + a)).obj (X - Polynomial.C c : k[X]))).obj
            ((pushforwardDModule σ₀).obj
              (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
                (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a)))) ∧
      Mono ((localisationUnit
        (parameterFunction (ambientVariety ρ (N + a)).obj (X - Polynomial.C c : k[X]))).app L) ∧
      (∀ n, Function.Bijective fun x : Ext.{u}
          (structureModule ((ambientVariety ρ (N + a)).obj ⨯ baseOver k k[X])) L n =>
        x.comp (cut (parameterFunction (ambientVariety ρ (N + a)).obj
          (X - Polynomial.C c : k[X])) L) rfl) ∧
      ∃ v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
          ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)),
      ∃ G : ∀ m, Ext.{u} (structureModule (ambientVariety ρ (N + a)).obj)
          ((pushforwardDModule σ₀).obj
            (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m,
        (∀ M, Function.Bijective fun x : ∀ l,
            Ext.{u} (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M l =>
          gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x)) ∧
        (∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
            (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
          degreeClasses (-(m : ℤ)) (structureModule (ambientVariety ρ (N + a)).obj)
            ((pushforwardDModule σ₀).obj
              (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)))) ∧
        ∃ κ : (ρ.cohomology B γ).obj A ⊗[k] (ρ.cohomology B γ).obj C ≃ₗ[k]
            ∀ n, Ext.{u} (structureModule (ambientVariety ρ (N + a)).obj)
              ((pushforwardDModule σ₀).obj
                (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
                  (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))) n,
          ∀ x y, κ (x ⊗ₜ y) = gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
              (gradedPre v.hom
            (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
              (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
              (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
              (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))) := by
  have : IsClosedImmersion (lineSum ρ N a hs hq).left := isClosedImmersion_familySumAmbient ρ _
    fun j => (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1
  have : IsOpenImmersion (prod.map (𝟙 (ambientVariety ρ (N + a)).obj)
      (baseMap k (IsScalarTower.toAlgHom k k[X] R'))).left :=
    isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
  have := smoothOfRelativeDimension_fst_away
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (R' := R')
  exact exists_pairFactor_kunneth_of_eq I (IsScalarTower.toAlgHom k k[X] R') ψ hψ
    (ambientVariety ρ N) (ambientVariety ρ a) (ambientVariety ρ (N + a))
    (Y' := ρ.latticeAmbient N k) (Z' := ρ.latticeAmbient a k) rfl rfl (lineSum ρ N a hs hq)
    (familySumAmbient_snd ρ _ fun j =>
      (exists_inverse_slotRootSplit ρ hs hq rfl j).imp fun _ e => e.1)
    hA.1 hC.1 hL e hKc
    (cohomologyClasses ρ γ hγ A N) (bijective_cohomologyClasses ρ γ hγ hG A hAN)
    (cohomologyClasses ρ γ hγ C a) (bijective_cohomologyClasses ρ γ hγ hG C hCa) σ₀ hσ₀

end SatakePackage.LanglandsSatake

end
