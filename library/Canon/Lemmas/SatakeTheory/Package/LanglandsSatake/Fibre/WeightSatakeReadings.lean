import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightGermRestrictions
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightLevelInputs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightLineDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightLineLevels
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightSatakeInputs

/-!
# Degrees and weights of the readings of the family of the product of two objects

A family of classes of the module of the product of two objects that reads at `c ≠ 0`, up to an
endomorphism of the fibre, as the product of two classes and at the origin as the bottom classes of
a third: the degrees of the two add to that of the third and, in that degree, so do their weights.

## Main results

* `LanglandsSatake.Internal.mem_cohomologyGrading_part_of_pairReading`
* `LanglandsSatake.Internal.mem_closureWeightPart_of_pairReading`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped TensorProduct DirectSum Polynomial

open Polynomial (X)

namespace SatakePackage.LanglandsSatake.Internal

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_baseOver
  smooth_prod smooth_smoothVariety

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hR : IsReductive k H)
  {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {N a b : ℕ} (hb : N + a = b)
  (κ₀ : structureModule (graphAmbient ρ 0 b) ⟶
    (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k))) [IsIso κ₀]
  (A C D : ρ.SatakeCategory P)
  (hAN : StableSystem.start A.obj ≤ N) (hCa : StableSystem.start C.obj ≤ a)
  (hDb : StableSystem.start D.obj ≤ b) (hM : supportedModules ρ b (StableSystem.obj D.obj b))
  [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
  (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
  [IsClosedImmersion σ₀.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
    ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (structureModule (ρ.latticeAmbient N k))).obj
      (structureModule (ρ.latticeAmbient a k)))
  (G : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
    ((pushforwardDModule σ₀).obj (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m)
  (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
      (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
  {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
  {c₁ : k}
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).Additive]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).Linear k]
  [PreservesFiniteLimits
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])))]
  [PreservesFiniteColimits
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])))]
  (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).obj L ≅
    (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).obj ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))))
  (hcut₁ : ∀ n, Function.Bijective fun x : Ext
      (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n =>
    x.comp (cut (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) L) rfl)
  [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
      inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  (θ₀ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L ⟶
    (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
        inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj (windowObj ρ P D 0 b))
  (w : ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k)
      (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))) ⟶ ((pushforwardDModule σ₀).obj (((externalProduct
            (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))))
  (hw : Function.Bijective fun z : ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))) n => gradedPost z w)
  {ξ : ∀ n, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n}
  {z : ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))) n}
  (hz : ∀ n, gysinClass
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))) (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))) (add_comm 1 n) (z n) =
    (ξ n).comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) L).comp
        (Ext.mk₀ θ₁.hom) (add_zero 1)) rfl)
  {x : (ρ.cohomology P γ).obj A} {y : (ρ.cohomology P γ).obj C}
  (hzw : gradedPost z w = gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
      (gradedPre v.hom
    (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
      (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))))
  {u₀ : (ρ.cohomology P γ).obj D}
  (hu : ∀ n, gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (add_comm 1 n)
      (bottomClasses ρ θ κ₀ γ hγ D u₀ n) =
    (ξ n).comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp (Ext.mk₀ θ₀)
        (add_zero 1)) rfl)

omit [IsClosedImmersion σ₀.left] in
include hR hDb hM hdeg hcut₁ hw hz hzw hu in
set_option maxHeartbeats 800000 in
-- the slices of the line are compared by unfolding
/-- **Degrees add in the readings of a pair.** -/
theorem mem_cohomologyGrading_part_of_pairReading {e e' : ℤ}
    (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) (hy : y ∈ (ρ.cohomologyGrading P γ).part C e')
    (hγ₁ : ∀ m, Function.Bijective (gysinClass
        (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))) (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])))
      (N := ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k)
          (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a)))) (m := m) rfl))
    (hγ₀ : ∀ r, Function.Injective (gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯
        baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))
      (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (N := windowObj ρ P D 0 b)
        (rfl : 1 + r = 1 + r))) :
    u₀ ∈ (ρ.cohomologyGrading P γ).part D (e + e') := by
  have := smoothOfRelativeDimension_fst_line (W₀ := ρ.latticeAmbient b k) (ambientVariety ρ b) rfl
  refine mem_cohomologyGrading_part_of_lineReading ρ γ hγ θ κ₀ hR D hDb hM (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))
    (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))) ((cut (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) L).comp (Ext.mk₀ θ₁.hom) (add_zero 1))
    (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp (Ext.mk₀ θ₀) (add_zero 1))
    hz hu (fun n => (bijective_comp_sliceFactorFibre_cls (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) θ₁ hγ₁ n (hcut₁ n)).1) hγ₀
    (mem_degreeClasses_iff.2 (hw.1 (?_ : gradedPost _ w = gradedPost z w)))
  refine (degreeProjection_gradedPost z w).symm.trans ?_
  rw [hzw]
  have h := gradedComp_gradedMap_cohomologyProduct_mem_degreeClasses ρ γ hγ σ₀ v.hom G hdeg A C
    hx hy (𝟙 _)
  rw [gradedPost_id] at h
  exact mem_degreeClasses_iff.1 h

include hR hDb hM hdeg hcut₁ hw hz hzw hu hAN hCa in
set_option maxHeartbeats 1600000 in
-- the family of the sums is compared with an abstract one by unfolding
/-- **Weights add in the readings of a pair**, in the degree of their sum. -/
theorem mem_closureWeightPart_of_pairReading
    (hGb : ∀ M, Function.Bijective fun q : ∀ i,
      Ext (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M i =>
      gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) q))
    {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
    [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
    (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q) (ψ : R' →ₐ[k] k)
    (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
        (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst = σ₀)
    [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R') (ρ.latticeAmbient b k)).left]
    [Smooth ((ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R').hom]
        [Smooth (ρ.latticeAmbient b k ⨯ baseOver k R').hom]
    (hL : IsHolonomicDModule L)
    (φ : (restrictDModules
        (parameterChange (IsScalarTower.toAlgHom k k[X] R') (ρ.latticeAmbient b k))).obj L ≅
      (pushforwardDModule (familySumAmbient ρ
          (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
          fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
        ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶
            _)).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
              (StableSystem.obj A.obj N)).obj
          (StableSystem.obj C.obj a))))
    [Mono ((localisationUnit
        (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).app L)]
    [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
    [PreservesFiniteLimits
        (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    [PreservesFiniteColimits
        (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    (hc₁ : c₁ ≠ 0)
    (hA : ∀ n, N ≤ n → ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    (hC : ∀ n, a ≤ n → ρ.IsSatakeModule P n (StableSystem.obj C.obj n))
    (hD : ∀ n, b ≤ n → ρ.IsSatakeModule P n (StableSystem.obj D.obj n))
    (hparA : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - s))
    (hparC : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part C e ≠ ⊥ → Even (e - s))
    {i j : Λ →+ ℤ} (hx : x ∈ ρ.closureWeightPart P γ A i)
    (hy : y ∈ ρ.closureWeightPart P γ C j)
    (hu₀ : u₀ ∈ (ρ.cohomologyGrading P γ).part D ((i + j) P.twoRho)) :
    u₀ ∈ ρ.closureWeightPart P γ D (i + j) := zeta% clean% by
  obtain ⟨rA, hrA⟩ := hparA
  obtain ⟨rC, hrC⟩ := hparC
  obtain ⟨x₀, hx₀, rfl⟩ :=
    exists_mem_closureWeightsTotal_of_isSatakeModule hR P ρ γ hγ A hAN hA hx
  obtain ⟨y₀, hy₀, rfl⟩ :=
    exists_mem_closureWeightsTotal_of_isSatakeModule hR P ρ γ hγ C hCa hC hy
  have : IsClosedImmersion (familySumAmbient ρ
      (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
      fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1).left :=
    isClosedImmersion_familySumAmbient ρ _ _
  have : QuasiCompact (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).hom :=
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.2.2
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (familySumAmbient ρ
    (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
    fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion (familySumAmbient ρ
    (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
    fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)
  have := smoothOfRelativeDimension_fst_away
    (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (R' := R')
  have : Smooth (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶
      ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).left :=
    SmoothOfRelativeDimension.smooth 1 (toSchemeHom (prodVarietyFst
      (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (parameterVariety k R')))
  have := preservesFiniteLimits_transferPullback (prod.fst : (ρ.latticeAmbient N k ⨯
    ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶ ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)
  have := preservesFiniteColimits_transferPullback (prod.fst : (ρ.latticeAmbient N k ⨯
    ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶ ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)
  let F := fun i => (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  refine mem_closureWeightPart_of_lineReading hR F (hA N le_rfl) (hC a le_rfl)
    (fun e he => even_sub_of_part_ne_bot ρ γ hγ A hrA hAN he)
    (fun e he => even_sub_of_part_ne_bot ρ γ hγ C hrC hCa he) σ₀
    (gradedPost G ((pushforwardDModule σ₀).map v.hom))
    (fun M => bijective_gradedComp_gradedPost _ v G (hGb M))
    (fun m => gradedPost_map_hom_mem_degreeClasses σ₀ v G hdeg m)
    (familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
      fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)
    (flagOpen_preimage_le_slotRootSplit hR ρ F N a hs hq hb) hL φ hc₁ θ₁ hcut₁ w hw γ hγ θ κ₀
    (notMem_flagClosure_slotRootSplit hR ρ F N a hs hq hb ψ σ₀ hσ₀ (i + j)) D hDb hD hM θ₀
    (h := x₀ ⊗ₜ[k] y₀)
    (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Or.inl rfl) (Submodule.apply_mem_map₂ _ hx₀ hy₀))))
    (fun n => ?_) hu₀ hu
  rw [gradedComp_tensorClasses_levelClasses ρ γ hγ σ₀ v G A C hAN hCa x₀ y₀, ← hzw]
  exact gysinClass_comp_mk₀_of_eq _ _ w n _ (ξ n) _ θ₁.hom (hz n)

end SatakePackage.LanglandsSatake.Internal

end
