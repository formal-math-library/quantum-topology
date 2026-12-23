import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightLevelKills
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightLineKills
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightOriginReading
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightPairInputs

/-!
# The weight of a class read on the line

Let a family of classes on the product of a level with the line read at `c ≠ 0` as products of
weights of sum `w` or of degree above it, and at the origin as the bottom classes of a class of
cohomology of degree `⟨2ρ, w⟩`. Then that class has weight `w`.

## Main results

* `LanglandsSatake.mem_closureWeightPart_of_lineReading`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped TensorProduct DirectSum Polynomial

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H)
  {ρ : MatrixRealisation k H} {P : BorelTorus k H Λ}
  (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {a b c : ℕ}
  [Smooth (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).hom]
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
  (hA : ρ.IsSatakeModule P a A) (hB : ρ.IsSatakeModule P c B) {rA rB : ℤ}
  (hparA : ∀ e, (totalPointPushforwardGrading (ρ.latticeAmbient a k)).part A e ≠ ⊥ →
    Even (e - rA))
  (hparB : ∀ e, (totalPointPushforwardGrading (ρ.latticeAmbient c k)).part B e ≠ ⊥ →
    Even (e - rB))
  (σ₀ : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ ρ.latticeAmbient b k)
  [IsClosedImmersion σ₀.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  (γσ : ∀ d, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
    (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj
      (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient c k)))) d)
  (hγσ : ∀ M, Function.Bijective fun x : ∀ i, Ext (((externalProduct (ρ.latticeAmbient a k)
      (ρ.latticeAmbient c k)).obj (structureModule (ρ.latticeAmbient a k))).obj
        (structureModule (ρ.latticeAmbient c k))) M i =>
    gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x))
  (hγσd : ∀ m : ℕ, gradedPost γσ ((pushforwardDModule σ₀).map ((clopenProjection
      (differentialOperatorSheaf (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))
      (isClosed_dimensionLocus' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) m)).app _)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k)) _)
  [Algebra.Smooth k k[X]] [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
  {R : Type u} [CommRing R] [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
  [IsLocalization.Away (X : k[X]) R]
  [Smooth ((ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R).hom]
  [Smooth (ρ.latticeAmbient b k ⨯ baseOver k R).hom]
  (σ : (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k) ⨯ baseOver k R ⟶
    ρ.latticeAmbient b k ⨯ baseOver k R) [IsClosedImmersion σ.left]
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [PreservesFiniteColimits (modulePullback
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k))]
  [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R) (ρ.latticeAmbient b k)).left]
  (hsum : ∀ l m : Λ →+ ℤ, (σ ≫ prod.fst).left ⁻¹ᵁ flagOpen hG F b (l + m) ≤
    (prod.fst : _ ⨯ baseOver k R ⟶ ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k).left ⁻¹ᵁ
      pairFlagOpen hG F l m)
  {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L)
  (φ : (restrictDModules
      (parameterChange (IsScalarTower.toAlgHom k k[X] R) (ρ.latticeAmbient b k))).obj L ≅
    (modulePullback prod.fst ⋙ pushforwardDModule σ).obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  {c₁ : k} (hc₁ : c₁ ≠ 0)
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).Additive]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).Linear k]
  [PreservesFiniteLimits
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])))]
  [PreservesFiniteColimits
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])))]
  (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).obj L ≅
    (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).obj
      ((pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B)))
  (hcut₁ : ∀ n, Function.Bijective fun x : Ext
      (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n =>
    x.comp (cut (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])) L) rfl)
  [Mono ((localisationUnit (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).app L)]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
      inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  (w₁ : (pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B) ⟶ (pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k)).obj A).obj B))
  (hw₁ : Function.Bijective fun x : ∀ n, Ext (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient a k)
          (ρ.latticeAmbient c k)).obj A).obj B)) n => gradedPost x w₁)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b)
  (κ : structureModule (graphAmbient ρ 0 b) ⟶
    (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k))) [IsIso κ]

set_option maxHeartbeats 2000000 in
-- the readings at the origin are compared with the classes of the level
include hA hB hparA hparB hγσ hγσd hsum hL φ hc₁ hcut₁ hw₁ hγ in
/-- **The weight of a class read on the line**: read at `c ≠ 0` as products of weights of sum `w`
or of degree above it, and at the origin as the bottom classes of a class of cohomology of degree
`⟨2ρ, w⟩`, a family gives that class the weight `w`. -/
theorem mem_closureWeightPart_of_lineReading {w : Λ →+ ℤ}
    (hdisj : ∀ l m v : Λ →+ ℤ, ¬(l + m = w ∨ w P.twoRho < (l + m) P.twoRho) →
      v = w ∨ w P.twoRho < v P.twoRho → ∀ u,
      (prod.fst : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P a l →
      (prod.snd : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient c k ⟶ _).left u ∈
        ρ.semiInfiniteClosure P c m → σ₀.left u ∉ flagClosure F b v)
    (D : ρ.SatakeCategory P) (hD : StableSystem.start D.obj ≤ b)
    (hDsat : ∀ n, b ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj D.obj n))
    (hM : supportedModules ρ b (StableSystem.obj D.obj b))
    (θ₀ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L ⟶
      (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj (windowObj ρ P D 0 b))
    {ξ : ∀ n, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n}
    {h : ((totalPointPushforward (ρ.latticeAmbient a k)).obj A : Type u) ⊗[k]
      ((totalPointPushforward (ρ.latticeAmbient c k)).obj B : Type u)}
    (hh : h ∈ aboveWeights P A B w)
    (hξ : ∀ n, gysinClass
        (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])))
        (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
            (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))) (add_comm 1 n)
        (gradedComp γσ (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
          ((tensorClasses (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient c k))
            (levelClasses (ρ.latticeAmbient a k) (M := A))
            (levelClasses (ρ.latticeAmbient c k) (M := B))) h)) n) =
      (ξ n).comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X])) L).comp
        (Ext.mk₀ (θ₁.hom ≫ (sliceImage
            (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - C c₁ : k[X]))).map w₁)) (add_zero 1)) rfl)
    {v : (ρ.cohomology P γ).obj D}
    (hv : v ∈ (ρ.cohomologyGrading P γ).part D (w P.twoRho))
    (hξ₀ : ∀ n, gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
        ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))
        (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (add_comm 1 n)
        (bottomClasses ρ θ κ γ hγ D v n) =
      (ξ n).comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp (Ext.mk₀ θ₀)
          (add_zero 1)) rfl) :
    v ∈ ρ.closureWeightPart P γ D w := zeta% clean% by
  obtain ⟨y, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ D hD).2 v
  have := isIso_graphLattice_zero ρ b
  have : Smooth (graphLattice ρ 0 b).left := smooth_left_of_isIso _
  obtain ⟨γ₀, hγ₀, ε, hε⟩ := exists_originReading ρ γ hγ θ κ (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) D hD hM θ₀
    fun n r => (bijective_gysinClass_originSlice ρ b (isHolonomicDModule_transferPullback
      (graphLattice ρ 0 b) (isHolonomicDModule_structureModuleOfDim n)) r).1
  exact mem_closureWeightPart_of_levelClasses hG P ρ γ hγ D hD hDsat hv
    fun q hq hqd r n i hni N₁ ψ =>
      comp_comp_eq_zero_of_lineFamily hG F hA hB (bijective_tensorClasses_levelClasses hG hA hB)
        hparA hparB σ₀ γσ hγσ hγσd σ hsum hL φ hc₁ θ₁ hcut₁ w₁ hw₁ hdisj hh hξ hq hqd.le hni
        γ₀ (hγ₀ N₁ r) ε _ (hε y n (ξ n) (hξ₀ n)) ψ

end SatakePackage.LanglandsSatake

end
