/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PairData.PointMoved
import Canon.Lemmas.LanglandsSatake.Fibre.LevelClasses
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem

/-!
# Classes of the family of a pair restricted to a point are products

Classes of the functions in the family of a pair, moved along the multiplication and restricted to a
point where the roots are apart, are products of classes of the two objects, read by the Künneth
equivalence after one endomorphism of the fibre.

## Main results

* `SatakeTheory.bottomClasses_eq_gradedPre`: the bottom classes are inverse images of the classes of
  the level.
* `SatakeTheory.exists_window_products`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake HopfAlgebra
open ClassicalLanglands hiding gradedMap
open scoped Polynomial TensorProduct
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

namespace SatakeTheory

attribute [local instance] hasModuleExt smooth_latticeAmbient smooth_graphAmbient
  zariskiTopologyPoints isProper_latticeAmbient

section Bottom

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ}
  [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 a))]
  [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 a))]

/-- The bottom classes out of the functions of a base, as inverse images of the classes of the
level. -/
theorem bottomClasses_eq_gradedPre {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
    (p : graphAmbient ρ 0 a ⟶ T) {B : ρ.SatakeCategory P} (hB : StableSystem.start B.obj ≤ a)
    (hM : supportedModules ρ a (StableSystem.obj B.obj a)) (y : (ρ.cohomology P γ).obj B) :
    bottomClasses ρ (bottomTheta ρ) (bottomKappa ρ a p).hom γ hγ B y =
      gradedPre (transferPullbackEvalIso p).hom
        (gradedPre (transferPullbackEvalIso (graphLattice ρ 0 a)).inv
          (gradedPost (gradedMap (modulePullback (graphLattice ρ 0 a))
            (cohomologyClasses ρ γ hγ B a y)) ((bottomTheta ρ a).app ⟨_, hM⟩).hom)) := by
  funext n
  rw [bottomClasses_eq_cohomologyClasses ρ γ hγ (bottomTheta ρ) _ B hB hM y n, gradedPre_gradedPre]
  rfl

end Bottom

section Pushforward

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {S T : Over (Spec (CommRingCat.of k))}

/-- Direct images of holonomic modules along closed immersions are holonomic. -/
private theorem isHolonomicDModule_pushforward_of_eq (hS : ∃ V : SmoothVariety k, V.obj = S)
    (hT : ∃ V : SmoothVariety k, V.obj = T) (f : S ⟶ T) [IsClosedImmersion f.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf S)} [Smooth S.hom] [Smooth T.hom]
    (hM : IsHolonomicDModule M) : IsHolonomicDModule ((pushforwardDModule f).obj M) := by
  let : ∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨T, rfl⟩ := hT
  have : IsClosedImmersion (toSchemeHom (ObjectProperty.homMk f : S ⟶ T)) := ‹_›
  exact isHolonomicDModule_pushforward (ObjectProperty.homMk f : S ⟶ T) hM

end Pushforward

attribute [local instance] SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts smooth_line smooth_graphAmbient_baseOver
  smooth_latticeAmbient_baseOver smooth_graphAmbient_prod smooth_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  {N a : ℕ} [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [Smooth (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).hom]
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q) (φ : R' →ₐ[k] k) {t : k}
  (hφ : φ (IsScalarTower.toAlgHom k k[X] R' X) = t)
  [PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ))]
  [PreservesFiniteLimits (modulePullback (jetFst ρ N a))]
  [PreservesFiniteColimits (modulePullback (jetFst ρ N a))]
  [PreservesFiniteLimits (modulePullback (graphLattice ρ 0 a))]
  [PreservesFiniteColimits (modulePullback (graphLattice ρ 0 a))]
  [PreservesFiniteLimits (modulePullback (pointMult ρ a (N + a) t))]
  [PreservesFiniteColimits (modulePullback (pointMult ρ a (N + a) t))]
  {σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (N + a) k}
  (hσ₀ : rationalSlice φ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
    lineSum ρ N a hs hq ≫ prod.fst = σ₀)
  [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
  [PreservesFiniteColimits (pushforwardDModule σ₀)] {A B : ρ.SatakeCategory P}
  (hA : ρ.IsSatakeModule P N (StableSystem.obj A.obj N))
  (hB : ρ.IsSatakeModule P a (StableSystem.obj B.obj a))
  (hinv : HasInvariantClasses ρ a (StableSystem.obj B.obj a))
  -- the classes of the first object at the point
  {Γs : ∀ c, Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
    ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
      (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))) c}
  (hΓs : ∀ M, Function.Bijective fun x : ∀ l, Ext.{u}
      (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))) M l =>
    gradedComp Γs (gradedMap (pushforwardDModule (rootSlice ρ hs hq φ)) x))
  (hΓd : ∀ m : ℕ, gradedPost Γs ((pushforwardDModule (rootSlice ρ hs hq φ)).map
      (dimensionProjection (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (graphAmbient ρ a (N + a)))
      ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
        (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))))
  (source : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n, Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
    ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
      ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) n)
  (hsource : ∀ x, source x = gradedComp Γs
    (gradedMap (pushforwardDModule (rootSlice ρ hs hq φ))
      (gradedPre (transferPullbackEvalIso (jetFst ρ N a)).inv
        (gradedMap (modulePullback (jetFst ρ N a)) (cohomologyClasses ρ γ hγ A N x)))))
  -- the Künneth equivalence at the point
  (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
    ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
      (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
  {G : ∀ m, Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k)) ((pushforwardDModule σ₀).obj
    (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m}
  (hGb : ∀ M, Function.Bijective fun x : ∀ l,
      Ext.{u} (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M l =>
    gradedComp G (gradedMap (pushforwardDModule σ₀) x))
  (hGd : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
      (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient (N + a) k))
      ((pushforwardDModule σ₀).obj
        (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
  (κ : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B ≃ₗ[k]
    ∀ n, Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k)) ((pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) n)
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ₀)
    (gradedPre v.hom (productClasses.{u, u} k
      (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj B.obj a)
      (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ B a y)))))
  -- the classes of the second object on the window
  {W Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a))}
  (hW : IsHolonomicDModule W)
  (θ : (modulePullback (graphLattice ρ 0 a)).obj (StableSystem.obj B.obj a) ≅ W)
  (z₀ : Z ≅ structureModule (graphAmbient ρ 0 a))
  (bottom : (ρ.cohomology P γ).obj B →ₗ[k] ∀ n, Ext.{u} Z W n)
  (hbottom : ∀ y, bottom y = gradedPre z₀.hom (gradedPre (transferPullbackEvalIso
    (graphLattice ρ 0 a)).inv (gradedPost (gradedMap (modulePullback
      (graphLattice ρ 0 a)) (cohomologyClasses ρ γ hγ B a y)) θ.hom)))
  -- the slices at the point
  [PreservesFiniteLimits (modulePullback (familyMult ρ a (N + a) (X : k[X])))]
  [PreservesFiniteColimits (modulePullback (familyMult ρ a (N + a) (X : k[X])))]
  [(sliceImage (prod.fst : ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).Additive]
  [(sliceImage (prod.fst : ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (prod.fst : ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])))]
  [PreservesFiniteColimits (sliceImage (prod.fst : ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X] ⟶ _)
    (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])))]
  [PreservesFiniteLimits
    (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t)))]
  [PreservesFiniteColimits
    (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t)))]
  [(sliceImage (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a (N + a) (X - C t : k[X]))).Additive]
  [(sliceImage (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a (N + a) (X - C t : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a (N + a) (X - C t : k[X])))]
  [PreservesFiniteColimits (sliceImage (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t))
    (pairParameter ρ a (N + a) (X - C t : k[X])))]
  -- the module of the family with its fibre at the point
  {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]))}
  [Mono ((localisationUnit (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).app L)]
  (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).obj L ≅
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).obj
      ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))))
  (hc : ∀ n, Function.Bijective (gysinClass
    (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])))
    (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])))
      (N := (pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) (m := n) rfl))
  -- the family of the source with its fibre at the point
  {K : SheafOfModules.{u} (differentialOperatorSheaf
    ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a))}
  {Ψ : ∀ n, Ext ((modulePullback (familyMult ρ a (N + a) (X : k[X]))).obj L) K n}
  (hΨ : Ψ ∈ codimensionClasses (familyMult ρ a (N + a) (X : k[X])) (jetsDimension k H (2 * a)) L K)

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
-- the windows are compared with products of varieties by unfolding
include hG hφ hσ₀ hA hB hinv hΓs hΓd hsource hGb hGd hκ hW hbottom hΨ in
/-- **Moved classes of the family of a pair, restricted to a point where the roots are apart, are
products** of classes of the two objects, read by the Künneth equivalence after one
endomorphism. -/
theorem exists_window_products
    (u : ((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]))).obj Z ⟶
      (modulePullback (familyMult ρ a (N + a) (X : k[X]))).obj (structureModule _))
    (i : ((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]))).obj Z ⟶
      (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t))).obj
        (((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
          (structureModule (graphAmbient ρ a (N + a)))).obj Z))
    (i' : CutHom (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t))
      (pairParameter ρ a (N + a) (X - C t : k[X])) K
        (((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
          ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
            ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))).obj W))
    (hi : IsIso i) :
    ∃ w : (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a)) ⟶ _,
      ∀ (ξ : ∀ n, Ext (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n)
        (z : ∀ n, Ext (((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
            (structureModule (graphAmbient ρ a (N + a)))).obj Z)
          (((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
            ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
              ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))).obj W) n),
      ClassesRestrictTo (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t))
        (pairParameter ρ a (N + a) (X - C t : k[X])) i i'
        (gradedPre u (gradedComp (gradedMap (modulePullback
          (familyMult ρ a (N + a) (X : k[X]))) ξ) Ψ)) z →
      z = TensorProduct.lift ((productClasses.{u, u} k
            (externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)) (structureModule _)
              _ Z W).compl₂ bottom)
          (source.rTensor _ (κ.symm (gradedPost ((sliceFactorFibre prod.fst
            (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])) θ₁ hc).restrict ξ)
              w))) := by
  have : Smooth (jetFst ρ N a).left :=
    (smooth_prod_fst_snd (ambientVariety ρ N).property.1 (jetVariety k H a).property.1).1
  have hN : IsHolonomicDModule ((pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) :=
    isHolonomicDModule_pushforward_of_eq (S := ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)
      (T := ρ.latticeAmbient (N + a) k)
      ⟨prodVariety (ambientVariety ρ N) (ambientVariety ρ a), rfl⟩ ⟨ambientVariety ρ (N + a), rfl⟩ σ₀
      (isHolonomicDModule_externalProduct (smooth_prod _ _) hA.1 hB.1)
  have hK₀ : IsHolonomicDModule (((externalProduct (graphAmbient ρ a (N + a))
      (graphAmbient ρ 0 a)).obj ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
        ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))).obj W) :=
    have := isClosedImmersion_rootSlice ρ hs hq φ
    isHolonomicDModule_externalProduct (smooth_prod _ _) (isHolonomicDModule_pushforward_of_eq
      (S := ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) (T := graphAmbient ρ a (N + a))
      ⟨prodVariety (ambientVariety ρ N) (jetVariety k H a), rfl⟩ ⟨graphVariety ρ a (N + a), rfl⟩
      (rootSlice ρ hs hq φ) (isHolonomicDModule_transferPullback (jetFst ρ N a) hA.1)) hW
  exact exists_reading_at_point ρ a (N + a) t hN θ₁ hc hK₀ (jetsDimension k H (2 * a)) hΨ z₀
    (fun ζ => TensorProduct.lift ((productClasses.{u, u} k
      (externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)) (structureModule _)
        _ Z W).compl₂ bottom) (source.rTensor _ (κ.symm ζ)))
    (fun v₁ Φ hΦ => exists_moved_at_point hG ρ γ hγ hs hq φ hφ hσ₀ hA hB hinv hΓs hΓd source hsource
      v hGb hGd κ hκ hW θ z₀ bottom hbottom v₁ hΦ) u i i' hi

end SatakeTheory

end
