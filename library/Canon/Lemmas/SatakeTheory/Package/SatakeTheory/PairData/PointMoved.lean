import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericMultiplication
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SatakeGenericFibre
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.FactorProducts
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.JetChart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.PointSlice

/-!
# Moved classes at a point of the line as products of classes of two objects

At a point where the roots are apart the multiplication of the family of windows is, on lattices
with jets beside a window, the sum of lattices after the chart.  So the classes by codimension along
it move those of the direct image by the sum to products of classes of the two objects, read by the
Künneth equivalence after one endomorphism.

## Main results

* `SatakeTheory.rootSlice_pointMult`: the multiplication at such a point.
* `SatakeTheory.exists_moved_at_point`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

open ClassicalLanglands hiding gradedMap

open scoped Polynomial TensorProduct

open Polynomial (X)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.SatakeTheory

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod smooth_prod

section Square

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

variable {N a : ℕ} [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q) (φ : R' →ₐ[k] k) {t : k}
  (hφ : φ (IsScalarTower.toAlgHom k k[X] R' X) = t)

include hφ in
/-- **The multiplication at a point where the roots are apart**, on lattices with jets beside a
window: the sum of lattices after the chart. -/
theorem rootSlice_pointMult :
    prod.map (rootSlice ρ hs hq φ) (𝟙 (graphAmbient ρ 0 a)) ≫ pointMult ρ a (N + a) t =
      jetChart ρ N a ≫ rationalSlice φ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
        lineSum ρ N a hs hq ≫ prod.fst := by
  have h : (Polynomial.aeval t : k[X] →ₐ[k] k) = φ.comp (IsScalarTower.toAlgHom k k[X] R') :=
    Polynomial.algHom_ext (by simp [← hφ])
  refine Eq.trans ?_ (rootSlice_familyMult ρ (IsScalarTower.toAlgHom k k[X] R') hs hq φ)
  rw [pointMult, pairSlice, h, prod.map_map_assoc, Category.comp_id]

end Square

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

set_option maxHeartbeats 1600000 in
set_option linter.unusedSectionVars false in
-- the spaces are compared with varieties by unfolding, and the linter does not finish
include hG hφ hσ₀ hA hB hinv hΓs hΓd hsource hGb hGd hκ hW hbottom in
/-- **Moved classes at a point where the roots are apart are products** of classes of the two
objects, read by the Künneth equivalence after one endomorphism. -/
theorem exists_moved_at_point
    (v₁ : ((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a (N + a)))).obj Z ⟶
      (modulePullback (pointMult ρ a (N + a) t)).obj
        (structureModule (ρ.latticeAmbient (N + a) k)))
    {Φ : ∀ i, Ext.{u} ((modulePullback (pointMult ρ a (N + a) t)).obj ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))))
      (((externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)).obj
        ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
          ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))).obj W) i}
    (hΦ : Φ ∈ codimensionClasses (pointMult ρ a (N + a) t) (jetsDimension k H (2 * a)) _ _) :
    ∃ w : (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a)) ⟶ _, ∀ ζ,
      gradedPre v₁ (gradedComp (gradedMap (modulePullback (pointMult ρ a (N + a) t)) ζ) Φ) =
        TensorProduct.lift ((productClasses.{u, u} k
            (externalProduct (graphAmbient ρ a (N + a)) (graphAmbient ρ 0 a)) (structureModule _)
              _ Z W).compl₂ bottom)
          (source.rTensor _ (κ.symm (gradedPost ζ w))) := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : IsDomain (JetAlgebra k H (2 * a)) := JetAlgebra.isDomain_of_smooth k H (2 * a)
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom :=
    smoothOfRelativeDimension_jets hG (2 * a)
  have hd : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (jetChart ρ N a).left :=
    smoothOfRelativeDimension_jetChart ρ N a
  have : Smooth (jetChart ρ N a).left :=
    SmoothOfRelativeDimension.smooth (jetsDimension k H (2 * a)) _
  have : Smooth (pointMult ρ a (N + a) t).left :=
    smooth_pairSlice_familyMult ρ a (N + a) (X : k[X]) (Polynomial.aeval t)
  have : PreservesFiniteLimits (modulePullback (jetChart ρ N a)) :=
    preservesFiniteLimits_transferPullback _
  have : PreservesFiniteColimits (modulePullback (jetChart ρ N a)) :=
    preservesFiniteColimits_transferPullback _
  have : IsClosedImmersion (rootSlice ρ hs hq φ).left := isClosedImmersion_rootSlice ρ hs hq φ
  have : Smooth (jetFst ρ N a).left :=
    (smooth_prod_fst_snd (ambientVariety ρ N).property.1 (jetVariety k H a).property.1).1
  refine (exists_isPullback_jetChart ρ N a).elim fun q' hq' => ?_
  exact exists_moved_of_products (E := ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))
    (T₁ := graphAmbient ρ a (N + a)) (Y := graphAmbient ρ 0 a) (L := ρ.latticeAmbient N k)
    (L' := ρ.latticeAmbient a k) (T := ρ.latticeAmbient (N + a) k)
    ⟨prodVariety (ambientVariety ρ N) (jetVariety k H a), rfl⟩ ⟨graphVariety ρ a (N + a), rfl⟩
    ⟨graphVariety ρ 0 a, rfl⟩ ⟨prodVariety (ambientVariety ρ N) (ambientVariety ρ a), rfl⟩
    ⟨ambientVariety ρ (N + a), rfl⟩ (rootSlice ρ hs hq φ) σ₀ (pointMult ρ a (N + a) t)
    (jetChart ρ N a) ((rootSlice_pointMult ρ hs hq φ hφ).trans (congrArg (jetChart ρ N a ≫ ·) hσ₀))
    (jetFst ρ N a) (graphLattice ρ 0 a) (K := JetAlgebra k H (2 * a))
    (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)) q' hq'
    (isHolonomicDModule_transferPullback (jetFst ρ N a) hA.1) hW
    (isHolonomicDModule_externalProduct (smooth_prod _ _) hA.1 hB.1)
    (cohomologyClasses ρ γ hγ A N) (cohomologyClasses ρ γ hγ B a)
    (exists_odd_endomorphism_satake hG ρ hA) (exists_odd_endomorphism_satake hG ρ hB) θ z₀ bottom
    hbottom hΓs hΓd source hsource v hGd hGb κ hκ
    (exists_productClasses_jetChart N hinv v (StableSystem.obj A.obj N) θ) v₁ hΦ

end SatakePackage.SatakeTheory

end
