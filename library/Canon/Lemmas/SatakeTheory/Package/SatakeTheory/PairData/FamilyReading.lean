import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SliceRestrict
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.BottomReading
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PairData.PairReading

/-!
# The reading of a pair of objects of the Satake category

At levels of two objects of the Satake category and a point of the line where the roots are apart,
the module of the family of the pair, with its fibres at the origin and at the point, gives a
reading of the pair along the transport of the first object.

## Main results

* `SatakeTheory.movedReads_of_classesRestrictTo`: moved classes read at a slice.
* `SatakeTheory.bijective_systemBottom`
* `SatakeTheory.exists_windowReading`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.PairingWindows SatakePackage.LanglandsSatake.PairingWindows HopfAlgebra

open ClassicalLanglands hiding gradedMap

open scoped Polynomial TensorProduct

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] hasModuleExt SheafOfModules.isGrothendieckAbelian

section Slices

variable {k : Type u} [Field k] [CharZero k]
  {S S₀ T T₀ : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
  {f : S ⟶ T} {p : S ⟶ S₀} {s : Γ(S.left, ⊤)}
  [(sliceImage p s).Additive] [PreservesFiniteLimits (sliceImage p s)]
  [PreservesFiniteColimits (sliceImage p s)]
  [(modulePullback p ⋙ cutTarget s).Additive]
  [PreservesFiniteLimits (modulePullback p ⋙ cutTarget s)]
  [PreservesFiniteColimits (modulePullback p ⋙ cutTarget s)]
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
  {OL L : SheafOfModules.{u} (differentialOperatorSheaf T)}
  {O K : SheafOfModules.{u} (differentialOperatorSheaf S)}
  {O₀ K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀)}
  {Ψ : ∀ n, Ext.{u} ((modulePullback f).obj L) K n}
  {read : (∀ n, Ext.{u} OL L n) → (N ⟶ N) → ∀ n, Ext.{u} O₀ K₀ n}

/-- Moved classes which restrict to a slice as they are read there. -/
theorem movedReads_of_classesRestrictTo
    (h : ∀ (u : O ⟶ (modulePullback f).obj OL) (i : O ⟶ (modulePullback p).obj O₀)
      (i' : CutHom p s K K₀), IsIso i → ∃ w : N ⟶ N, ∀ ξ z,
        ClassesRestrictTo p s i i' (gradedPre u (gradedComp (gradedMap (modulePullback f) ξ) Ψ)) z →
          z = read ξ w) :
    MovedReads (modulePullback f) (modulePullback p) (cutTarget s) (fun R => cut s R) O Ψ read :=
  fun u r r' _ hr _ => (h u r r' hr).imp fun _ hw ξ z hz => hw ξ z hz

end Slices

section Functions

variable {k : Type u} [Field k] [CharZero k]

/-- The functions of a product as the product of modules isomorphic to those of the factors. -/
theorem nonempty_structureModule_iso_product {Y Z : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [Smooth Z.hom] [Smooth (Y ⨯ Z).hom] {O : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {O' : SheafOfModules.{u} (differentialOperatorSheaf Z)} (e : structureModule Y ≅ O)
    (e' : structureModule Z ≅ O') :
    Nonempty (structureModule (Y ⨯ Z) ≅ ((externalProduct Y Z).obj O).obj O') :=
  (nonempty_structureModule_iso_externalProduct Y Z).map fun i =>
    i ≪≫ ((externalProduct Y Z).mapIso e).app _ ≪≫ ((externalProduct Y Z).obj O).mapIso e'

end Functions

attribute [local instance] zariskiTopologyPoints HasFiniteBiproducts.of_hasFiniteProducts
  smooth_prod smooth_latticeAmbient preservesFiniteLimits_transferPullback
  preservesFiniteColimits_transferPullback isProper_latticeAmbient smooth_graphAmbient smooth_line
  smooth_latticeAmbient_baseOver smooth_graphAmbient_baseOver smooth_graphAmbient_prod
  preservesFiniteLimits_latticeSlice preservesFiniteColimits_latticeSlice additive_latticeSlice
  linear_latticeSlice preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice
  additive_levelSlice linear_levelSlice

section Bottom

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- The bottom classes in a given spelling of the window are the bottom classes. -/
theorem bottomClasses_heq {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {b : ℕ}
    (hY : Y = graphAmbient ρ 0 b) {A : ρ.SatakeCategory P}
    {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {Z₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))} (hZ : HEq Z Z₀)
    (hM : HEq M ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)))
    (κ : Z₀ ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k))) :
    HEq (bottomClasses ρ (bottomTheta ρ) κ γ hγ A) (bottomClassesOn ρ γ hγ hY hZ hM κ) := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  exact HEq.rfl

/-- The classes of cohomology on a bottom window are bijective from the level of the object on. -/
theorem bijective_systemBottom [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    [MonoidalCategory (ρ.SatakeCategory P)] {A : ρ.SatakeCategory P} {b : ℕ}
    (hA : StableSystem.start A.obj ≤ b) (h : ρ.IsSatakeModule P b (StableSystem.obj A.obj b)) :
    Function.Bijective (systemBottom P ρ γ hγ A b) := by
  have := finite_cohomology hG P ρ γ hγ A
  exact bijective_bottomClassesOn ρ γ hγ (A := A) (Y := (windowSpace ρ 0 b).toOver) rfl
    HEq.rfl HEq.rfl _ (bijective_bottomClasses ρ (bottomTheta ρ) _ γ hγ A hA
      (supportedModules_of_isSatakeModule ρ h))

end Bottom

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PsiFamily (space := windowSpace ρ) (systemMult ρ) (windowObj ρ P)}
  (he : IsEvenFamily psi) (hn : IsNaturalFamily (windowHom ρ P) psi)
  (ha : IsAssociativeFamily (windowHom ρ P) (isAssociativeMult_systemMult ρ) psi)

set_option maxHeartbeats 8000000 in
-- the spaces of the system are compared with products of windows in each argument
/-- **The reading of a pair**, from the module of its family with its fibres at the origin and at a
point where the roots are apart. -/
theorem exists_windowReading (hG : IsReductive k H)
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    {A B : ρ.SatakeCategory P} {N a : ℕ} (hA : HasSatakeLevel ρ P A N) (hB : HasSatakeLevel ρ P B a)
    (huniv : IsUniversalFromZero ψ A B a (N + a))
    (hpsi : HEq (ψ A B 0 a (N + a)) (psi A B 0 a (N + a)))
    -- the roots and the sum of lattices at the point
    [Algebra.Smooth k (JetAlgebra k H (2 * a))]
    [Smooth (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).hom]
    {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
    (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q) (φ : R' →ₐ[k] k) {t : k}
    (hφ : φ (IsScalarTower.toAlgHom k k[X] R' X) = t)
    [PreservesFiniteLimits (pushforwardDModule (rootSlice ρ hs hq φ))]
    [PreservesFiniteColimits (pushforwardDModule (rootSlice ρ hs hq φ))]
    [PreservesFiniteLimits (modulePullback (jetFst ρ N a))]
    [PreservesFiniteColimits (modulePullback (jetFst ρ N a))]
    {σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (N + a) k}
    (hσ₀ : rationalSlice φ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      lineSum ρ N a hs hq ≫ prod.fst = σ₀)
    [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
    [PreservesFiniteColimits (pushforwardDModule σ₀)]
    -- the fibres of the family of the first object
    {F₀ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
      (objectFamily ρ A N a) (systemFunctions (windowSpace ρ a (N + a)))
      (windowObj ρ P A a (N + a))}
    {F₁ : FactorFibre.{u, u} k (structureModule (familyLine (k := k) ρ a (N + a)).toOver)
      (objectFamily ρ A N a) (structureModule (windowSpace ρ a (N + a)).toOver)
      ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
        ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N)))}
    (h₁ : ∀ n, Function.Surjective fun x : Ext.{u}
        (structureModule (familyLine (k := k) ρ a (N + a)).toOver) (objectFamily ρ A N a) n =>
      x.comp F₁.cls (add_comm n 1))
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
    (source : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
      Ext.{u} (structureModule (graphAmbient ρ a (N + a)))
        ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
          ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) n)
    (hsource : ∀ x, source x = gradedComp Γs
      (gradedMap (pushforwardDModule (rootSlice ρ hs hq φ))
        (gradedPre (transferPullbackEvalIso (jetFst ρ N a)).inv
          (gradedMap (modulePullback (jetFst ρ N a)) (cohomologyClasses ρ γ hγ A N x)))))
    {src : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n, Ext.{u}
      (structureModule (windowSpace ρ a (N + a)).toOver : (windowSpace ρ a (N + a)).Modules)
      ((pushforwardDModule (rootSlice ρ hs hq φ)).obj
        ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))) n} (hsrc : HEq source src)
    (fibre₀ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₀
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) 0) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)) R))
    (fibre₁ : PairingWindows.HasCutFibre (E := smoothExternalSystem k) F₁
      (Y := windowSpace ρ 0 a) (Q := systemFunctions (windowSpace ρ 0 a))
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) t) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)) R))
    -- the family of the pair with its fibre at the origin
    {L : SheafOfModules.{u}
      (differentialOperatorSheaf (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]))}
    (θ₀ : (cutTarget (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).obj L ≅
      (sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
        (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).obj
          (windowObj ρ P (A ⊗ B) 0 (N + a) : (windowSpace ρ 0 (N + a)).Modules))
    (hmono₀ : Mono ((localisationUnit
      (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).app L))
    (hcut₀ : ∀ n, Function.Bijective fun x : Ext.{u}
        (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
      x.comp (cut (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) L) rfl)
    {γ₀ : Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]))
      ((sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
        (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).obj
          (systemFunctions (windowSpace ρ 0 (N + a)))) 1}
    (hγ₀ : γ₀ = sliceUnitClass (prod.fst ≫ inverseLattice ρ (N + a))
      (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) (bottomUnitIso ρ (N + a)))
    (hg₀ : ∀ m, Function.Bijective (gysinClass (sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
      (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))) γ₀
        (N := (windowObj ρ P (A ⊗ B) 0 (N + a) : (windowSpace ρ 0 (N + a)).Modules)) (m := m) rfl))
    [Smooth (familyMult ρ a (N + a) (X : k[X])).left]
    (hΨ : ∃ Ψ ∈ codimensionClasses
          (X := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
          (Y := ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]) (familyMult ρ a (N + a) (X : k[X]))
        (jetsDimension k H (2 * a)) L
        (((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
          (objectFamily ρ A N a)).obj (windowObj ρ P B 0 a)),
      Function.Injective fun x : ∀ n, Ext.{u}
          (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
        gradedComp (gradedMap (modulePullback
          (X := (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
          (Y := ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])
          (familyMult ρ a (N + a) (X : k[X]))) x) Ψ)
    -- its fibre at the point
    (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).obj L ≅
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).obj
        ((pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))))
    (hmono₁ : Mono ((localisationUnit
      (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))).app L))
    (hcut₁ : ∀ n, Function.Bijective fun x : Ext.{u}
        (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n =>
      x.comp (cut (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])) L) rfl)
    (hg₁ : ∀ m, Function.Bijective (gysinClass
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])))
      (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])))
        (N := (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) (m := m) rfl))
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
        (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ B a y))))) :
    ∃ (w : (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a)) ⟶ _)
      (f : (windowObj ρ P (A ⊗ B) 0 (N + a) : (windowSpace ρ 0 (N + a)).Modules) ⟶
        windowObj ρ P (A ⊗ B) 0 (N + a))
      (e : (ρ.cohomology P γ).obj (A ⊗ B) ≃ₗ[k] ∀ n,
        Ext.{u} (structureModule (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X])) L n),
      (∀ x, fibreRestrict k _ hg₀
        (((cut (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X])) L).comp
          (Ext.mk₀ θ₀.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ (N + a))
              (parameterFunction (ρ.latticeAmbient (N + a) k) (X : k[X]))).map f)) (add_zero 1))
                (e x) = bottomClasses ρ (bottomTheta ρ) (windowKappa ρ
                  (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) (N + a)).hom γ hγ (A ⊗ B) x) ∧
      IsPairReading (F := ρ.cohomology P γ) (systemBottom P ρ γ hγ) (isAssociativeMult_systemMult ρ)
        he @hn ha (B := B) (factorTransport k F₀ F₁ h₁ src)
        fun x => κ.symm (gradedPost ((sliceFactorFibre prod.fst
          (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X])) θ₁ hg₁).restrict (e x))
            w) := by
  have hwin : (graphAmbient ρ 0 a : Over _) = (windowSpace (k := k) ρ 0 a).toOver := rfl
  have hwin' : (graphAmbient ρ a (N + a) : Over _) =
    (windowSpace (k := k) ρ a (N + a)).toOver := rfl
  have hline : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X] : Over _) =
    (familyLine (k := k) ρ a (N + a)).toOver := rfl
  have eB : (⟨SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a))⟩ :
      LinearCategory k) = ⟨(windowSpace ρ 0 a).Modules⟩ := rfl
  have eA : (⟨SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a (N + a)))⟩ :
      LinearCategory k) = ⟨(windowSpace ρ a (N + a)).Modules⟩ := rfl
  have eP₀ : (⟨SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))⟩ : LinearCategory k) =
      ⟨(((smoothExternalSystem k).tensor.obj (windowSpace ρ a (N + a))).obj
        (windowSpace ρ 0 a)).Modules⟩ := rfl
  have hS : Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    ((familyLine ρ a (N + a)).prod (windowSpace ρ 0 a)).smooth
  have hS₀ : Smooth (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom :=
    ((windowSpace ρ a (N + a)).prod (windowSpace ρ 0 a)).smooth
  have hS₁ : Smooth ((graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) ⨯ baseOver k k[X]).hom :=
    (prodVariety (prodVariety (graphVariety ρ a (N + a)) (graphVariety ρ 0 a))
      (parameterVariety k k[X])).property.1
  have i₀ := exact_sliceImage_pairSlice ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k))
    (r := (X : k[X]))
  have i₁ := exact_sliceImage_pairSlice ρ a (N + a) (X : k[X]) (Polynomial.aeval t)
    (r := (X - C t : k[X]))
  have : Smooth (graphLattice ρ 0 a).left := smooth_graphLattice ρ 0 a
  have : Smooth (pointMult ρ a (N + a) t).left :=
    smooth_pairSlice_familyMult ρ a (N + a) (X : k[X]) (Polynomial.aeval t)
  have : Smooth (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t)).left :=
    (exists_pairSliceIso ρ a (N + a) (X : k[X]) (Polynomial.aeval t)).elim fun U h => by
      have := (smooth_prod_fst_snd hS₀ (parameterVariety k k[X]).property.1).1
      have : IsIso U.hom.left := ((Over.forget _).mapIso U).isIso_hom
      rw [← h.1, Over.comp_left]
      exact MorphismProperty.comp_mem _ _ _ inferInstance ‹_›
  have := i₁.1
  have := i₁.2.1
  have := i₁.2.2.1
  have := i₁.2.2.2
  have : PreservesFiniteLimits
      (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t)) ⋙
        cutTarget (pairParameter ρ a (N + a) (X - C t : k[X]))) := i₁.1
  have : PreservesFiniteColimits
      (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t)) ⋙
        cutTarget (pairParameter ρ a (N + a) (X - C t : k[X]))) := i₁.2.1
  have : (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval t)) ⋙
        cutTarget (pairParameter ρ a (N + a) (X - C t : k[X]))).Additive := i₁.2.2.1
  refine hΨ.elim fun Ψ h => ?_
  refine (exists_bottomClasses_eq ρ γ hγ hB).elim fun θ h' => h'.elim fun z₀ hbottom => ?_
  have hW : IsHolonomicDModule (X := graphAmbient ρ 0 a) (windowObj ρ P B 0 a) :=
    isHolonomicDModule_graphLift ρ (hB.2 a le_rfl).1.1
  have products := movedReads_of_classesRestrictTo fun u i i' hi => exists_window_products hG ρ γ hγ
    hs hq φ hφ hσ₀ (hA.2 N le_rfl).1 (hB.2 a le_rfl).1 (hasInvariantClasses_obj ρ hG hB) hΓs hΓd
    source hsource v hGb hGd κ hκ hW θ z₀ _ hbottom θ₁ hg₁ h.1 u i i' hi
  have hAB := (hasSatakeLevel_satakeLevel ρ P (A ⊗ B)).2 (N + a)
    (huniv.level_tensor.trans (Nat.sub_le (N + a) 0))
  have hAB' := (hasSatakeLevel_satakeLevel ρ P (A ⊗ B)).1.trans
    (huniv.level_tensor.trans (Nat.sub_le (N + a) 0))
  have := i₀.1
  have := i₀.2.1
  have := i₀.2.2.1
  have := i₀.2.2.2
  have : PreservesFiniteLimits
      (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k))) ⋙
        cutTarget (pairParameter ρ a (N + a) (X : k[X]))) := i₀.1
  have : PreservesFiniteColimits
      (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k))) ⋙
        cutTarget (pairParameter ρ a (N + a) (X : k[X]))) := i₀.2.1
  have : (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k))) ⋙
        cutTarget (pairParameter ρ a (N + a) (X : k[X]))).Additive := i₀.2.2.1
  have : (modulePullback (pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k))) ⋙
        cutTarget (pairParameter ρ a (N + a) (X : k[X]))).Linear k := i₀.2.2.2
  have hbot := bottomClasses_heq ρ γ hγ (A := B) (Y := (windowSpace ρ 0 a).toOver) rfl HEq.rfl
    HEq.rfl (windowKappa ρ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) a).hom
  have hbot' := bottomClasses_heq ρ γ hγ (A := A ⊗ B) (Y := (windowSpace ρ 0 (N + a)).toOver) rfl
    HEq.rfl HEq.rfl
      (windowKappa ρ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) (N + a)).hom
  have hbox := lift_productClasses_heq_bottomProducts (F := ρ.cohomology P γ)
      (E := smoothExternalSystem k)
      (U := systemPoints k) (space := windowSpace ρ) (obj := windowObj ρ P)
      (T₁ := windowSpace ρ a (N + a)) (A := A) (B := B) (a := a) eA eB eP₀
      (externalProduct_heq_systemExt (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hwin'
        hwin)
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl hsrc hbot
  refine (nonempty_structureModule_iso_product (Y := graphAmbient ρ a (N + a))
    (Z := graphAmbient ρ 0 a) (pointUnitIso (windowSpace ρ a (N + a)))
      (pointUnitIso (windowSpace ρ 0 a))).elim fun e₀' => ?_
  exact exists_windowReading_of_eq ρ γ hγ he hn ha h₁ src fibre₀ fibre₁ HEq.rfl HEq.rfl HEq.rfl
    HEq.rfl HEq.rfl
    (externalProduct_obj_heq (S := familyLine ρ a (N + a)) (T := windowSpace ρ 0 a) hline hwin
      HEq.rfl HEq.rfl)
    (externalProduct_obj_heq (S := familyLine ρ a (N + a)) (T := windowSpace ρ 0 a) hline hwin
      HEq.rfl HEq.rfl)
    (externalProduct_obj_heq (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hwin' hwin
      HEq.rfl HEq.rfl)
    (externalProduct_obj_heq (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hwin' hwin
      HEq.rfl HEq.rfl)
    (externalProduct_obj_heq (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hwin' hwin
      HEq.rfl HEq.rfl)
    (externalProduct_obj_heq (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hwin' hwin
      HEq.rfl HEq.rfl)
    hbox HEq.rfl HEq.rfl hbot' hpsi
    (sliceFactorFibre prod.fst (parameterFunction (ρ.latticeAmbient (N + a) k) (X - C t : k[X]))
      θ₁ hg₁) hg₀ κ hG huniv HEq.rfl HEq.rfl θ₀ hcut₀ h.1 h.2 (bottomUnitIso ρ (N + a)) hγ₀ e₀'
    (bijective_restrict_sliceFactorFibre _ _ θ₁ hg₁ hcut₁) products
    (bijective_systemBottom ρ γ hγ hG hB.1 (hB.2 a le_rfl).1)
    (bijective_systemBottom ρ γ hγ hG hAB' hAB.1)

end SatakePackage.SatakeTheory

end
