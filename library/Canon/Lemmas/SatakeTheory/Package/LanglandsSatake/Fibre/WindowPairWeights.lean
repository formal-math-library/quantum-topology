import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapFibreReadings
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightSatakeReadings

/-!
# Degrees and weights of the readings on a window

The family of the product of two objects has at a point other than the origin a fibre read in their
cohomology and at the origin the bottom classes of the product. When a reading at the point is that
fibre followed by an endomorphism, bijective on classes, the classes it reads as a product of two
degrees have their sum as degree, and in that degree those it reads as a product of weights have
their sum as weight.

## Main results

* `LanglandsSatake.Internal.windowReading_clauses`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation

open scoped TensorProduct DirectSum Polynomial

open Polynomial (X)

namespace SatakePackage.LanglandsSatake.Internal

open _root_.LanglandsSatake

open SatakePackage

/-- A class of a source changed along a map reads classes as those out of the new source. -/
theorem gysinClass_comp_mk₀_map {C D : Type*} [Category C] [Abelian C] [HasExt.{w} C] [Category D]
    [Abelian D] [HasExt.{w} D] (J : C ⥤ D) [J.Additive] [PreservesFiniteLimits J]
    [PreservesFiniteColimits J] {O : D} {Z Z' M : C} {c n m : ℕ} (γ : Ext O (J.obj Z) c)
    (e : Z ⟶ Z') (h : c + n = m) (y : Ext Z' M n) :
    gysinClass J (γ.comp (Ext.mk₀ (J.map e)) (add_zero c)) h y =
      gysinClass J γ h ((Ext.mk₀ e).comp y (zero_add n)) := by
  simp [gysinClass, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero]

/-- The moved classes out of another source. -/
theorem movedClasses_comp_source {k : Type*} [Field k] {C D : Type*} [Category C] [Abelian C]
    [Linear k C] [HasExt.{w} C] [Category D] [Abelian D] [Linear k D] [HasExt.{u} D] {L G : C ⥤ D}
    [L.Additive] [L.Linear k] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {P : ObjectProperty C} (θ : P.ι ⋙ L ≅ P.ι ⋙ G) {S M : C} {Z Z' : D} (e : Z ⟶ Z')
    (κ : Z' ⟶ L.obj S) (hM : P M) {V : ModuleCat k} (c : V →ₗ[k] ⨁ n, Ext S M n) (y : V) (n : ℕ) :
    movedClasses θ (e ≫ κ) hM c y n =
      (Ext.mk₀ e).comp (movedClasses θ κ hM c y n) (zero_add n) :=
  (Ext.mk₀_comp_mk₀_assoc e κ _).symm

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_baseOver
  smooth_prod smooth_smoothVariety

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}

omit [IsAlgClosed k] [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The classes of a module on a window out of another source. -/
private theorem windowClasses_comp_source {Z Z' : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ 0 b))} (e : Z ⟶ Z')
    (κ : Z' ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
        (hM : supportedModules ρ b M)
    (y : (totalPointPushforward (ρ.latticeAmbient b k)).obj M) (n : ℕ) :
    windowClasses ρ θ (e ≫ κ) M hM y n =
      (Ext.mk₀ e).comp (windowClasses ρ θ κ M hM y n) (zero_add n) :=
  haveI := (exact_modulePullback_graphLattice_zero ρ b).1
  haveI := (exact_modulePullback_graphLattice_zero ρ b).2.1
  haveI := (exact_modulePullback_graphLattice_zero ρ b).2.2
  movedClasses_comp_source (θ b) e κ hM (classesEquiv (ρ.latticeAmbient b k) M).toLinearMap y n

/-- The bottom classes out of another source. -/
theorem bottomClasses_comp_source {Z Z' : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ 0 b))} (e : Z ⟶ Z')
    (κ : Z' ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    (D : ρ.SatakeCategory P) (hD : StableSystem.start D.obj ≤ b)
    (hM : supportedModules ρ b (StableSystem.obj D.obj b)) (x : (ρ.cohomology P γ).obj D) (n : ℕ) :
    bottomClasses ρ θ (e ≫ κ) γ hγ D x n =
      (Ext.mk₀ e).comp (bottomClasses ρ θ κ γ hγ D x n) (zero_add n) := by
  obtain ⟨y, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ D hD).2 x
  refine (congrFun (bottomClasses_cohomologyLevel ρ θ (e ≫ κ) γ hγ D hD hM y) n).trans
    (Eq.trans ?_ (congrArg (fun t => (Ext.mk₀ e).comp t (zero_add n))
      (congrFun (bottomClasses_cohomologyLevel ρ θ κ γ hγ D hD hM y) n)).symm)
  exact windowClasses_comp_source ρ θ e κ _ hM y n

set_option maxHeartbeats 1600000 in
-- the readings on the slices are compared by unfolding
include hγ in
/-- **The clauses of degrees and weights for the readings on a window.** -/
theorem windowReading_clauses
    [ConnectedSpace (PrimeSpectrum H)] (hR : IsReductive k H) {N a : ℕ} (hb : N + a = b)
    (A C D : ρ.SatakeCategory P)
    [Smooth (ρ.latticeAmbient b k ⨯ baseOver k k[X]).hom]
    (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
    [IsClosedImmersion σ₀.left]
    [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
    {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
    [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
    (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q) (ψ : R' →ₐ[k] k)
    [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R') (ρ.latticeAmbient b k)).left]
    [Smooth ((ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R').hom]
        [Smooth (ρ.latticeAmbient b k ⨯ baseOver k R').hom]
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
    [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
        inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
    [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
        inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Linear k]
    [PreservesFiniteLimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
        ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    [PreservesFiniteColimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
        ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
    [PreservesFiniteLimits
        (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    [PreservesFiniteColimits
        (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
    (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
        (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst = σ₀)
    (hc₁ : c₁ ≠ 0) (hL : IsHolonomicDModule L)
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
    (hmono : Mono ((localisationUnit
        (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).app L))
    (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).obj L
        ≅
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))).obj ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))))
    (hγ₁ : ∀ m, Function.Bijective (gysinClass
        (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))) (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])))
      (N := ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k)
          (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a)))) (m := m) rfl))
    (hcut₁ : ∀ n, Function.Bijective fun x : Ext
        (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n =>
      x.comp (cut (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) L) rfl)
    (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
      ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (structureModule (ρ.latticeAmbient N k))).obj
        (structureModule (ρ.latticeAmbient a k)))
    (G : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)))
          m)
    (hGb : ∀ M, Function.Bijective fun q : ∀ i,
        Ext (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M i =>
      gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) q))
    (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
        (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
        ((pushforwardDModule σ₀).obj
            (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
    (κ : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj C ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))) n)
    (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀)
        (gradedPre v.hom
      (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
        (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
        (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
        (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))))
    {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (κ₀ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
        [IsIso κ₀]
    (eZ : structureModule (graphAmbient ρ 0 b) ≅ Z)
    (γ' : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) ((sliceImage ((prod.fst :
        ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj Z) 1)
    (hγ' : γ' = (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b
        k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
      (Ext.mk₀ ((sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b
          k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map eZ.hom)) (add_zero 1))
    (hγ'b : ∀ n, Function.Bijective (gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯
        baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ'
      (N := windowObj ρ P D 0 b) (m := n) rfl))
    (cls : Ext L ((sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient
        b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj (windowObj ρ P D 0 b)) 1)
    (θ₀ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L ⟶ (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj (windowObj ρ P D 0 b))
    (hcls : cls = (cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp (Ext.mk₀ θ₀)
        (add_zero 1))
    (e : (ρ.cohomology P γ).obj D ≃ₗ[k] ∀ n,
        Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n)
    (he : ∀ u, fibreRestrict k (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
        ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) hγ'b cls (e u) = bottomClasses ρ θ κ₀ γ
        hγ D u)
    (w : ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k)
        (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))) ⟶ ((pushforwardDModule σ₀).obj (((externalProduct
            (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))))
    (f : (ρ.cohomology P γ).obj D → (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj C)
    (hf : Function.Injective f)
    (hfw : ∀ u, f u = κ.symm (gradedPost
      ((sliceFactorFibre (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) θ₁ hγ₁).restrict (e u)) w))
    (hA : ∀ n, N ≤ n → ρ.IsSatakeModule P n (StableSystem.obj A.obj n))
    (hC : ∀ n, a ≤ n → ρ.IsSatakeModule P n (StableSystem.obj C.obj n))
    (hD : ∀ n, b ≤ n → ρ.IsSatakeModule P n (StableSystem.obj D.obj n))
    (hAN : StableSystem.start A.obj ≤ N) (hCa : StableSystem.start C.obj ≤ a)
    (hDb : StableSystem.start D.obj ≤ b)
    (hDhol : IsHolonomicDModule (windowObj ρ P D 0 b))
    (hparA : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - s))
    (hparC : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part C e ≠ ⊥ → Even (e - s)) :
    (∀ (p p' : ℤ), ∀ x ∈ (ρ.cohomologyGrading P γ).part A p,
      ∀ y ∈ (ρ.cohomologyGrading P γ).part C p', ∀ u, f u = x ⊗ₜ y →
      u ∈ (ρ.cohomologyGrading P γ).part D (p + p')) ∧
    ∀ (i j : Λ →+ ℤ), ∀ x ∈ ρ.closureWeightPart P γ A i,
      ∀ y ∈ ρ.closureWeightPart P γ C j, ∀ u, f u = x ⊗ₜ y →
      u ∈ (ρ.cohomologyGrading P γ).part D ((i + j) P.twoRho) →
      u ∈ ρ.closureWeightPart P γ D (i + j) := zeta% clean% by
  let F₁ := sliceFactorFibre (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b
      k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) θ₁ hγ₁
  have hsurj : Function.Surjective fun u => F₁.restrict (e u) :=
    (bijective_restrict_sliceFactorFibre (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X])) θ₁ hγ₁ hcut₁).2.comp e.surjective
  have hw : Function.Bijective fun z : ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))) n =>
      gradedPost z w := by
    have := finite_cohomology hR P ρ γ hγ A
    have := finite_cohomology hR P ρ γ hγ C
    have := Module.Finite.equiv κ
    have hinj : Function.Injective fun z : ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj (StableSystem.obj A.obj N)).obj
        (StableSystem.obj C.obj a))) n =>
        gradedPost z w := fun z z' hzz => by
      obtain ⟨u, rfl⟩ := hsurj z
      obtain ⟨u', rfl⟩ := hsurj z'
      exact congrArg (fun t => F₁.restrict (e t))
        (hf ((hfw u).trans ((congrArg κ.symm hzz).trans (hfw u').symm)))
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := gradedPostLinear k _ w).1 hinj⟩
  have hM := supportedModules_of_isSatakeModule ρ (hD b le_rfl)
  have hread : ∀ u n, gysinClass
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))) (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))) (add_comm 1 n)
      (F₁.restrict (e u) n) =
    (e u n).comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c₁ : k[X]))
        L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)) rfl := fun u n =>
    (F₁.comp_cls_eq (e u) n).symm
  have horig : ∀ u n, gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
      ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))
      (add_comm 1 n) (bottomClasses ρ θ (eZ.hom ≫ κ₀) γ hγ D u n) =
    (e u n).comp ((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp (Ext.mk₀ θ₀)
        (add_zero 1)) rfl := fun u n => by
    have key : ∀ m (h : 1 + n = m), gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯
        baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ' h (bottomClasses ρ θ κ₀ γ hγ D u n) =
        (e u n).comp cls (by omega) := by
      rintro _ rfl
      exact (congrArg (gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
          ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ' rfl) (congrFun (he u).symm n)).trans
        (gysinClass_fibreRestrict k _ hγ'b cls (e u) n)
    exact ((congrArg (gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
        ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))
        (add_comm 1 n)) (bottomClasses_comp_source ρ γ hγ θ eZ.hom κ₀ D hDb hM u n)).trans
      ((gysinClass_comp_mk₀_map (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶
          ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) eZ.hom
          (add_comm 1 n) _).symm.trans
        (congrArg (fun t => gysinClass (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k
            k[X] ⟶ ρ.latticeAmbient b k) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) t (add_comm 1 n)
          (bottomClasses ρ θ κ₀ γ hγ D u n)) hγ'.symm))).trans
      ((key _ (add_comm 1 n)).trans (congrArg (fun c => (e u n).comp c rfl) hcls))
  have hz : ∀ u x y, f u = x ⊗ₜ[k] y → gradedPost (F₁.restrict (e u)) w =
      gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) (gradedPre v.hom
        (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
          (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
          (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
          (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))) :=
    fun u x y h => (κ.apply_symm_apply _).symm.trans
      ((congrArg κ ((hfw u).symm.trans h)).trans (hκ x y))
  refine ⟨fun p p' x hx y hy u hu => ?_, fun i j x hx y hy u hu hu₀ => ?_⟩
  · exact mem_cohomologyGrading_part_of_pairReading hR ρ γ hγ θ (eZ.hom ≫ κ₀) A C D hDb hM σ₀ v G
      hdeg θ₁ hcut₁ θ₀ w hw (hread u) (hz u x y hu) (horig u) hx hy hγ₁
      fun r => (bijective_gysinClass_originSlice ρ b
        hDhol r).1
  · exact mem_closureWeightPart_of_pairReading hR ρ γ hγ θ hb (eZ.hom ≫ κ₀) A C D hAN hCa hDb
      hM σ₀ v G hdeg θ₁ hcut₁ θ₀ w hw (hread u) (hz u x y hu) (horig u) hGb hs hq ψ hσ₀ hL φ hc₁
      hA hC hD hparA hparC hx hy hu₀

end SatakePackage.LanglandsSatake.Internal

end
