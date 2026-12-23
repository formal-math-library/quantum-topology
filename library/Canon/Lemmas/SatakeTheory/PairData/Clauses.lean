/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WindowPairWeights
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem

/-!
# Degrees and weights of the readings of the family of a pair on the windows of graphs

For the family of the product of two objects on the lattices of a level times the line, with its
fibre at a point other than the origin read by the Künneth equivalence followed by an endomorphism
and its classes at the origin cuts followed by a map into the bottom window, the classes read at
the point as a product of two degrees, or of two weights, have their sum as degree, or as weight.
The modules are spelled on varieties, so that nothing of the system of smooth spaces is
unfolded.

## Main results

* `SatakeTheory.pairFibre_clauses`: the clauses of the weights of the family of a pair.
-/

noncomputable section

universe u

open CategoryTheory Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation HopfAlgebra LanglandsSatake
open scoped TensorProduct Polynomial
open Polynomial (X)

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_baseOver smooth_prod smooth_smoothVariety

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.Smooth k k[X]]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (hG : IsReductive k H) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  [MonoidalCategory (ρ.SatakeCategory P)]
  {N a b : ℕ} (hb : N + a = b) {A C : ρ.SatakeCategory P}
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
  {c : k}
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X]))).Additive]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage
    (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X])))]
  [PreservesFiniteColimits (sliceImage
    (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X])))]
  [(sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage
    (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage
    (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
    (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Additive]
  [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X])))]

set_option maxHeartbeats 800000 in
-- the readings of varieties are compared with those of the system of smooth spaces
include hG hγ hb hs hq in
/-- **The clauses of degrees and weights for the family of a pair on the windows of graphs**, for a
reading at the point by the Künneth equivalence and classes at the origin which are cuts followed
by maps. -/
theorem pairFibre_clauses
    (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
        (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst = σ₀)
    (hc : c ≠ 0) {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))} (hL : IsHolonomicDModule L)
    (θR : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
        (ρ.latticeAmbient b k))).obj L ≅
      (pushforwardDModule (familySumAmbient ρ
          (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
          fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
        ((modulePullback (prod.fst :
            (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯ baseOver k R' ⟶ _)).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))))
    (hmono : Mono ((localisationUnit
      (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X]))).app L))
    (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k)
        (X - Polynomial.C c : k[X]))).obj L ≅
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
        (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X]))).obj
          ((pushforwardDModule σ₀).obj
            (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
              (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))))
    (hγ₁ : ∀ m, Function.Bijective (gysinClass
      (sliceImage (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
        (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X])))
      (sliceClass (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
        (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X])))
      (N := ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a)))) (m := m) rfl))
    (hcut₁ : ∀ n, Function.Bijective fun x :
        Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n =>
      x.comp (cut (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X])) L) rfl)
    (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
      ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
    (G : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj
        (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m)
    (hGb : ∀ M, Function.Bijective fun q : ∀ i,
        Ext (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M i =>
      gradedComp G (gradedMap (pushforwardDModule σ₀) q))
    (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
        (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
        ((pushforwardDModule σ₀).obj
          (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
    (κ : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj C ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))) n)
    (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ₀) (gradedPre v.hom
      (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
        (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
        (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
        (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))))
    (eZ : structureModule (graphAmbient ρ 0 b) ≅
      ((smoothPullbackSystem k).pull (SmoothSpace.toPoint (windowSpace ρ 0 b))).obj
        (structureModule (SmoothSpace.point (k := k)).toOver))
    (γ' : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
      ((sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj
        (((smoothPullbackSystem k).pull (SmoothSpace.toPoint (windowSpace ρ 0 b))).obj
          (structureModule (SmoothSpace.point (k := k)).toOver))) 1)
    (hγ'eq : γ' = (sliceClass ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).comp
      (Ext.mk₀ ((sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map eZ.hom))
        (add_zero 1))
    (hγ' : ∀ n, Function.Bijective (gysinClass
      (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ'
        (N := windowObj ρ P (A ⊗ C) 0 b) (m := n) rfl))
    (hA : HasSatakeLevel ρ P A N) (hC : HasSatakeLevel ρ P C a)
    (hAC : HasSatakeLevel ρ P (A ⊗ C) b)
    (hparA : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part A e ≠ ⊥ → Even (e - s))
    (hparC : ∃ s, ∀ e, (ρ.cohomologyGrading P γ).part C e ≠ ⊥ → Even (e - s)) :
    ∀ (φ : (∀ n, Ext.{u} (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))) n) →
        (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj C)
      (cls : Ext.{u} L ((sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj
        (windowObj ρ P (A ⊗ C) 0 b)) 1),
      (∃ w, ∀ z, φ z = κ.symm (gradedPost z w)) →
      (∃ θ₀, cls = (cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp
        (Ext.mk₀ θ₀) (add_zero 1)) →
      ∀ e : (ρ.cohomology P γ).obj (A ⊗ C) ≃ₗ[k]
          ∀ n, Ext.{u} (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n,
        (∀ x, fibreRestrict k (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k) ≫
          inverseLattice ρ b)
            (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) hγ' cls (e x) =
          systemBottom P ρ γ hγ (A ⊗ C) b x) →
        (Function.Injective fun v => φ ((sliceFactorFibre
            (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
            (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X]))
            θ₁ hγ₁).restrict (e v))) →
        (∀ (i j : ℤ), ∀ x ∈ (ρ.cohomologyGrading P γ).part A i,
          ∀ y ∈ (ρ.cohomologyGrading P γ).part C j,
          ∀ v, φ ((sliceFactorFibre
            (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
            (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X]))
            θ₁ hγ₁).restrict (e v)) = x ⊗ₜ y →
          v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ C) (i + j)) ∧
        ∀ (i j : Λ →+ ℤ), ∀ x ∈ ρ.closureWeightPart P γ A i,
          ∀ y ∈ ρ.closureWeightPart P γ C j,
          ∀ v, φ ((sliceFactorFibre
            (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ ρ.latticeAmbient b k)
            (parameterFunction (ρ.latticeAmbient b k) (X - Polynomial.C c : k[X]))
            θ₁ hγ₁).restrict (e v)) = x ⊗ₜ y →
          v ∈ (ρ.cohomologyGrading P γ).part (A ⊗ C) ((i + j) P.twoRho) →
          v ∈ ρ.closureWeightPart P γ (A ⊗ C) (i + j) := by
  intro φ cls hφ hcls e he hinj
  obtain ⟨w, hw⟩ := hφ
  obtain ⟨θ₀, hcls⟩ := hcls
  exact windowReading_clauses ρ γ hγ (bottomTheta ρ) hG hb A C (A ⊗ C) σ₀ hs hq ψ hσ₀ hc hL θR
    hmono θ₁ hγ₁ hcut₁ v G hGb hdeg κ hκ
    (windowKappa ρ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) b).hom eZ γ' hγ'eq hγ' cls θ₀
    hcls e he w _ hinj (fun u => hw _) (fun n hn => (hA.2 n hn).1) (fun n hn => (hC.2 n hn).1)
    (fun n hn => (hAC.2 n hn).1) hA.1 hC.1 hAC.1
    (isHolonomicDModule_graphLift ρ (hAC.2 b le_rfl).1.1) hparA hparC

end SatakeTheory

end
