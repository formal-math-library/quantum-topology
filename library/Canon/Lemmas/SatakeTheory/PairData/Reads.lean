/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomInstance
import Canon.Lemmas.LanglandsSatake.Fibre.SwapLatticeKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.SwapLineReadings
import Canon.Lemmas.LanglandsSatake.Fibre.SwapLiftTranslated
import Canon.Lemmas.SatakeTheory.PairData.Slices

/-!
# Readings of a pair at a point of the line

The family of the pair `(A, B)` on the lattices of a level times the line has the window of the
product as fibre at the origin and, at a point `t`, the direct image by the sum of lattices with its
Künneth equivalence.  Its classes restrict at the origin to those of the product, up to a map of
modules, and are read at `t` as tensors of classes of `A` and `B`, again up to a map of modules.

## Main definitions

* `SatakeTheory.PairReads`: the maps which arise so from `A ⊗ B` to tensors.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake HopfAlgebra
open scoped Polynomial TensorProduct
open Polynomial (X C)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_line smooth_latticeAmbient_baseOver smooth_prod
  smooth_coordinates smooth_graphAmbient_baseOver quasiCompact_graphAmbient_baseOver
  smooth_smoothVariety smooth_prodObj quasiCompact_prodObj HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  smooth_prodVariety quasiCompact_prodVariety smooth_ambientPair smooth_baseOver
  preservesFiniteLimits_latticeSlice preservesFiniteColimits_latticeSlice additive_latticeSlice
  linear_latticeSlice preservesFiniteLimits_levelSlice preservesFiniteColimits_levelSlice
  additive_levelSlice linear_levelSlice

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ]
  [_root_.Module.Free ℤ Λ] [_root_.Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R']
  (A B : ρ.SatakeCategory P) (N a b : ℕ) (t : k)
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ₀ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
  (γ₀ : Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X]))
    ((sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj Z) 1)

/-- **The readings of the pair `(A, B)` at the point `t`**: the classes of a family of the pair,
given by those of the product, are read at `t` as tensors. -/
inductive PairReads : ((ρ.cohomology P γ).obj (A ⊗ B) →
    (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B) → Prop
  | intro (hb : N + a = b)
    -- the roots and the sum of lattices at the point
    [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k k[X] R')
      (ρ.latticeAmbient b k)).left]
    (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q : R'[X]}
    (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q) (ψ : R' →ₐ[k] k)
    (hψ : ψ (IsScalarTower.toAlgHom k k[X] R' X) = t)
    (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
    (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
        (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst = σ₀)
    [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
    [PreservesFiniteColimits (pushforwardDModule σ₀)]
    -- the module of the family, with nothing over the origin
    {L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ baseOver k k[X]))}
    (hL : IsHolonomicDModule L)
    (hsub : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L), Mono f →
      isQuasicoherentDModule _ Q →
        IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
    (hquot : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
      isQuasicoherentDModule _ Q →
        IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q)
    (θR : (restrictDModules (parameterChange (IsScalarTower.toAlgHom k k[X] R')
        (ρ.latticeAmbient b k))).obj L ≅
      (pushforwardDModule (familySumAmbient ρ
          (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
          fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
        ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
          baseOver k R' ⟶ _)).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))))
    -- its fibre at the origin
    (θ₀ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj L ≅
      (sliceImage (prod.fst ≫ inverseLattice ρ b)
        (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).obj
          (windowObj ρ P (A ⊗ B) 0 b : (windowSpace ρ 0 b).Modules))
    (hg₀ : ∀ m, Function.Bijective (gysinClass (sliceImage (prod.fst ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))) γ₀
        (N := (windowObj ρ P (A ⊗ B) 0 b : (windowSpace ρ 0 b).Modules)) (m := m) rfl))
    -- its fibre at the point
    (hmono : Mono ((localisationUnit
      (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).app L))
    (hcut : ∀ n, Function.Bijective fun x :
        Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n =>
      x.comp (cut (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])) L) rfl)
    (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).obj L ≅
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X]))).obj
        ((pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))))
    (hg₁ : ∀ m, Function.Bijective (gysinClass
      (sliceImage prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))
      (sliceClass prod.fst (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])))
        (N := (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) (m := m) rfl))
    -- its classes, restricted to those of the product
    (f₀ : (windowObj ρ P (A ⊗ B) 0 b : (windowSpace ρ 0 b).Modules) ⟶ windowObj ρ P (A ⊗ B) 0 b)
    (e : (ρ.cohomology P γ).obj (A ⊗ B) ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k ⨯ baseOver k k[X])) L n)
    (he : ∀ x, fibreRestrict k _ hg₀
        (((cut (parameterFunction (ρ.latticeAmbient b k) (X : k[X])) L).comp
          (Ext.mk₀ θ₀.hom) (add_zero 1)).comp (Ext.mk₀ ((sliceImage (prod.fst ≫ inverseLattice ρ b)
            (parameterFunction (ρ.latticeAmbient b k) (X : k[X]))).map f₀)) (add_zero 1)) (e x) =
      bottomClasses ρ (bottomTheta ρ) κ₀ γ hγ (A ⊗ B) x)
    -- the Künneth equivalence at the point
    (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
      ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
    (G : ∀ m, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
      (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m)
    (hG : ∀ M, Function.Bijective fun x : ∀ l,
        Ext (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M l =>
      gradedComp G (gradedMap (pushforwardDModule σ₀) x))
    (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
        (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
        ((pushforwardDModule σ₀).obj
          (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
    (κ : (ρ.cohomology P γ).obj A ⊗[k] (ρ.cohomology P γ).obj B ≃ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) n)
    (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ₀) (gradedPre v.hom
      (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
        (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
        (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj B.obj a)
        (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ B a y)))))
    (f₁ : (pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a)) ⟶
      (pushforwardDModule σ₀).obj
        (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
          (StableSystem.obj A.obj N)).obj (StableSystem.obj B.obj a))) :
    PairReads fun x => κ.symm (gradedPost ((sliceFactorFibre prod.fst
      (parameterFunction (ρ.latticeAmbient b k) (X - C t : k[X])) θ₁ hg₁).restrict (e x)) f₁)

end SatakeTheory

end
