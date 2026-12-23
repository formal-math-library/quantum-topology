/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaCupInjective
import Canon.Lemmas.SatakeTheory.PinningPart2.ThetaReaches

/-!
# Quasi-minuscule strata under a pinned equivalence

A pinned equivalence whose endomorphism is the cup product with a class of degree two makes the
products with the class injective below the middle degree, so on every stratum of a
quasi-minuscule Schubert variety the extensions have one parity and the lowest class reaches.

## Main results

* `SatakeTheory.exists_reaches_strata_of_isPinnedEquivalence`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  HopfAlgebra

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H X}
  {Pd : Pinning k Hd (Module.Dual ℤ X)} (hG : IsReductive k H) (hGd : IsReductive k Hd)
  (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))
  {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
    (structureModule (ρ.latticeAmbient n k)) 2}
  (hc : ρ.CommutesWithCup γ c) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
    (ρ.classCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent S β)

include hG hGd hdual hγ hwt hS in
/-- **The strata of a quasi-minuscule Schubert variety under a pinned equivalence.** -/
theorem exists_reaches_strata_of_isPinnedEquivalence {θ : X →+ ℤ} (hθ : P.IsDominant θ)
    (h0 : θ ≠ 0) (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ) {N : ℕ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsIntersectionCohomology P.toBorelTorus N θ A) {n s : ℕ}
    (hsn : (s : ℤ) + θ P.twoRho = n)
    (v : Abelian.Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) A s) (hv : v ≠ 0)
    (hn : ρ.schubertVariety P.toBorelTorus N θ ⊆
      dimensionLocus (ρ.latticeAmbient N k) n) :
    ∃ (_ : Finite {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (_ : PartialOrder {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (S : Strata (ρ.latticeAmbient N k).left.toPresheafedSpace.carrier
        {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)})
      (T : LowerSet {l : X →+ ℤ // ρ.IsBounded N (P.loopPoint l)}),
      S.closedUnion T = ρ.schubertVariety P.toBorelTorus N θ ∧
      (∀ a, a ∈ T ↔ P.grassmannianPoint a.1 ∈
        @closure _ (zariskiTopologyPoints (loopQuotient k H)) (P.arcOrbit θ)) ∧
      (∃ (ι : Type u) (_ : Finite ι) (D : CellDatum k H ι X (X →+ ℤ)) (b : D.P.Base)
        (F : RootDecomposition P.toBorelTorus.torus D.P) (_ : D.P.IsReduced),
        (∀ x l, D.P.toLinearMap x l = l x) ∧ D.torus = P.toBorelTorus.torus ∧
        D.root = F.rootCurve ∧
        ∀ a, S.stratum a ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N
          (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell a.1)) ∧
      (∀ a ν, P.IsDominant ν → P.grassmannianPoint a.1 ∈ P.arcOrbit ν →
        S.stratum a ⊆ ρ.schubertCell P.toBorelTorus N ν) ∧
      ∀ a ∈ T,
        (∀ q, Odd (q + s) → Subsingleton (Abelian.Ext
          ((extendByZero (S.isLocallyClosed a)).obj A)
          (structureModuleOfDim (ρ.latticeAmbient N k) n) q)) ∧
        Reaches (S.isLocallyClosed a) v (structureModuleOfDim (ρ.latticeAmbient N k) n) := by
  have hS' : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
      (fun A (l : Module.Dual ℤ X) =>
        ρ.closureWeightPart P.toBorelTorus γ A l.toAddMonoidHom)
      (ρ.classCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent S β :=
    ⟨hS.isEquivalence, hS.additive, hS.linear, hS.isMonoidal,
      fun V l => (congrArg _ (hwt _ _)).symm.trans (hS.map_weight V l), hS.map_endomorphism⟩
  exact exists_reaches_strata_quasiMinimal hG P.toBorelTorus ρ hθ h0 hcone hmin hA hsn v hv hn
    (classOfDim (ρ.latticeAmbient N k) (c N) n) fun r r' h hr' =>
      injective_classOfDim_comp hG hGd hdual hγ hc hS' hθ hA h (by omega)

end SatakeTheory

end
