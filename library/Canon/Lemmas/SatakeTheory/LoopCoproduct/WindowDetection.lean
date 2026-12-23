/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyTransfer
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ImageDetection

/-!
# Products of classes detect classes on the products of loops and lattices

A class on the products of loops and lattices goes to a class where the roots are apart. There the
products of classes of objects of the Satake category detect its restriction to a smaller level.

## Main results

* `SatakeTheory.LoopCoproduct.comp_eq_zero_of_annihilates_root`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison DerivedCategory LanglandsSatake
  Abelian
open ClassicalLanglands hiding gradedMap
open scoped Polynomial
open Polynomial (X C)

noncomputable section

namespace SatakeTheory.LoopCoproduct

attribute [local instance] SheafOfModules.hasExt smooth_prod SheafOfModules.isGrothendieckAbelian
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  HasDerivedCategory.standard MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient JetGroup.smooth_affineJetScheme
  smooth_fst_left

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} {L L' N a : ℕ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext.{u} (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) {T : List (ρ.SatakeCategory P)}
  (hT : DetectsLevel T L L' N a) (hlev : ∀ A ∈ T, HasSatakeLevel ρ P A L') (hL : L ≤ L')
  (hN : L' ≤ N) (ha : L' ≤ a)
  [Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom]
  -- the family of pairs
  {p₀ p₁ : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
    graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a}
  {f₀ f₁ : Γ(((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).left, ⊤)}
  [(modulePullback p₀ ⋙ cutTarget f₀).Additive]
  [PreservesFiniteLimits (modulePullback p₀ ⋙ cutTarget f₀)]
  [PreservesFiniteColimits (modulePullback p₀ ⋙ cutTarget f₀)]
  [(modulePullback p₁ ⋙ cutTarget f₁).Additive]
  [PreservesFiniteLimits (modulePullback p₁ ⋙ cutTarget f₁)]
  [PreservesFiniteColimits (modulePullback p₁ ⋙ cutTarget f₁)]
  [PreservesFiniteLimits (modulePullback p₀)] [PreservesFiniteColimits (modulePullback p₀)]
  [PreservesFiniteLimits (modulePullback p₁)] [PreservesFiniteColimits (modulePullback p₁)]
  (r₀ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
    (modulePullback p₀).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)))
  [IsIso r₀]
  (r₁ : structureModule ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a) ⟶
    (modulePullback p₁).obj (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)))
  [IsIso r₁]
  {R : Type u} [CommRing R] [Algebra k R] {s : R} {r q : R[X]} (hs : IsUnit s)
  (hq : IsRootMultiplier N a s r q) (ψ : R →ₐ[k] k)
  (hp₀ : p₀ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (0 : k)))
  (hp₁ : p₁ = pairRetraction ρ a (N + a) (X : k[X]) (Polynomial.aeval (ψ s)))
  (hf₀ : f₀ = pairParameter ρ a (N + a) (X : k[X]))
  (hf₁ : f₁ = pairParameter ρ a (N + a) (X - C (ψ s) : k[X]))
  -- the Gysin classes where the roots are apart
  {g : (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a ⟶
    graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a}
  (hg : prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a)) = g)
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [IsClosedImmersion g.left]
  {Γ : ∀ c, Ext.{u} (structureModule (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a))
    ((pushforwardDModule g).obj (structureModule
      ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a))) c}
  (hΓ : ∀ M, Function.Bijective fun x : ∀ l, Ext (structureModule
    ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a)) M l =>
      gradedComp Γ (gradedMap (pushforwardDModule g) x)) {S : Finset ℕ} (hS : ∀ c ∉ S, Γ c = 0)
  -- the class on the products of loops and lattices
  {K₀ K₀' : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)}
  {t₀ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₀} {q₀ : K₀ ⟶ K₀'}
  (ht₀ : IsConstantComplex (windowPart ρ L' N a) t₀)
  (ht₀' : IsConstantComplex (windowPart ρ L N a) (t₀ ≫ q₀)) {e : ℕ}
  (z : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₀ (e : ℤ))

set_option linter.unusedSectionVars false in -- the linter takes minutes
include hG hγ hT hlev hL hN ha hp₀ hp₁ hf₀ hf₁ hg hΓ hS ht₀ ht₀' in
/-- **Detection on the products of loops and lattices**: the class restricts to zero on those of a
smaller level when its classes where the roots are apart annihilate the products of classes. -/
theorem comp_eq_zero_of_annihilates_root
    (hz : ∀ {K : Complexes ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)}
      {K₁ : Complexes (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a)}
      {Z₁ : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left}
      {t : (singleFunctor _ 0).obj (structureModule _) ⟶ K}
      {t₁ : (singleFunctor _ 0).obj (structureModule _) ⟶ K₁}
      {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K (e : ℤ)}
      {y₁ : ShiftedHom ((singleFunctor _ 0).obj (structureModule _)) K₁ (e : ℤ)},
      IsConstantComplex (familyPart ρ L' N a) t → g.left '' splitPart ρ L' N a = Z₁ →
      IsConstantComplex Z₁ t₁ →
      IsFibreClass (modulePullback p₀ ⋙ cutTarget f₀).mapDerivedCategory
        (derivedClass (modulePullback p₀ ⋙ cutTarget f₀) ((Ext.mk₀ r₀).comp (cut f₀
          ((modulePullback p₀).obj (structureModule _))) (zero_add 1))) t t₀ y z →
      IsFibreClass (modulePullback p₁ ⋙ cutTarget f₁).mapDerivedCategory
        (derivedClass (modulePullback p₁ ⋙ cutTarget f₁) ((Ext.mk₀ r₁).comp (cut f₁
          ((modulePullback p₁).obj (structureModule _))) (zero_add 1))) t t₁ y y₁ →
      ∀ A ∈ T, ∀ B ∈ T, ∀ (x : (ρ.cohomology P γ).obj A)
        (v : ∀ n, Ext.{u} (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a) n),
        Annihilates t₁ y₁ (gradedComp Γ (gradedMap (pushforwardDModule g)
          (gradedPre structureProductIso.hom (productClasses k
            (externalProduct (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a))
              (graphAmbient ρ 0 a))
            (structureModule (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)))
            ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))
            (structureModule (graphAmbient ρ 0 a)) (windowObj ρ P B 0 a)
              (gradedPre (transferPullbackEvalIso (jetFst ρ N a)).inv
                (gradedMap (modulePullback (jetFst ρ N a)) (cohomologyClasses ρ γ hγ A N x)))
                  v))))) :
    z ≫ q₀⟦(e : ℤ)⟧' = 0 := by
  subst hg
  have hX := (windowPairs ρ a (N + a)).property
  have : QuasiCompact (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom := hX.2.2
  have : IsSeparated (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).hom := hX.2.1
  have hF := (familyPairs ρ a (N + a)).property
  have : QuasiCompact ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    hF.2.2
  have : IsSeparated ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    hF.2.1
  have hi (M : ℕ) : ∃ Z₁ : Closeds (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a).left,
      (prod.map (rootSlice ρ hs hq ψ) (𝟙 (graphAmbient ρ 0 a))).left '' splitPart ρ M N a = Z₁ :=
    ⟨⟨_, (prod.map (rootSlice ρ hs hq ψ) (𝟙 _)).left.isClosedEmbedding.isClosedMap _
      (splitPart ρ M N a).isClosed⟩, rfl⟩
  refine (hi L').elim fun Z₁ hZ₁ => (hi L).elim fun Z₁' hZ₁' => ?_
  have hZ : Z₁' ≤ Z₁ := by
    rw [← SetLike.coe_subset_coe, ← hZ₁, ← hZ₁']
    exact Set.image_mono fun _ h => ⟨levelLocus_mono ρ hL N h.1, levelLocus_mono ρ hL a h.2⟩
  refine (exists_isConstantComplex ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯
    graphAmbient ρ 0 a) (familyPart ρ L' N a)).elim fun K h => h.elim fun t ht => ?_
  refine (exists_isConstantComplex (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) Z₁).elim
    fun K₁ h => h.elim fun t₁ ht₁ => ?_
  refine (exists_isConstantComplex (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) Z₁').elim
    fun K₁' h => h.elim fun t₁' ht₁' => ?_
  refine (ht₁.2 K₁' (holonomicOn_mono hZ _ ht₁'.1) t₁').exists.elim fun q₁ hq₁ => ?_
  refine (exists_isFibreClass_root ρ a hG P r₀ r₁ hs hq ψ hp₀ hp₁ hf₀ hf₁ ht hN hZ₁ ht₀ ht₁ z).elim
    fun y h => h.elim fun y₁ hy => ?_
  exact comp_eq_zero_of_root ρ a hG P r₀ r₁ rfl hs hq ψ hp₀ hp₁ hf₀ hf₁ ht hL hN hZ₁' ht₀' ht₁' hq₁
    hy.1 hy.2 (hT.eq_zero_of_cohomologyClasses hG hγ hlev hL hN ha hΓ hS hZ₁.symm hZ₁'.symm ht₁ ht₁'
      hq₁ (hz ht hZ₁ ht₁ hy.1 hy.2))

end SatakeTheory.LoopCoproduct

end
