import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapModuleCut
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SwapModuleInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowMovedClasses

/-!
# The module of the family of pairs on windows times the line, with its classes

For objects `A`, `B` of the Satake category of levels `N` and `a` there is a holonomic module `L` on
the windows of level `b = N + a` times the line without submodule or quotient at the origin, with
constant direct image to the line, bijective cut at the origin on the classes of the functions, the
fibre of the product at the origin, the exterior product of the modules off it, and a family of
classes by codimension of the multiplication with values in `L_S A ⊠ B` moving the classes of the
functions injectively.

## Main results

* `LanglandsSatake.exists_movedClasses_satake`
* `LanglandsSatake.exists_satake_product_module`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory CategoryTheory.Abelian

open scoped Polynomial

open Polynomial (X monic_X_pow natDegree_X_pow)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line smooth_coordinates
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient standardDModuleDerived smooth_smoothVariety smooth_prodObj
  quasiCompact_prodObj SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback smooth_prod
  smooth_prodVariety quasiCompact_prodVariety smooth_familySources smooth_ambientPairParameter
  smooth_tripleObj quasiCompact_tripleObj smooth_ambientPair smooth_baseOver smooth_graphAmbient

section Congr

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))

/-- The lowest part on `B × S` read on an equal space. -/
theorem lowest_of_heq {B B' C S : SmoothVariety k} (h : B = B') {q : B ⟶ C} {q' : B' ⟶ C}
    (hq : HEq q q') {L G : Hol.{u + 1} (prodVariety B S)} {L' G' : Hol.{u + 1} (prodVariety B' S)}
    (hL : HEq L L') (hG : HEq G G')
    {X : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (prodVariety C S).obj))}
    (hconst : constantObjects I.operations S
      ((holonomicPreservation.holPush (prodVarietySnd B S)).obj L))
    (hfib : ∀ p : point ⟶ S,
      ((holonomicPreservation.holPull (pointSlice B p)).obj L).obj.IsLE 1 ∧
        ((holonomicPreservation.holPull (pointSlice B p)).obj L).obj.IsGE 1 ∧
          ((holonomicPreservation.holPull (pointSlice B p)).obj G).obj.IsGE 2)
    (e : ((holonomicPreservation.holPush (prodVarietyMap q S)).obj L).obj ≅ X) :
    constantObjects I.operations S
        ((holonomicPreservation.holPush (prodVarietySnd B' S)).obj L') ∧
      (∀ p : point ⟶ S, ((holonomicPreservation.holPull (pointSlice B' p)).obj L').obj.IsLE 1 ∧
        ((holonomicPreservation.holPull (pointSlice B' p)).obj L').obj.IsGE 1 ∧
          ((holonomicPreservation.holPull (pointSlice B' p)).obj G').obj.IsGE 2) ∧
      Nonempty (((holonomicPreservation.holPush (prodVarietyMap q' S)).obj L').obj ≅ X) := by
  subst h
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hG
  exact ⟨hconst, hfib, ⟨e⟩⟩

end Congr

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (B : BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) (N a : ℕ) [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))

omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The module of pairs on the source of the multiplication is the lift in the family times the
window of level zero, the exterior product being formed on varieties. -/
theorem nonempty_pullback_pairFamilyModule_variety_iso {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] {c : ℕ} (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N)
    (hf : f.Monic) (hfa : f.natDegree = a) (hc : N + a = c)
    (E : TopologicalSpace.Closeds (graphAmbient ρ a c ⨯ baseOver k R).left)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
    (A' : ρ.SatakeCategory B) (hB : ρ.IsSatakeModule B a (StableSystem.obj A'.obj a)) :
    haveI := smooth_graphAmbient ρ 0 a
    haveI : Smooth ((graphAmbient ρ a c ⨯ baseOver k R) ⨯ ρ.latticeAmbient a k).hom :=
      smooth_prod_hom (smooth_graphAmbient_baseOver ρ a c) inferInstance
    Nonempty ((modulePullback (pairSource ρ a c)).obj
        (((pairFamilyModule ρ h f hh hhN hf hfa hc E
          (externalProduct (prodVariety (graphVariety ρ a c) (parameterVariety k R)).obj
            (ambientVariety ρ a).obj)).obj A).obj (StableSystem.obj A'.obj a)) ≅
      ((externalProduct (graphAmbient ρ a c ⨯ baseOver k R) (graphAmbient ρ 0 a)).obj
        ((familyLift ρ h f hh hhN hf hfa hc E).obj A)).obj (windowObj ρ B A' 0 a)) := by
  have := smooth_graphAmbient ρ 0 a
  have : Smooth ((graphAmbient ρ a c ⨯ baseOver k R) ⨯ ρ.latticeAmbient a k).hom :=
    smooth_prod_hom (smooth_graphAmbient_baseOver ρ a c) inferInstance
  obtain ⟨e⟩ := nonempty_pullback_pairFamilyModule_windowObj_iso ρ a c h f hh hhN hf hfa hc E B A A'
    hB
  have hext : externalProduct (prodVariety (graphVariety ρ a c) (parameterVariety k R)).obj
      (ambientVariety ρ a).obj =
        externalProduct (graphAmbient ρ a c ⨯ baseOver k R) (ρ.latticeAmbient a k) := rfl
  have t := congrArg (fun T : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a c ⨯ baseOver k R)) ⥤ SheafOfModules.{u}
        (differentialOperatorSheaf (ρ.latticeAmbient a k)) ⥤ SheafOfModules.{u}
          (differentialOperatorSheaf ((graphAmbient ρ a c ⨯ baseOver k R) ⨯
            ρ.latticeAmbient a k)) =>
    (modulePullback (pairSource ρ a c)).obj
      (((pairFamilyModule ρ h f hh hhN hf hfa hc E T).obj A).obj (StableSystem.obj A'.obj a)))
    hext
  exact ⟨eqToIso t ≪≫ e⟩

section Lowest

variable {A A' : ρ.SatakeCategory B} (hA : HasSatakeLevel ρ B A N) (hA' : HasSatakeLevel ρ B A' a)

include hA hA' in
omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The lift in the family times the window of level zero is holonomic, and is the module of pairs
read on the source of the multiplication. -/
theorem exists_pairSource_window_iso :
    IsHolonomicDModule (((externalProduct _ (graphAmbient ρ 0 a)).obj
          ((familyLift ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a) (monic_X_pow N)
            (natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) rfl
            (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))).obj
              (windowObj ρ B A' 0 a)) ∧
    Nonempty ((modulePullback (pairSource ρ a (N + a))).obj
      (((pairFamilyModule ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a)
        (monic_X_pow N) (natDegree_X_pow N) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _) rfl (familyTorsor ρ a (N + a) N (X : k[X]))
        (externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
          (ambientVariety ρ a).obj)).obj (StableSystem.obj A.obj N)).obj
            (StableSystem.obj A'.obj a)) ≅ (((externalProduct _ (graphAmbient ρ 0 a)).obj
          ((familyLift ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a) (monic_X_pow N)
            (natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) rfl
            (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))).obj
              (windowObj ρ B A' 0 a))) := by
  have hB₁ := (hA'.2 a le_rfl).1
  obtain ⟨e⟩ := nonempty_pullback_pairFamilyModule_variety_iso B ρ N a
    ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a) (monic_X_pow N) (natDegree_X_pow N)
    (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) rfl
    (familyTorsor ρ a (N + a) N (X : k[X])) (StableSystem.obj A.obj N) A' hB₁
  have := isIso_pairSource (R := k[X]) ρ a (N + a)
  have : Smooth (pairSource (R := k[X]) ρ a (N + a)).left := smooth_left_of_isIso _
  refine ⟨IsHolonomicDModule.prop_of_iso (e) (isHolonomicDModule_transferPullback
    (pairSource ρ a (N + a))
    (isHolonomicDModule_pairFamilyModule_torsor ρ a (hA.2 N le_rfl).1.1 hB₁.1)), ⟨e⟩⟩

variable {X₁ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (eX : X₁.obj ≅ (singleFunctor _ (1 : ℤ)).obj
    (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
      (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)))
  {K L₂ G₂ : Hol.{u + 1} (prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X]))}
  (eK : K ≅ ((holonomicPreservation.holPush (linePairMap ρ N a)).obj
    (pairSections ρ N a (P := holonomicPreservation) X₁))⟦-(2 * jetsDimension k H (2 * a) : ℤ)⟧)
  (u : L₂ ⟶ K) (v : K ⟶ G₂) (t : G₂ ⟶ L₂⟦(1 : ℤ)⟧) (hd : Triangle.mk u v t ∈ distTriang _)
  (hconst : constantObjects I.operations (parameterVariety k k[X])
    ((holonomicPreservation.holPush (prodVarietySnd _ _)).obj L₂))
  (hbounds : ∀ p : point ⟶ parameterVariety k k[X],
    ((holonomicPreservation.holPull (pointSlice _ p)).obj L₂).obj.IsLE 1 ∧
      ((holonomicPreservation.holPull (pointSlice _ p)).obj L₂).obj.IsGE 1 ∧
        ((holonomicPreservation.holPull (pointSlice _ p)).obj G₂).obj.IsGE 2)
  {L : SheafOfModules.{u} (differentialOperatorSheaf
    (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj)}
  (eN : ((holonomicPreservation.holPush (prodVarietyMap (pairSnd ρ (N + a) (N + a))
    (parameterVariety k k[X]))).obj L₂).obj ≅ (singleFunctor _ 0).obj L)

set_option maxHeartbeats 1600000 in
-- the sections over the torsor are large terms to compare with those of the family
include hG I hA hA' eX eK hd hconst hbounds eN in
/-- The classes along the multiplication of the lowest part of the pairs move those of the
functions injectively. -/
theorem exists_movedClasses_satake :
    haveI : Smooth (ObjectProperty.homMk (familyMult ρ a (N + a) (X : k[X])) :
        multiplicationSource ρ k[X] a (N + a) ⟶ prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).hom.left :=
      smooth_familyMult ρ a (N + a) (X : k[X])
    ∃ Ψ ∈ codimensionClasses (ObjectProperty.homMk (familyMult ρ a (N + a) (X : k[X])) :
        multiplicationSource ρ k[X] a (N + a) ⟶ prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).hom (jetsDimension k H (2 * a)) L
        (((externalProduct _ (graphAmbient ρ 0 a)).obj
          ((familyLift ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a) (monic_X_pow N)
            (natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) rfl
            (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))).obj
              (windowObj ρ B A' 0 a)),
      ∀ O : SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj),
        (O ≅ structureModule _) → Function.Injective fun x : ∀ m, Ext O L m =>
          gradedComp (LanglandsSatake.gradedMap (modulePullback (ObjectProperty.homMk
            (familyMult ρ a (N + a) (X : k[X])) : multiplicationSource ρ k[X] a (N + a) ⟶
              prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).hom) x) Ψ := by
  obtain ⟨hK', ⟨eK'⟩⟩ := exists_pairSource_window_iso B ρ N a hA hA'
  have hM := externalProduct_heq (X := ρ.latticeAmbient N k) (X' := (ambientVariety ρ N).obj)
    (V := ρ.latticeAmbient a k) (V' := (ambientVariety ρ a).obj) rfl rfl
    (M := StableSystem.obj A.obj N) (M' := StableSystem.obj A.obj N) HEq.rfl
    (N := StableSystem.obj A'.obj a) (N' := StableSystem.obj A'.obj a) HEq.rfl
  have hs := supportedSections_heq
    (Z := familyGraphs (R := k[X]) ρ a (N + a)) (Z' := familyGraphs (R := k[X]) ρ a (N + a)) rfl
    (E := (familyTorsor ρ a (N + a) N (X : k[X])).preimage (toSchemeHom (parameterFst
      (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]))).continuous)
    (E' := torsorPairs ρ N a) HEq.rfl
    (T := familyTransfer holonomicPreservation
        (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
          (natDegree_rootPolynomial _ _))
        (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
          (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) X₁)
    (T' := familyTransfer holonomicPreservation
        (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
          (natDegree_rootPolynomial _ _))
        (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
          (rfl : N + a = N + a) (X ^ N) (monic_X_pow N) (natDegree_X_pow N)) X₁) HEq.rfl
  obtain ⟨eK₁⟩ := nonempty_iso_push_of_heq (P := holonomicPreservation)
    (O := familyGraphs (R := k[X]) ρ a (N + a)) (O' := familyGraphs (R := k[X]) ρ a (N + a))
    (T := familySources (R := k[X]) ρ (N + a) (N + a))
    (T' := prodVariety (ambientPair ρ (N + a) (N + a)) (parameterVariety k k[X])) rfl rfl
    (π := familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _)) (π' := linePairMap ρ N a) HEq.rfl hs
    (K := K) (K' := K) HEq.rfl eK
  obtain ⟨hc, hf, ⟨eN₁⟩⟩ := lowest_of_heq I (B := ambientPair ρ (N + a) (N + a))
    (B' := prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))) rfl
    (q := pairSnd ρ (N + a) (N + a))
    (q' := prodVarietySnd (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))) HEq.rfl
    (L := L₂) (L' := L₂) HEq.rfl (G := G₂) (G' := G₂) HEq.rfl hconst hbounds eN
  exact exists_movedClasses_familyMult ρ a hG
    (fun j => (FDComod.exists_weightFrame B.torus (ρ.isComatrix j)).some) I (hA.2 N le_rfl).1.1
    (isZeroOn_loopFreeOpen ρ (hA.2 N le_rfl).1) (hA'.2 a le_rfl).1.1 (hA'.2 a le_rfl).1.2.2
    (eX ≪≫ eqToIso (congrArg (fun M => (singleFunctor _ (1 : ℤ)).obj M) (eq_of_heq hM))) eK₁ u v t
    hd hf hc eN₁ hK' eK'

end Lowest

variable {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R'] [IsScalarTower k k[X] R']
  [IsLocalization.Away (X : k[X]) R'] [Algebra.Smooth k R'] [Nontrivial R']
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X))
  {r q : R'[X]} (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  {A A' : ρ.SatakeCategory B} (hA : HasSatakeLevel ρ B A N) (hA' : HasSatakeLevel ρ B A' a)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The second pairs over the line keep the parameter. -/
theorem pairSndLine_snd :
    prodVarietyMap (pairSnd ρ (N + a) (N + a)) (parameterVariety k k[X]) ≫
      prodVarietySnd (ambientVariety ρ (N + a)) _ = prodVarietySnd _ _ :=
  ObjectProperty.hom_ext _ ((prod.map_snd _ _).trans (Category.comp_id _))

set_option maxHeartbeats 1600000 in
-- the conclusion is a large conjunction to elaborate
include hG I hs hq hA hA' in
/-- **The module of the family of pairs of two objects of the Satake category**, with its cut at
the origin, its fibres and its classes along the multiplication. -/
theorem exists_satake_product_module {b : ℕ} (hb : N + a = b) :
    ∃ (E : Hol.{u + 1} (prodVariety (graphVariety ρ a b) (ambientVariety ρ a)))
      (_ : E.obj ≅ (singleFunctor _ 0).obj (((externalProduct (graphAmbient ρ a b)
        (ρ.latticeAmbient a k)).obj (windowObj ρ B A a b)).obj
          (StableSystem.obj A'.obj a)))
      (L : SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (ambientVariety ρ b) (parameterVariety k k[X])).obj))
      (N₀ : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
      (hL : IsHolonomicDModule L),
      IsHolonomicDModule N₀ ∧
      Nonempty (((holonomicPreservation.holPush (pairSnd ρ b b)).obj
          (pushHomology (P := holonomicPreservation) (ObjectProperty.homMk (graphPair ρ a b)) E
            (-(jetsDimension k H (2 * a) : ℤ)))).obj ≅ (singleFunctor _ 0).obj N₀) ∧
      Nonempty ((shriekPullback (originSlice (ambientVariety ρ b)).hom).obj
        ((singleFunctor _ 0).obj L) ≅ (singleFunctor _ (1 : ℤ)).obj N₀) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (f : Q ⟶ L), Mono f →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ b)
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q) ∧
      (∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf _)) (p : L ⟶ Q), Epi p →
        isQuasicoherentDModule (prodVariety (ambientVariety ρ b)
          (parameterVariety k k[X])).obj Q →
        IsZero (Q.over (puncture (ambientVariety ρ b) (X : k[X]))) → IsZero Q) ∧
      (∀ m, Function.Bijective fun x : Ext.{u}
          (structureModule ((ambientVariety ρ b).obj ⨯ baseOver k k[X])) L m =>
        x.comp (cut (parameterFunction (ambientVariety ρ b).obj (X : k[X])) L) rfl) ∧
      constantObjects I.operations (parameterVariety k k[X])
        ((I.operations.push (prodVarietySnd (ambientVariety ρ b)
          (parameterVariety k k[X]))).obj
            ⟨(singleFunctor _ 0).obj L, holonomicComplexes_single _ hL⟩) ∧
      (haveI : Smooth (ObjectProperty.homMk (familyMult ρ a b (X : k[X])) :
          multiplicationSource ρ k[X] a b ⟶ prodVariety (ambientVariety ρ b)
            (parameterVariety k k[X])).hom.left :=
        smooth_familyMult ρ a b (X : k[X])
      ∃ Ψ ∈ codimensionClasses (ObjectProperty.homMk (familyMult ρ a b (X : k[X])) :
          multiplicationSource ρ k[X] a b ⟶ prodVariety (ambientVariety ρ b)
            (parameterVariety k k[X])).hom (jetsDimension k H (2 * a)) L
          (((externalProduct _ (graphAmbient ρ 0 a)).obj
            ((familyLift ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a) (monic_X_pow N)
            (natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) hb
            (familyTorsor ρ a b N (X : k[X]))).obj (StableSystem.obj A.obj N))).obj
              (windowObj ρ B A' 0 a)),
        ∀ O : SheafOfModules.{u} (differentialOperatorSheaf
          (prodVariety (ambientVariety ρ b) (parameterVariety k k[X])).obj),
          (O ≅ structureModule _) → Function.Injective fun x : ∀ m, Ext O L m =>
            gradedComp (LanglandsSatake.gradedMap (modulePullback (ObjectProperty.homMk
              (familyMult ρ a b (X : k[X])) : multiplicationSource ρ k[X] a b ⟶
                prodVariety (ambientVariety ρ b) (parameterVariety k k[X])).hom) x) Ψ) ∧
      haveI : IsOpenImmersion (familyChange (IsScalarTower.toAlgHom k k[X] R')
          (ambientVariety ρ b)).hom.left :=
        isOpenImmersion_parameterChange_away (R' := R') (X : k[X]) _
      Nonempty ((restrictDModules
          (familyChange (IsScalarTower.toAlgHom k k[X] R') (ambientVariety ρ b)).hom).obj L ≅
        (pushforwardDModule (familySumAmbient ρ
            (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
            fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1)).obj
          ((modulePullback (prod.fst : (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ⨯
            baseOver k R' ⟶ _)).obj
            (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
              (StableSystem.obj A.obj N)).obj (StableSystem.obj A'.obj a)))) := by
  subst hb
  obtain ⟨E, eE, L, N₀, hL, hN₀, ⟨X₁, eX, K, L₂, G₂, eK, u, v, t, hd, _, _, hconst, hbounds,
    ⟨eN⟩⟩, hsub, hquot, ⟨e₀⟩, hE₀, hres⟩ := exists_satake_swap_module hG B ρ I N a hs hq hA hA'
  rw [show graphPairMap ρ N a = ObjectProperty.homMk (graphPair ρ a (N + a)) from rfl] at hE₀
  refine ⟨E, ?_, L, N₀, hL, hN₀, hE₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eE ≪≫ eqToIso (congrArg (fun M => (singleFunctor _ (0 : ℤ)).obj M) (eq_of_heq
      (externalProduct_heq (X := (graphVariety ρ a (N + a)).obj) (X' := graphAmbient ρ a (N + a))
        (V := (ambientVariety ρ a).obj) (V' := ρ.latticeAmbient a k) rfl rfl
        (M := (graphLift ρ a (N + a)).obj (StableSystem.obj A.obj (N + a)))
        (M' := windowObj ρ B A a (N + a)) HEq.rfl
        (N := StableSystem.obj A'.obj a) (N' := StableSystem.obj A'.obj a) HEq.rfl)))
  · exact ⟨e₀⟩
  · exact hsub
  · exact hquot
  · exact bijective_comp_cut_of_push_iso I (ambientVariety ρ (N + a)) _ (pairSndLine_snd ρ N a) hL
      eN hconst (i := originSlice (ambientVariety ρ (N + a))) rfl e₀ HEq.rfl
  · exact constant_push_of_push_iso I _ _ (holonomicComplexes_single _ hL) eN
      (pairSndLine_snd ρ N a) hconst
  · exact exists_movedClasses_satake hG B ρ N a I hA hA' eX eK u v t hd hconst hbounds eN
  · exact hres

end SatakePackage.LanglandsSatake

end
