import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairFamilySupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairLowestMono
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairSourcePush

/-!
# The family of classes of the multiplication at modules on windows

For `A` on the windows of level `N`, zero off the closure of the points of loops, and `M` of level
`a` invariant under the jets let `K` be the direct image to pairs, shifted by twice the dimension of
the jets, of the sections with support over the torsor of the transfer of `A ⊠ M` put in degree one.
When the lowest part of `K` has constant direct image to the line, degree one on the slices and a
module as direct image to the windows, `L_S A ⊠ M`, read on the source of the multiplication of the
family, has a family of classes by codimension from the inverse image of this module along which the
classes of the functions of the windows move injectively.

## Main results

* `LanglandsSatake.exists_movedClasses_familyMult`
-/

noncomputable section

universe u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory CategoryTheory.Abelian

open scoped Polynomial

open Polynomial (X)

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
  smooth_tripleObj quasiCompact_tripleObj

attribute [local instance low] IsLocalRing.toNontrivial

section General

variable {k : Type u} [Field k]

/-- The value of a composite that ends in an inverse image along a smooth map is holonomic when it
is before the inverse image. -/
private theorem isHolonomicDModule_of_eq_comp [CharZero k]
    {X₁ X₂ X₃ X₄ X₅ : Over (Spec (CommRingCat.of k))} [Smooth X₄.hom] [Smooth X₅.hom]
    {F : SheafOfModules.{u} (differentialOperatorSheaf X₁) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X₂) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf X₅)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf X₁) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X₃)}
    {ext : SheafOfModules.{u} (differentialOperatorSheaf X₃) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X₂) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf X₄)} (g : X₅ ⟶ X₄) [Smooth g.left]
    (hF : F = L ⋙ ext ⋙ (Functor.whiskeringRight _ _ _).obj (modulePullback g))
    {A : SheafOfModules.{u} (differentialOperatorSheaf X₁)}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X₂)}
    (h : IsHolonomicDModule ((ext.obj (L.obj A)).obj M)) :
    IsHolonomicDModule ((F.obj A).obj M) := by
  subst hF
  exact isHolonomicDModule_transferPullback g h

/-- A module in degree one is the shift of the module in degree zero. -/
private theorem nonempty_shift_iso [IsAlgClosed k] [CharZero k] {V : SmoothVariety k}
    {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)} {X₀ X₁ : Hol.{u + 1} V}
    {s₀ s₁ : SheafOfModules.{u} (differentialOperatorSheaf V.obj) ⥤
      DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf V.obj))}
    (hs₀ : s₀ = singleFunctor _ 0) (hs₁ : s₁ = singleFunctor _ 1) (e₀ : X₀.obj ≅ s₀.obj B)
    (e₁ : X₁.obj ≅ s₁.obj B) : Nonempty (X₀⟦(-1 : ℤ)⟧ ≅ X₁) := by
  subst hs₀ hs₁
  exact ⟨(holonomicComplexes _).ι.preimageIso
    (((holonomicComplexes _).ι.commShiftIso (-1 : ℤ)).app X₀ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso e₀ ≪≫
        ((singleFunctors _).shiftIso (-1 : ℤ) 1 0 (by omega)).app B ≪≫ e₁.symm)⟩

/-- An isomorphism with a shifted value of a functor, in another spelling of the functors. -/
private def isoOfEq {C D : Type*} [Category* C] [Category* D] {Y : D} {F F' : C ⥤ D} {K K' : C}
    {s s' : D ⥤ D} (e : Y ≅ s.obj (F.obj K)) (hs : s = s') (hF : F = F') (hK : K = K') :
    Y ≅ s'.obj (F'.obj K') :=
  e ≪≫ eqToIso (by rw [hs, hF, hK])

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {N : ℕ} (a : ℕ)

omit [IsAlgClosed k] in
/-- The transfer of the family, read through maps that agree with those of the family between
varieties that agree with its products. -/
theorem familyTransfer_heq (P : HolonomicPreservation.{u + 1} k) {G X Y S A B C : SmoothVariety k}
    {q : prodVariety G S ⟶ prodVariety Y S} {e : prodVariety X S ⟶ prodVariety Y S}
    (hA : prodVariety G S = A) (hB : prodVariety Y S = B) (hC : prodVariety X S = C)
    {q' : A ⟶ B} (hq : HEq q q') {e' : C ⟶ B} (he : HEq e e') {p : C ⟶ X}
    (hp : HEq (prodVarietyFst X S) p) (M : Hol.{u + 1} X) :
    HEq (familyTransfer P (q := q) (e := e) M)
      ((P.holPull q').obj ((P.holPush e').obj ((P.holPull p).obj M))) := by
  subst hA hB hC
  cases hq
  cases he
  cases hp
  rfl

omit [IsAlgClosed k] [CharZero k] in
/-- The complement of the torsor over the pairs. -/
theorem preimage_torsorFreeOpen_eq_compl :
    toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
        (parameterVariety k k[X])) ⁻¹ᵁ torsorFreeOpen ρ N a =
      ((familyTorsor ρ a (N + a) N (X : k[X])).preimage (toSchemeHom (parameterFst
        (graphVariety ρ a (N + a)) (ambientVariety ρ a)
        (parameterVariety k k[X]))).continuous).compl :=
  TopologicalSpace.Opens.ext rfl

/-- The sections with support over the torsor vanish off it. -/
theorem vanishesOn_torsorSections
    (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))
    (Y : Hol.{u + 1} (familyGraphs (R := k[X]) ρ a (N + a)))
    (D : (familyGraphs (R := k[X]) ρ a (N + a)).obj.left.Opens)
    (hD : D = ((familyTorsor ρ a (N + a) N (X : k[X])).preimage (toSchemeHom (parameterFst
      (graphVariety ρ a (N + a)) (ambientVariety ρ a)
      (parameterVariety k k[X]))).continuous).compl) :
    I.operations.vanishesOn (familyGraphs (R := k[X]) ρ a (N + a)) D
      (holSupportedSections ((familyTorsor ρ a (N + a) N (X : k[X])).preimage
        (toSchemeHom (parameterFst (graphVariety ρ a (N + a)) (ambientVariety ρ a)
          (parameterVariety k k[X]))).continuous) Y) :=
  vanishesOn_holSupportedSections holonomicPreservation I _ D hD Y

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
  (I : HolonomicInputs (holonomicPreservation.{u + 1} (k := k)))
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ N).obj)}
  (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N))
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ambientVariety ρ a).obj)}
  (hM : IsHolonomicDModule M)
  (hMinv : IsInvariantAlong (ρ.ambientAction a)
    (ρ.ambientProjection a (JetAlgebra k H (2 * a))) M)
  {X₁ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (eX : X₁.obj ≅ (singleFunctor _ (1 : ℤ)).obj (((externalProduct (ambientVariety ρ N).obj
    (ambientVariety ρ a).obj).obj A).obj M))

include hG hA hoff hM hMinv eX in
/-- `A ⊠ M` in degree one vanishes where `A` does and is invariant under the jets of the second
factor. -/
theorem vanishesOn_and_jetInvariant_degreeOne :
    I.operations.vanishesOn (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
        (toSchemeHom (prodVarietyFst (ambientVariety ρ N) (ambientVariety ρ a)) ⁻¹ᵁ
          loopFreeOpen ρ N) X₁ ∧
      Nonempty ((holonomicPreservation.holPull (ObjectProperty.homMk
          (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
            prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
              prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₁ ≅
        (holonomicPreservation.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
          (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
            prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
              prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj X₁) := by
  let B := ((externalProduct (ambientVariety ρ N).obj (ambientVariety ρ a).obj).obj A).obj M
  let X₀ : Hol.{u + 1} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) :=
    ⟨(singleFunctor _ 0).obj B, holonomicComplexes_single _ (isHolonomicDModule_externalProduct
      (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.1 hA hM)⟩
  obtain ⟨e⟩ : Nonempty (X₀⟦(-1 : ℤ)⟧ ≅ X₁) := nonempty_shift_iso rfl rfl (Iso.refl _) eX
  refine ⟨((vanishesOn_shift I.operations (vanishesOn_externalProduct_pair ρ hA hM
    holonomicPreservation (M := X₀) (Iso.refl _) I hoff) (-1))).of_iso
      ((I.operations.pull _).mapIso e.symm), ?_⟩
  obtain ⟨f⟩ := nonempty_holPull_externalProduct_jetAct_iso ρ hG hA hM hMinv holonomicPreservation
    (M := X₀) (Iso.refl _)
  exact ⟨(holonomicPreservation.holPull _).mapIso e.symm ≪≫
    ((holonomicPreservation.holPull _).commShiftIso (-1 : ℤ)).app X₀ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso f ≪≫
        (((holonomicPreservation.holPull _).commShiftIso (-1 : ℤ)).app X₀).symm ≪≫
          (holonomicPreservation.holPull _).mapIso e⟩

variable {K : Hol.{u + 1} (familySources (R := k[X]) ρ (N + a) (N + a))}
  (eK : K ≅ ((holonomicPreservation.holPush (familyRootPairMap ρ (X : k[X]) (N + a)
    (rootPolynomial X a) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _))).obj
      (holSupportedSections
        ((familyTorsor ρ a (N + a) N (X : k[X])).preimage (toSchemeHom (parameterFst
          (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]))).continuous)
        (familyTransfer holonomicPreservation
          (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
            (natDegree_rootPolynomial _ _))
          (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
            (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N) (Polynomial.monic_X_pow N)
            (Polynomial.natDegree_X_pow N)) X₁)))⟦-(2 * jetsDimension k H (2 * a) : ℤ)⟧)

variable {L G : Hol.{u + 1} (familySources (R := k[X]) ρ (N + a) (N + a))} (b : L ⟶ K) (b' : K ⟶ G)
  (d : G ⟶ L⟦(1 : ℤ)⟧) (hd : Triangle.mk b b' d ∈ distTriang _)
  (hfib : ∀ p : point ⟶ parameterVariety k k[X],
    ((holonomicPreservation.holPull (pointSlice _ p)).obj L).obj.IsLE 1 ∧
      ((holonomicPreservation.holPull (pointSlice _ p)).obj L).obj.IsGE 1 ∧
        ((holonomicPreservation.holPull (pointSlice _ p)).obj G).obj.IsGE 2)
  (hconst : constantObjects I.operations (parameterVariety k k[X])
    ((holonomicPreservation.holPush (prodVarietySnd _ _)).obj L))
  [Smooth (multiplicationSource ρ k[X] a (N + a)).obj.hom]
  [Smooth (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj.hom]
  {N₁ : SheafOfModules.{u} (differentialOperatorSheaf
    (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj)}
  (eN : ((holonomicPreservation.holPush (prodVarietyMap (prodVarietySnd (ambientVariety ρ (N + a))
    (ambientVariety ρ (N + a))) _)).obj L).obj ≅ (singleFunctor _ 0).obj N₁)
  {K' : SheafOfModules.{u} (differentialOperatorSheaf (multiplicationSource ρ k[X] a (N + a)).obj)}
  (hK' : IsHolonomicDModule K')
  (eK' : (modulePullback (pairSource ρ a (N + a))).obj
    (((pairFamilyModule ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _) rfl (familyTorsor ρ a (N + a) N (X : k[X]))
      (externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
        (ambientVariety ρ a).obj)).obj A).obj M) ≅ K')

include hA hM in
omit [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [Smooth (multiplicationSource ρ k[X] a (N + a)).obj.hom]
  [Smooth (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj.hom] in
/-- **The module of the family of pairs over the torsor is holonomic.** -/
theorem isHolonomicDModule_pairFamilyModule_torsor :
    haveI := (familyGraphs (R := k[X]) ρ a (N + a)).property.1
    IsHolonomicDModule (((pairFamilyModule ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _) rfl (familyTorsor ρ a (N + a) N (X : k[X]))
      (externalProduct (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj
        (ambientVariety ρ a).obj)).obj A).obj M) := by
  have : Smooth (((graphVariety ρ a (N + a)).obj ⨯ baseOver k k[X]) ⨯
      (ambientVariety ρ a).obj).hom :=
    (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
      (ambientVariety ρ a)).property.1
  have : Smooth (((graphVariety ρ a (N + a)).obj ⨯ (ambientVariety ρ a).obj) ⨯
      baseOver k k[X]).hom :=
    (familyGraphs (R := k[X]) ρ a (N + a)).property.1
  have : Smooth (familySwap (R := k[X]) (X := (graphVariety ρ a (N + a)).obj)
      (Z := (ambientVariety ρ a).obj)).left := by
    have := isIso_toSchemeHom_iso
      (familySwapIso (R := k[X]) (graphVariety ρ a (N + a)) (ambientVariety ρ a))
    exact inferInstanceAs (Smooth (toSchemeHom
      (familySwapIso (R := k[X]) (graphVariety ρ a (N + a)) (ambientVariety ρ a)).hom))
  exact isHolonomicDModule_of_eq_comp
    (familySwap (R := k[X]) (X := (graphVariety ρ a (N + a)).obj) (Z := (ambientVariety ρ a).obj))
    rfl (isHolonomicDModule_externalProduct
      (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
        (ambientVariety ρ a)).property.1
      (isHolonomicDModule_familyLift ρ ((X : (k[X])[X]) ^ N) (rootPolynomial (X : k[X]) a)
        (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _) rfl (familyTorsor ρ a (N + a) N (X : k[X])) hA) hM)

include hG F I hA hoff hM eX hK' eK' in
omit [Smooth (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj.hom] in
/-- **The sections over the torsor are the direct image from the source of the multiplication.** -/
theorem nonempty_iso_push_torsorSections :
    Nonempty (holSupportedSections (Z := familyGraphs (R := k[X]) ρ a (N + a))
        ((familyTorsor ρ a (N + a) N (X : k[X])).preimage (toSchemeHom (parameterFst
          (graphVariety ρ a (N + a)) (ambientVariety ρ a) (parameterVariety k k[X]))).continuous)
        ((holonomicPreservation.holPull (familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a)
          (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _))).obj
            ((holonomicPreservation.holPush (familyEMap ρ (monic_rootPolynomial (X : k[X]) a)
              (natDegree_rootPolynomial _ _) (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
              (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))).obj
                ((holonomicPreservation.holPull (prodVarietyFst _ _)).obj X₁))) ≅
      ((holonomicPreservation.holPush (pairSourceMap ρ k[X] a (N + a))).obj
        ⟨(singleFunctor _ 0).obj K', holonomicComplexes_single _ hK'⟩)⟦(jetsDimension k H (2 * a) :
          ℤ)⟧) := by
  have : Smooth (familyGraphs (R := k[X]) ρ a (N + a)).obj.hom :=
    (familyGraphs (R := k[X]) ρ a (N + a)).property.1
  let e₂ : X₁.obj ≅ ((singleFunctor _ 0).obj (((externalProduct (ambientVariety ρ N).obj
      (ambientVariety ρ a).obj).obj A).obj M))⟦-((1 : ℕ) : ℤ)⟧ :=
    eX ≪≫ (((singleFunctors _).shiftIso (-1 : ℤ) 1 0 (by omega)).app _).symm
  obtain ⟨eA⟩ := nonempty_familyPairTorsor_sections_iso hG ρ F a (monic_rootPolynomial _ _)
    (natDegree_rootPolynomial _ _) I hA hoff hM e₂
  obtain ⟨e⟩ := nonempty_iso_push_pairSourceMap (P := holonomicPreservation) ρ I eK'
    (isHolonomicDModule_pairFamilyModule_torsor ρ a hA hM) hK' (jetsDimension k H (2 * a) : ℤ)
    (isoOfEq eA rfl rfl rfl)
  have hT := eq_of_heq (familyTransfer_heq holonomicPreservation.{u + 1}
    (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _))
    (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
      (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N) (Polynomial.monic_X_pow N)
      (Polynomial.natDegree_X_pow N))
    (A := familyGraphs (R := k[X]) ρ a (N + a))
    (B := familySources (R := k[X]) ρ (N + a) a)
    (C := familySources (R := k[X]) ρ N a) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl X₁)
  exact ⟨(eqToIso (congrArg (holSupportedSections _) hT)).symm ≪≫ e⟩

set_option maxHeartbeats 1600000 in
include hG F I hA hoff hM hMinv eX eK hd hfib hconst eN hK' eK' in
/-- **The family of classes of the multiplication at modules on windows** moves the classes of the
functions of the windows injectively. -/
theorem exists_movedClasses_familyMult :
    haveI : Smooth (ObjectProperty.homMk (familyMult ρ a (N + a) (X : k[X])) :
        multiplicationSource ρ k[X] a (N + a) ⟶ prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).hom.left := smooth_familyMult ρ a (N + a) (X : k[X])
    ∃ Ψ ∈ codimensionClasses (ObjectProperty.homMk (familyMult ρ a (N + a) (X : k[X])) :
        multiplicationSource ρ k[X] a (N + a) ⟶ prodVariety (ambientVariety ρ (N + a))
          (parameterVariety k k[X])).hom (jetsDimension k H (2 * a)) N₁ K',
      ∀ O : SheafOfModules.{u} (differentialOperatorSheaf
        (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj),
        (O ≅ structureModule _) → Function.Injective fun x : ∀ m, Ext O N₁ m =>
          gradedComp (LanglandsSatake.gradedMap (modulePullback (ObjectProperty.homMk
            (familyMult ρ a (N + a) (X : k[X])) : multiplicationSource ρ k[X] a (N + a) ⟶
              prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).hom) x) Ψ := by
  let p : point ⟶ parameterVariety k k[X] :=
    ObjectProperty.homMk (toBaseOver _ ≫ baseMap k (Polynomial.aeval (1 : k)))
  have : Smooth (familyGraphs (R := k[X]) ρ a (N + a)).obj.hom :=
    (familyGraphs (R := k[X]) ρ a (N + a)).property.1
  have : QuasiCompact (multiplicationSource ρ k[X] a (N + a)).obj.hom :=
    (multiplicationSource ρ k[X] a (N + a)).property.2.2
  have : CompactSpace (multiplicationSource ρ k[X] a (N + a)).obj.left :=
    compactSpace_of_quasiCompact _
  have : Smooth (ObjectProperty.homMk (familyMult ρ a (N + a) (X : k[X])) :
      multiplicationSource ρ k[X] a (N + a) ⟶ prodVariety (ambientVariety ρ (N + a))
        (parameterVariety k k[X])).hom.left := smooth_familyMult ρ a (N + a) (X : k[X])
  obtain ⟨eS⟩ := nonempty_iso_push_torsorSections ρ a hG F I hA hoff hM eX hK' eK'
  obtain ⟨hvan, hjet⟩ := vanishesOn_and_jetInvariant_degreeOne ρ a hG I hA hoff hM hMinv eX
  have hT := eq_of_heq (familyTransfer_heq holonomicPreservation.{u + 1}
    (q := familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _))
    (e := familyEMap ρ (monic_rootPolynomial (X : k[X]) a) (natDegree_rootPolynomial _ _)
      (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N) (Polynomial.monic_X_pow N)
      (Polynomial.natDegree_X_pow N))
    (A := familyGraphs (R := k[X]) ρ a (N + a))
    (B := familySources (R := k[X]) ρ (N + a) a)
    (C := familySources (R := k[X]) ρ N a) rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl X₁)
  exact exists_codimensionClasses_torsorPairs hG ρ F a (monic_rootPolynomial _ _)
    (natDegree_rootPolynomial _ _) holonomicPreservation I hvan hjet (holSupportedSectionsι _ _)
    (vanishesOn_torsorSections ρ a I _ _ (preimage_torsorFreeOpen_eq_compl ρ a))
    (fun x hx => isIso_holPull_map_supportedSectionsι holonomicPreservation _ _ x (not_not.1 hx))
    (isHolonomicDModule_externalProduct
      (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).property.1 hA hM).isQuasicoherent eX
    (eK ≪≫ (shiftFunctor _ _).mapIso ((holonomicPreservation.holPush _).mapIso
      (eqToIso (congrArg (holSupportedSections _) hT)))) b b' d hd
    1 one_ne_zero p rfl (hfib p).1 (hfib p).2.2 (pairSourceMap ρ k[X] a (N + a)) hK'
    eS hconst _
    (pairSourceMap_familyRootPairMap ρ k[X] a (N + a) X _ (monic_rootPolynomial _ _)
      (natDegree_rootPolynomial _ _)) eN

end SatakePackage.LanglandsSatake

end
