import Canon.Lemmas.CategoryTheory.Functor.DerivedExchange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedAdjunction
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Flat base change for derived direct images

For a cartesian square with a flat base `g`, the map `g^* Rf_* ⟶ Rf'_* g'^*` that extends the
base change map of direct images is an isomorphism on unbounded derived categories of
quasi-coherent modules. It is the only extension, the derived direct image being absolute.

## Main results

* `Scheme.Modules.derivedPushforwardExchange`
* `Scheme.Modules.isIso_derivedPushforwardExchange`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ w₂ w₃ w₄ u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

section

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [Abelian B'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] [HasDerivedCategory B'] {F : A ⥤ B} {F' : A' ⥤ B'} {G : B ⥤ B'}
  {G' : A ⥤ A'} [F.Additive] [F'.Additive] [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {RF : DerivedCategory A ⥤ DerivedCategory B} {RF' : DerivedCategory A' ⥤ DerivedCategory B'}
  (η : F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  (η' : F'.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF')
  [(RF ⋙ G.mapDerivedCategory).IsRightDerivedFunctor (Functor.whiskerRight η G.mapDerivedCategory ≫
    (Functor.associator _ _ _).hom) (HomologicalComplex.quasiIso A (.up ℤ))]
  (b : F ⋙ G ⟶ G' ⋙ F')

/-- The map of derived functors induced by a map of functors, next to exact functors. -/
def exactExchange : RF ⋙ G.mapDerivedCategory ⟶ G'.mapDerivedCategory ⋙ RF' :=
  Functor.derivedExchange (HomologicalComplex.quasiIso A (.up ℤ)) η η'
    G'.mapDerivedCategoryFactors G.mapDerivedCategoryFactors
    (NatTrans.mapHomologicalComplex b (.up ℤ))

/-- A natural map is invertible at an object. -/
def IsIsoAt {C D : Type*} [Category* C] [Category* D] {S T : C ⥤ D} (τ : S ⟶ T) (K : C) : Prop :=
  IsIso (τ.app K)

/-- The predicate, from an instance. -/
theorem isIsoAt_of {C D : Type*} [Category* C] [Category* D] {S T : C ⥤ D} {τ : S ⟶ T} {K : C}
    (h : IsIso (τ.app K)) : IsIsoAt τ K :=
  h

/-- It is invertible if it is so on resolutions adapted to both functors. -/
theorem isIso_exactExchange {ρ : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (a : 𝟭 _ ⟶ ρ)
    (ha : ∀ K, QuasiIso (a.app K)) (hη : ∀ K, IsIsoAt η (ρ.obj K))
    (hb : ∀ K, IsIsoAt (NatTrans.mapHomologicalComplex b (.up ℤ)) (ρ.obj K))
    (hη' : ∀ K, IsIsoAt η' ((G'.mapHomologicalComplex (.up ℤ)).obj (ρ.obj K))) :
    IsIso (exactExchange η η' b) := by
  have hρ (K : CochainComplex A ℤ) :
      IsIso ((exactExchange η η' b).app (DerivedCategory.Q.obj (ρ.obj K))) := by
    have : IsIso _ := hη K
    have : IsIso _ := hb K
    have : IsIso _ := hη' K
    exact Functor.isIso_derivedExchange_app _ η η' _ _ _ _
  have (M : DerivedCategory A) : IsIso ((exactExchange η η' b).app M) := by
    have := Localization.essSurj DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    have := ha (DerivedCategory.Q.objPreimage M)
    exact (NatTrans.isIso_app_iff_of_iso _ ((DerivedCategory.Q.objObjPreimageIso M).symm ≪≫
      asIso (DerivedCategory.Q.map (a.app (DerivedCategory.Q.objPreimage M))))).2 (hρ _)
  exact NatIso.isIso_of_isIso_app _

/-- The map to a resolved functor is invertible where the functor inverts the resolution. -/
theorem isIso_resolutionUnit_of_quasiIso {P : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {ρ : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (a : 𝟭 _ ⟶ ρ)
    [Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (ρ ⋙ P ⋙ DerivedCategory.Q) RF] (K : CochainComplex A ℤ) (h : QuasiIso (P.map (a.app K))) :
    IsIso ((Functor.resolutionUnit (L := DerivedCategory.Q) (F := P ⋙ DerivedCategory.Q)
      (HomologicalComplex.quasiIso A (.up ℤ)) a RF).app K) := by
  rw [Functor.resolutionUnit_app, Functor.comp_map]
  infer_instance

end

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
  [QuasiCompact g] [QuasiSeparated g] [Flat g] [QuasiCompact g'] [QuasiSeparated g'] [Flat g']
  (H : IsPullback f' g' g f)
  {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  [HasDerivedCategory.{w₁} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w₂} (qcProp Y).FullSubcategory]
  [HasDerivedCategory.{w₃} (qcProp X').FullSubcategory]
  [HasDerivedCategory.{w₄} (qcProp Y').FullSubcategory]

omit [LinearOrder ι] [Fintype ι] [∀ s : Finset ι, QuasiCompact (s.inf U).ι] [∀ s : Finset ι,
    QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι] [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
    [QuasiSeparated f'] [QuasiCompact g] [QuasiSeparated g] [Flat g] [QuasiCompact g']
    [QuasiSeparated g'] [Flat g'] [HasDerivedCategory.{w₁} (qcProp X).FullSubcategory]
    [HasDerivedCategory.{w₂} (qcProp Y).FullSubcategory]
    [HasDerivedCategory.{w₃} (qcProp X').FullSubcategory]
    [HasDerivedCategory.{w₄} (qcProp Y').FullSubcategory] in
include H hUf in
/-- The preimage of a cover affine over the base is affine over the new base. -/
lemma isAffineOpen_finsetInf_preimage_inf (s : Finset ι) (hs : s.Nonempty) (W : Y'.Opens)
    (hW : IsAffineOpen W) : IsAffineOpen ((s.inf fun i ↦ g' ⁻¹ᵁ U i) ⊓ f' ⁻¹ᵁ W) := by
  rw [← preimage_finsetInf]
  exact isAffineOpen_preimage_inf_of_isPullback H _ (hUf s hs) W hW

variable (hU : ⨆ i, U i = ⊤)

/-- **The exchange map** `g^* Rf_* ⟶ Rf'_* g'^*`, which extends the base change map. -/
def derivedPushforwardExchange :
    derivedPushforward f U hUf ⋙ (qcPullback g).mapDerivedCategory ⟶
      (qcPullback g').mapDerivedCategory ⋙ derivedPushforward f' (fun i ↦ g' ⁻¹ᵁ U i)
          (isAffineOpen_finsetInf_preimage_inf H U hUf) :=
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hU
    (qcPullback g).mapDerivedCategory
  exactExchange (derivedPushforwardUnit f U hUf) (derivedPushforwardUnit f' (fun i ↦ g' ⁻¹ᵁ U i)
    (isAffineOpen_finsetInf_preimage_inf H U hUf)) (qcBaseChangeMap f g f' g' H.w.symm)

/-- **Flat base change**: the exchange map is an isomorphism, for a cover with affine
inclusions of intersections. -/
theorem isIso_derivedPushforwardExchange
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι) :
    IsIso (derivedPushforwardExchange H U hUf hU) := by
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hU
    (qcPullback g).mapDerivedCategory
  have h₁ K := isIsoAt_of (isIso_derivedPushforwardUnit_app f U hUf K)
  have h₂ K := isIsoAt_of (isIso_qcBaseChangeMap_cechFunctor U H hUi hUf K)
  have h₃ K := isIsoAt_of (isIso_resolutionUnit_of_quasiIso (RF := derivedPushforward f' _
    (isAffineOpen_finsetInf_preimage_inf H U hUf)) _ _
      (quasiIso_map_cechUnit_pullback_cechFunctor (f' := f') (g' := g') U hUi K))
  exact isIso_exactExchange _ _ _ (cechUnit U) (quasiIso_cechUnit_app U hU) h₁ h₂ h₃

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
