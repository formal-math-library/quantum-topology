import Canon.Lemmas.MainEquivalence.Isogeny.CoordinateModules
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CoordinatePush
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.NegatedImages
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PairDescent
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PositionSheaves
import Canon.Lemmas.SatakeTheory.Existence.VertexObjects
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections

/-!
# Direct images of half-twisted sheaves

At the position of the module, the chains of Hecke actions with a point of affine space are the
product of the chains with affine space, and the change of the signs of the roots is an involution
of both.  So the direct image of a half-twisted sheaf on the chains with a point of affine space is
half-twisted.

## Main definitions

* `MainEquivalence.identityChains`: the chains at the position of the module.

## Main results

* `MainEquivalence.isHalfTwistedOnCurve_push_of_position`: direct images along spaces over the
  global Hecke spaces.
* `MainEquivalence.exists_coordinateModulePoint`: chains with a point of affine space.
* `MainEquivalence.isHalfTwistedOnCurve_push`: direct images from affine space.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory ClassicalLanglands LanglandsTheory LanglandsSpectral SSet
  LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Sections (positionPoints mapPosition toParts)

noncomputable section

namespace MainEquivalence

section Datum

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {M : SSet.{u + 1}} (g : M ⟶ (globalAutomorphicPoints χ hχ).left)
  {σ₀ : ComposableArrows HeckeActionOperad.{u + 1} 0}
  {r : Fin (HeckeActionOperad.toFinPtd.obj (σ₀.obj 0)).card}

omit [CharZero k] in
/-- The half twist of sheaves on chains with a datum, at a position. -/
theorem isNegationEdge_of_isHalfTwistedDatum
    {v : (vertexSections (globalDatumOperations g) (globalDatumAlgebras g)
      (moduleFamilyProj k) σ₀) _⦋0⦌}
    (hv : IsHalfTwistedDatum g ((toFamily (globalDatumOperations g) (globalDatumAlgebras g)
      (moduleFamilyProj k) σ₀).app _ v))
    (e : (positionPoints (globalDatumOperations g) σ₀ r) _⦋1⦌)
    (he : IsGlobalNegationLoop χ hχ (((pullback.snd _ _ : positionPoints (globalDatumOperations g)
      σ₀ r ⟶ _) ≫ dgPointsOverMap g rfl).app _ e)) :
    Prestack.IsNegationEdge ((operationPoints.base (globalDatumOperations g)
        (globalDatumAlgebras g) _).app _ ((positionPoints (globalDatumOperations g) σ₀ r).δ 1 e))
      ((toParts (globalDatumOperations g) σ₀ r ≫ sectionValue v).app _
        ((positionPoints (globalDatumOperations g) σ₀ r).δ 1 e))
      ((toParts (globalDatumOperations g) σ₀ r ≫ sectionValue v).app _ e) := by
  let ω := globalDatumOperations g
  let T := toParts ω σ₀ r
  let p := T.app _ e
  have hval : ((toFamily ω (globalDatumAlgebras g) (moduleFamilyProj k) σ₀).app _ v).2.1 =
    sectionValue v := LanglandsSpectral.toFibre_app_vertex v
  let Q : partPoints ω (constantChain σ₀ 0) ⟶ _ :=
    pullback.fst (nerveMap (SubOperation.toOperation (constantChain σ₀ 0))) ω
  let R : partPoints ω (constantChain σ₀ 0) ⟶ dgPointsOver _ :=
    pullback.snd (nerveMap (SubOperation.toOperation (constantChain σ₀ 0))) ω
  have hQ : T ≫ Q = SSet.const (nerveEquiv.symm (Sections.positionPart σ₀ r)) :=
    (pullback.lift_fst _ _ _).trans (SSet.comp_const _ _)
  have hR : T ≫ R = pullback.snd _ _ := pullback.lift_snd _ _ _
  let c : (nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))) _⦋0⦌ :=
    nerveEquiv.symm (Sections.positionPart σ₀ r)
  have hc : Q.app _ p =
      (nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))).σ 0 c :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hQ (op ⦋1⦌)) e).trans
      (const_app_one_eq_σ _ _)
  have hδ : (nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))).δ 1
      ((nerve (SubOperation HeckeActionOperad.toFinPtd (constantChain σ₀ 0))).σ 0 c) = c :=
    δ_comp_σ_succ_apply (i := (0 : Fin 1)) c
  have hs := hv p (hc.trans (congrArg _ (hδ.symm.trans (congrArg _ hc.symm))))
    ((congrArg (IsGlobalNegationLoop χ hχ) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (· ≫ dgPointsOverMap g rfl) hR) (op ⦋1⦌)) e)).mpr he)
  rw [hval] at hs
  have hs' : Prestack.IsNegationEdge ((R ≫ globalDatumAlgebras g).app _
      ((partPoints ω (constantChain σ₀ 0)).δ 1 p)) ((sectionValue v).app _
        ((partPoints ω (constantChain σ₀ 0)).δ 1 p)) ((sectionValue v).app _ p) := hs
  rw [← δ_naturality_apply T 1 e] at hs'
  rw [← toParts_snd_base r]
  exact hs'

variable {Z : Prestack k}

/-- At a position, a sheaf on chains with a datum that is half-twisted is negated by the signs. -/
theorem isNegatedBy_of_isHalfTwistedDatum
    {i : positionPoints (globalDatumOperations g) σ₀ r ⟶ (Prestack.dgPoints Z : SSet.{u + 1})}
    (hi : i ≫ Prestack.dgPoints.algebra Z = pullback.snd _ _ ≫ globalDatumAlgebras g)
    {v : (vertexSections (globalDatumOperations g) (globalDatumAlgebras g)
      (moduleFamilyProj k) σ₀) _⦋0⦌} {N : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : (positionSections (moduleFamilyProj k) i hi).app _ N =
      (MarkedPair.restriction (moduleFamilyProj k) (toParts _ σ₀ r) rfl).app _ v)
    (hv : IsHalfTwistedDatum g ((toFamily (globalDatumOperations g) (globalDatumAlgebras g)
      (moduleFamilyProj k) σ₀).app _ v))
    (e : (positionPoints (globalDatumOperations g) σ₀ r) _⦋1⦌)
    (he : IsGlobalNegationLoop χ hχ (((pullback.snd _ _ : positionPoints (globalDatumOperations g)
      σ₀ r ⟶ _) ≫ dgPointsOverMap g rfl).app _ e)) : Prestack.IsNegatedBy Z N (i.app _ e) := by
  have key := isNegationEdge_of_isHalfTwistedDatum g hv e he
  rw [toParts_comp_sectionValue hi h] at key
  exact (ModuleFibre.isNegationEdge_comp_iff i hi N e).1 key

/-- Sheaves are half-twisted on the curve when their values at the module are negated. -/
theorem isHalfTwistedOnCurve_of_isNegatedBy
    {i : positionPoints (globalOperations χ hχ) σ₀ (ModuleOperation.modulePosition (σ₀.obj 0)) ⟶
      (Prestack.dgPoints Z : SSet.{u + 1})}
    (hi : i ≫ Prestack.dgPoints.algebra Z = pullback.snd _ _ ≫ globalAlgebras χ hχ)
    {v : (vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) σ₀) _⦋0⦌} {N : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (h : (positionSections (moduleFamilyProj k) i hi).app _ N =
      (MarkedPair.restriction (moduleFamilyProj k) (toParts _ σ₀ _) rfl).app _ v)
    (hN : ∀ e : (positionPoints (globalOperations χ hχ) σ₀ _) _⦋1⦌,
      IsGlobalNegationLoop χ hχ ((pullback.snd _ _ : positionPoints (globalOperations χ hχ) σ₀ _ ⟶
        _).app _ e) → Prestack.IsNegatedBy Z N (i.app _ e)) :
    IsHalfTwistedOnCurve χ hχ ((toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) σ₀).app _ v) := by
  refine (isHalfTwistedOnCurve_toFamily_iff v rfl).2 fun e he => ?_
  have key := (ModuleFibre.isNegationEdge_comp_iff i hi N e).2 (hN e he)
  rw [← toParts_comp_sectionValue hi h] at key
  exact key

/-- **The push of a half-twisted sheaf is half-twisted**, when the points at the module are those of
prestacks on which the signs act. -/
theorem isHalfTwistedOnCurve_push_of_position
    [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]
    [InnerFibration (correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k))] [InnerFibration (globalDatumSheaves.proj g)]
    {hE : SSet.Quasicategory (globalHeckeSheaves χ hχ)}
    {hE' : SSet.Quasicategory (globalDatumSheaves g)}
    {G : (⟨globalDatumSheaves g, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨globalHeckeSheaves χ hχ, hE⟩}
    {adj : InfinityCat.Adjunction (ObjectProperty.homMk (globalDatumSheaves.fromChains g)) G}
    (hadj : adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k)) (globalDatumSheaves.proj g))
    {A B : ClassicalPrestack k} (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {β : A.baseCenter}
    {γ : B.baseCenter} (hβ : β * β = 1) (hγ : γ * γ = 1)
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    {i : positionPoints (globalOperations χ hχ) σ₀ (ModuleOperation.modulePosition (σ₀.obj 0)) ⟶
      (Prestack.dgPoints B.deRham : SSet.{u + 1})} (hi₀ : IsIso i)
    (hi : i ≫ Prestack.dgPoints.algebra B.deRham = pullback.snd _ _ ≫ globalAlgebras χ hχ)
    {i' : positionPoints (globalDatumOperations g) σ₀ (ModuleOperation.modulePosition (σ₀.obj 0)) ⟶
      (Prestack.dgPoints A.deRham : SSet.{u + 1})} (hi₀' : IsIso i')
    (hi' : i' ≫ Prestack.dgPoints.algebra A.deRham = pullback.snd _ _ ≫ globalDatumAlgebras g)
    (hsq : mapPosition σ₀ (dgPointsOverMap g rfl) (dgPointsOverMap_globalOperations g)
      (ModuleOperation.modulePosition (σ₀.obj 0)) ≫ i = i' ≫ Prestack.dgPointsMap (deRhamMap F))
    (hloop : ∀ e : (positionPoints (globalOperations χ hχ) σ₀
      (ModuleOperation.modulePosition (σ₀.obj 0))) _⦋1⦌, i.app _ e ∈ automorphismLoops γ.1.app ↔
        IsGlobalNegationLoop χ hχ ((pullback.snd _ _ : positionPoints (globalOperations χ hχ) σ₀ _ ⟶
          _).app _ e))
    {d : (vertexSections (globalDatumOperations g) (globalDatumAlgebras g)
      (moduleFamilyProj k) σ₀) _⦋0⦌}
    (hd : IsHalfTwistedDatum g ((toFamily (globalDatumOperations g) (globalDatumAlgebras g)
      (moduleFamilyProj k) σ₀).app _ d)) :
    IsHalfTwistedOnCurve χ hχ (G.hom.app _ ((toFamily (globalDatumOperations g)
      (globalDatumAlgebras g) (moduleFamilyProj k) σ₀).app _ d)) := by
  obtain ⟨m, hm, c, hc⟩ := exists_counit_of_adjunction (dgPointsOverMap g rfl)
    (dgPointsOverMap_globalOperations g) (pullback.lift_snd _ _ _)
    (ModuleOperation.modulePosition (σ₀.obj 0)) (isCoCartesianFibration_moduleFamilyProj k) hadj d
  obtain ⟨N, N', hN, hN', c', hc'⟩ := exists_counit_sheaves (dgPointsOverMap_globalOperations g)
    (pullback.lift_snd _ _ _) (deRhamMap F) hi hi' hsq c hc
  rw [← hm]
  refine isHalfTwistedOnCurve_of_isNegatedBy hi hN fun e he => ?_
  refine isNegatedBy_of_counit F hβ hγ h c' (hc' _).injective (fun e' he' => ?_) _ ((hloop e).2 he)
  obtain ⟨e', rfl⟩ : ∃ z, i'.app _ z = e' := ⟨(inv i').app _ e',
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id i') (op ⦋1⦌)) e'⟩
  have h₁ : i.app _ ((mapPosition σ₀ (dgPointsOverMap g rfl) (dgPointsOverMap_globalOperations g)
      (ModuleOperation.modulePosition (σ₀.obj 0))).app _ e') ∈ automorphismLoops γ.1.app :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋1⦌)) e').symm ▸
      automorphismLoops_image F h he'
  have h₂ : mapPosition σ₀ (dgPointsOverMap g rfl) (dgPointsOverMap_globalOperations g)
      (ModuleOperation.modulePosition (σ₀.obj 0)) ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ dgPointsOverMap g rfl := pullback.lift_snd _ _ _
  exact isNegatedBy_of_isHalfTwistedDatum g hi' hN' hd e' ((congrArg (IsGlobalNegationLoop χ hχ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) e')).mp ((hloop _).1 h₁))

end Datum

section Position

open SatakeTheory.MainEquivalence (prodFst)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) (Y : HeckeActionOperad.{u + 1}) {n : ℕ}
  {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})

/-- The chains over the identity of a tuple. -/
abbrev identityChains : ClassicalPrestack k :=
  ModuleFibre.chainFibre hG (ModuleFibre.identityOperation Y)

include α in
/-- **The dg points at the module of chains with coordinates** are those of the product of the
chains over the identity with affine space. -/
theorem exists_coordinateModulePoint :
    let o := ModuleOperation.toOperation.obj (ModuleFibre.identityOperation Y)
    ∃ i : operationPoints (globalDatumOperations (globalCoordinateSpace χ hχ n).hom) o ⟶
          (Prestack.dgPoints ((identityChains hG Y).prod (.ofFunctor F)).deRham : SSet.{u + 1}),
      IsIso i ∧ i ≫ Prestack.dgPoints.algebra _ =
        pullback.snd _ _ ≫ globalDatumAlgebras (globalCoordinateSpace χ hχ n).hom ∧
      operationPointsMap (dgPointsOverMap_globalOperations (globalCoordinateSpace χ hχ n).hom) o ≫
        (ModuleFibre.chainSpaceIso hG (ModuleFibre.identityOperation Y)).inv =
          i ≫ Prestack.dgPointsMap (deRhamMap (prodFst (identityChains hG Y) (.ofFunctor F))) := by
  intro o
  let P := identityChains hG Y
  let j := (ModuleFibre.chainSpaceIso hG (ModuleFibre.identityOperation Y)).inv
  have h₁ := (isPullback_operationPointsMap
    (dgPointsOverMap_globalOperations (globalCoordinateSpace χ hχ n).hom) o).paste_horiz
      (isPullback_coordinateDgPoint χ hχ α).flip
  have hj : j ≫ Prestack.dgPoints.algebra P.deRham = pullback.snd _ _ ≫ pullback.snd _ _ :=
    (Iso.inv_comp_eq _).2 (fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) _ _ _).symm
  have h₂ := h₁.paste_vert
    (IsPullback.of_vert_isIso (CommSq.mk ((Category.comp_id _).trans hj.symm)))
  rw [Category.comp_id] at h₂
  have h₃ := isPullback_dgPointsMap_prodFst P (.ofFunctor F)
  have hi := h₂.flip.isoIsPullback_hom_fst _ _ h₃
  refine ⟨(h₂.flip.isoIsPullback _ _ h₃).hom, inferInstance, ?_, hi.symm⟩
  refine (congrArg (_ ≫ ·) (Prestack.dgPointsMap_algebra (deRhamMap
    (prodFst P (.ofFunctor F)))).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hi).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hj).trans ?_))))
  exact (operationPointsMap_snd_assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))

end Position

section Curve

open SatakeTheory.MainEquivalence (prodFst prodCentre prodCentre_mul_self)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ} {F : CommAlgCat.{u} k ⥤ Type u}
  (α : affineCoordinates k n ≅ F ⋙ CategoryTheory.uliftFunctor.{u + 1})
  [hE : SSet.Quasicategory (globalHeckeSheaves χ hχ)]
  [hE' : SSet.Quasicategory (coordinateFamily χ hχ n)]
  {G : (⟨coordinateFamily χ hχ n, hE'⟩ : SSet.QCat.{u + 1}) ⟶ ⟨globalHeckeSheaves χ hχ, hE⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk
    (globalDatumSheaves.fromChains (globalCoordinateSpace χ hχ n).hom)) G)
  (hadj : adj.IsOver (correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _)
    (moduleFamilyProj k)) (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom))

include hH α hadj

/-- **The push keeps half-twisted sheaves.** -/
theorem isHalfTwistedOnCurve_push {x : (coordinateFamily χ hχ n) _⦋0⦌}
    (hx : IsHalfTwistedDatum (globalCoordinateSpace χ hχ n).hom x) :
    IsHalfTwistedOnCurve χ hχ (G.hom.app _ x) := by
  have hG := (leftFibrations_chains hH).2 L χ hχ
  have := quasicategory_moduleBase k
  have := (isCoCartesianFibration_globalHeckeSheaves hH χ hχ).1
  have := ((isAlgebraDatum_globalCoordinateSpace χ hχ n).isCoCartesianFibration hH).1
  obtain ⟨Y, hY⟩ : ∃ Y : HeckeActionOperad.{u + 1},
      (globalDatumSheaves.proj (globalCoordinateSpace χ hχ n).hom).app _ x =
        (ComposableArrows.mk₀ Y : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :=
    ⟨_, ComposableArrows.ext₀ rfl⟩
  obtain ⟨d, rfl⟩ := exists_toFamily_eq hY
  obtain ⟨i', h₁, h₂, h₃⟩ := exists_coordinateModulePoint hG Y α
  let ρ := ModuleFibre.identityOperation Y
  have hj : (ModuleFibre.chainSpaceIso hG ρ).inv ≫ Prestack.dgPoints.algebra _ =
      pullback.snd _ _ ≫ globalAlgebras χ hχ :=
    (Iso.inv_comp_eq _).2 (fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) _ _ _).symm
  refine isHalfTwistedOnCurve_push_of_position (σ₀ := ComposableArrows.mk₀ Y)
    (globalCoordinateSpace χ hχ n).hom hadj (prodFst (identityChains hG Y) (.ofFunctor F))
    (β := prodCentre (ModuleFibre.curveCentre hG ρ) 1) (γ := ModuleFibre.curveCentre hG ρ)
    (prodCentre_mul_self (ModuleFibre.curveCentre_mul_self hG ρ) (mul_one 1))
    (ModuleFibre.curveCentre_mul_self hG ρ) (fun _ => rfl)
    (i := (ModuleFibre.chainSpaceIso hG ρ).inv) (Iso.isIso_inv _) hj (i' := i') h₁ h₂ h₃
    (fun e => ?_) hx
  refine (ModuleFibre.mem_automorphismLoops_curveCentre_iff hG ρ _).trans (Iff.of_eq ?_)
  exact congrArg (fun z => IsGlobalNegationLoop χ hχ
    ((pullback.snd _ (globalOperations χ hχ)).app _ z)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ModuleFibre.chainSpaceIso hG ρ).inv_hom_id (op ⦋1⦌)) e)

end Curve

end MainEquivalence

end
