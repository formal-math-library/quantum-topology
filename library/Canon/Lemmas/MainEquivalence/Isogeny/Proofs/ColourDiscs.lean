import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddlePoints
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.StartCrystals

/-!
# Points over an operation of colours, on discs and among all chains

The chains of Hecke actions over an operation with a colour as output are those with roots on discs.
On points over dg algebras this comparison is that of the local spaces with the global ones.

## Main results

* `MainEquivalence.dgPointsMap_chainsOnDiscs`
* `MainEquivalence.pullbackClass_chainsOnDiscs`: the crystals at a colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  CartesianMonoidalCategory SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsStatement.HeckeActionOperad
open LanglandsTheory.Hecke (partPoint)
open LanglandsTheory.Sections (positionPart)

noncomputable section

namespace MainEquivalence

section Parts

variable {O O' : Type u} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{u}}
  {π' : O' ⥤ FinPtd.{u}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{u}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))

/-- The kept points over a part, among the points over all parts. -/
theorem keptPointsAt_partPoint {n : ℕ} (σ : ComposableArrows O n) (z : SubOperation π' (σ ⋙ Φ)) :
    keptPointsAt ι α hω ((SubOperation.toKeptOperation ι σ).obj z) ≫
        partPoint (ω := ω) ((SubOperation.keep ι σ).obj z) =
      partPoint (ω := ω') z ≫ partPoints.keep ι α hω σ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_fst _ _ _).trans
      ((SSet.comp_const _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= partPoints.keep_fst ι α hω σ)).symm
    refine Eq.trans ?_ ((pullback.lift_fst_assoc _ _ _ _).trans (SSet.const_comp _ _)).symm
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_snd _ _ _).trans
      ((pullback.lift_snd _ _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= partPoints.keep_snd ι α hω σ)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans ((SSet.comp_const _ _).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_fst _ _ _)).symm
      refine Eq.trans ?_ ((pullback.lift_fst_assoc _ _ _ _).trans (SSet.const_comp _ _)).symm
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (_ ≫= pullback.lift_snd _ _ _)).symm)
      exact (pullback.lift_snd _ _ _).symm

end Parts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! m : b ⟶ c, (RootedChainPoint.toBase k H X).map m = w ∧ φ ≫ m = g)
  (hW : leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
  (κ : ColourOperation.{u + 1})

/-- The chains with roots over an operation of colours as chains over colours. -/
abbrev overColours :
    (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
      (ColourOperation.toFactorisation.obj κ) ⥤ RootedColourChain.{u, u + 1} k H X where
  obj a := ⟨κ, a.1, a.2⟩
  map φ := Hecke.colourHom φ
  map_id _ := RootedColourChain.Hom.ext' rfl rfl
  map_comp φ ψ := RootedColourChain.Hom.ext' (g := Hecke.colourHom φ ≫ Hecke.colourHom ψ)
    (Category.id_comp _).symm rfl

/-- Chains over an operation of colours read as chains over colours. -/
theorem keptColourChains_eq_overColours {T : SSet.{u + 1}}
    (f : T ⟶ pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X))
    (q : T ⟶ (operationFibre (RootedChainPoint.toBase k H X) hR hR'
      (ColourOperation.toFactorisation.obj κ)).points)
    (h₁ : f ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm κ))
    (h₂ : f ≫ pullback.snd _ _ ≫ automorphicPoints.toChains k H X =
      q ≫ nerveMap (Functor.Fiber.fiberInclusion
        (p := RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _)
        (S := ColourOperation.toFactorisation.obj κ))) :
    f ≫ keptColourChains k H X = q ≫ nerveMap (overColours κ) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) t
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) t
  have key : ∀ {m : ℕ} {τ : ComposableArrows ColourOperation.{u + 1} m}
      {c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) m}
      (z : ComposableArrows ((RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber
        (ColourOperation.toFactorisation.obj κ)) m)
      (_ : τ = (CategoryTheory.Functor.const _).obj κ)
      (_ : c = z ⋙ Functor.Fiber.fiberInclusion) (h),
      RootedColourChain.ofChains τ c h = z ⋙ overColours κ := by
    rintro m _ _ z rfl rfl h
    rfl
  exact key (q.app d t) e₁ e₂ (keptColourChains_compat k H X d (f.app d t))

/-- The points of the local spaces over an operation of colours, with that operation. -/
abbrev pointsAtColours :
    operationPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
          ((KeptOperation.toKept algebraEmbedding.{u + 1}).obj κ) ⟶
      pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) :=
  toKeptPoints algebraEmbedding κ ≫
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The chains of the points among all chains are those on the discs. -/
theorem keptPointsAt_toChains :
    keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) κ ≫ pullback.snd _ _ ≫
      pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) ≫
        globalAutomorphicPoints.toChains χ hχ =
      pointsAtColours (X := X) (H := H) κ ≫
        keptColourChains k H X ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (_ ≫ ·) ?_
  refine ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)

/-- **The comparison of points over an operation of colours is that of chains.** -/
theorem dgPointsMap_chainsOnDiscs [CharZero k] :
    Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (Hecke.colourChains χ hχ
        (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
        hR hR' κ)) ≫ (operationSpaceIso χ hχ hG κ.whole).hom =
    (Hecke.fibreSpaceIso hR hR' (isPullback_localChains k H X) hW
        (ColourOperation.toFactorisation.obj κ)).hom ≫
      keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
        (keptColourDgPoints_operations χ hχ) κ := by
  let e₁ := (Hecke.fibreSpaceIso hR hR' (isPullback_localChains k H X) hW
    (ColourOperation.toFactorisation.obj κ)).hom
  let e₂ := (operationSpaceIso χ hχ hG κ.whole).hom
  let K := keptPointsAt algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) κ
  let F := ClassicalPrestack.deRhamMap (Hecke.colourChains χ hχ
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) hR hR' κ)
  change Prestack.dgPointsMap F ≫ e₂ = e₁ ≫ K
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  have hbase : (Prestack.dgPointsMap F ≫ e₂) ≫ pullback.snd _ _ ≫ globalBase χ hχ =
      (e₁ ≫ K) ≫ pullback.snd _ _ ≫ globalBase χ hχ := by
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (operationSpaceIso_hom_base χ hχ hG _)).trans (Prestack.dgPointsMap_algebra F))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) (keptPointsAt_base algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
      _)).trans (Hecke.fibreSpaceIso_hom_base hR hR' (isPullback_localChains k H X) hW _))).symm
  refine pullback.hom_ext ?_
    (((Category.assoc _ _ _).trans hbase).trans (Category.assoc _ _ _).symm)
  refine points_hom_ext (isPullback_globalChains χ hχ) ?_ ?_ ?_
  · simp only [Category.assoc]
    have hι : Prestack.dgPointsMap F ≫ (Prestack.dgPoints _).ι ≫ fst _ _ =
        (Prestack.dgPoints _).ι ≫ fst _ _ ≫ Prestack.Hom.points F := by
      rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
    refine ((congrArg (Prestack.dgPointsMap F ≫ ·)
      (operationSpaceIso_hom_chains χ hχ hG _)).trans ((reassoc_of% hι) _)).trans ?_
    refine Eq.trans ?_ (congrArg (e₁ ≫ ·) (keptPointsAt_toChains hχ κ)).symm
    rw [← Category.assoc e₁, ← Category.assoc (e₁ ≫ pointsAtColours κ),
      keptColourChains_eq_overColours hR hR' κ (e₁ ≫ pointsAtColours κ)
        ((Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X) hR hR'
          (ColourOperation.toFactorisation.obj κ)).deRham).ι ≫
          fst _ _ ≫ ClassicalPrestack.deRhamPoints _) ?_ ?_]
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _)
        (ClassicalPrestack.isPullback_deRhamPoints _).w.symm).trans rfl)
    · exact (Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ((pullback.lift_fst _ _ _).trans
          (SSet.comp_const _ _))))).trans (SSet.comp_const _ _))
    · refine (Category.assoc _ _ _).trans ((congrArg (e₁ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd_assoc _ _ _ _)).trans ?_))).trans
          (Hecke.fibreSpaceIso_hom_chains hR hR' (isPullback_localChains k H X) hW _))
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (pullback.lift_snd_assoc _ _ _ _)
  · simp only [Category.assoc]
    have h : ∀ {ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}} {T : SSet.{u + 1}}
        (g : T ⟶ operationPoints (globalOperations χ hχ) ρ),
        g ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toOperation χ hχ =
          SSet.const (nerveEquiv.symm ρ) := fun g =>
      (congrArg (g ≫ ·) pullback.condition.symm).trans
        ((congrArg (g ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
    exact ((Category.assoc _ _ _).symm.trans (h (Prestack.dgPointsMap F ≫ e₂))).trans
      ((Category.assoc _ _ _).symm.trans (h (e₁ ≫ K))).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) pullback.condition).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) pullback.condition).symm)
    exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ toAnimated k) ((Category.assoc _ _ _).trans hbase)))).trans
        ((congrArg (· ≫ toAnimated k) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _))

section Classes

variable [CharZero k] {Y : HeckeActionOperad.{u + 1}}
  {s : partPoints (globalOperations χ hχ) (ComposableArrows.mk₀ Y) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y) s)
  {s' : partPoints (LanglandsSpectral.localOperations k H X) (ComposableArrows.mk₀ Y.points) ⟶
    moduleFamily k}
  (hs' : IsCorrespondenceSection (LanglandsSpectral.localOperations k H X)
    (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
    (ComposableArrows.mk₀ Y.points) s')
  (h : (globalHeckeSheaves.keepColours χ hχ).app (op ⦋0⦌) ⟨ComposableArrows.mk₀ Y, s, hs⟩ =
    ⟨ComposableArrows.mk₀ Y.points, s', hs'⟩) (a : Fin Y.points.index.card)

include h in
/-- **The crystal at a colour among all chains** pulls back to that on discs. -/
theorem pullbackClass_chainsOnDiscs :
    Prestack.pullbackClass (ClassicalPrestack.deRhamMap (Hecke.colourChains χ hχ
        (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
        hR hR' ⟨Y, Y, 𝟙 Y, a⟩)) (Prestack.sheafClass (HeckeAction.fibreSheaf
          (hlift := exists_isHomLift_of_leftFibrations hG)
          (hfac := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ)
          (leftFibrations_globalPoints χ hχ hG) hs
          (positionPart (ComposableArrows.mk₀ Y) (algebraEmbedding.toFun Y a))
          (Hecke.card_leaves_eq_one _ rfl))) =
      Prestack.sheafClass (HeckeAction.fibreSheaf (hlift := hR) (hfac := hR')
        (isPullback_localChains k H X) hW hs'
          (positionPart (ComposableArrows.mk₀ Y.points) a) (Hecke.card_leaves_eq_one _ rfl)) := by
  let κ : ColourOperation.{u + 1} := ⟨Y, Y, 𝟙 Y, a⟩
  have hh := congr_arg_heq (fun e : (localHeckeSheaves k H X : SSet.{u + 1}) _⦋0⦌ => e.2.1) h
  have hss : s' = partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ Y) ≫ s := (eq_of_heq hh).symm
  refine (Prestack.pullbackClass_sheafClass _ _).trans
    (congrArg Prestack.sheafClass (HeckeAction.sheaf_ext ?_))
  refine (HeckeAction.sectionMap_underlyingPullback _ _).trans
    ((congrArg (_ ≫ ·) (Hecke.sectionMap_pulledSheaf hs _ _ _ _)).trans ?_)
  refine Eq.trans ?_ (Hecke.sectionMap_pulledSheaf hs' _ _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (dgPointsMap_chainsOnDiscs hχ hG hR hR' hW κ)).trans ((Category.assoc _ _ _).trans ?_))
  refine congrArg (_ ≫ ·) ?_
  rw [hss]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ s) (keptPointsAt_partPoint algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (ComposableArrows.mk₀ Y)
      (positionPart (ComposableArrows.mk₀ Y.points) a))

end Classes

end MainEquivalence

end
