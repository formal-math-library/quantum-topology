import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChainPairs
import Canon.Lemmas.MainEquivalence.Isogeny.CommonBundles
import Canon.Lemmas.MainEquivalence.Isogeny.OffPointsAlong
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FibreConvolution

/-!
# The pair of bundles of an induced chain

A chain by which one Hecke colour acts is a pair of bundles with roots that agree off the points at
which the colour acts.  Let a line on the stack of bundles of a group be the inverse image of one
for a second group, along a homomorphism.  Then the pair of an induced chain is the induced pair.

## Main definitions

* `MainEquivalence.inducedPairs`: pairs of bundles along a map of groups.
* `MainEquivalence.inducedChainPairs`: the pair of an induced chain is the induced pair.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.ModuleFibre SatakeTheory.Tori
  SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (FiberProductPoint.Hom fiberProductFst fiberProductSnd)
open SatakeTheory.CoarseFunctor (invTransformation isIso_transformation_app)

namespace MainEquivalence

/-- The image of a composite with an inverse. -/
theorem map_comp_inv_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A A' B B' : C}
    {a : A ⟶ B} {n : B ⟶ B'} {c : A' ⟶ B'} (_ : IsIso c) :
    F.map (a ≫ n ≫ inv c) ≫ F.map c = F.map a ≫ F.map n := by
  rw [← F.map_comp, ← F.map_comp, Category.assoc, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]

/-- The faces of a cube with two edges reversed. -/
theorem comp_inv_eq_of_cube {C : Type*} [Category* C] {r₀ r₁ b₀ b₁ B₀ B₁ T₀ T₁ S₀ S₁ : C}
    {e₀ : r₀ ⟶ b₀} {e₁ : r₁ ⟶ b₁} {m₀ : b₀ ⟶ B₀} {m₁ : b₁ ⟶ B₁} {t₀ : B₀ ⟶ T₀} {t₁ : B₁ ⟶ T₁}
    {f₀ : r₀ ⟶ S₀} {f₁ : r₁ ⟶ S₁} {u₀ : S₀ ⟶ T₀} {u₁ : S₁ ⟶ T₁} {n : S₀ ⟶ S₁} {n' : T₀ ⟶ T₁}
    {w : r₀ ⟶ r₁} (_ : IsIso e₀) (_ : IsIso t₁) (h₀ : e₀ ≫ m₀ ≫ t₀ = f₀ ≫ u₀)
    (h₁ : e₁ ≫ m₁ ≫ t₁ = f₁ ≫ u₁) (hn : n ≫ u₁ = u₀ ≫ n') (hw : w ≫ f₁ = f₀ ≫ n) :
    m₀ ≫ t₀ ≫ n' ≫ inv t₁ = (inv e₀ ≫ w ≫ e₁) ≫ m₁ := by
  rw [← cancel_epi e₀, ← cancel_mono t₁]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc, h₁]
  rw [reassoc_of% h₀, reassoc_of% hw, hn]

/-- A transformation carried through a square of based functors that commutes up to isomorphism. -/
def squareTransformation {𝒮 : Type*} [Category* 𝒮] {𝒱 𝒳 𝒴 𝒵 𝒲 : BasedCategory 𝒮} {p q : 𝒱 ⥤ᵇ 𝒳}
    {F : 𝒳 ⥤ᵇ 𝒴} {G : 𝒴 ⥤ᵇ 𝒲} {F' : 𝒳 ⥤ᵇ 𝒵} {G' : 𝒵 ⥤ᵇ 𝒲} (α : F.comp G ⟶ F'.comp G')
    (γ : p.comp F' ⟶ q.comp F') (β : F'.comp G' ⟶ F.comp G) :
    (p.comp F).comp G ⟶ (q.comp F).comp G :=
  BasedCategory.whiskerLeft p α ≫ BasedCategory.whiskerRight γ G' ≫ BasedCategory.whiskerLeft q β

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) {ι : Type u} [Fintype ι]
  {ρ : ModuleOperation.{u + 1}} (l : ι → Fin ρ.tgt.size)

/-- The modifications of induced pairs. -/
def inducedPairHom :
    ((fiberProductFst (restrictRooted (stepLabels l) L₁) (restrictRooted (stepLabels l) L₁)).comp
      (inducedTuples i _)).comp (restrictRooted (stepLabels l) L₂) ⟶
      ((fiberProductSnd (restrictRooted (stepLabels l) L₁) (restrictRooted (stepLabels l) L₁)).comp
        (inducedTuples i _)).comp (restrictRooted (stepLabels l) L₂) :=
  squareTransformation (invTransformation (inducedOffRestriction (stepLabels l) i))
    (pairTransformation _ _) (inducedOffRestriction (stepLabels l) i)

/-- **Pairs of bundles that agree off moving points** along a map of groups. -/
def inducedPairs :
    (modifications (stepLabels l) L₁ (restrictRooted (stepLabels l) L₁)).toBasedCategory ⥤ᵇ
      (modifications (stepLabels l) L₂ (restrictRooted (stepLabels l) L₂)).toBasedCategory :=
  pairLift _ _ (inducedPairHom i l)

/-- The map of the bundle of a chain at a cut to that of the induced chain. -/
def cutWholeAlong (D : GlobalCut ρ) (a : (rootedCurveFibre L₁ ρ).obj) :
    TorsorMapAlong φ (BunPoint.torsor ((cutFunctor D).obj ((forgetCurveRoots L₁ ρ).obj a)))
      (cutWhole (inducedGlobal φ a.1.chain).chain (cutAt ((forgetCurveRoots L₁ ρ).obj a) D)) :=
  (inducedGlobal φ a.1.chain).wholeAlong (cutAt ((forgetCurveRoots L₁ ρ).obj a) D)

/-- The bundles at the cuts, off the points. -/
theorem inducedOffRestriction_cut (D : GlobalCut ρ) (a : (rootedCurveFibre L₁ ρ).obj) :
    (inducedOffRestriction (stepLabels l) i).toNatTrans.app ((cutTuple L₁ D).obj a) ≫
        (restrictRooted (stepLabels l) L₂).map ((inducedCut i D).toNatTrans.app a) ≫
          (cutTupleRestriction l L₂ D).toNatTrans.app ((curveFibreMap i ρ).obj a) =
      (inducedOffPoints φ X (stepLabels l)).map ((cutTupleRestriction l L₁ D).toNatTrans.app a) ≫
        offAlong (cutWholeAlong D a)
          ((tupleFunctor X (hopfGroup k H₁) ρ).obj ((forgetCurveRoots L₁ ρ).obj a)).2 :=
  have : IsAffineHom (hopfGroup k H₂).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := flat_hopfGroup k H₂
  have := locallyOfFinitePresentation_hopfGroup k H₂
  have := BorelTorus.isMonHom_algHomEquivSpec φ
  OffPoint.inducedRestriction_comp_eq (π := algHomEquivSpec (φ : H₂ →ₐ[k] H₁))
    (fromBunImage (cutWholeAlong D a)) _ _ _ _ _ _

variable {l} (h : IsStep l)

/-- **The modification of an induced chain** is the induced one. -/
theorem map_stepModification_offAlong (a : (rootedCurveFibre L₁ ρ).obj) :
    (inducedOffPoints φ X (stepLabels l)).map
        ((stepModification h).toNatTrans.app ((forgetCurveRoots L₁ ρ).obj a)) ≫
        offAlong (cutWholeAlong (finish ρ) a)
          ((tupleFunctor X (hopfGroup k H₁) ρ).obj ((forgetCurveRoots L₁ ρ).obj a)).2 =
      offAlong (cutWholeAlong (GlobalCut.start ρ) a)
          ((tupleFunctor X (hopfGroup k H₁) ρ).obj ((forgetCurveRoots L₁ ρ).obj a)).2 ≫
        (stepModification h).toNatTrans.app
          ((forgetCurveRoots L₂ ρ).obj ((curveFibreMap i ρ).obj a)) := by
  let C := (forgetCurveRoots L₁ ρ).obj a
  have hd := cutAt_le_nodeAt C (start_le_offNode l)
  have hc := cutAt_le_nodeAt C h.finish_le_offNode
  have hl := nodeAt_punctured_subset C (l := l) (N := offNode l) subset_rfl
  have e := map_ofIso_offAlong (l := stepLabels l)
    (x := ((tupleFunctor X (hopfGroup k H₁) ρ).obj C).2)
    (cutWholeAlong (GlobalCut.start ρ) a) (cutWholeAlong (finish ρ) a)
    ((inducedGlobal φ a.1.chain).commonIso_nodeToCut_along hd hc hl)
  exact e

/-- The maps of the bundles at both ends commute with the modifications. -/
theorem map_inducedCut_comp (a : (rootedCurveFibre L₁ ρ).obj) :
    (restrictRooted (stepLabels l) L₂).map ((inducedCut i (GlobalCut.start ρ)).toNatTrans.app a) ≫
        (chainModification L₂ h).toNatTrans.app ((curveFibreMap i ρ).obj a) =
      (inducedPairHom i l).toNatTrans.app ((chainPairs L₁ h).obj a) ≫
        (restrictRooted (stepLabels l) L₂).map ((inducedCut i (finish ρ)).toNatTrans.app a) := by
  have e := comp_inv_eq_of_cube
    (isIso_transformation_app (inducedOffRestriction (stepLabels l) i) _)
    (isIso_transformation_app (cutTupleRestriction l L₂ (finish ρ)) _)
    (inducedOffRestriction_cut i l (GlobalCut.start ρ) a)
    (inducedOffRestriction_cut i l (finish ρ) a)
    (map_stepModification_offAlong i h a)
    (map_comp_inv_comp (inducedOffPoints φ X (stepLabels l)).toFunctor
      (isIso_transformation_app (cutTupleRestriction l L₁ (finish ρ)) a))
  exact e

/-- **The pair of bundles of an induced chain** is the induced pair. -/
def inducedChainPairs : (chainPairs L₁ h).comp (inducedPairs i l) ⟶
    (curveFibreMap i ρ).comp (chainPairs L₂ h) where
  app a := ⟨(inducedCut i (GlobalCut.start ρ)).toNatTrans.app a,
    (inducedCut i (finish ρ)).toNatTrans.app a, map_inducedCut_comp i h a⟩
  naturality _ _ f := FiberProductPoint.Hom.ext
    ((inducedCut i (GlobalCut.start ρ)).toNatTrans.naturality f)
    ((inducedCut i (finish ρ)).toNatTrans.naturality f)
  isHomLift' a := IsHomLift.of_fac' _ _ _ rfl rfl
    (@IsHomLift.fac' _ _ _ _ ((squareRootGerbe L₂).prod (pointsStack X _)).p _ _ _ _
      (𝟙 _) ((inducedCut i (GlobalCut.start ρ)).toNatTrans.app a)
        ((inducedCut i (GlobalCut.start ρ)).isHomLift' a))

end MainEquivalence
