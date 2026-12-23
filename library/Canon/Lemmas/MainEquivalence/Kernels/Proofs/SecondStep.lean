import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SecondStepFrames
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedRestriction

/-!
# Canonical roots are multiplicative for bundles on a curve

In a family of chains of two steps on a curve let the first step, and the step from the first to the
last bundle, be the changes of one bundle by two families of points of the affine Grassmannian with
canonical roots.  Then the crystal that a Hecke colour gives on the second step is that of the pairs
of loops of the two points, moved by the last pair of loops of a framed chain.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_rootedCrystals_secondStep_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberProductFst restrictPointsι)
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsTheory.ChainMoves LanglandsTheory.LoopFamilies
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.OneLabel
  SatakeTheory.Tori
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- Framed chains over one algebra that are isomorphic have one class. -/
theorem map_loopTorsorClass_of_hom {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {P Q : FramedChain k H 1} (f : P ⟶ Q) {R : CommAlgCat.{u} k}
    (hf : (framedChains k H 1).p.IsHomLift (𝟙 R) f) {S : CommAlgCat.{u} k} (hP : P.base = S)
    (hQ : Q.base = S) : (torsorGrassmannian (hopfGroup k H)).map (eqToHom hP)
        (loopTorsorClass k H P.base (P.loop 0)) =
      (torsorGrassmannian (hopfGroup k H)).map (eqToHom hQ)
        (loopTorsorClass k H Q.base (Q.loop 0)) := by
  have e : FramedChain.Hom.base f = eqToHom (hP.trans hQ.symm) :=
    (IsHomLift.fac' (framedChains k H 1).p (𝟙 R) f).trans (by simp; rfl)
  have h := FramedChain.Hom.isArc f 0
  rw [← mul_one (_)⁻¹] at h
  rw [← map_loopTorsorClass_of_mem h, e, ← Functor.map_comp_apply, eqToHom_trans]

section Step

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {Z : ClassicalPrestack k}

section Second

variable {m : ℕ} {e : Fin 1 → Fin (m + 1)}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L (twoSteps.{u} e)).toBasedCategory}
  (A₀ : HasChartedDiscs 𝒜 F hL χ hχ W (actedDrop.{u} e 0))
  (A₁ : HasChartedDiscs 𝒜 F hL χ hχ W (actedDrop.{u} e 1))
  (A₂ : HasChartedDiscs 𝒜 F hL χ hχ (W.comp (firstPart e L)) (actedDrop.{u} e 2))
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  {p₀ p₁ : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory}
  (i₀ : W.comp (firstChain e L) ⟶
    p₀.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)))
  (i₁ : W.comp (rootedCurveTransport L (joinedStep e)) ⟶
    p₁.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)))
  {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start _)).obj (W.obj z)}
  (h₀ : ∀ z, (q z ≫ (firstStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₀.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₀.obj z)).2)
  (h₁ : ∀ z, (q z ≫ (joinedStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₁.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₁.obj z)).2)
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
  (ht : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) t)
  (G : Z.toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory)
  (θ₀ : G.comp (framedRestrict k H ![(0 : Fin 2)]) ⟶
    (p₀.comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F ht))
  (θ₁ : G.comp (framedRestrict k H ![(1 : Fin 2)]) ⟶
    (p₁.comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F ht))

include A₀ A₁ A₂ h₀ h₁ θ₀ θ₁ in
/-- The crystals on the second step when its discs have charts. -/
theorem nonempty_rootedCrystals_secondStep_iso_of_charts
    {D : Z.toBasedCategory ⥤ᵇ (localFibre hL (FactorisationOperation.identity
      (heckeColour.{u} 0))).toBasedCategory}
    (hD : D = actedDiscs hG hL (W.comp (rootedCurveTransport L (secondStep e)))) :
    Nonempty (rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd ⋙ crystalPullback D ≅
      crystalPullback (G.comp (lastPair k H))) := by
  obtain ⟨hx, o, ho, hf, hc⟩ :=
    exists_frames_secondStep hH 𝒜 F hG hL A₀ A₁ A₂ σ i₀ i₁ h₀ h₁ ht hD
  subst hD
  obtain ⟨hK, hc'⟩ := hasCanonicalDiscs_secondStep hH 𝒜 F hG hL A₀ A₁ A₂
    (hasCanonicalDiscs_of_modified hH 𝒜 F hG hL σ i₀)
    (hasCanonicalDiscs_of_modified hH 𝒜 F hG hL σ i₁)
  obtain ⟨e₁⟩ := nonempty_rootedCrystals_iso_of_isCanonical hH 𝒜 F hL _ hK hasOneLabel_identity
    startEnd hc'
  obtain ⟨φ⟩ := nonempty_loopsOf_hom hH 𝒜 F hasOneLabel_identity startEnd hK hx ho ht hf (G := G)
    fun z i hn => by
      obtain ⟨h, hz⟩ := hc z i hn
      rw [hz]
      fin_cases i
      · exact (map_loopTorsorClass_of_hom (θ₀.toNatTrans.app z) (θ₀.isHomLift' z) _ h).symm
      · exact (map_loopTorsorClass_of_hom (θ₁.toNatTrans.app z) (θ₁.isHomLift' z) _ h).symm
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  obtain ⟨e₂⟩ := (areNaturallyEquivalent_underlyingPullback_deRhamMap φ).nonempty_iso_hoFunctor
  exact ⟨e₁ ≪≫ e₂⟩

end Second

end Step

section Global

/-- Functors to crystals are isomorphic when they are so on a part that reaches all points smooth
locally. -/
theorem nonempty_iso_of_restriction {k : Type u} [Field k] [CharZero k] {Z : ClassicalPrestack k}
    {A : Type*} [Category* A] {P : ObjectProperty Z.obj} (hP : ∀ {a b : Z.obj}, (a ⟶ b) → P a → P b)
    (h : HoldsSmoothLocally P) {M N : A ⥤ Crystals Z}
    (i : M ⋙ crystalPullback (restrictPointsι Z P hP) ≅
      N ⋙ crystalPullback (restrictPointsι Z P hP)) : Nonempty (M ≅ N) := by
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  have : (crystalPullback (restrictPointsι Z P hP)).IsEquivalence :=
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_restrictPointsι hP h)
  exact ⟨((Functor.whiskeringRight A _ _).obj
    (crystalPullback (restrictPointsι Z P hP))).preimageIso i⟩

/-- Discs with charts exist on a part that reaches all points smooth locally. -/
theorem holdsSmoothLocally_chart {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ) {Z : ClassicalPrestack k}
    (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory) :
    HoldsSmoothLocally (X := Z) (fun z => hasSpinorChart 𝒜 F (K.obj z).1.chain) ∧
      ∀ {a b : Z.obj}, (a ⟶ b) → hasSpinorChart 𝒜 F (K.obj a).1.chain →
        hasSpinorChart 𝒜 F (K.obj b).1.chain :=
  ⟨holdsSmoothLocally_hasSpinorChart hH hρ hL K,
    fun f => chain_of_hom hL (hasSpinorChart_of_hom hH hρ) (K.map f)⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {m : ℕ} {e : Fin 1 → Fin (m + 1)}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
  (ht : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) t)

variable {Z : ClassicalPrestack k}
  (W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L (twoSteps.{u} e)).toBasedCategory)
  {p₀ p₁ : Z.toBasedCategory ⥤ᵇ
    ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory}
  (i₀ : W.comp (firstChain e L) ⟶
    p₀.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)))
  (i₁ : W.comp (rootedCurveTransport L (joinedStep e)) ⟶
    p₁.comp ((modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)))
  (q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start _)).obj (W.obj z))
  (h₀ : ∀ z, (q z ≫ (firstStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₀.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₀.obj z)).2)
  (h₁ : ∀ z, (q z ≫ (joinedStart L e).toNatTrans.app (W.obj z)) ≫
    (rootFunctor L (GlobalCut.start _)).map (i₁.toNatTrans.app z) =
      ((modifiedChain hH 𝒜 F hG σ hL).obj (p₁.obj z)).2)
  (G : Z.toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory)
  (θ₀ : G.comp (framedRestrict k H ![(0 : Fin 2)]) ⟶
    (p₀.comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F ht))
  (θ₁ : G.comp (framedRestrict k H ![(1 : Fin 2)]) ⟶
    (p₁.comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F ht))

include h₀ h₁ θ₀ θ₁

/-- The crystals on the second step, on a part where the discs have charts. -/
theorem nonempty_rootedCrystals_secondStep_iso_restrict {Y : ClassicalPrestack k}
    (J : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    (A₀ : HasChartedDiscs 𝒜 F hL χ hχ (J.comp W) (actedDrop.{u} e 0))
    (A₁ : HasChartedDiscs 𝒜 F hL χ hχ (J.comp W) (actedDrop.{u} e 1))
    (A₂ : HasChartedDiscs 𝒜 F hL χ hχ (J.comp (W.comp (firstPart e L))) (actedDrop.{u} e 2)) :
    Nonempty ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd ⋙
        crystalPullback (W.comp ((rootedCurveTransport L (secondStep e)).comp
          ((chainColour hG e).comp (discChain hL hG (m + 1)))))) ⋙ crystalPullback J ≅
      crystalPullback (G.comp (lastPair k H)) ⋙ crystalPullback J) := by
  have key := nonempty_rootedCrystals_secondStep_iso_of_charts hH 𝒜 F hG hL (W := J.comp W)
    A₀ A₁ A₂ σ (p₀ := J.comp p₀) (p₁ := J.comp p₁) (BasedCategory.whiskerLeft J i₀)
    (BasedCategory.whiskerLeft J i₁) (q := fun z => q (J.obj z)) (fun z => h₀ (J.obj z))
    (fun z => h₁ (J.obj z)) ht (J.comp G) (BasedCategory.whiskerLeft J θ₀)
    (BasedCategory.whiskerLeft J θ₁) (D := J.comp (W.comp
      ((rootedCurveTransport L (secondStep e)).comp ((chainColour hG e).comp
        (discChain hL hG (m + 1)))))) rfl
  have e : crystalPullback ((J.comp G).comp (lastPair k H)) =
      crystalPullback (G.comp (lastPair k H)) ⋙ crystalPullback J :=
    (congrArg crystalPullback (BasedFunctor.comp_assoc J G _)).trans (crystalPullback_comp J _)
  exact key.elim fun i => ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (crystalPullback_comp J _).symm) ≪≫ i ≪≫ eqToIso e⟩

/-- **Canonical roots are multiplicative** for bundles on the curve. -/
theorem nonempty_rootedCrystals_secondStep_iso :
    Nonempty (rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd ⋙
        crystalPullback (W.comp ((rootedCurveTransport L (secondStep e)).comp
          ((chainColour hG e).comp (discChain hL hG (m + 1))))) ≅
      crystalPullback (G.comp (lastPair k H))) := by
  obtain ⟨K₀, w₀, hw₀⟩ := exists_discMaps hG hL W (actedDrop e 0)
  obtain ⟨K₁, w₁, hw₁⟩ := exists_discMaps hG hL W (actedDrop e 1)
  obtain ⟨K₂, w₂, hw₂⟩ := exists_discMaps hG hL (W.comp (firstPart e L)) (actedDrop e 2)
  obtain ⟨h₀', g₀⟩ := holdsSmoothLocally_chart hH 𝒜 F hL (hasOneLabel_dropColour e 0) K₀
  obtain ⟨h₁', g₁⟩ := holdsSmoothLocally_chart hH 𝒜 F hL (hasOneLabel_dropColour e 1) K₁
  obtain ⟨h₂', g₂⟩ := holdsSmoothLocally_chart hH 𝒜 F hL (hasOneLabel_dropColour e 2) K₂
  have hJ := (h₀'.inf g₀ h₁').inf (fun f h => ⟨g₀ f h.1, g₁ f h.2⟩) h₂'
  have hP {a b : Z.obj} (f : a ⟶ b) (h : (hasSpinorChart 𝒜 F (K₀.obj a).1.chain ∧
      hasSpinorChart 𝒜 F (K₁.obj a).1.chain) ∧ hasSpinorChart 𝒜 F (K₂.obj a).1.chain) :
      (hasSpinorChart 𝒜 F (K₀.obj b).1.chain ∧ hasSpinorChart 𝒜 F (K₁.obj b).1.chain) ∧
        hasSpinorChart 𝒜 F (K₂.obj b).1.chain :=
    ⟨⟨g₀ f h.1.1, g₁ f h.1.2⟩, g₂ f h.2⟩
  let J := restrictPointsι Z _ hP
  exact (nonempty_rootedCrystals_secondStep_iso_restrict hH 𝒜 F hG σ hL ht W i₀ i₁ q h₀ h₁ G θ₀ θ₁ J
    ⟨J.comp K₀, Functor.whiskerLeft J.toFunctor w₀, fun z => hw₀ z.obj, fun z => z.property.1.1⟩
    ⟨J.comp K₁, Functor.whiskerLeft J.toFunctor w₁, fun z => hw₁ z.obj, fun z => z.property.1.2⟩
    ⟨J.comp K₂, Functor.whiskerLeft J.toFunctor w₂, fun z => hw₂ z.obj, fun z => z.property.2⟩).elim
      fun i => nonempty_iso_of_restriction hP hJ i

end Global

end SatakeTheory.MainEquivalence
