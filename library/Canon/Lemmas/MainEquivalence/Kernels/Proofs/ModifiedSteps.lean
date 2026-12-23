import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConstantPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedRoot
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairsOver

/-!
# Two changes of a bundle as chains of two steps

A bundle with a section on the disc at a rational point is changed by the points of the affine
Grassmannian there.  The changes by two points are the chains of two steps whose first bundle is
that of the two chains.  So the chains of one step that end in the changed bundle are the points of
the affine Grassmannian, too.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_twoChanges`: the changes by two points.
* `SatakeTheory.MainEquivalence.changeChain`: the chain of a change.
* `SatakeTheory.MainEquivalence.exists_modifiedSteps`: the chains that end in the changed bundle.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd prodLift
  FiberProductPoint elementsProj)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori

namespace SatakeTheory.MainEquivalence

/-- A common object under two. -/
private theorem exists_common_source {C : Type*} [Category* C] {b r r₀ r₁ s₀ s₁ : C} {f : r ⟶ r₀}
    {g : r ⟶ r₁} {θ : r₀ ⟶ r₁} {i₀ : r₀ ⟶ s₀} {i₁ : r₁ ⟶ s₁} {ε : s₀ ⟶ s₁} {β₀ : b ⟶ s₀}
    {β₁ : b ⟶ s₁} (hg : IsIso g) (hi : IsIso i₁) (hε : IsIso ε) (hf : f ≫ θ = g)
    (hβ : β₀ ≫ ε = β₁) (h : i₀ ≫ ε = θ ≫ i₁) :
    ∃ q : b ⟶ r, (q ≫ f) ≫ i₀ = β₀ ∧ (q ≫ g) ≫ i₁ = β₁ := by
  refine ⟨β₁ ≫ inv i₁ ≫ inv g, ?_, by simp⟩
  rw [← cancel_mono ε, hβ, Category.assoc, h, Category.assoc, reassoc_of% hf]
  simp

/-- Sides of a square after identities. -/
private theorem comp_eq_of_id {C : Type*} [Category* C] {a b c d d' : C} {f : a ⟶ b} {y : b ⟶ b}
    {g : b ⟶ c} {s : a ⟶ d} {t : d ⟶ d'} {z : d' ⟶ d'} {v : d' ⟶ c} (hy : y = 𝟙 b) (hz : z = 𝟙 d')
    (h : f ≫ y ≫ g = (s ≫ t) ≫ z ≫ v) : f ≫ g = s ≫ t ≫ v := by
  subst hy hz
  simpa using h

section Changes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u}
  {x : I → (testScheme (CommAlgCat.of k k) ⟶ X)} {B W W' C G : ClassicalPrestack k}
  {R : W.toBasedCategory ⥤ᵇ B.toBasedCategory} {R' : W'.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {Q : W.toBasedCategory ⥤ᵇ (pointsStack X I).toBasedCategory}
  {F J : W'.toBasedCategory ⥤ᵇ W.toBasedCategory} {f : R' ⟶ F.comp R} {g : R' ⟶ J.comp R}
  {θ : F.comp (prodLift R Q) ⟶ J.comp (prodLift R Q)} {b : B.obj}
  {Γ : (sliceTotal ((elementsProj W (Q.toFunctor ⋙ coyoneda.obj (op (groundPoint x)))).comp R)
    b).toBasedCategory ⥤ᵇ G.toBasedCategory}
  {M : (C.prod (sliceBase b)).toBasedCategory ⥤ᵇ (sliceTotal ((elementsProj W (Q.toFunctor ⋙
    coyoneda.obj (op (groundPoint x)))).comp R) b).toBasedCategory}
  {ι : C.toBasedCategory ⥤ᵇ G.toBasedCategory}

variable (C) in
/-- The first of two points, with the bundle. -/
abbrev firstPointOfPair (S : ClassicalPrestack k) : (C.prod (C.prod S)).toBasedCategory ⥤ᵇ
      (C.prod S).toBasedCategory :=
  prodLift (fiberProductFst _ _) ((fiberProductSnd _ _).comp (fiberProductSnd _ _))

/-- **The changes of a bundle by two points are chains of two steps.** -/
theorem exists_twoChanges
    (hθ : ∀ a, f.toNatTrans.app a ≫ FiberProductPoint.Hom.fst (θ.toNatTrans.app a) =
      g.toNatTrans.app a) (h : IsPointEquivalence (pairLift F J θ))
    (hE : IsPointEquivalence (prodLift (sliceMap _ b) Γ))
    (ν : M.comp (prodLift (sliceMap _ b) Γ) ⟶
      prodLift (fiberProductSnd _ _) ((fiberProductFst _ _).comp ι)) :
    ∃ K : (G.prod (C.prod (sliceBase b))).toBasedCategory ⥤ᵇ
        (fiberProduct J (M.comp ((elementsProj _ _).comp (elementsProj _ _)))).toBasedCategory,
      IsPointEquivalence K ∧ Nonempty (K.comp (fiberProductSnd _ _) ⟶ fiberProductSnd _ _) ∧
      ∃ (i₀ : (((timesMap ι _).comp K).comp (fiberProductFst _ _)).comp F ⟶
          (firstPointOfPair C _).comp (M.comp ((elementsProj _ _).comp (elementsProj _ _))))
        (i₁ : (((timesMap ι _).comp K).comp (fiberProductFst _ _)).comp J ⟶
          (fiberProductSnd _ _).comp (M.comp ((elementsProj _ _).comp (elementsProj _ _)))), ∀ z,
        ∃ q : b ⟶ R'.obj ((((timesMap ι _).comp K).comp (fiberProductFst _ _)).obj z),
          (q ≫ f.toNatTrans.app _) ≫ R.map (i₀.toNatTrans.app z) =
            (M.obj ((firstPointOfPair C _).obj z)).2 ∧
          (q ≫ g.toNatTrans.app _) ≫ R.map (i₁.toNatTrans.app z) =
            (M.obj (FiberProductPoint.snd z)).2 := by
  obtain ⟨K, hK, hν, hK'⟩ :=
    exists_pairs_over_slice h (isPointEquivalence_pairLift_constant x R Q b) hE M
  refine ⟨K, hK, hν, ?_⟩
  let νB := BasedCategory.whiskerRight ν (fiberProductFst _ _)
  let νΓ := BasedCategory.whiskerRight ν (fiberProductSnd _ _)
  let p₀ := firstPointOfPair C (sliceBase b)
  let S := sliceMap ((elementsProj W (Q.toFunctor ⋙ coyoneda.obj (op (groundPoint x)))).comp R) b
  let t := fiberProductSnd C.toFinal (C.prod (sliceBase b)).toFinal
  let ε : (p₀.comp M).comp S ⟶ t.comp (M.comp S) :=
    BasedCategory.whiskerLeft p₀ νB ≫ invTransformation (BasedCategory.whiskerLeft t νB)
  let β : timesMap ι _ ⟶ prodLift ((p₀.comp M).comp Γ) t :=
    invTransformation (prodLiftMap (BasedCategory.whiskerLeft p₀ νΓ) (𝟙 t))
  obtain ⟨i, j, hw⟩ := hK' (p₀.comp M) t ε _ β
  let mc : (C.prod (sliceBase b)).toBasedCategory ⥤ᵇ W.toBasedCategory :=
    M.comp ((elementsProj _ _).comp (elementsProj _ _))
  let i₁ := BasedCategory.whiskerLeft ((timesMap ι _).comp K) (pairTransformation J mc) ≫
    BasedCategory.whiskerRight j mc
  refine ⟨i, i₁, fun z => ?_⟩
  let w := FiberProductPoint.fst (K.obj ((timesMap ι _).obj z))
  let εz : R.obj (mc.obj (p₀.obj z)) ⟶ R.obj (mc.obj (t.obj z)) := (ε.toNatTrans.app z).1
  have hε : IsIso εz :=
    have := isIso_transformation_app ε z
    (elementsProj B (coyoneda.obj (op b))).toFunctor.map_isIso (ε.toNatTrans.app z)
  have hi₁ : IsIso (R.map (i₁.toNatTrans.app z)) :=
    have := isIso_transformation_app i₁ z
    R.toFunctor.map_isIso (i₁.toNatTrans.app z)
  have hz : R.map (i.toNatTrans.app z) ≫ εz =
      FiberProductPoint.Hom.fst (θ.toNatTrans.app w) ≫ R.map (i₁.toNatTrans.app z) := by
    have h₁ := congrArg FiberProductPoint.Hom.fst (hw z)
    have h₂ := comp_eq_of_id (fst_inv_constantAt x R _ _) (fst_inv_constantAt x R _ _) h₁
    exact h₂.trans (congrArg (FiberProductPoint.Hom.fst (θ.toNatTrans.app w) ≫ ·)
      (R.map_comp _ _).symm)
  exact exists_common_source (isIso_transformation_app g w) hi₁ hε (hθ w) (ε.toNatTrans.app z).2 hz

end Changes

section Modified

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {e : Fin 1 → Fin (0 + 1)}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- The chain of a bundle and its change by a point of the affine Grassmannian. -/
abbrev changeChain : ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b)).toBasedCategory ⥤ᵇ
    (actionFibre L e).toBasedCategory :=
  (modifiedChain hH 𝒜 F hG σ hL).comp (sliceChains L e x b)

/-- **The chains with the last bundle of a changed one** are the points of the affine Grassmannian,
and those with a canonical root are the second steps of the changes by two points. -/
theorem exists_modifiedSteps :
    ∃ V : ((grassmannianGerbeAt (H := H) (x ⟨e 0⟩)).prod
          ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod (sliceBase b))).toBasedCategory ⥤ᵇ
        (fiberProduct (lastTuple L e)
          ((changeChain hH 𝒜 F hG σ hL).comp (lastTuple L e))).toBasedCategory,
      IsPointEquivalence V ∧ Nonempty (V.comp (fiberProductSnd _ _) ⟶ fiberProductSnd _ _) ∧
      ∃ (W : ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod ((canonicalFibre hH 𝒜 F (x ⟨e 0⟩)).prod
          (sliceBase b))).toBasedCategory ⥤ᵇ (rootedCurveFibre L (twoSteps.{u} e)).toBasedCategory)
        (_ : W.comp (rootedCurveTransport L (secondStep e)) ⟶
          ((timesMap (canonicalFibreι hH 𝒜 F (x ⟨e 0⟩)) _).comp V).comp (fiberProductFst _ _))
        (i₀ : W.comp (firstChain e L) ⟶ (firstPointOfPair _ _).comp (changeChain hH 𝒜 F hG σ hL))
        (i₁ : W.comp (rootedCurveTransport L (joinedStep e)) ⟶
          (fiberProductSnd _ _).comp (changeChain hH 𝒜 F hG σ hL))
        (q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start _)).obj (W.obj z)),
        (∀ z, (q z ≫ (firstStart L e).toNatTrans.app (W.obj z)) ≫
          (rootFunctor L (GlobalCut.start _)).map (i₀.toNatTrans.app z) =
            ((modifiedChain hH 𝒜 F hG σ hL).obj ((firstPointOfPair _ _).obj z)).2) ∧
        ∀ z, (q z ≫ (joinedStart L e).toNatTrans.app (W.obj z)) ≫
          (rootFunctor L (GlobalCut.start _)).map (i₁.toNatTrans.app z) =
            ((modifiedChain hH 𝒜 F hG σ hL).obj ((fiberProductSnd _ _).obj z)).2 := by
  obtain ⟨θ, hθ, h⟩ := exists_firstPair L e
  obtain ⟨θ', h'⟩ := exists_lastPair L e
  obtain ⟨K, hK, hν, i₀, i₁, hq⟩ := exists_twoChanges hθ h (isPointEquivalence_slice hG σ hH hL)
    (nonempty_modifiedChain_hom hH 𝒜 F hG σ hL).some
  choose q h₀ h₁ using hq
  exact ⟨K.comp (pairOverMap θ' (changeChain hH 𝒜 F hG σ hL)),
    hK.comp (isPointEquivalence_pairOverMap _ h'), hν, _, 𝟙 _, i₀, i₁, q, h₀, h₁⟩

end Modified

end SatakeTheory.MainEquivalence

end
