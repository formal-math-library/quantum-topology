import Canon.Lemmas.MainEquivalence.Isogeny.GlobalPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateFamily
import Canon.Lemmas.MainEquivalence.Kunneth.GlobalCoordinateMaps
import Canon.Lemmas.MainEquivalence.Kunneth.HeckeBundles

/-!
# Half-twisted sheaves on the chains of a second group

Chains of Hecke actions of one group with a point of affine space give chains of another group, with
the same square roots on the curve.  So loops that change the signs of the roots go to such loops,
and half-twisted sheaves pull back to half-twisted ones.

## Main results

* `MainEquivalence.isHalfTwistedDatum_heckeBundleFunctor`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SatakeTheory CartesianMonoidalCategory ClassicalLanglands

noncomputable section

namespace MainEquivalence

section Functor

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {F : HeckeChain χ₁ hχ₁ ⥤ Type (u + 1)}
  {b : F.Elements ⥤ HeckeChain χ₂ hχ₂}
  (hb : b ⋙ HeckeChain.toBase χ₂ hχ₂ = CategoryOfElements.π F ⋙ HeckeChain.toBase χ₁ hχ₁)
  (hn : ∀ (c : ComposableArrows F.Elements 1) {A : RootedGlobalChain.{u, u + 1} L₁} (f : A ⟶ A),
    RootedGlobalChain.IsNegation f → c ⋙ CategoryOfElements.π F =
      ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ₁ hχ₁)).map f) →
    ∃ (B : RootedGlobalChain.{u, u + 1} L₂) (g : B ⟶ B), RootedGlobalChain.IsNegation g ∧
      c ⋙ b = ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ₂ hχ₂)).map g))

include hn in
/-- Loops that change the signs of the roots are kept by maps of chains with a datum that keep
changes of the signs. -/
theorem isGlobalNegationLoop_coordinateMap
    {e : (dgPointsOver ((nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).hom ≫
      globalAutomorphicPoints.toAlgebras χ₁ hχ₁)) _⦋1⦌}
    (he : IsGlobalNegationLoop χ₁ hχ₁ ((dgPointsOverMap (nerveElements _ F).hom rfl).app _ e)) :
    IsGlobalNegationLoop χ₂ hχ₂ ((dgPointsOverMap (globalCoordinateMap hb)
      (globalCoordinateMap_toAlgebras hb)).app _ e) := by
  let g := (nerveElements (globalAutomorphicPoints.toChains χ₁ hχ₁) F).hom
  let y := (pullback.fst (g ≫ globalAutomorphicPoints.toAlgebras χ₁ hχ₁) (toAnimated k)).app _ e
  let c := (pullback.snd (globalAutomorphicPoints.toChains χ₁ hχ₁)
    (nerveMap (CategoryOfElements.π F))).app _ y
  have h₁ := simplex_app_app (pullback.lift_fst _ _ _ :
    dgPointsOverMap g rfl ≫ pullback.fst _ _ = pullback.fst _ _ ≫ g) e
  have h₂ := simplex_app_app (pullback.lift_snd _ _ _ :
    dgPointsOverMap g rfl ≫ pullback.snd _ _ = pullback.snd _ _) e
  have k₁ := simplex_app_app (pullback.lift_fst _ _ _ :
    dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb) ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ globalCoordinateMap hb) e
  have k₂ := simplex_app_app (pullback.lift_snd _ _ _ :
    dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb) ≫
      pullback.snd _ _ = pullback.snd _ _) e
  have k₃ := simplex_app_app (globalCoordinateMap_hom hb) y
  have k₄ := simplex_app_app (globalCoordinateMap_toChains hb) y
  obtain ⟨e₁, e₂, A, f, hf, e₃⟩ := he
  have e₄ : c ⋙ CategoryOfElements.π F =
      ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ₁ hχ₁)).map f) :=
    (simplex_app_app (pullback.condition (f := globalAutomorphicPoints.toChains χ₁ hχ₁)
      (g := nerveMap (CategoryOfElements.π F))).symm y).trans
        ((congrArg ((globalAutomorphicPoints.toChains χ₁ hχ₁).app _) h₁).symm.trans e₃)
  obtain ⟨B, n, hn, e₅⟩ := hn c f hf e₄
  have e₆ := ((congrArg ((globalAutomorphicPoints χ₂ hχ₂).hom.app _) k₁).trans k₃).trans
    (congrArg ((globalAutomorphicPoints χ₁ hχ₁).hom.app _) h₁).symm
  exact ⟨e₆.trans (e₁.trans (congrArg (fun t => SimplicialObject.σ
      (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) 0
        (SimplicialObject.δ (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) 1 t)) e₆.symm)),
    (k₂.trans h₂.symm).trans (e₂.trans (congrArg (fun t => SimplicialObject.σ (DGAlgebra k) 0
      (SimplicialObject.δ (DGAlgebra k) 1 t)) (k₂.trans h₂.symm).symm)), B, n, hn,
    (congrArg ((globalAutomorphicPoints.toChains χ₂ hχ₂).app _) k₁).trans (k₄.trans e₅)⟩

end Functor

section Bundles

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}

/-- A change of the signs of the roots of a chain on the curve is one for the second group. -/
theorem CurveBundles.isNegation_rootedMap (ℓ : LineExtension 𝓔 L₁ L₂)
    {A : RootedGlobalChain.{u, u + 1} L₁} {a : R ⟶ A.chain.algebra} (T : CurveBundles 𝓔 A.chain a)
    {f : A ⟶ A} (hf : RootedGlobalChain.IsNegation f)
    (h : a ≫ (RootedGlobalChain.Hom.chain f).map = a) :
    RootedGlobalChain.IsNegation (A := T.rootedChain ℓ) (T.rootedMap ℓ T f h) := by
  refine ⟨?_, fun {D c} h e x => ?_⟩
  · have key : ∀ (φ : GlobalChain.Hom A.chain A.chain) (_ : φ = GlobalChain.Hom.id A.chain)
        (hφ : a ≫ φ.map = a), T.map T φ hφ = GlobalChain.Hom.id T.chain := by
      rintro _ rfl hφ
      exact T.map_id hφ
    exact key _ hf.1 h
  · subst e
    exact hf.2 h rfl x

end Bundles

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {ℓ : LineExtension.{u, u + 1} 𝓔 L₁ L₂} {d : DetExtension.{u, u + 1} 𝓔}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {χ₂ : RatioFamily.{u, u + 1} L₂} (hχ₁ : IsDetRatio χ₁)
  (hχ₂ : IsDetRatio χ₂) (s : RatioRoot ℓ d χ₁ χ₂)

/-- The chains of the second group keep changes of the signs of the roots. -/
theorem exists_isNegation_heckeBundleFunctor
    (c : ComposableArrows (globalCoordinates χ₁ hχ₁ n).Elements 1)
    {A : RootedGlobalChain.{u, u + 1} L₁} (f : A ⟶ A) (hf : RootedGlobalChain.IsNegation f)
    (hc : c ⋙ CategoryOfElements.π _ =
      ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ₁ hχ₁)).map f)) :
    ∃ (B : RootedGlobalChain.{u, u + 1} L₂) (g : B ⟶ B), RootedGlobalChain.IsNegation g ∧
      c ⋙ heckeBundleFunctor e hχ₁ hχ₂ s =
        ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ₂ hχ₂)).map g) := by
  obtain ⟨⟨a, z⟩, ⟨b, w⟩, v, rfl⟩ := ComposableArrows.mk₁_surjective c
  obtain rfl : a = Collage.left A := congrArg (fun t : ComposableArrows _ 1 => t.obj 0) hc
  obtain rfl : b = Collage.left A := congrArg (fun t : ComposableArrows _ 1 => t.obj 1) hc
  obtain ⟨f', hv⟩ := v
  obtain rfl : f' = f := eq_of_heq (congr_arg_heq (fun t : ComposableArrows _ 1 => t.hom) hc)
  obtain rfl : z = w := by
    have h : 𝟙 A.chain.algebra = (RootedGlobalChain.Hom.chain f').map :=
      congrArg GlobalChain.Hom.map hf.1.symm
    exact (congrArg (fun t => (affineCoordinates k n).map t z) h).trans hv
  let F := curveBundleFunctor e ℓ
  let x : (curveCoordinates L₁ n).Elements := ⟨A, z⟩
  exact ⟨F.obj x, F.map (X := x) (Y := x) ⟨f', hv⟩, CurveBundles.isNegation_rootedMap ℓ _ hf _,
    ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)⟩

/-- **Half-twisted sheaves pull back to half-twisted sheaves** on the chains with a point of affine
space. -/
theorem isHalfTwistedDatum_heckeBundleFunctor {x : (globalHeckeSheaves χ₂ hχ₂) _⦋0⦌}
    (hx : IsHalfTwistedOnCurve χ₂ hχ₂ x) :
    have hb := heckeBundleFunctor_toBase e hχ₁ hχ₂ s
    IsHalfTwistedDatum (globalCoordinateSpace χ₁ hχ₁ n).hom
      ((correspondenceFamily.pullback (moduleFamilyProj k)
        (dgPointsOverMap (globalCoordinateMap hb) (globalCoordinateMap_toAlgebras hb))
        (globalCoordinateMap_operations hb) (pullback.lift_snd _ _ _)).app _ x) :=
  HasEdgeValues.pullback (N' := {l | IsGlobalNegationLoop χ₁ hχ₁
      ((dgPointsOverMap (globalCoordinateSpace χ₁ hχ₁ n).hom rfl).app _ l)})
    (isHalfTwistedOnCurve_iff.1 hx) _ _ fun _ =>
      isGlobalNegationLoop_coordinateMap _ (exists_isNegation_heckeBundleFunctor e hχ₁ hχ₂ s)

end MainEquivalence
