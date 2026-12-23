import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.MainEquivalence.Isogeny.AutomorphicPullback

/-!
# Sheaves on the automorphic spaces along a functor of chains

A functor from the chains of Hecke actions of one group to those of another, over the operations and
the algebras, gives a map of the automorphic spaces, along which sheaves pull back.

## Main definitions

* `MainEquivalence.globalAutomorphicMap`: the map of the automorphic spaces.
* `MainEquivalence.globalHeckePullback`: pullback of sheaves.
* `MainEquivalence.KeepsNegations`: the functor keeps changes of the signs of the roots.

## Main results

* `MainEquivalence.isHalfTwistedOnCurve_globalHeckePullback`: then sheaves that are half-twisted on
  the curve pull back to such sheaves.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement InfinityCat Simplicial DerivedGeometry

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {hχ₁ : IsDetRatio χ₁} {χ₂ : RatioFamily.{u, u + 1} L₂}
  {hχ₂ : IsDetRatio χ₂} {Φ : HeckeChain χ₁ hχ₁ ⥤ HeckeChain χ₂ hχ₂}
  (hΦ : Φ ⋙ HeckeChain.toBase χ₂ hχ₂ = HeckeChain.toBase χ₁ hχ₁)

/-- The map of the automorphic spaces of a functor of chains. -/
def globalAutomorphicMap :
    (globalAutomorphicPoints χ₁ hχ₁).left ⟶ (globalAutomorphicPoints χ₂ hχ₂).left :=
  pullback.lift (pullback.fst _ _) (globalAutomorphicPoints.toChains χ₁ hχ₁ ≫ nerveMap Φ) (by
    have h : nerveMap Φ ≫ nerveMap (HeckeChain.toBase χ₂ hχ₂) =
      nerveMap (HeckeChain.toBase χ₁ hχ₁) := congrArg nerveMap hΦ
    rw [Category.assoc, h]
    exact pullback.condition)

theorem globalAutomorphicMap_hom : globalAutomorphicMap hΦ ≫ (globalAutomorphicPoints χ₂ hχ₂).hom =
    (globalAutomorphicPoints χ₁ hχ₁).hom :=
  pullback.lift_fst _ _ _

theorem globalAutomorphicMap_toAlgebras :
    globalAutomorphicMap hΦ ≫ globalAutomorphicPoints.toAlgebras χ₂ hχ₂ =
      globalAutomorphicPoints.toAlgebras χ₁ hχ₁ :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) (globalAutomorphicMap_hom hΦ))

theorem globalAutomorphicMap_operations :
    dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ) ≫
      globalOperations χ₂ hχ₂ = globalOperations χ₁ hχ₁ := by
  rw [dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ fst _ _) (globalAutomorphicMap_hom hΦ)))

/-- A functor of chains keeps changes of the signs of the roots. -/
def KeepsNegations (Φ : HeckeChain χ₁ hχ₁ ⥤ HeckeChain χ₂ hχ₂) : Prop :=
  ∀ {A : RootedGlobalChain.{u, u + 1} L₁} (f : A ⟶ A), RootedGlobalChain.IsNegation f →
    ∃ (B : RootedGlobalChain.{u, u + 1} L₂) (g : B ⟶ B), RootedGlobalChain.IsNegation g ∧
      ComposableArrows.mk₁ (Φ.map ((Collage.inclLeft (P := partMaps χ₁ hχ₁)).map f)) =
        ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ₂ hχ₂)).map g)

/-- Loops that change the signs of the roots are kept. -/
theorem isGlobalNegationLoop_map (hn : KeepsNegations Φ)
    {e : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ₁ hχ₁)) _⦋1⦌}
    (he : IsGlobalNegationLoop χ₁ hχ₁ e) : IsGlobalNegationLoop χ₂ hχ₂ ((dgPointsOverMap
      (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ)).app _ e) := by
  have h₁ := simplex_app_app (pullback.lift_fst _ _ _ :
    dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ) ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ globalAutomorphicMap hΦ) e
  have h₂ := simplex_app_app (pullback.lift_snd _ _ _ :
    dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ) ≫
      pullback.snd _ _ = pullback.snd _ _) e
  have h₃ := simplex_app_app (globalAutomorphicMap_hom hΦ)
    ((pullback.fst (globalAutomorphicPoints.toAlgebras χ₁ hχ₁) (toAnimated k)).app _ e)
  have h₄ := simplex_app_app (pullback.lift_snd _ _ _ : globalAutomorphicMap hΦ ≫
    globalAutomorphicPoints.toChains χ₂ hχ₂ = globalAutomorphicPoints.toChains χ₁ hχ₁ ≫ nerveMap Φ)
    ((pullback.fst (globalAutomorphicPoints.toAlgebras χ₁ hχ₁) (toAnimated k)).app _ e)
  have h₅ := (congrArg ((globalAutomorphicPoints χ₂ hχ₂).hom.app _) h₁).trans h₃
  obtain ⟨e₁, e₂, A, f, hf, e₃⟩ := he
  obtain ⟨B, g, hg, e₄⟩ := hn f hf
  exact ⟨h₅.trans (e₁.trans (congrArg (fun t => SimplicialObject.σ
      (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) 0
        (SimplicialObject.δ (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) 1 t)) h₅.symm)),
    h₂.trans (e₂.trans (congrArg (fun t => SimplicialObject.σ (DGAlgebra k) 0
      (SimplicialObject.δ (DGAlgebra k) 1 t)) h₂.symm)), B, g, hg,
    (congrArg ((globalAutomorphicPoints.toChains χ₂ hχ₂).app _) h₁).trans
      (h₄.trans ((congrArg ((nerveMap Φ).app _) e₃).trans ((nerveMap_app_mk₁ Φ _).trans e₄)))⟩

/-- **Pullback of sheaves on the automorphic spaces along a functor of chains.** -/
def globalHeckePullback : globalHeckeSheaves χ₂ hχ₂ ⟶ globalHeckeSheaves χ₁ hχ₁ :=
  correspondenceFamily.pullback (moduleFamilyProj k)
    (dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ))
    (globalAutomorphicMap_operations hΦ) (pullback.lift_snd _ _ _)

/-- A sheaf is half-twisted on the curve when it has negations at the loops that change the signs of
the roots. -/
theorem isHalfTwistedOnCurve_iff {x : (globalHeckeSheaves χ₁ hχ₁) _⦋0⦌} :
    IsHalfTwistedOnCurve χ₁ hχ₁ x ↔ HasEdgeValues (ω := globalOperations χ₁ hχ₁)
      (β := pullback.snd _ _) (p := moduleFamilyProj k) Prestack.IsNegationEdge
        {e | IsGlobalNegationLoop χ₁ hχ₁ e} x :=
  Iff.rfl

/-- It lies over the operators of Hecke actions. -/
theorem globalHeckePullback_proj : globalHeckePullback hΦ ≫ correspondenceFamily.proj _ _ _ =
    correspondenceFamily.proj (globalOperations χ₂ hχ₂) (pullback.snd _ _) (moduleFamilyProj k) :=
  correspondenceFamily.pullback_proj (moduleFamilyProj k)
    (dgPointsOverMap (globalAutomorphicMap hΦ) (globalAutomorphicMap_toAlgebras hΦ))
    (globalAutomorphicMap_operations hΦ) (pullback.lift_snd _ _ _)

/-- Sheaves that are half-twisted on the curve pull back to such sheaves. -/
theorem isHalfTwistedOnCurve_globalHeckePullback (hn : KeepsNegations Φ)
    {x : (globalHeckeSheaves χ₂ hχ₂) _⦋0⦌} (hx : IsHalfTwistedOnCurve χ₂ hχ₂ x) :
    IsHalfTwistedOnCurve χ₁ hχ₁ ((globalHeckePullback hΦ).app _ x) :=
  isHalfTwistedOnCurve_iff.2 ((isHalfTwistedOnCurve_iff.1 hx).pullback
    (globalAutomorphicMap_operations hΦ) (pullback.lift_snd _ _ _) fun _ =>
      isGlobalNegationLoop_map hΦ hn)

end MainEquivalence
