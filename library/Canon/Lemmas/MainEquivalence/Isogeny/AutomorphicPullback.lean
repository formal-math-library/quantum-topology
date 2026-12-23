import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.MainEquivalence.Isogeny.EdgeValues
import Canon.Lemmas.MainEquivalence.Isogeny.RootedChains

/-!
# Half-twisted crystals on the local Hecke spaces along an isogeny

An isogeny of groups maps the local Hecke spaces with roots of the first to those of the second, so
the half-twisted crystals pull back, as families over the operators.

## Main definitions

* `MainEquivalence.automorphicMap`: the map of the local Hecke spaces.
* `MainEquivalence.localHeckePullback`: pullback of crystals.
* `MainEquivalence.isogenyPullback`: pullback of half-twisted crystals.

## Main results

* `MainEquivalence.isHalfTwisted_localHeckePullback`: half-twisted crystals stay half-twisted.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement InfinityCat Simplicial DerivedGeometry

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- The operation and the algebra are kept. -/
theorem rootedFunctor_toBase :
    rootedFunctor hφ X ⋙ RootedChainPoint.toBase k H₂ X = RootedChainPoint.toBase k H₁ X :=
  rfl

/-- The map of the local Hecke spaces of an isogeny. -/
def automorphicMap : (automorphicPoints k H₁ X).left ⟶ (automorphicPoints k H₂ X).left :=
  pullback.lift (pullback.fst _ _)
    (automorphicPoints.toChains k H₁ X ≫ nerveMap (rootedFunctor hφ X)) (by
      rw [Category.assoc]
      exact pullback.condition)

theorem automorphicMap_hom :
    automorphicMap hφ X ≫ (automorphicPoints k H₂ X).hom = (automorphicPoints k H₁ X).hom :=
  pullback.lift_fst _ _ _

theorem automorphicMap_toAlgebras : automorphicMap hφ X ≫ automorphicPoints.toAlgebras k H₂ X =
    automorphicPoints.toAlgebras k H₁ X :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) (automorphicMap_hom hφ X))

variable {X} in
/-- Changes of the sign of a root are kept. -/
theorem isNegation_rootedFunctor {A : RootedChainPoint.{u, u + 1} k H₁ X} {f : A ⟶ A}
    (h : RootedChainPoint.IsNegation f) :
    RootedChainPoint.IsNegation ((rootedFunctor hφ X).map f) :=
  ⟨h.1, h.2.1, ((chainFunctor φ X).congr_map h.2.2.1).trans ((chainFunctor φ X).map_id A.chain),
    h.2.2.2⟩

variable {X} in
/-- Loops that change the sign of a root are kept. -/
theorem isNegationLoop_map (h : automorphicMap hφ X ≫ automorphicPoints.toAlgebras k H₂ X =
      automorphicPoints.toAlgebras k H₁ X)
    {e : (dgPointsOver (automorphicPoints.toAlgebras k H₁ X)) _⦋1⦌} (he : IsNegationLoop e) :
    IsNegationLoop ((dgPointsOverMap (automorphicMap hφ X) h).app _ e) := by
  have h₁ := simplex_app_app (pullback.lift_fst _ _ _ : dgPointsOverMap (automorphicMap hφ X) h ≫
    pullback.fst _ _ = pullback.fst _ _ ≫ automorphicMap hφ X) e
  have h₂ := simplex_app_app (pullback.lift_snd _ _ _ : dgPointsOverMap (automorphicMap hφ X) h ≫
    pullback.snd _ _ = pullback.snd _ _) e
  have h₃ := simplex_app_app (automorphicMap_hom hφ X)
    ((pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k)).app _ e)
  have h₄ := simplex_app_app (pullback.lift_snd _ _ _ : automorphicMap hφ X ≫
    automorphicPoints.toChains k H₂ X = automorphicPoints.toChains k H₁ X ≫
      nerveMap (rootedFunctor hφ X))
    ((pullback.fst (automorphicPoints.toAlgebras k H₁ X) (toAnimated k)).app _ e)
  have h₅ := (congrArg ((automorphicPoints k H₂ X).hom.app _) h₁).trans h₃
  obtain ⟨e₁, e₂, A, f, hf, e₃⟩ := he
  exact ⟨h₅.trans (e₁.trans (congrArg (fun t => SimplicialObject.σ
      (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) 0
        (SimplicialObject.δ (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) 1 t))
          h₅.symm)),
    h₂.trans (e₂.trans (congrArg (fun t => SimplicialObject.σ (DGAlgebra k) 0
      (SimplicialObject.δ (DGAlgebra k) 1 t)) h₂.symm)), (rootedFunctor hφ X).obj A,
    (rootedFunctor hφ X).map f, isNegation_rootedFunctor hφ hf,
    (congrArg ((automorphicPoints.toChains k H₂ X).app _) h₁).trans
      (h₄.trans ((congrArg ((nerveMap (rootedFunctor hφ X)).app _) e₃).trans
        (nerveMap_app_mk₁ (rootedFunctor hφ X) f)))⟩

variable [CharZero k]

/-- **Pullback of crystals on the local Hecke spaces along an isogeny.** -/
def localHeckePullback : localHeckeSheaves k H₂ X ⟶ localHeckeSheaves k H₁ X :=
  sheafFamily.pullback (automorphicMap hφ X)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) (automorphicMap_hom hφ X)))
    (automorphicMap_toAlgebras hφ X)

/-- A crystal is half-twisted when it has negations at the loops that change the sign of a root. -/
theorem isHalfTwisted_iff {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : (localHeckeSheaves k H X) _⦋0⦌} :
    IsHalfTwisted x ↔ HasEdgeValues (ω := pullback.fst (automorphicPoints.toAlgebras k H X)
      (toAnimated k) ≫ automorphicPoints.toOperation k H X) (β := pullback.snd _ _)
        (p := moduleFamilyProj k) Prestack.IsNegationEdge {e | IsNegationLoop e} x :=
  Iff.rfl

variable {X} in
/-- **Half-twisted crystals pull back to half-twisted ones.** -/
theorem isHalfTwisted_localHeckePullback {x : (localHeckeSheaves k H₂ X) _⦋0⦌}
    (hx : IsHalfTwisted x) : IsHalfTwisted ((localHeckePullback hφ X).app _ x) :=
  isHalfTwisted_iff.2 ((isHalfTwisted_iff.1 hx).pullback _ (pullback.lift_snd _ _ _) fun _ =>
    isNegationLoop_map hφ (automorphicMap_toAlgebras hφ X))

/-- **Pullback of half-twisted crystals on the local Hecke spaces along an isogeny.** -/
def isogenyPullback : (automorphicFamily k H₂ X : SSet.{u + 1}) ⟶ automorphicFamily k H₁ X :=
  SSet.Subcomplex.lift ((automorphicFamily k H₂ X).ι ≫ localHeckePullback hφ X)
    (range_le_fullSubcomplex _ fun x => isHalfTwisted_localHeckePullback hφ
      ((vertex_mem_fullSubcomplex_iff _).1 x.2))

/-- It lies over the operators. -/
theorem isogenyPullback_proj :
    isogenyPullback hφ X ≫ automorphicFamily.proj k H₁ X = automorphicFamily.proj k H₂ X :=
  rfl

end MainEquivalence
