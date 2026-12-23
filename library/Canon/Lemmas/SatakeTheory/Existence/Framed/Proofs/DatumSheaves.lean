import Canon.Lemmas.SatakeTheory.Existence.Framed.FramedSpace
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples

/-!
# Sheaves on the chains of modifications with an extra datum

Let a space over the local Hecke spaces be a datum on the chains, for a connected reductive group on
a smooth projective curve.  Then the sheaves on it are a coCartesian fibration over the operators,
over a tuple of colours they are the families of sheaves over its colours, and pullback from the
local Hecke spaces keeps coCartesian edges.

## Main definitions and results

* `SatakeTheory.datumSheaves g`: the sheaves, with `SatakeTheory.datumSheaves.fromChains`.
* `SatakeTheory.IsChainDatum.isCoCartesianFibration`
* `SatakeTheory.IsChainDatum.isCoCartesianEdge_fromChains`
* `SatakeTheory.IsChainDatum.hasTuples`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

section Sheaves

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {M : SSet.{u + 1}}
  (g : M ⟶ (automorphicPoints k H X).left)

/-- The sheaves on a space over the local Hecke spaces, over the operators. -/
abbrev datumSheaves : SSet.{u + 1} :=
  sheafFamily (g ≫ automorphicPoints.toOperation k H X) (g ≫ automorphicPoints.toAlgebras k H X)

/-- The projection to the operators. -/
abbrev datumSheaves.proj : datumSheaves g ⟶ nerve FactorisationOperad.{u + 1} :=
  sheafFamily.proj _ _

/-- Pullback of sheaves on the local Hecke spaces. -/
def datumSheaves.fromChains : localHeckeSheaves k H X ⟶ datumSheaves g :=
  sheafFamily.pullback g rfl rfl

/-- Pullback lies over the operators. -/
theorem datumSheaves.fromChains_proj : fromChains g ≫ proj g = sheafFamily.proj _ _ :=
  sheafFamily.pullback_proj _ _ _

end Sheaves

namespace IsChainDatum

section Lifts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {M : SSet.{u + 1}}
  {g : M ⟶ (automorphicPoints k H X).left} (hg : IsChainDatum g)

include hg

/-- The points of the space form a left fibration. -/
theorem leftFibrations_lift (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) :
    SSet.leftFibrations (lift (g ≫ automorphicPoints.toOperation k H X)
      (g ≫ automorphicPoints.toAlgebras k H X)) := by
  rw [← comp_lift]
  exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hg.leftFibrations
    (leftFibrations_localPoints hL)

/-- **The space lifts backwards** where the chains do, along maps of operations that keep steps and
labels. -/
theorem liftsBackwardsAlong {P : Arrow FactorisationOperation.{u + 1} → Prop}
    (hP : ∀ a, P a → KeepsFrames a.hom) (h : LiftsBackwardsAlong
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) P) :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd)
      (g ≫ automorphicPoints.toOperation k H X) (g ≫ automorphicPoints.toAlgebras k H X) P := by
  intro C θ hθ A w hw hA
  obtain ⟨l, hl₁, hlA, hlω, hla⟩ := h θ hθ A (w ≫ g)
    (by rw [Category.assoc, hw]) (by rw [hA, Category.assoc])
  have hc : IsConstantAlong g l := hg.isConstantAlong l
    (w ≫ g ≫ automorphicPoints.toAlgebras k H X) (fun y => by
      rw [hlω]
      exact (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 1 =>
        KeepsFrames c.hom) (arrowCylinder_component θ y)).mpr (hP _ (hθ y)))
    (hla.trans (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)))
  obtain ⟨l', hl', hl₁', hlA'⟩ := hc.exists_lift hg.leftFibrations hl₁.symm A.ι hlA
  exact ⟨l', hl₁', hlA', by rw [← hlω, ← hl', Category.assoc], by
    rw [← Category.assoc, hl', hla, Category.assoc]⟩

end Lifts

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {M : SSet.{u + 1}}
  {g : M ⟶ (automorphicPoints k H X).left} (hg : IsChainDatum g)

include hH hg

/-- **The dg points of the space lift backwards** along the parts of an operator that forgets
positions and keeps the colours of the others. -/
theorem liftsAlongParts {S T : FactorisationOperad.{u + 1}} {f : S ⟶ T}
    (hf : KeepsColours f) : LiftsAlongParts (π := FactorisationOperad.toFinPtd)
      (pullback.fst (g ≫ automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        g ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (g ≫ automorphicPoints.toAlgebras k H X) (toAnimated k))
      (ComposableArrows.mk₁ f) :=
  (LiftsBackwardsAlong.pullback (hg.liftsBackwardsAlong
    (fun _ ha => keepsFrames_of_keepsColours ha.1 ha.2)
    (liftsBackwardsAlong_automorphicPoints (exists_isStronglyCartesian_of_keepsColours hH
      (leftFibrations_chains hH).1))) _).mono fun _ => keepsColours_of_isPartArrow hf

/-- **The sheaves are a coCartesian fibration** over the operators. -/
theorem isCoCartesianFibration : IsCoCartesianFibration (datumSheaves.proj g) :=
  isCoCartesianFibration_of_isConstantOver rfl rfl _
    (hg.leftFibrations_lift (leftFibrations_chains hH).1) hg.leftFibrations
    _ _ (isPullback_localChains k H X)
    (fun f hf => hg.isConstantOver (keepsFrames_of_post_eq_id f hf))
    (hasAdjointablePush_of_reductive hH) colourSteps
    (fun _ _ f => multiplicativeClosure_colourSteps f)
    fun _ hσ d => hasChangedPosition_of_colourSteps hH hσ d

/-- **Pullback keeps coCartesian edges.** -/
theorem isCoCartesianEdge_fromChains {e : (localHeckeSheaves k H X) _⦋1⦌}
    (he : IsCoCartesianEdge (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) e) :
    IsCoCartesianEdge (datumSheaves.proj g) ((datumSheaves.fromChains g).app _ e) := by
  have hL := leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1
  have hM := hg.leftFibrations_lift (leftFibrations_chains (X := X) hH).1
  let σ : ComposableArrows FactorisationOperad.{u + 1} 1 := e.1
  have hc : ∀ c, KeepsFrames ((SubOperation.toOperation σ).map (pushHom c)) := fun c =>
    keepsFrames_of_post_eq_id _ (σ.map_id 1)
  have hU := hasUniversalPushes_of_isConstantOver (g := 𝟙 _) (Category.id_comp _)
    (Category.id_comp _) hL hL (isChainDatum_id k H X).leftFibrations
    (hasAdjointablePush_of_reductive hH e.1) fun c => (isChainDatum_id k H X).isConstantOver (hc c)
  refine (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (hg.isCoCartesianFibration hH) _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge
      (leftFibrations_dgLift hM) ?_))
  exact isUniversalEdge_pullback rfl rfl _ hM hg.leftFibrations
    (isPullback_dgPointsOverMap _ _).flip _ (pullback.lift_snd _ _ _)
    (hasAdjointablePush_of_reductive hH e.1) (fun c => hg.isConstantOver (hc c))
    (isUniversalEdge_of_isCoCartesianEdge (leftFibrations_dgLift hL) hU he)

/-- **The sheaves over a tuple of colours** are the families of those over the single colours. -/
theorem hasTuples : HasTuples (indexFunctor (datumSheaves.proj g)) := by
  have hq := hg.isCoCartesianFibration hH
  have := hq.1
  exact hasTuples_indexFunctor hq fun S =>
    hasProductFibre_sheafFamily
      (leftFibrations_dgLift (hg.leftFibrations_lift (leftFibrations_chains hH).1))
      (fun b => hg.liftsAlongParts hH (keepsColours_positionMap S b)) hq

end IsChainDatum

end SatakeTheory

end
