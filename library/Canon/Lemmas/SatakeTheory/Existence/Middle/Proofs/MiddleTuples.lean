import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.KernelEdges
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourLifts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.SheafTuples

/-!
# Crystals on the chains and sheaves on the middle spaces over tuples of colours

For a connected reductive group on a smooth projective curve the middle spaces lift backwards where
the chains of modifications do.  So the sheaves on them over a tuple of colours are the families of
sheaves over its colours, as are all crystals on the chains, whose pullback to the middle spaces
keeps coCartesian edges.

## Main results

* `SatakeTheory.isCoCartesianFibration_localHeckeSheaves`: the crystals on the chains.
* `SatakeTheory.isUniversalLocalEdge_of_isCoCartesianEdge`: their coCartesian edges.
* `SatakeTheory.isCoCartesianEdge_fromChains_app`: their pullback to the middle spaces.
* `SatakeTheory.hasSheafTuples_localHeckeSheaves`, `SatakeTheory.hasSheafTuples_middleSheaves`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- The identity is constant along every homotopy. -/
theorem isConstantAlong_id {K W : SSet.{u}} (L : K ⊗ Δ[1] ⟶ W) : IsConstantAlong (𝟙 W) L :=
  ⟨K, 𝟙 K, L, by
    rw [id_whiskerRight]
    exact IsPullback.id_vert L⟩

section Lifts

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (W : Prestack k)

/-- **The middle spaces lift backwards** where the chains do, along maps of operations that keep the
output. -/
theorem liftsBackwardsAlong_middleSpace {P : Arrow FactorisationOperation.{u + 1} → Prop}
    (hP : ∀ a, P a → KeepsOutput a.hom) (h : LiftsBackwardsAlong
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) P) :
    LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd)
      (middleSpace.toOperation k H (spectralSpace X W))
      (middleSpace.toAlgebras k H (spectralSpace X W)) P := by
  intro C θ hθ A w hw hA
  obtain ⟨l, hl₁, hlA, hlω, hla⟩ := h θ hθ A (w ≫ middleSpace.toChains k H (spectralSpace X W))
    (by rw [Category.assoc, hw]) (by rw [hA, Category.assoc])
  have e := automorphicPoints.toTuples_hom k H X
  have h₁ : (l ≫ automorphicPoints.toTuples k H X) ≫ (operationTuples X).hom ≫ fst _ _ =
      nerveArrowCylinder θ := by
    rw [Category.assoc, ← Category.assoc (automorphicPoints.toTuples k H X), e]
    exact hlω
  have h₂ : (l ≫ automorphicPoints.toTuples k H X) ≫ operationTuples.toAlgebras X =
      fst _ _ ≫ w ≫ middleSpace.toAlgebras k H (spectralSpace X W) := by
    rw [Category.assoc, ← Category.assoc (automorphicPoints.toTuples k H X), e]
    exact hla.trans (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _))
  have hc : IsConstantAlong (middleSpace.toChains k H (spectralSpace X W)) l :=
    .of_isPullback (IsPullback.of_hasPullback _ _) (isConstantAlong_spectralSpace_of_forall
      (fun y => by
        rw [h₁]
        exact (congrArg (fun c : ComposableArrows FactorisationOperation.{u + 1} 1 =>
          KeepsOutput c.hom) (arrowCylinder_component θ y)).mpr (hP _ (hθ y))) h₂ W)
  obtain ⟨l', hl', hl₁', hlA'⟩ := hc.exists_lift (leftFibrations_toChains k H X W) hl₁.symm A.ι hlA
  exact ⟨l', hl₁', hlA', by rw [← hlω, ← hl', Category.assoc], by
    rw [← Category.assoc, hl', hla, Category.assoc]⟩

end Lifts

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k)

include hH

/-- **The dg points of the middle spaces lift backwards** along the parts of an operator that
forgets positions and keeps the colours of the others. -/
theorem liftsAlongParts_middleSpace {S T : FactorisationOperad.{u + 1}} {f : S ⟶ T}
    (hf : KeepsColours f) : LiftsAlongParts (π := FactorisationOperad.toFinPtd)
      (pullback.fst (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k) ≫
        middleSpace.toOperation k H (spectralSpace X W))
      (pullback.snd (middleSpace.toAlgebras k H (spectralSpace X W)) (toAnimated k))
      (ComposableArrows.mk₁ f) :=
  (LiftsBackwardsAlong.pullback (liftsBackwardsAlong_middleSpace W (fun a ha =>
      ⟨(ha.2.keepsLabelsAt a.hom.map_root).bijective, (ha.2.keepsLabelsAt a.hom.map_root).isHecke⟩)
    (liftsBackwardsAlong_automorphicPoints (exists_isStronglyCartesian_of_keepsColours hH
      (leftFibrations_chains hH).1))) _).mono fun _ => keepsColours_of_isPartArrow hf

/-- **All crystals on the local Hecke spaces are a coCartesian fibration** over the operators, for a
connected reductive group. -/
theorem isCoCartesianFibration_localHeckeSheaves : IsCoCartesianFibration
    (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) :=
  isCoCartesianFibration_of_isConstantOver (g := 𝟙 _) (Category.id_comp _) (Category.id_comp _)
    (leftFibrations_localPoints (leftFibrations_chains hH).1)
    (leftFibrations_localPoints (leftFibrations_chains hH).1)
    (MorphismProperty.rlp_of_isIso _ (𝟙 _)) _ _ (isPullback_localChains k H X)
    (fun _ _ => fun _ L _ _ _ => isConstantAlong_id L)
    (hasAdjointablePush_of_reductive hH) colourSteps
    (fun _ _ f => multiplicativeClosure_colourSteps f)
    fun _ hσ d => hasChangedPosition_of_colourSteps hH hσ d

/-- The crystals on the local Hecke spaces are a quasicategory. -/
theorem quasicategory_localHeckeSheaves : Quasicategory (localHeckeSheaves k H X) :=
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  quasicategory_of_innerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))

/-- **CoCartesian edges of crystals** on the local Hecke spaces have universal values. -/
theorem isUniversalLocalEdge_of_isCoCartesianEdge {e : (localHeckeSheaves k H X) _⦋1⦌}
    (he : IsCoCartesianEdge (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) e) : IsUniversalLocalEdge k H X e := by
  have hL := leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1
  exact isUniversalEdge_of_isCoCartesianEdge (leftFibrations_dgLift hL)
    (hasUniversalPushes_of_isConstantOver (g := 𝟙 _) (Category.id_comp _) (Category.id_comp _) hL hL
      (MorphismProperty.rlp_of_isIso _ (𝟙 _)) (hasAdjointablePush_of_reductive hH e.1)
        fun _ => fun _ L _ _ _ => isConstantAlong_id L) he

/-- **Pullback of crystals to the middle spaces keeps coCartesian edges.** -/
theorem isCoCartesianEdge_fromChains_app {e : (localHeckeSheaves k H X) _⦋1⦌}
    (he : IsCoCartesianEdge (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) e) :
    IsCoCartesianEdge (middleSheaves.proj k H (spectralSpace X W))
      ((middleSheaves.fromChains k H (spectralSpace X W)).app _ e) :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge (isCoCartesianFibration_middleSheaves hH W) _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge
      (leftFibrations_dgLift (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1))
        (isUniversalEdge_fromChains hH W (isUniversalLocalEdge_of_isCoCartesianEdge hH he))))

/-- **The crystals on the chains over a tuple of colours** are families of those over the single
colours. -/
theorem hasSheafTuples_localHeckeSheaves : HasSheafTuples (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) where
  leftFibrations := leftFibrations_localPoints (leftFibrations_chains hH).1
  liftsAlongParts S b :=
    liftsAlongParts_localPoints hH (leftFibrations_chains hH).1 (keepsColours_positionMap S b)
  isCoCartesianFibration := isCoCartesianFibration_localHeckeSheaves hH

/-- Their homotopy category has tuples. -/
theorem hasTuples_localHeckeSheaves : HasTuples (indexFunctor
    (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) :=
  (hasSheafTuples_localHeckeSheaves hH).hasTuples

/-- **The sheaves on the middle spaces over a tuple of colours** are families of those over the
single colours. -/
theorem hasSheafTuples_middleSheaves :
    HasSheafTuples (middleSpace.toOperation k H (spectralSpace X W))
      (middleSpace.toAlgebras k H (spectralSpace X W)) where
  leftFibrations := leftFibrations_middleSpace W (leftFibrations_chains hH).1
  liftsAlongParts S b := liftsAlongParts_middleSpace hH W (keepsColours_positionMap S b)
  isCoCartesianFibration := isCoCartesianFibration_middleSheaves hH W

/-- Their homotopy category has tuples. -/
theorem hasTuples_middleSheaves :
    HasTuples (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) :=
  (hasSheafTuples_middleSheaves hH W).hasTuples

end SatakeTheory
