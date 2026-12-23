import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OneStepTransport
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleReadings
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.FamilyReading
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.TransportPush

/-!
# Arrows that keep chains, read at points

Chains over an operation on colours whose parts at the outputs have the same labels, nodes and runs
as these outputs are chains over the outputs: for example over the identification of labels of a
colour.  So arrows with universal values over such an operation are read, at any points of any
space, as coCartesian arrows.

## Main results

* `SatakeTheory.MainEquivalence.isBijectivePart_colourDiagonal`: the identification of labels.
* `SatakeTheory.MainEquivalence.isCoCartesianEdge_familyReading_of_isBijectivePart`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- **The points over the operation that identifies labels of a colour** are those at its output. -/
theorem isBijectivePart_colourDiagonal {n r : ℕ} {q : Fin (n + 1) → Fin (r + 1)}
    (hq : Function.Surjective q) (c : Fin 1) :
    IsBijectivePart (toOutputPosition (π := FactorisationOperad.toFinPtd)
      (Hom.points (colourDiagonal.{u + 1} q hq)) c) :=
  isBijectivePart_pushHom (σ := ComposableArrows.mk₁ (Hom.points (colourDiagonal.{u + 1} q hq)))
    fun i j _ _ => Subsingleton.elim (α := Fin 1) i j

/-- Parts at outputs, for any form of the identity of the output. -/
theorem isBijectivePart_of_toOutputPosition {Y Y' : FactorisationOperad.{u + 1}} {f : Y ⟶ Y'}
    {r : Fin (FactorisationOperad.toFinPtd.obj Y').card}
    (hf : IsBijectivePart (toOutputPosition (π := FactorisationOperad.toFinPtd) f r)) {g : Y' ⟶ Y'}
    (hg : g = 𝟙 Y') (o : (⟨Y, Y', f, r⟩ : FactorisationOperation.{u + 1}) ⟶ ⟨Y', Y', g, r⟩)
    (ho : o.pre = f) (ho' : o.post = 𝟙 Y') : IsBijectivePart o := by
  subst hg
  have h : o = toOutputPosition (π := FactorisationOperad.toFinPtd) f r :=
    Operation.Hom.ext ho ho'
  exact h ▸ hf

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **Inverse images to parts with the same labels, nodes and runs** are equivalences. -/
theorem isEquivalence_pullFunctor_of_isBijectivePart {n : ℕ}
    {σ : ComposableArrows FactorisationOperad.{u + 1} n}
    {x y : SubOperation FactorisationOperad.toFinPtd σ} {f : x ⟶ y}
    (hf : IsBijectivePart ((SubOperation.toOperation σ).map f))
    (T : PartTransport (pullback.fst _ _ ≫ automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) f) :
    (T.pullFunctor (moduleFamilyProj k)).IsEquivalence := by
  obtain ⟨hL, -⟩ := leftFibrations_chains (X := X) hH
  exact isEquivalence_pullFunctor_of_fibre (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (fun R _ =>
      isEquivalence_fiber_rootedTransport_of_isBijectivePart (invertible_runDet_chainPoint hH)
        (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
        (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
        (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
          isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) hf R) T

variable {D : Type (u + 1)} [Category.{0} D] {Ψ : D ⥤ FactorisationOperad.{u + 1}}
  {Z : SSet.{u + 1}} {b : Z ⟶ DGAlgebra k}
  {a : nerve (Operation (Ψ ⋙ FactorisationOperad.toFinPtd)) ⊗ Z ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hω : a ≫ pullback.fst _ _ ≫ automorphicPoints.toOperation k H X =
    fst _ _ ≫ nerveMap (Operation.along Ψ FactorisationOperad.toFinPtd))
  (hβ : a ≫ pullback.snd _ _ = snd _ _ ≫ b)

include hH in
/-- **Arrows with universal values over operations whose parts at the outputs are these outputs**
are read at any points as coCartesian arrows. -/
theorem isCoCartesianEdge_familyReading_of_isBijectivePart (hb : leftFibrations b)
    {e : (pullback (nerveMap Ψ) (correspondenceFamily.proj
      (pullback.fst _ _ ≫ automorphicPoints.toOperation k H X) (pullback.snd _ _)
        (moduleFamilyProj k))) _⦋1⦌}
    (he : IsUniversalEdge (pullback.fst _ _ ≫ automorphicPoints.toOperation k H X)
      (pullback.snd _ _) (moduleFamilyProj k) ((pullback.snd (nerveMap Ψ) _).app _ e))
    {c d : D} {f : c ⟶ d} (hf : (pullback.fst (nerveMap Ψ) _).app _ e = ComposableArrows.mk₁ f)
    (hp : ∀ r, IsBijectivePart (toOutputPosition (π := FactorisationOperad.toFinPtd) (Ψ.map f) r)) :
    IsCoCartesianEdge (constantFamily.proj b (moduleFamilyProj k))
      ((familyReading (moduleFamilyProj k) a hω hβ).app _ e) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW := leftFibrations_dgLift
    (leftFibrations_localPoints (leftFibrations_chains (X := X) hH).1)
  have hZ := leftFibrations_constantOperations hb
  have hu : IsUniversalEdge (constantOperations Z) (snd _ _ ≫ b) (moduleFamilyProj k)
      ((familyReading (moduleFamilyProj k) a hω hβ).app _ e) := by
    refine isUniversalEdge_span (allPositions (Ψ ⋙ FactorisationOperad.toFinPtd))
      (familyReading.points a) (familyReading.points_operation a hω)
      (familyReading.points_base a hβ) (isCoCartesianFamily_moduleFamilyProj k) hW hZ he hf
      fun r => Or.inr ⟨⟨constantTransport _ b, isEquivalence_constantTransport _ _⟩, ?_⟩
    obtain ⟨T⟩ := exists_partTransport hW ((SubOperation.span
      (allPositions (Ψ ⋙ FactorisationOperad.toFinPtd)) (ComposableArrows.mk₁ f)).map (pushHom r))
    exact ⟨T, isEquivalence_pullFunctor_of_isBijectivePart hH
      (isBijectivePart_of_toOutputPosition (hp r) (Ψ.map_id d) _ rfl (Ψ.map_id d)) T⟩
  have hc := (isSymmetricMonoidal_constantFamily hb hq hpart).isCoCartesianFibration
  exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hc _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_of_isUniversalEdge hZ hu))

end SatakeTheory.MainEquivalence

end
