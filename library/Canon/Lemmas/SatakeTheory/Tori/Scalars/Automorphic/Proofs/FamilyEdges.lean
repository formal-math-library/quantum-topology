import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ColourPoints
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Beside.Proofs.BaseOutputs
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanUniversal

/-!
# Universal values when scalars are colours

Reading sheaves over operators with a further label of the module as sheaves over the operators
whose scalars are colours keeps the edges with universal values at their outputs.

## Main results

* `SatakeTheory.isUniversalGlobalEdge_family`
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.Sections LanglandsSpectral
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

/-- The map of points over an operation with kept output is that of the change of spaces. -/
theorem keptPoints_eq_changeAt {O D : Type w} [Category.{0} O] [Category.{0} D] {F G : O ⥤ D}
    {π : D ⥤ FinPtd.{w}} (ι : PositionEmbedding G (F ⋙ π) π) {W : SSet.{w}}
    {ω : W ⟶ nerve (Operation π)} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω ⟶ W)
    (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along F π))
    (κ : KeptOperation ι) : keptPoints ι α hα κ = changeAt α hα κ :=
  pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} (c : ColourPoints χ hχ)

include hH in
/-- **Edges with universal values** go to such edges when scalars become colours. -/
theorem isUniversalGlobalEdge_family
    (hc : ∀ κ : ColourScalarOperation.{u}, κ.IsNoScalar → (sectionsFunctor (moduleFamilyProj k)
      (changeAt c.map c.map_operation κ) (changeAt_base c.map_base κ)).IsEquivalence)
    {e : (pullback (nerveMap furtherLabel) (globalProjection χ hχ)) _⦋1⦌}
    (he : IsUniversalGlobalEdge χ hχ ((pullback.snd _ (globalProjection χ hχ)).app _ e)) :
    IsUniversalGlobalEdge χ hχ (c.family.app _ e) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
  have hW := leftFibrations_globalOperations χ hχ hG
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hinv := invertible_runDet_chainPoint (X := X) hH
  have hpush := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D E} (h : RootSet.IsComap f.operation D E) => exists_runPushMap hH f h
  have hcomp := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' {a₁ a₂ a₃ b₁ b₂ b₃} =>
      isRunComposite_of_isRunPushed hH f (D₁ := D₁) (D₂ := D₂) (D₃ := D₃) (E₁ := E₁) (E₂ := E₂)
        (E₃ := E₃) h₁ h₂ h₃ h h' (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃)
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 :=
    (pullback.fst (nerveMap furtherLabel) (globalProjection χ hχ)).app _ e
  refine isUniversalEdge_span labelPositions c.map c.map_operation c.map_base
    (isCoCartesianFamily_moduleFamilyProj k) hW hW he (σ := σ) rfl fun o => ?_
  by_cases ho : ∃ i, (σ.obj 1).slot (Fin.cast (ScalarReading.positions_eq (σ.obj 1)) o) = .scalar i
  · obtain ⟨i, hi⟩ := ho
    obtain ⟨T⟩ := exists_partTransport hW (pushHom (σ := σ ⋙ asColours) o)
    obtain ⟨T'⟩ := exists_partTransport hW
      ((SubOperation.span labelPositions σ).map (pushHom (σ := σ ⋙ asColours) o))
    exact Or.inr ⟨⟨T, isEquivalence_pullFunctor_baseColour χ hχ
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) hinv hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp hG hi T⟩, T',
      isEquivalence_pullFunctor_scalar χ hχ hG hi T'⟩
  · have key : ∀ κ : ColourScalarOperation.{u}, κ.IsNoScalar →
        (sectionsFunctor (moduleFamilyProj k) (keptPoints labelPositions c.map c.map_operation κ)
          (keptPoints_base labelPositions c.map c.map_operation c.map_base κ)).IsEquivalence := by
      intro κ hκ
      simp only [keptPoints_eq_changeAt]
      exact hc κ hκ
    refine Or.inl fun z hz => key _ ?_
    rcases hz with rfl | rfl <;> exact fun i hi => ho ⟨i, hi⟩

end SatakeTheory

end
