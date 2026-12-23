import Canon.Lemmas.LanglandsTheory.Family.PositionRegions
import Canon.Lemmas.LanglandsTheory.Family.Proofs.SectionFibres
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RestrictionColimits
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanColimits

/-!
# Restriction of modules on the points over a tuple preserves colimits

The points over a tuple lie over the pointed set with one point, so the modules on them are
coCartesian sections of the modules over dg algebras.  Pulling these back along maps of spaces
preserves small colimits, and so does the map of families of modules over a span of operators.

## Main results

* `SatakeTheory.preservesSmallColimits_restriction_vertexBase`: pullback on the points over a tuple.
* `SatakeTheory.preservesSmallColimits_span_moduleFamilyProj`: maps of families over a span.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory InfinityCat DerivedGeometry
  LanglandsSpectral

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W C : SSet.{u + 1}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k)
  (σ₀ : ComposableArrows O 0)

/-- **Pullback of modules from the points over a tuple preserves small colimits.** -/
theorem preservesSmallColimits_restriction_vertexBase {v : C ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
    (r : C ⟶ partPoints ω (constantChain σ₀ 0)) (h : r ≫ vertexBase ω β σ₀ = v) :
    SSet.PreservesSmallColimits.{u} (MarkedPair.restriction (moduleFamilyProj k) r h) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := MarkedPair.quasicategory_sectionsOver hp.1 (vertexBase ω β σ₀)
  have := MarkedPair.quasicategory_sectionsOver hp.1 v
  refine (preservesSmallColimits_iff _).2 fun L hL =>
    preservesColimitsOfShape_restriction_familyAt hp (NFin.pt.{u + 1} 1)
      (fun s => hasColimitsOfShape_moduleOne exists_isPresentable_moduleCategory s hL) (fun f => ?_)
      (LanglandsTheory.vertexBase_eq ω β σ₀) r h
  obtain ⟨F, hF, hFc, -⟩ := LanglandsTheory.exists_moduleTransport f
  exact ⟨F, hF, hFc L hL⟩

variable {O₁ O₂ : Type (u + 1)} [Category.{0} O₁] [Category.{0} O₂] {Ψ₁ : O ⥤ O₁} {Ψ₂ : O ⥤ O₂}
  {π₁ : O₁ ⥤ FinPtd.{u + 1}} {π₂ : O₂ ⥤ FinPtd.{u + 1}} (ι : PositionEmbedding Ψ₂ (Ψ₁ ⋙ π₁) π₂)
  {W₁ W₂ : SSet.{u + 1}} {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ DGAlgebra k}
  {ω₂ : W₂ ⟶ nerve (Operation π₂)} {β₂ : W₂ ⟶ DGAlgebra k}

/-- **The map of families of modules over a span of operators preserves small colimits** over every
operator. -/
theorem preservesSmallColimits_span_moduleFamilyProj
    [InnerFibration (correspondenceFamily.proj ω₁ β₁ (moduleFamilyProj k))]
    [InnerFibration (correspondenceFamily.proj ω₂ β₂ (moduleFamilyProj k))]
    (α : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W₁)
    (hω : α ≫ ω₁ =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ₁ π₁))
    (hβ : α ≫ β₁ = pullback.snd _ _ ≫ β₂) (s : (nerve O) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (fibreMapOver (nerveMap Ψ₂)
      (correspondenceFamily.span ι (moduleFamilyProj k) α hω hβ)
      (correspondenceFamily.span_proj ι (moduleFamilyProj k) α hω hβ) s) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let σ₀ : ComposableArrows O 0 := s
  have : Quasicategory (tupleFibre ω₁ β₁ (moduleFamilyProj k) (σ₀ ⋙ Ψ₁)) :=
    quasicategory_fibre _ _
  have : Quasicategory (tupleFibre ω₂ β₂ (moduleFamilyProj k) (σ₀ ⋙ Ψ₂)) :=
    quasicategory_fibre _ _
  exact preservesSmallColimits_fibreMapOver_span ι _ α hω hβ σ₀
    (isCoCartesianFibration_moduleFamilyProj k)
    (preservesSmallColimits_restriction_vertexBase ω₁ β₁ (σ₀ ⋙ Ψ₁) _ _)

end SatakeTheory
