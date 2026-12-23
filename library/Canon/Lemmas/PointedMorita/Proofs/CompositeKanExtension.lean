import Canon.HigherCat.MoritaObject.Proofs.SegalClause
import Canon.InfinityCat.CutPullback
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTrivialFibration
import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique
import Canon.Lemmas.InfinityCat.Proofs.LeftExtendedCones
import Canon.Lemmas.Links3.Proofs.InfinityCat.LineBarColimits

/-!
# Composite algebras are determined by their cellular part

An algebra on the objects over `I` in an infinity-category with compatible tensor products is
composite if it is the tensor product of its restrictions to the cells of `I`.  It is then a left
Kan extension, over the base, of its restriction to the objects with a cellular morphism to `I`.  So
composite algebras with equivalent restrictions to these objects are equivalent.

## Main results

* `InfinityCat.DeltaAlg.IsComposite.isColimitOver`: composite algebras are left Kan extensions.
* `InfinityCat.DeltaAlg.IsComposite.areNaturallyEquivalentOver`: they are determined by their
  restriction to the cellular objects.
* `InfinityCat.DeltaAlg.IsComposite.areNaturallyEquivalentOver_of_isCutPullback`: for the tensor
  products of a symmetric monoidal infinity-category, the underlying values there suffice.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open InfinityCat.KanExtension (cone)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat

variable {n : ℕ} {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}
  {M M' : NDelta.over.{u} I ⟶ C}

/-- Across a span of trivial fibrations to a relative nerve composite algebras are left Kan
extensions of their restriction to the cellular objects. -/
theorem isColimitOver_of_isComposite_of_span {D : Canon.EnMonoidalQuasicategory.{u} n}
    [SSet.InnerFibration p] {φ : E ⟶ C} {ψ : E ⟶ Canon.relativeNerve D.diagram}
    (hbase : φ ≫ p = ψ ≫ diagramBase D.diagram)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ) (hM : DeltaAlg.IsComposite p I M)
    (b : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    NerveCone.IsColimitOver p
      (nerveMap (cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b)) ≫ M) := by
  have := isDeltaMonoidal_diagramBase D
  have := D.isQuasicategory
  have hgood : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase D.diagram) k r → HasGoodRelativeTensorProducts r := by
    refine (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tψ _).1 ?_
    rw [← hbase]
    exact (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tφ p).2 hM.2.1
  obtain ⟨N, rfl⟩ := HigherCat.Bridge.exists_lift_over tφ M
  have : SSet.InnerFibration (φ ≫ p) := (innerFibration_comp_iff_of_rlp tφ p).2 inferInstance
  have : SSet.InnerFibration (diagramBase D.diagram) :=
    HigherCat.Bridge.innerFibration_diagramBase D.isQuasicategory
  rw [← DeltaAlg.isComposite_comp_iff_of_rlp tφ, hbase,
    DeltaAlg.isComposite_comp_iff_of_rlp tψ] at hM
  obtain ⟨s, hs⟩ := HigherCat.Bridge.exists_section_of_over (N ≫ ψ) hM.2.2.1.1
  rw [← hs] at hM
  obtain ⟨halg, hc⟩ := (DeltaAlg.isComposite_sectionAlg_iff s hgood).1 hM
  have hline := (Published3.Links.LineBarColimits.hasLineBarColimits_iff D).2 hgood
  let γ : nerve _ ⟶ NDelta.over.{u} I :=
    nerveMap (cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b))
  have h : NerveCone.IsColimitOver (diagramBase D.diagram) ((γ ≫ N) ≫ ψ) :=
    (congrArg (NerveCone.IsColimitOver _)
      ((congrArg (γ ≫ ·) hs).trans (Category.assoc _ _ _).symm)).mp
        (isColimitOver_sectionAlg s b (hc.isLeftExtended hline.hasStableLineColimits halg))
  have h' := (NerveCone.isColimitOver_comp_iff_of_rlp tψ _ _).2 h
  rw [← hbase] at h'
  exact (congrArg (NerveCone.IsColimitOver p) (Category.assoc _ _ _)).mp
    ((NerveCone.isColimitOver_comp_iff_of_rlp tφ _ _).1 h')

namespace DeltaAlg.IsComposite

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- **Composite algebras are left Kan extensions** of their restriction to the cellular objects. -/
theorem isColimitOver (hM : DeltaAlg.IsComposite p I M) (b : (Over (DeltaN.of.{u} I))ᵒᵖ) :
    NerveCone.IsColimitOver p
      (nerveMap (cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b)) ≫ M) := by
  have hp := hM.1
  have : SSet.InnerFibration p := (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)).1
  obtain ⟨E, φ, χ, hbase, tφ, tχ⟩ :=
    Rectification.exists_straighten_span hp.isCoCartesianFibration
  exact isColimitOver_of_isComposite_of_span (D := Rectification.enMonoidal hp)
    (hbase.trans (comp_reindexIso_inv_diagramBase _ χ).symm) tφ (rlp_comp_reindexIso_inv _ tχ) hM b

/-- **Composite algebras with equivalent restrictions to the cellular objects are equivalent.** -/
theorem areNaturallyEquivalentOver (hM : DeltaAlg.IsComposite p I M)
    (hM' : DeltaAlg.IsComposite p I M')
    (h : AreNaturallyEquivalentOver p (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M)
      (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M')) : AreNaturallyEquivalentOver p M M' := by
  have := hM.1
  exact KanExtension.areNaturallyEquivalentOver_of_isColimitOver
    (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)) (hM'.2.2.1.1.trans hM.2.2.1.1.symm)
    (fun b _ ↦ hM.isColimitOver b) (fun b _ ↦ hM'.isColimitOver b)
    (CatTransfer.areNaturallyEquivalentOver_comp_left
      (nerveMap (DeltaN.cellular.{u} I).opEquivalence.functor) h)

/-- Composite algebras in a symmetric monoidal infinity-category are equivalent if their values on
the cellular objects are. -/
theorem areNaturallyEquivalentOver_of_isCutPullback {V : SSet.{u}} {q : V ⟶ NFin.{u}} {t : C ⟶ V}
    (hq : IsCoCartesianFibration q) (ht : IsCutPullback q p t) (hM : DeltaAlg.IsComposite p I M)
    (hM' : DeltaAlg.IsComposite p I M')
    (h : AreNaturallyEquivalentOver q (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M ≫ t)
      (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M' ≫ t)) : AreNaturallyEquivalentOver p M M' := by
  refine hM.areNaturallyEquivalentOver hM'
    (InfinityCat.areNaturallyEquivalentOver_of_isPullback ht hq ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg _ (hM.2.2.1.1.trans hM'.2.2.1.1.symm)).trans
      (Category.assoc _ _ _).symm)
  · rwa [Category.assoc, Category.assoc]

end DeltaAlg.IsComposite

end InfinityCat
