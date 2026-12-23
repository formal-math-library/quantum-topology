import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Homotopy
import Canon.Lemmas.Checks.Proofs.HigherCat.Operadic.CellularSections
import Canon.Lemmas.InfinityCat.BarResolution.Lift
import Canon.Lemmas.InfinityCat.EquivalentOverPullback
import Canon.Lemmas.PointedMorita.Proofs.CompositeKanExtension

/-!
# Composite algebras as left Kan extensions of their cellular part

In an infinity-category with compatible tensor products and good relative tensor products every
algebra on the cellular objects over `I` extends to a composite algebra on all objects over `I`.  So
the composite algebras are the algebras that are left Kan extensions, over the base, of their
restriction to the cellular objects.

## Main results

* `InfinityCat.DeltaAlg.exists_isComposite`
* `InfinityCat.isComposite_iff_isColimitOver`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open InfinityCat.KanExtension (cone)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat

variable {n : ℕ} {C E : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- In the relative nerve of a diagram an algebra on the cellular objects extends to a composite
algebra. -/
theorem exists_isComposite_relativeNerve (D : Canon.EnMonoidalQuasicategory.{u} n)
    (hgood : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase D.diagram) k r → HasGoodRelativeTensorProducts r)
    (A : NDelta.cellOver.{u} I ⟶ Canon.relativeNerve D.diagram)
    (hA : IsDeltaAlg (NDelta.cellOverProj I) (diagramBase D.diagram) A) :
    ∃ M : NDelta.over.{u} I ⟶ Canon.relativeNerve D.diagram,
      nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M = A ∧
        DeltaAlg.IsComposite (diagramBase D.diagram) I M := by
  have := D.isQuasicategory
  have := isDeltaMonoidal_diagramBase D
  have hline := (Published3.Links.LineBarColimits.hasLineBarColimits_iff D).2 hgood
  obtain ⟨t, ht, hext⟩ := Checks.OperadicExtension.exists_cellularSection A hA
  obtain ⟨s, hs, hst⟩ := Canon.NerveSection.exists_leftExtension_cellular hline ht
  have e : s.pullback (nerveMap (Canon.MultiSimplex.cellularOver (I : Canon.MultiSimplex n)).ι.op) =
      t := Canon.NerveSection.ext (funext fun _ => funext fun x => eq_of_heq (hst x))
  have hcomp := hs.isStablyComposite hline (e.symm ▸ ht)
  exact ⟨sectionAlg s, hext s e,
    (DeltaAlg.isComposite_sectionAlg_iff s hgood).2 ⟨hcomp.1, hcomp.isCompositeAlgebra⟩⟩

/-- Composite extensions in an infinity-category joined with a relative nerve by a span of trivial
fibrations. -/
theorem exists_isComposite_of_span {D : Canon.EnMonoidalQuasicategory.{u} n}
    [SSet.InnerFibration p] {φ : E ⟶ C} {ψ : E ⟶ Canon.relativeNerve D.diagram}
    (hbase : φ ≫ p = ψ ≫ diagramBase D.diagram)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (hg : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)
    (A : NDelta.cellOver.{u} I ⟶ C) (hA : IsDeltaAlg (NDelta.cellOverProj I) p A) :
    ∃ M : NDelta.over.{u} I ⟶ C,
      nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M = A ∧ DeltaAlg.IsComposite p I M := by
  have := isDeltaMonoidal_diagramBase D
  have := D.isQuasicategory
  have : SSet.InnerFibration (φ ≫ p) := (innerFibration_comp_iff_of_rlp tφ p).2 inferInstance
  have : SSet.InnerFibration (diagramBase D.diagram) :=
    HigherCat.Bridge.innerFibration_diagramBase D.isQuasicategory
  have hgood : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase D.diagram) k r → HasGoodRelativeTensorProducts r := by
    refine (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tψ _).1 ?_
    rw [← hbase]
    exact (forall_hasGoodRelativeTensorProducts_comp_iff_of_rlp tφ p).2 hg
  obtain ⟨A', rfl⟩ := exists_hom_of_rlp tφ A
  rw [← isDeltaAlg_comp_iff_of_rlp tφ, hbase, isDeltaAlg_comp_iff_of_rlp tψ] at hA
  obtain ⟨M, hM, hc⟩ := exists_isComposite_relativeNerve D hgood (A' ≫ ψ) hA
  have : Mono (nerveMap (DeltaN.cellular.{u} I).ι.op) := mono_nerveMap_of_faithful _ fun X Y h =>
    congrArg op (ObjectProperty.FullSubcategory.ext (congrArg unop h))
  obtain ⟨M', hM', rfl⟩ := exists_lift_of_rlp_mono tψ (nerveMap (DeltaN.cellular.{u} I).ι.op)
    A' M hM.symm
  refine ⟨M' ≫ φ, by rw [← Category.assoc, hM'], ?_⟩
  rw [← DeltaAlg.isComposite_comp_iff_of_rlp tφ, hbase, DeltaAlg.isComposite_comp_iff_of_rlp tψ]
  exact hc

variable (hp : IsDeltaMonoidal n p)
  (hg : ∀ (k : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal p k r → HasGoodRelativeTensorProducts r)

include hp hg

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- **Composite extensions exist.**  With good relative tensor products every algebra on the
cellular objects extends to a composite algebra. -/
theorem DeltaAlg.exists_isComposite (A : NDelta.cellOver.{u} I ⟶ C)
    (hA : IsDeltaAlg (NDelta.cellOverProj I) p A) : ∃ M : NDelta.over.{u} I ⟶ C,
      nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M = A ∧ DeltaAlg.IsComposite p I M := by
  have := hp
  have : SSet.InnerFibration p := (IsDeltaMonoidal.isCoCartesianFibration (n := n) (p := p)).1
  obtain ⟨E, φ, χ, hbase, tφ, tχ⟩ :=
    Rectification.exists_straighten_span hp.isCoCartesianFibration
  exact exists_isComposite_of_span (D := Rectification.enMonoidal hp)
    (hbase.trans (comp_reindexIso_inv_diagramBase _ χ).symm) tφ (rlp_comp_reindexIso_inv _ tχ) hg
    A hA

/-- **Composite algebras as left Kan extensions.**  With good relative tensor products the composite
algebras are the algebras that are left Kan extensions, over the base, of their restriction to the
cellular objects. -/
theorem isComposite_iff_isColimitOver {M : NDelta.over.{u} I ⟶ C} :
    DeltaAlg.IsComposite p I M ↔ IsDeltaAlg (NDelta.overProj.{u} I) p M ∧
      ∀ b : (Over (DeltaN.of.{u} I))ᵒᵖ, NerveCone.IsColimitOver p
        (nerveMap (cone (DeltaN.cellular I).op (ComposableArrows.mk₀ b)) ≫ M) := by
  refine ⟨fun h => ⟨h.2.2.1, h.isColimitOver⟩, fun ⟨hM, h⟩ => ?_⟩
  obtain ⟨M', hM', hc⟩ := DeltaAlg.exists_isComposite hp hg
    (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M) (Checks.OperadicExtension.isDeltaAlg_cellular hM)
  have := hp.isCoCartesianFibration.1
  have e : AreNaturallyEquivalentOver p (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M')
      (nerveMap (DeltaN.cellular.{u} I).ι.op ≫ M) := by
    rw [hM']
    exact .refl _ _
  exact (DeltaAlg.isComposite_iff_of_areNaturallyEquivalent p I
    (KanExtension.areNaturallyEquivalentOver_of_isColimitOver hp.isCoCartesianFibration
      (hM.1.trans hc.2.2.1.1.symm) (fun b _ ↦ hc.isColimitOver b) (fun b _ ↦ h b)
      (CatTransfer.areNaturallyEquivalentOver_comp_left
        (nerveMap (DeltaN.cellular.{u} I).opEquivalence.functor) e)).areNaturallyEquivalent).1 hc

end InfinityCat

end
