import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.Presentable.ColimitApex
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Equivalence
import Canon.Models.FurtherNotions.PerfectStack

/-!
# Perfect stacks up to equivalence

Ind-completions are carried along equivalences, so a prestack equivalent to a perfect stack is one.

## Main results

* `FurtherTheorems.PerfectStacks.isPerfectQC_iff_of_isPointwiseEquivalence`: the statement.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack FurtherTheory.SimplicialModules
open scoped Cardinal

namespace FurtherNotions

/-- If the objects of a full subcategory generate an Ind-completion, so do their images under an
equivalence. -/
theorem isIndCompletion_of_isEquivalence {C D : SSet.{u}} {F : C ⟶ D}
    (hF : InfinityCat.IsEquivalence F) {P : Set (C _⦋0⦌)} {Q : Set (D _⦋0⦌)}
    (hPQ : ∀ x, x ∈ P ↔ F.app _ x ∈ Q) (hQ : ∀ y z, D.VertexIso y z → y ∈ Q → z ∈ Q)
    (hD : HasSmallColimits.{w} D) (h : IsIndCompletion.{w} (InfinityCat.fullSubcomplex C P).ι) :
    IsIndCompletion.{w} (InfinityCat.fullSubcomplex D Q).ι := by
  obtain ⟨_, _, G, -, hG⟩ := id hF
  have hy y : D.VertexIso (F.app _ (G.app _ y)) y := vertexIso_app_of_areNaturallyEquivalent hG y
  obtain ⟨-, -, -, -, hcpt, hgen⟩ := h
  refine ⟨inferInstance, inferInstance, fun K hK p _ => hD K hK p,
    (isFullyFaithful_fullSubcomplex_ι Q).toQuasicategory, fun b => ?_, fun R hR hcl y => ?_⟩
  · have hb := (hPQ _).2 (hQ _ _ ⟨(hy b.1).some.symm⟩ ((vertex_mem_fullSubcomplex_iff _).1 b.2))
    exact isCardinalCompact_of_retract (Retract.ofIso (hy b.1).some.symm)
      ((hF.isCardinalCompact_iff _ _).2 (hcpt ⟨_, (vertex_mem_fullSubcomplex_iff _).2 hb⟩))
  · refine hgen (fun x => ∀ z, D.VertexIso (F.app _ x) z → R z) (fun a z hz => ?_)
      (fun K hK p c hfil hc hk z ⟨i⟩ => ?_) (G.app _ y) y (hy y)
    · exact hR ⟨z, (vertex_mem_fullSubcomplex_iff _).2
        (hQ _ _ hz ((hPQ _).1 ((vertex_mem_fullSubcomplex_iff _).1 a.2)))⟩
    · obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i.symm
      obtain ⟨g, hg, hz⟩ := ((hF.isColimitCocone_comp_iff (ι₁_coconeCylinder c)).2
        (isColimitCocone_of_sset hc)).exists_apex e ((isInvertibleEdge_iff_edge e).1 he)
      obtain ⟨c', hc', rfl⟩ := exists_coconeCylinder_eq (p := p ≫ F) g z (by
        rw [hg, ← Category.assoc, ι₀_coconeCylinder]) hz.1
      exact hcl K hK (p ≫ F) c' hfil (IsColimitCocone.sset (hc' ▸ hz)) fun j =>
        hk j _ ⟨Iso.refl _⟩

variable {k : Type u} [CommRing k] {W Z : Prestack k} {a : W ⟶ Z}

/-- A prestack equivalent to a perfect stack is one. -/
theorem isPerfectQC_of_isPointwiseEquivalence (ha : IsPointwiseEquivalence a)
    (hZ : IsPerfectQC Z) : IsPerfectQC W := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := hq.1.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  have : Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  obtain ⟨hE, hov⟩ := isEquivalence_qcPullback_of_fibrewise a ha
  have hC := (qcMonoidal hq Z).isSymmetricMonoidal.isCoCartesianFibration
  have hD := (qcMonoidal hq W).isSymmetricMonoidal.isCoCartesianFibration
  have : InnerFibration (qcProj Z) := hC.1
  have : InnerFibration (qcProj W) := hD.1
  have hsm : IsSymMonFunctor (qcProj Z) (qcProj W) (qcPullback a) :=
    ⟨qcPullback_proj a, (CatTransfer.exists_inverse_preserving hC hD hov).2.1⟩
  have hu := hov.isEquivalence_underlyingMap
  have := hu.2.1
  have h x := (vertex_mem_fullSubcomplex_iff x).symm.trans
    (((isDualisable_iff_mem_perfectComplexes (Y := Z) x).symm.trans
      ⟨Operators.isDualisable_map (C := qcMonoidal hq Z) (D := qcMonoidal hq W) hsm,
        IsEquivalence.isDualisable_of_app (C := qcMonoidal hq Z) (D := qcMonoidal hq W) hsm hE⟩).trans
          ((isDualisable_iff_mem_perfectComplexes (Y := W) _).trans (vertex_mem_fullSubcomplex_iff _)))
  have hi y z (i : (QC W : SSet.{u + 1}).VertexIso y z) hy := (vertex_mem_fullSubcomplex_iff z).1
    (mem_perfectComplexes_of_retract (Retract.ofIso i.some.symm)
      ((vertex_mem_fullSubcomplex_iff y).2 hy))
  obtain ⟨hd, ⟨A, hA, φ, hφ⟩, hI⟩ := hZ
  exact ⟨(FurtherTheorems.PerfectStacks.hasAffineDiagonal_iff_of_isPointwiseEquivalence ha).2 hd,
    ⟨A, hA, _, hφ.comp (hu.fullMap (Set.ext h) fun y z g hg =>
      hi z y ⟨(nonempty_hoIso_of_edge g hg).some.symm⟩)⟩,
    isIndCompletion_of_isEquivalence hu h hi (hasSmallColimits_qc W) hI⟩

end FurtherNotions

namespace FurtherTheorems.PerfectStacks

/-- **Perfect stacks are invariant under equivalences.** -/
theorem isPerfectQC_iff_of_isPointwiseEquivalence {k : Type u} [CommRing k] {W Z : Prestack k}
    {a : W ⟶ Z} (ha : IsPointwiseEquivalence a) : IsPerfectQC W ↔ IsPerfectQC Z :=
  have ⟨b, hb⟩ := FurtherTheory.exists_inverse a (FurtherTheory.isEquivalence_of_pointwise ha)
  ⟨FurtherNotions.isPerfectQC_of_isPointwiseEquivalence (isPointwiseEquivalence_of_isEquivalence b hb),
    FurtherNotions.isPerfectQC_of_isPointwiseEquivalence ha⟩

end FurtherTheorems.PerfectStacks
