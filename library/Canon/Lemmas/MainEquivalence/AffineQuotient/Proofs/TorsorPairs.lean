import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.AffineMaps.Equivalences
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.CosetQuotient
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FiniteTypeQuotients
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.LinearlyReductive
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralPullback

/-!
# Pairs of torsors with an isomorphism of their vector bundles

Let `G` be a reductive subgroup of `GL_n`.  The quotient stack of the action of `G × G` on `GL_n`
from two sides classifies pairs of `G`-torsors with an isomorphism of their vector bundles.  It is
the quotient stack of the action of `G` on the affine scheme `GL_n / G`, so it is affine and of
finite type over the classifying stack of the second torsor.

## Main results

* `MainEquivalence.isAffineMorphismWith_snd`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack FDComod HopfAlgebra SatakeTheory
  SatakeTheory.DerivedFoundations TensorProduct

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Pairs of torsors with an isomorphism of their vector bundles are affine over one torsor.** -/
theorem isAffineMorphismWith_snd (hH : IsReductive k H) {n : ℕ} {v : Fin n → Fin n → H}
    (hv : FDComod.IsComatrix (k := k) v)
    (hgen : Algebra.adjoin k (insert (antipode k (Matrix.of v).det)
      (Set.range fun p : Fin n × Fin n => v p.1 p.2)) = ⊤) {BG U : Prestack k}
    {η : classifyingPoints k H ⟶ BG.obj} (hη : IsClassifyingStack k H η) {ζ}
    {f : U ⟶ Prestack.prod BG BG} (h : IsAffineQuotient (productClassifyingMap η η)
      (generalLinearCoaction (hv.map (i := includeLeftBialgHom k H H))
        (hv.map (i := includeRightBialgHom k H H))) ζ f) :
    IsAffineMorphismWith BG.proj {e | (animatedAlgebras.piZeroMap e).FiniteType}
      (Hom.points (f ≫ Prestack.prod.snd BG BG)) := by
  have := animatedAlgebras.quasicategory k
  have := hη.1.innerFibration
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨π, hs, hπ⟩ := HopfAlgebra.exists_bialgHom_entry_eq_of_det hv hgen
  have : Algebra.FiniteType k (rightInvariants π) := (Subalgebra.fg_iff_finiteType _).1
    (RightComodule.fg_invariantSubalgebra (isAlgebraCoaction_subgroupCoaction π) hμ)
  have := full_toCosetQuotient hv hπ hs hμ
  have := faithful_toCosetQuotient hv hπ hs hμ
  obtain ⟨Z, f', ζ', h'⟩ := exists_isAffineQuotient hη (pullbackCoaction (invariantCoaction π) π)
  let j := ClassicalPrestack.animatedPointsMap (toCosetQuotient hv hπ hs hμ)
  have hu : SSet.IsUniversalMapTo IsDerivedStack (j ≫ ζ') :=
    ClassicalPrestack.isUniversalMapTo_animatedPointsMap_comp
      (fun F hF => ⟨_, _, _, hF.isAugmentedCechConerve_ofAlgebra (isEquivalence_toAnimated k)⟩) _
      (exists_covering_toCosetQuotient hv hπ hs hμ) h'.isUniversalMapTo
  -- both quotients have the second torsor
  have hj : ζ ≫ (f ≫ Prestack.prod.snd BG BG).hom = (j ≫ ζ') ≫ f'.hom := by
    have h₁ : (productClassifyingMap η η).left ≫ Limits.pullback.snd BG.proj BG.proj =
        (classifyingPointsMap (includeRightBialgHom k H H) ≫ η).left :=
      Limits.pullback.lift_snd _ _ _
    exact Over.OverMorphism.ext ((congrArg (· ≫ Limits.pullback.snd BG.proj BG.proj)
      h.comp_points).trans (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)).trans
        (congrArg (j.left ≫ ·) h'.comp_points).symm))
  obtain ⟨e, he, hef⟩ := h.isUniversalMapTo.exists_isEquivalence_comp_eq hu hη.1 hη.2.1
    h'.leftFibrations_points (f := (f ≫ Prestack.prod.snd BG BG).hom)
      (hj ▸ InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
  have hfq : SSet.leftFibrations ((e.left ≫ Hom.points f') ≫ BG.proj) := by
    rw [Category.assoc, Hom.points_proj, show e.left ≫ Z.proj = U.proj from Over.w e]
    exact U.property
  rw [Hom.points, ← hef]
  exact (h'.isAffineMorphismWith_finiteType hη).comp_isEquivalence
    (piZeroMap_δ_one (P := fun f => f.FiniteType) RingHom.finiteType_respectsIso
      RingHom.finiteType_stableUnderComposition)
    (piZeroMap_of_isInvertibleEdge (P := fun f => f.FiniteType) RingHom.finiteType_respectsIso
      fun _ => .id _) hη.1 he hfq

end MainEquivalence

end
