import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Assembly
import Canon.CobordismProgram.Theta.Proofs.StableThom
import Canon.Published5.ManifoldSequences

/-!
# The two sequences of loops of planes

The planes of the Thom spaces in `Published5.planeSeq` are the planes of `ℝ^(1+q)` that are values
of `θ`, while those in `CobordismProgram.Stages.planeSeq` are all planes of `ℝ^(1+q)` with an
isomorphism to a value of `θ`. So the two sequences differ at each stage; their colimits are weakly
equivalent.

## Main results

* `Links5.SubmanifoldSpace.areWeaklyEquivalent_colimit_planeSeq`
-/

open CategoryTheory Limits CobordismProgram

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The colimits of the two sequences of loops of planes are weakly equivalent. -/
theorem areWeaklyEquivalent_colimit_planeSeq : AreWeaklyEquivalent
    ((Functor.const (Discrete PUnit.{1})).obj (colimit (Published5.planeSeq θ)))
    ((Functor.const (Discrete PUnit.{1})).obj (colimit (Stages.planeSeq θ))) := by
  obtain ⟨T, S, a, b, e, ha, hb, he⟩ := Stages.exists_span_thomSeq_planeSeq θ
  exact (Stages.areWeaklyEquivalent_const _ (Stages.isWeakEquivalence_colimMap_stageToThom θ)).trans
    _ _ _ (((Stages.areWeaklyEquivalent_const a ha).symm _ _).trans _ _ _
      ((Stages.areWeaklyEquivalent_const b hb).trans _ _ _
        ((Stages.areWeaklyEquivalent_const e he).symm _ _)))

end Links5.SubmanifoldSpace
