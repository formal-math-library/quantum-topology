import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Assembly
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.Cuts
import Canon.Lemmas.Links5.Proofs.SubmanifoldSpace.LongManifolds

/-!
# The sequences of long manifolds, with and without cuts

The long manifolds of `Published5.longSeq` lie in `ℝ × (-1, 1)^q` and those of
`CobordismProgram.Stages.longSeq` are bounded over each bounded part of the first axis, locally
uniformly in the parameter: the inclusion is a weak equivalence. The cuts of `Published5.cutsSeq`
vary continuously and may run together, while those of `CobordismProgram.Stages.cutsSeq` vary
smoothly and any two of them are equal or different for all parameters. Forgetting the cuts is a
weak equivalence in both cases, so the two sequences of long manifolds with cuts agree up to weak
equivalences, through those of long manifolds.

## Main results

* `Links5.SubmanifoldSpace.isWeakEquivalence_longSeqHom`
* `Links5.SubmanifoldSpace.areWeaklyEquivalent_cutsSeq`
-/

open CobordismProgram

noncomputable section

namespace Links5.SubmanifoldSpace

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The comparison of the two sequences of long manifolds is a weak equivalence at each stage. -/
theorem isWeakEquivalence_longSeqHom (q : ℕ) : HigherCat.IsWeakEquivalence ((longSeqHom θ).app q) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_longHom _)

/-- Forgetting the cuts is a weak equivalence at each stage. -/
theorem isWeakEquivalence_cutsToLongSeq (q : ℕ) : HigherCat.IsWeakEquivalence
    ((Published5.cutsToLongSeq (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).app q) :=
  isWeakEquivalence_forgetCuts_theta

/-- The two sequences of long manifolds with cuts are weakly equivalent. -/
theorem areWeaklyEquivalent_cutsSeq : AreWeaklyEquivalent
    (Published5.cutsSeq (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) (Stages.cutsSeq θ) :=
  .trans _ _ _ (.rel _ _ ⟨_, isWeakEquivalence_cutsToLongSeq θ⟩)
    (.trans _ _ _ (.rel _ _ ⟨_, isWeakEquivalence_longSeqHom θ⟩)
      (.symm _ _ (.rel _ _ ⟨Stages.cutsToLongSeq θ, fun q =>
        (HigherCat.Bridge.isWeakEquivalence_iff _).1
          (CutsResolution.isWeakEquivalence_cutsToLong θ q)⟩)))

end Links5.SubmanifoldSpace
