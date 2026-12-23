/-
Open subsets of singular manifolds are paracompact.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.Pieces
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Open subsets of singular manifolds

A singular manifold is the disjoint union of open and closed σ-compact pieces.  These are second
countable, hence metrizable, so every open subset of the manifold is paracompact, second countable
or not.

## Main results

* `Topology.ConicallySmoothStratifiedSpace.paracompactSpace_opens`
-/

open Set TopologicalSpace

namespace Topology.ConicallySmoothStratifiedSpace

/-- The open subsets of a singular manifold are paracompact. -/
theorem paracompactSpace_opens (X : ConicallySmoothStratifiedSpace) (V : Opens X.carrier) :
    ParacompactSpace (V : Set X.carrier) := by
  have := X.weaklyLocallyCompactSpace
  obtain ⟨S, hS, hSeq⟩ := exists_isClopen_pieces X.carrier
  let W : range S → Set (V : Set X.carrier) := fun T => Subtype.val ⁻¹' T.1
  have hW : ∀ T, IsClopen (W T) := by
    rintro ⟨_, y, rfl⟩
    exact (hS y).1.preimage continuous_subtype_val
  have hmem : ∀ x : (V : Set X.carrier), x ∈ W ⟨S x.1, x.1, rfl⟩ := fun x => (hS x.1).2.1
  refine FactorizationHomology.paracompactSpace_of_locallyFinite_cover W W (fun T => (hW T).2)
    (fun x => ⟨_, (hW ⟨S x.1, x.1, rfl⟩).2.mem_nhds (hmem x), ?_⟩) (fun T => (hW T).2)
    (fun T => (hW T).1.closure_eq.le)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, hmem x⟩) fun T => ?_
  · refine (finite_singleton (⟨S x.1, x.1, rfl⟩ : range S)).subset ?_
    rintro ⟨_, y, rfl⟩ ⟨z, hz, hz'⟩
    exact Subtype.ext ((hSeq y z.1 hz).symm.trans (hSeq x.1 z.1 hz'))
  · have : SecondCountableTopology T.1 := by
      obtain ⟨_, y, rfl⟩ := T
      exact X.secondCountableTopology_of_isSigmaCompact (hS y).2.2
    have : SecondCountableTopology (W T) := (IsEmbedding.subtypeVal.restrict (s := W T) (t := T.1)
      fun x hx => hx).secondCountableTopology
    have := metrizableSpace_of_t3_secondCountable (W T)
    let := metrizableSpaceMetric (W T)
    infer_instance

end Topology.ConicallySmoothStratifiedSpace
