/-
A space openly embedded onto the range of a chart is a basic.
-/
import Canon.Lemmas.Topology.Conical.EmbeddingImage
import Canon.Lemmas.Topology.Conical.FamilyFactor

/-!
# Spaces embedded onto the range of a chart

The range of a chart is an open subspace which is a basic, and an open embedding onto it factors
the inclusion, so its source is a basic.

## Main results

* `Topology.IsOpenEmbeddingFamily.isBasic_of_range_eq`
-/

open Set

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace}

/-- A space which is openly embedded onto the range of a chart is a basic. -/
theorem IsOpenEmbeddingFamily.isBasic_of_range_eq {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Subsingleton E] {f : E × Y.carrier → X.carrier}
    (hf : IsOpenEmbeddingFamily E f) {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) (h : range (fun y => f (0, y)) = range φ.map) : Y.IsBasic := by
  have := X.str.compactSpace_link hφ
  have hφe := X.str.isOpenEmbedding_map hφ
  have := ConicallySmoothStructure.paracompactSpace_range hφe
  let W := X.openSubspace hφe.isOpen_range
  let φ' : BasicChart ConicallySmoothStructure (X.restrictStratified (range φ.map)) :=
    ⟨φ.dim, φ.link, φ.str, fun z => ⟨φ.map z, mem_range_self z⟩⟩
  have hW : W.IsBasic := ⟨φ', X.mem_charts_openSubspace hφe.isOpen_range (φ := φ') hφ,
    eq_univ_of_forall fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  have hι : IsOpenEmbeddingFamily E fun z : E × W.carrier => (z.2.1 : X.carrier) :=
    isOpenEmbeddingFamily_of_charts (X := W) (Y := X) E
      ⟨⟨Subtype.val, continuous_subtype_val⟩, ContinuousMap.id _, fun _ => rfl⟩ rfl
      hφe.isOpen_range.isOpenEmbedding_subtypeVal (fun _ _ hle => hle) fun x => by
        obtain ⟨η, hη, hx, -, hX⟩ :=
          X.exists_chart_openSubspace hφe.isOpen_range x isOpen_univ trivial
        exact ⟨η, hη, hx, hX⟩
  have hmem : ∀ w : W.carrier, ∃ y, f (0, y) = w.1 := fun w => (Set.ext_iff.1 h _).2 w.2
  choose k hk using hmem
  have hg : IsOpenEmbeddingFamily E fun z : E × W.carrier => k z.2 :=
    hf.of_comp hι fun z => by rw [Subsingleton.elim z.1 0]; exact hk z.2
  refine hg.isBasic_of_surjective hW fun y => ?_
  obtain ⟨w, hw⟩ : ∃ w : W.carrier, w.1 = f (0, y) :=
    ⟨⟨f (0, y), (Set.ext_iff.1 h _).1 ⟨y, rfl⟩⟩, rfl⟩
  exact ⟨w, (hf.isOpenEmbedding 0).injective ((hk w).trans hw)⟩

end Topology
