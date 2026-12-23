/-
Lifting charts and collars along open embeddings.
-/
import Canon.Lemmas.Topology.Conical.BasicRange
import Canon.Lemmas.Topology.Conical.Generation.Slice
import Canon.Lemmas.Topology.Conical.Splitting.Pieces

/-!
# Lifting charts and collars along open embeddings

A chart inside the image of an open embedding whose link meets all its strata comes from a chart
of the source.  So a collar inside the image comes from a collar of the source, on the slice that
the lifted products of charts define.

## Main results

* `Topology.IsOpenEmbeddingFamily.exists_chart_lift`
* `Topology.IsOpenEmbeddingFamily.exists_cylinder_lift`
-/

open Set

noncomputable section

namespace Topology

open ConicallySmoothStratifiedSpace

variable {X Y : ConicallySmoothStratifiedSpace} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Subsingleton E] {f : E × Y.carrier → X.carrier}

/-- A chart inside the image of an open embedding whose link meets all its strata lifts to a
chart of the source. -/
theorem IsOpenEmbeddingFamily.exists_chart_lift (hf : IsOpenEmbeddingFamily E f)
    {τ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hτ : τ ∈ X.charts)
    (hs : Function.Surjective τ.link.strat) (h : range τ.map ⊆ range fun y => f (0, y)) :
    ∃ g : EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier → Y.carrier,
      (∀ z, f (0, g z) = τ.map z) ∧
        (⟨τ.dim, τ.link, τ.str, g⟩ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace) ∈
          Y.charts := by
  have := X.str.compactSpace_link hτ
  have hτe := X.str.isOpenEmbedding_map hτ
  have := ConicallySmoothStructure.paracompactSpace_range hτe
  let W := X.openSubspace hτe.isOpen_range
  let τ' : BasicChart ConicallySmoothStructure (X.restrictStratified (range τ.map)) :=
    ⟨τ.dim, τ.link, τ.str, fun z => ⟨τ.map z, mem_range_self z⟩⟩
  choose k hk using fun w : W.carrier => h w.2
  have hg : IsOpenEmbeddingFamily E fun z : E × W.carrier => k z.2 :=
    hf.of_comp (X.isOpenEmbeddingFamily_val hτe.isOpen_range E) fun z => by
      rw [Subsingleton.elim z.1 0]
      exact hk z.2
  exact ⟨fun z => k (τ'.map z), fun z => hk _,
    hg.comp_chart_mem (X.mem_charts_openSubspace hτe.isOpen_range (φ := τ') hτ) hs
      (eq_univ_of_forall fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩)⟩

/-- A collar inside the image of an open embedding lifts to a collar of the source. -/
theorem IsOpenEmbeddingFamily.exists_cylinder_lift (hf : IsOpenEmbeddingFamily E f)
    {X₀ : ConicallySmoothStratifiedSpace} {κ : ℝ × X₀.carrier → X.carrier}
    (hκ : IsOpenCylinderEmbedding κ) (h : range κ ⊆ range fun y => f (0, y)) :
    ∃ (H : ConicallySmoothStratifiedSpace) (e : H.carrier → X₀.carrier)
      (κ' : ℝ × H.carrier → Y.carrier), Function.Surjective e ∧ IsOpenCylinderEmbedding κ' ∧
        ∀ t x, f (0, κ' (t, x)) = κ (t, e x) := by
  choose κ' hκ' using fun z => h (mem_range_self z)
  have hcomp : (fun y => f (0, y)) ∘ κ' = κ := funext hκ'
  have hemb : IsOpenEmbedding κ' :=
    IsOpenEmbedding.of_comp κ' (hf.isOpenEmbedding 0) (hcomp.symm ▸ hκ.1)
  refine ⟨slice (X := Y) (s := Conical.headTail) (κ := κ') (fun x => ?_) hemb, id, κ',
    Function.surjective_id, isOpenCylinderEmbedding_slice _ hemb, fun t x => hκ' _⟩
  obtain ⟨η₀, hη₀, hx⟩ := X₀.str.exists_mem_range_map x
  obtain ⟨η, hη, hs, hr⟩ := X₀.str.exists_chart_surjective hη₀
  obtain ⟨g, hg, hgY⟩ := hf.exists_chart_lift (hκ.2.1 η hη) hs (by
    rintro _ ⟨z, rfl⟩
    exact h (mem_range_self _))
  refine ⟨η.dim, η.link, η.str, η.map, ⟨X₀.str.isOpenEmbedding_map hη, ?_⟩, hr.symm ▸ hx⟩
  obtain rfl : g = fun z => κ' ((Conical.headTail η.dim z.1).1,
      η.map ((Conical.headTail η.dim z.1).2, z.2)) :=
    funext fun z => (hf.isOpenEmbedding 0).injective ((hg z).trans (hκ' _).symm)
  exact hgY

end Topology
