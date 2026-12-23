/-
The filtration of the module on homology spheres by Y-graphs is decreasing.
-/
import Canon.Manifold3.FiniteType
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Combinatorics.SubsetSums

/-!
# The filtration by Y-graphs is decreasing

The alternating sum of `d + 1` disjoint Y-graphs is the alternating sum of the first `d` of
them minus the alternating sum of the images of these `d` in the result of surgery on the last
one, so each step of the filtration contains the next.

## Main results

* `Manifold3.IsYBracket.mem_yFiltration_of_succ`: a bracket of `d + 1` Y-graphs lies in the step
  of index `d`.
* `Manifold3.antitone_yFiltration`: the filtration is decreasing.
-/

open scoped Manifold ContDiff

namespace Manifold3

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The alternating sum of `d + 1` disjoint Y-graphs lies in the step of index `d` of the
filtration: it is a difference of two alternating sums of `d` Y-graphs, in the manifold and in
the result of surgery on the last member. -/
theorem IsYBracket.mem_yFiltration_of_succ {M : BordismB.ClosedOrientedManifold 3}
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {S : Fin (d + 1) → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {x : HomologySphereClass →₀ R} (h : IsYBracket R S κ x) : x ∈ yFiltration R d := by
  classical
  obtain ⟨U, W, hW, hS, hU, hT, hx⟩ := h
  obtain ⟨j, S', U', κ', hjc, hS', hU', hstage⟩ := Clasper.exists_stage_family S
    (fun i => (hS i).2) hU {Fin.last d} Fin.castSuccEmb
    (fun i => by simp [Fin.castSucc_ne_last]) (hT {Fin.last d})
  rw [hx, Finset.sum_finset_fin_succ]
  refine add_mem (Submodule.subset_span ⟨M, fun i => S i.castSucc, fun i => κ i.castSucc, hM,
    fun i => U i.castSucc, fun s => W (s.map Fin.castSuccEmb), fun s => hW _,
    fun i => hS i.castSucc, fun i i' hne => hU fun he => hne (Fin.castSucc_injective _ he),
    fun s => ?_, ?_⟩) ?_
  · exact (Clasper.isTubeSurgery_sigma_map_iff (fun i => κ i) (s.map Fin.castSuccEmb)
      Fin.castSuccEmb s (fun k => by simp)).1 (hT _)
  · simp only [Finset.card_map]
  · rw [← neg_neg (∑ s : Finset (Fin d), _)]
    refine neg_mem (Submodule.subset_span ⟨W {Fin.last d}, S', κ', hW _, U',
      fun s => W (insert (Fin.last d) (s.map Fin.castSuccEmb)), fun s => hW _, fun i => ?_, hU',
      fun s => hstage s _ (fun k => by simp) (hT _), ?_⟩)
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hS' i
      obtain ⟨⟨hn, hl, hdl, hc⟩, htube⟩ := hS (Fin.castSucc i)
      refine ⟨⟨h₁.trans hn, h₂.trans hl, h₃.trans hdl, ?_⟩, h₅⟩
      rw [h₄]
      exact hc.image j (hjc.mono fun y hy =>
        Set.mem_iUnion.2 ⟨i, htube.carrier_subset_tube hy⟩)
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map,
        pow_succ, mul_neg_one, neg_smul, neg_neg]

/-- The filtration by Y-graphs is a decreasing family of submodules. -/
theorem antitone_yFiltration (R : Type*) [CommRing R] : Antitone (yFiltration R) :=
  antitone_nat_of_succ_le fun _ => Submodule.span_le.2 fun _ ⟨_, _, _, hM, hx⟩ =>
    hx.mem_yFiltration_of_succ hM

end Manifold3
