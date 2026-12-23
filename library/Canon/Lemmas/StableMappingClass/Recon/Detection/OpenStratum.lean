/-
The curves whose nodes are the edges of a graph.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGeometry

/-!
# The open stratum of a stable graph

Smooth curves at all vertices of a stable graph glue to curves whose nodes are exactly the edges.
A graph with as many edges gluing to such a curve cuts it alike, so glues to no other curves than
the graph.

## Main definitions

* `StableMappingClass.Recon.smoothVertices M Γ`: smooth curves at all vertices.

## Main results

* `StableMappingClass.Recon.range_glueGraph_subset`: graphs with equally many edges through a
  point of the open stratum have no other points.
-/

open Function Set ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ} {M : ModuliIntersectionData.{1}}

/-- **Smooth curves at all vertices.** -/
def smoothVertices (M : ModuliIntersectionData.{1}) (Γ : StableGraph g n) :
    Set (∀ v, M.space (Γ.genus v) (Γ.valence v)) :=
  {x | ∀ v, x v ∈ (M.toModularGluingData.boundary _ _)ᶜ}

/-- A cut has a pair for every edge. -/
theorem ncard_cutPairs {Γ : StableGraph g n} {C : StableNodalCurve g n} (d : GraphCut Γ C) :
    (cutPairs d.point).ncard = Γ.numEdges := by
  rw [cutPairs, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_fin]
  intro k l h
  rcases Sym2.eq_iff.1 h with ⟨h₁, -⟩ | ⟨h₁, -⟩
  · exact congrArg Prod.fst (Sum.inr.inj (d.injective_point h₁))
  · exact congrArg Prod.fst (Sum.inr.inj (d.injective_point h₁))

/-- **Graphs with equally many edges through a point of the open stratum have no other points.** -/
theorem range_glueGraph_subset (hM : M.IsDeligneMumford) {Γ B : StableGraph g n}
    (hE : B.numEdges = Γ.numEdges) {x : ∀ v, M.space (Γ.genus v) (Γ.valence v)}
    (hx : x ∈ smoothVertices M Γ) {y : ∀ v, M.space (B.genus v) (B.valence v)}
    (h : M.glueGraph Γ x = M.glueGraph B y) :
    range (M.glueGraph B) ⊆ range (M.glueGraph Γ) := by
  obtain ⟨e, hrel, hsep, hnonsep, hglue, -⟩ := hM
  have key := fun (A : StableGraph g n) (z : ∀ v, M.space (A.genus v) (A.valence v)) C
      (hC : e g n (M.glueGraph A z) = .mk C) =>
    exists_graphCut_of_glueGraph e (fun Cs C h => hglue g n A Cs C _ (slot_graphLeg A) h) hC
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n (M.glueGraph Γ x))
  obtain ⟨Cs, d, hCs, hd⟩ := key Γ x C hC.symm
  obtain ⟨-, d', -, -⟩ := key B y C (by rw [hC, h])
  have hnodes : C.nodePairs = cutPairs d.point := by
    refine Subset.antisymm (fun z hz => by_contra fun hzc => ?_) d.cut_subset
    induction z using Sym2.ind with | _ a b => ?_
    set v := d.vertex a
    have hmem : s(a, b) ∈ d.inner v :=
      ⟨⟨hz, hzc⟩, fun c hc => d.vertex_eq _ ⟨hz, hzc⟩ c hc a (Sym2.mem_mk_left a b)⟩
    have h0 : (Cs v).nodes = 0 := by
      by_contra h0
      exact hx v (hCs v ▸ mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep _ h0)
    have := (ncard_pos ((finite_range _).subset fun w hw => hw.1.1)).2 ⟨_, hmem⟩
    rw [hd v, h0] at this
    exact lt_irrefl 0 this
  have hcut : cutPairs d.point = cutPairs d'.point := by
    refine (eq_of_subset_of_ncard_le (hnodes ▸ d'.cut_subset) ?_ ?_).symm
    · rw [ncard_cutPairs, ncard_cutPairs, hE]
    · exact (finite_range _).subset fun w hw => d.cut_subset hw
  rintro _ ⟨y₂, rfl⟩
  obtain ⟨C₂, hC₂⟩ := exists_mk_eq (e g n (M.glueGraph B y₂))
  obtain ⟨-, d₂, -, -⟩ := key B y₂ C₂ hC₂.symm
  obtain ⟨d₂', -, -⟩ := GraphCut.exists_transfer d' d hcut d₂
  obtain ⟨Ds, -, -, -, -, -, -, hD⟩ := d₂'.exists_pieces
  exact ⟨_, (e g n).injective ((hglue g n Γ Ds C₂ _ (slot_graphLeg Γ) hD).trans hC₂)⟩

end StableMappingClass.Recon
