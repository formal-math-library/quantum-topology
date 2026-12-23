import Canon.Lemmas.LanglandsSatake.Convolution.GraphDimension
import Canon.Lemmas.LanglandsSatake.Convolution.RelativeDimensionParts
import Canon.Lemmas.LanglandsSatake.Fibre.PointCorepresentability
import Canon.Lemmas.LanglandsSatake.SmoothProduct
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.GraphComponent

/-!
# Dimensions at the graphs of loops

For a self-dual realisation the graphs of loops lie in the part of one dimension of the graph
ambient. So the composition has one relative dimension at the pairs of graphs of loops, and so have
the two compositions at the triples.

## Main results

* `SatakeTheory.IsSelfDual.graphLocus_subset_dimensionLocus`: the dimension at the graphs of loops.
* `SatakeTheory.IsSelfDual.mem_relativeDimensionPart`,
  `SatakeTheory.IsSelfDual.mem_relativeDimensionPart_threefold`: the relative dimensions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsSatake LanglandsStatement

namespace SatakeTheory

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- **The graphs of loops lie in the part of one dimension.** -/
theorem IsSelfDual.graphLocus_subset_dimensionLocus (hρ : IsSelfDual ρ) {a b : ℕ} (hab : a ≤ b) :
    (graphLocus ρ a b : Set (graphAmbient ρ a b).left) ⊆
      dimensionLocus (graphAmbient ρ a b) (∑ j, ((a + b) * ρ.size j) ^ 2) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  have := smooth_graphAmbient ρ a (a + N)
  rw [coe_graphLocus]
  refine closure_minimal ?_ (isClosed_dimensionLocus' (graphAmbient ρ a (a + N)) _)
  rintro _ ⟨g, rfl⟩
  refine mem_dimensionLocus_graphAmbient ρ a (a + N) _ fun j => ?_
  have h := mem_dimensionLocus_graphFactor (congrArg (fun f => f.left (IsLocalRing.closedPoint k))
    (graphPoint_factor (M := a) ρ g.1 g.2 j))
  have e : ((a + (a + N)) * ρ.size j) ^ 2 = Module.finrank k (graphWindow ρ a (a + N) g.1 j) *
      (Fintype.card (ρ.Slots j a ⊕ ρ.Slots j (a + N)) -
        Module.finrank k (graphWindow ρ a (a + N) g.1 j)) := by
    rw [hρ.finrank_graphWindow g.2 a j, Fintype.card_sum, Fintype.card_ulift, Fintype.card_ulift,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      sq, show ρ.size j * (2 * a) + ρ.size j * (2 * (a + N)) =
        (a + (a + N)) * ρ.size j + (a + (a + N)) * ρ.size j by ring, Nat.add_sub_cancel]
  exact e ▸ h

end

attribute [local instance] smooth_graphAmbient smooth_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a b c d : ℕ}

section Dimensions

variable (hρ : IsSelfDual ρ) (hab : a ≤ b) (hbc : b ≤ c)

include hρ hab hbc

omit hρ in
theorem graphComp_mem_of_mem_pairLocus {z : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left}
    (hz : z ∈ OneLabel.pairLocus ρ a b c) : (graphComp ρ a b c).left z ∈ graphLocus ρ a c :=
  graphComp_mem_graphLocus ρ hab hbc hz.1 hz.2

/-- Pairs of graphs of loops lie in the part of one dimension. -/
theorem IsSelfDual.mem_dimensionLocus_pair
    {z : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left} (hz : z ∈ OneLabel.pairLocus ρ a b c) :
    z ∈ dimensionLocus (graphAmbient ρ b c ⨯ graphAmbient ρ a b)
      (∑ j, ((b + c) * ρ.size j) ^ 2 + ∑ j, ((a + b) * ρ.size j) ^ 2) :=
  mem_dimensionLocus_prod (hρ.graphLocus_subset_dimensionLocus hbc hz.1)
    (hρ.graphLocus_subset_dimensionLocus hab hz.2)

/-- **Pairs of graphs of loops lie in one part of relative dimension** for the composition. -/
theorem IsSelfDual.mem_relativeDimensionPart
    {z : (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left} (hz : z ∈ OneLabel.pairLocus ρ a b c) :
    z ∈ relativeDimensionPart (graphComp ρ a b c)
      (((b + c) ^ 2 + (a + b) ^ 2 - (a + c) ^ 2) * ∑ j, ρ.size j ^ 2) := by
  refine (mem_relativeDimensionPart_iff _ (hρ.mem_dimensionLocus_pair hab hbc hz)
    (hρ.graphLocus_subset_dimensionLocus (hab.trans hbc)
      (graphComp_mem_of_mem_pairLocus hab hbc hz))).2 ?_
  push_cast
  simp only [mul_pow, ← Finset.mul_sum]
  ring

/-- Triples of graphs of loops lie in one part of relative dimension for the two compositions. -/
theorem IsSelfDual.mem_relativeDimensionPart_threefold (hcd : c ≤ d)
    {z : ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b).left}
    (hz : z ∈ OneLabel.tripleLocus ρ a b c d) :
    z ∈ relativeDimensionPart
      (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d)
      (((c + d) ^ 2 + (b + c) ^ 2 + (a + b) ^ 2 - (a + d) ^ 2) * ∑ j, ρ.size j ^ 2) := by
  have : Smooth (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b))).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id_right _ _).map (Over.forget _)).flip (smooth_graphComp ρ b c d)
  obtain ⟨hz₁, hz₂⟩ : (prod.fst (X := graphAmbient ρ c d ⨯ graphAmbient ρ b c)).left z ∈
      OneLabel.pairLocus ρ b c d ∧
        (prod.snd (X := graphAmbient ρ c d ⨯ graphAmbient ρ b c)).left z ∈ graphLocus ρ a b := hz
  have h₁ : (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b))).left z ∈
      OneLabel.pairLocus ρ a b d := by
    refine ⟨?_, ?_⟩
    · exact (congrArg (fun f : _ ⟶ graphAmbient ρ b d => f.left z ∈ graphLocus ρ b d)
        (prod.map_fst _ _)).mpr (graphComp_mem_of_mem_pairLocus hbc hcd hz₁)
    · exact (congrArg (fun f : _ ⟶ graphAmbient ρ a b => f.left z ∈ graphLocus ρ a b)
        ((prod.map_snd _ _).trans (Category.comp_id _))).mpr hz₂
  refine (mem_relativeDimensionPart_iff _ (mem_dimensionLocus_prod
    (hρ.mem_dimensionLocus_pair hbc hcd hz₁)
      (hρ.graphLocus_subset_dimensionLocus hab hz₂))
    (hρ.graphLocus_subset_dimensionLocus (hab.trans (hbc.trans hcd))
      (graphComp_mem_of_mem_pairLocus hab (hbc.trans hcd) h₁))).2 ?_
  push_cast
  simp only [mul_pow, ← Finset.mul_sum]
  ring

end Dimensions

end SatakeTheory

end
