/-
The degree count for a pair with generators of the stalks of vanishing cycles.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PieceCount
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.Existence
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorDescent

/-!
# The hypercohomology of the perverse sheaf of a pair

Let the intersection of a pair be the union of finitely many disjoint open pieces, each with
one-dimensional hypercohomology of the constant sheaf in its degree.  If charts cover it, the
vanishing cycles have natural generators and one family lies over it by an open surjection with
connected fibres, then the pair has a perverse sheaf and every one has hypercohomology of
dimension the number of pieces.

## Main results

* `FarTopology.SkeinFloer.StalkGenerators.exists_and_rank_eq_card`.
-/

open CategoryTheory Limits TopologicalSpace Topology Opposite

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {k : Type} [Field k] {ι : Type} [Finite ι] {Y : ι → TopCat.{0}} {e : ∀ i, Y i ⟶ L.intersection}
  {d : ι → ℤ}

/-- **Existence and count**: the pair has a perverse sheaf and each has hypercohomology of
dimension the number of pieces. -/
theorem StalkGenerators.exists_and_rank_eq_card (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun a b => Disjoint (Set.range (e a)) (Set.range (e b)))
    (hc : ∀ x, ∃ i, x ∈ Set.range (e i))
    (G : StalkGenerators L k (fun i => pieceOpens (he i)) d) (n : ℤ)
    (hF : ∀ i, Nonempty ((ClassicalLanglands.hypercohomology k (Y i) n).obj
      (singlePlus (d i) (rankOneSheaf k (Y i))) ≃ₗ[k] k))
    (hcov : ∀ x : L.intersection, ∃ c : ChartFamily L,
      c.paramDim = 0 ∧ x ∈ Set.range c.toIntersection)
    (c : ChartFamily L) (S : Opens c.crit)
    (hsurj : ∀ x : L.intersection, ∃ z ∈ S, c.toIntersection z = x)
    (hopen : IsOpenMap fun z : S => c.toIntersection z.1)
    (hconn : ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x})) :
    (∃ K, IsPerverseSheafOfPair L k K) ∧
      ∀ K, IsPerverseSheafOfPair L k K →
        Module.rank k ((ClassicalLanglands.hypercohomology k L.intersection n).obj K) =
          (Nat.card ι : Cardinal) := by
  have hd' : Pairwise fun a b => Disjoint (pieceOpens (he a)) (pieceOpens (he b)) := fun a b hab =>
    disjoint_iff.2 (pieceOpens_inf_eq_bot he hd hab)
  have hc' : ⨆ i, pieceOpens (he i) = ⊤ := top_le_iff.1 (le_iSup_pieceOpens he hc)
  obtain ⟨K, -, -, hK⟩ := G.exists_isPerverseSheafOfPair hd' hc' hcov
  refine ⟨⟨K, hK⟩, fun K' hK' => ?_⟩
  obtain ⟨s, hs⟩ := G.exists_pieceGenerators hc' c S hsurj hopen hconn hK'
  exact rank_hypercohomology_eq_card_of_pieceGenerators he hd hc K' d s hs n hF

end FarTopology.SkeinFloer

end
