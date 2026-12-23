/-
Minus grid homology of a knot and of its reverse, and the reverse of a Heegaard diagram.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.KnotFloer.TorsionDistance

/-!
# Reversing a knot

Exchanging the two basepoints of a Heegaard diagram of a knot gives a diagram of the reversed knot.
Transposing a grid diagram does the same and keeps minus grid homology, so a knot and its reverse
have isomorphic minus grid homology over `F₂[v]`.

## Main results

* `MixedLemmas.KnotFloer.isDiagramOf_reverse`: the diagram of the reverse.
* `MixedLemmas.KnotFloer.nonempty_linearEquiv_of_presentsAt_reverse`: the homologies.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer

namespace MixedLemmas.KnotFloer

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Minus grid homology does not see the orientation of a knot.** -/
theorem nonempty_linearEquiv_of_presentsAt_reverse {n n' : ℕ} {G : Grid.Diagram n}
    {G' : Grid.Diagram n'} {c : Fin n} {c' : Fin n'} (h : G.PresentsAt ![c] K)
    (h' : G'.PresentsAt ![c'] K.reverse) :
    Nonempty (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c] ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c']) := by
  obtain ⟨m, hm⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1
    (GridConcordance.presents_transpose h.presents)
  obtain ⟨a, rfl⟩ : ∃ a, m = ![a] := ⟨m 0, funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl⟩
  have aux : ∀ {m : ℕ} {D : Grid.Diagram m} {a : Fin m}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      D.PresentsAt ![a] L → Nonempty (D.Component ≃ Fin 1) := fun hD => by
    obtain ⟨-, ⟨hb, -⟩, -⟩ := hD
    exact ⟨(Equiv.ofBijective _ hb).symm⟩
  obtain ⟨e⟩ := aux h
  obtain ⟨e'⟩ := aux hm
  have hS := Grid.isSignFunction_of_two_eq_zero (k := ZMod 2) (by decide)
    fun _ : Grid.EmptyRectB n => 1
  obtain ⟨⟨Φ, hΦ, -⟩, -⟩ := Grid.Diagram.minusHatEquiv_transpose G ![c] e e'
    (fun _ => Subsingleton.elim _ _) hS hS
  obtain ⟨e₁, -⟩ := Grid.Diagram.exists_markedMinusHomology_linearEquiv_of_comp_eq G.transpose hS
    (G.O ∘ ![c]) ![a] fun _ => e'.injective (Subsingleton.elim _ _)
  obtain ⟨e₂⟩ := _root_.KnotFloer.nonempty_linearEquiv_of_presentsAt hm h'
  exact ⟨(Grid.Diagram.markedLinearEquiv Φ hΦ).trans (e₁.trans e₂)⟩

/-- **Exchanging the basepoints of a Heegaard diagram reverses the knot.** -/
theorem isDiagramOf_reverse {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {d : ℕ} {a b : Fin d → Set S} {w z : S}
    (h : IsKnotFilteredComplex.IsDiagramOf a b w z K) :
    IsKnotFilteredComplex.IsDiagramOf a b z w K.reverse := by
  obtain ⟨H₁, H₂, α, β, ι, hk, hc, ha, hb⟩ := h
  refine ⟨H₁, H₂, α, β, ι,
    ⟨hk.isPointed.symm, fun i => ?_, hk.disjoint_basepoints.symm, ?_, ?_, ?_⟩,
    { hc with isPointed := hk.isPointed.2 }, ha, hb⟩
  · obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := hk.crosses i
    refine ⟨-t, -s, ε, hε, ?_, ?_, fun u hu' => ?_⟩
    · rw [Knot.Link.reverse_apply, neg_neg]; exact ht
    · rw [Knot.Link.reverse_apply, neg_neg]; exact hs
    · obtain ⟨h1, h2, h3, h4⟩ := hu u hu'
      simp only [Knot.Link.reverse_apply, neg_sub, sub_neg_eq_add, neg_add_rev, neg_neg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rwa [add_comm]
      · rwa [neg_add_eq_sub]
      · rwa [add_comm]
      · rwa [neg_add_eq_sub]
  · rw [Knot.Link.carrier_reverse, union_comm]; exact hk.carrier_inter
  · rw [Knot.Link.carrier_reverse]; exact hk.lower_arcs
  · rw [Knot.Link.carrier_reverse]; exact hk.upper_arcs

end MixedLemmas.KnotFloer
