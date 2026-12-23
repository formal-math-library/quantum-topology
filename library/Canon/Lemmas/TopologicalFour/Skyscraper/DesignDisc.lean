/-
A flat framed disc from a design shared with the standard handle.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.Design
import Canon.Lemmas.TopologicalFour.Skyscraper.Replication.ChartedDisc

/-!
# The disc given by a common design

When a compact space with charts and the bidisc share a design, the bidisc's collapse is near
homeomorphisms fixed on the boundary, and the thickened gaps miss the boundary, then the space
contains the bidisc, embedded with open interior and with the values of the design on the part
`‖z.1‖ = 1` of its boundary: a flat disc with a framing, attached as the design prescribes.

* `TopologicalFour.Skyscraper.exists_framedDisc_of_designs`.
-/

open Metric Set Function
open scoped Topology

namespace TopologicalFour.Skyscraper

universe u

variable {ι : Type*} [Countable ι] {D : Type u} [MetricSpace D] [CompactSpace D] {X : Type*}
  [MetricSpace X] [CompactSpace X] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- A design shared with the bidisc gives a framed disc: an embedding of the bidisc with open
interior around the central disc which on the side follows the design. -/
theorem exists_framedDisc_of_designs (hrk : 1 < Module.rank ℝ (E₁ × E)) {d : D → X}
    {U : ι → Set X} {F G : ι → Set D} {d' : D → closedBall (0 : E₁ × E) 1}
    {V : ι → Set (closedBall (0 : E₁ × E) 1)} (hX : HasGaps d U F) (hH : HasGaps d' V F)
    (hc : ∀ i, IsClosed (G i)) (hd : Pairwise (Disjoint on G)) (hFG : ∀ i, F i ⊆ G i)
    (hn : ∀ δ > 0, {i | δ < diam (G i)}.Finite) (hdense : interior (closure (⋃ i, G i)) = ∅)
    {A : Set D} (hA : ∀ i, Disjoint A (G i))
    (hbdry : ∀ z : closedBall (0 : E₁ × E) 1, z ∈ d' '' A ↔ ‖(z : E₁ × E)‖ = 1)
    (hnear : ∀ (Q : Type u) [MetricSpace Q] [CompactSpace Q] (g : closedBall (0 : E₁ × E) 1 → Q),
      Continuous g → Surjective g →
      (∀ x y, g x = g y ↔ x = y ∨ ∃ i, x ∈ V i ∪ d' '' G i ∧ y ∈ V i ∪ d' '' G i) →
      ∃ e : closedBall (0 : E₁ × E) 1 ≃ₜ Q, ∀ a ∈ A, e (d' a) = g (d' a))
    (hchart : ∀ x, ∃ W ∈ 𝓝 x, ∃ j : X → E₁ × E, ContinuousOn j W ∧ InjOn j W ∧
      ∀ O, IsOpen O → O ⊆ W \ d '' A → IsOpen (j '' O)) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ < 1 ∧
      ∃ Φ : closedBall (0 : E₁ × E) 1 → X, Topology.IsEmbedding Φ ∧
        (∀ z : closedBall (0 : E₁ × E) 1, ‖(z : E₁ × E).1‖ = 1 →
          ∀ a ∈ A, (d' a : E₁ × E) = boxChart 0 hρ.ne' z → Φ z = d a) ∧
        IsOpen (Φ '' {z : closedBall (0 : E₁ × E) 1 | ‖(z : E₁ × E)‖ < 1}) ∧
        ∀ z : closedBall (0 : E₁ × E) 1, Φ z ∈ d '' A → ‖(z : E₁ × E).1‖ = 1 := by
  have : ProperSpace (E₁ × E) := FiniteDimensional.proper ℝ _
  obtain ⟨φ, hφ, hφs, hφA, hφpre, S, hSc, hSd, hSb, hφi⟩ :=
    exists_map_of_commonQuotient hX hH hc hd hFG hn hdense hA hnear
  set f : X → E₁ × E := fun x => φ x with hfdef
  have hA' : ∀ x, ‖f x‖ = 1 ↔ x ∈ d '' A := fun x => by
    rw [← hφpre, mem_preimage, hbdry]
  have hS1 : ∀ z ∈ Subtype.val '' S, ‖z‖ < (1 : ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => ?_
    exact hSb.notMem_of_mem_left hz ((hbdry z).2 h)
  have hSd' : IsNowhereDense (Subtype.val '' S : Set (E₁ × E)) := by
    -- an open set of the space inside the closure meets the open bidisc
    rw [IsNowhereDense,
      isClosed_closedBall.isClosedEmbedding_subtypeVal.closure_image_eq S,
      eq_empty_iff_forall_notMem]
    intro z hz
    have hzb : z ∈ interior (closedBall (0 : E₁ × E) 1) :=
      interior_mono (image_subset_iff.2 fun y _ => y.2) hz
    have hsub : (Subtype.val ⁻¹' interior (Subtype.val '' closure S) :
        Set (closedBall (0 : E₁ × E) 1)) ⊆ interior (closure S) :=
      interior_maximal (fun y hy => by
        obtain ⟨y', hy', e⟩ := interior_subset hy
        exact Subtype.ext e ▸ hy') (isOpen_interior.preimage continuous_subtype_val)
    have := hsub (show (⟨z, interior_subset hzb⟩ : closedBall (0 : E₁ × E) 1) ∈ _ from hz)
    rw [hSd] at this
    exact this
  obtain ⟨ρ, hρ, hρ1, Φ, hΦ, hΦb, hΦsph, hopen⟩ := exists_framedDisc_of_charts hrk
    (f := f) (continuous_subtype_val.comp hφ)
    (fun z hz => ⟨(hφs ⟨z, mem_closedBall_zero_iff.2 hz⟩).choose,
      congrArg Subtype.val (hφs _).choose_spec⟩)
    (hSc.image _) hSd' hS1
    (fun x y hxy hx => hφi x y (Subtype.ext hxy) fun h => hx ⟨_, h, rfl⟩)
    (fun x => by
      obtain ⟨W, hW, j, hj, hji, hjo⟩ := hchart x
      refine ⟨W, hW, j, hj, hji, fun O hO hOW => hjo O hO fun y hy => ⟨(hOW hy).1, fun hyA => ?_⟩⟩
      exact (mem_ball_zero_iff.1 (hOW hy).2).ne ((hA' y).2 hyA))
  refine ⟨ρ, hρ, hρ1, Φ, hΦ, fun z hz a ha he => ?_, hopen,
    fun z hz => hΦsph z ((hA' _).2 hz)⟩
  have h1 : φ (Φ z) = d' a := Subtype.ext ((hΦb z hz).trans he.symm)
  refine hφi _ _ (h1.trans (hφA a ha).symm) fun hS => hSb.notMem_of_mem_left hS ?_
  rw [h1]
  exact mem_image_of_mem d' ha

end TopologicalFour.Skyscraper
