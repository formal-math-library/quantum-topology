/-
The tree of bubbles at a point of concentration exists.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.BubbleTree

/-!
# The recursion

If along a subsequence every sequence with one point of concentration of at least the quantum has
a bubble, it has a tree of bubbles: the amount at a child on the edge, or on the plane, is less by
half the quantum, and a child inside the half plane lives on the plane.

## Main results

* `Symplectic.GromovCompactness.IsBubbleSeq.comp`: subsequences.
* `Symplectic.GromovCompactness.exists_bubbleTree`: the tree.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {L : Set X} {e : X → W} {Ω : X → W →L[ℝ] W →L[ℝ] ℝ}
  {J : Option ℕ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Set (ℝ × ℝ)} {ρ : ℝ} {v : ℕ → ℝ × ℝ → X} {w : ℝ × ℝ → X} {m ħ : ℝ}

omit [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Two reindexings of structures make one. -/
theorem reindex_comp {α : Type*} (J : Option ℕ → α) (a b : ℕ → ℕ) :
    (J ∘ Option.map a) ∘ Option.map b = J ∘ Option.map (a ∘ b) :=
  funext fun i => by cases i <;> rfl

/-- A subsequence has one point of concentration too. -/
theorem IsBubbleSeq.comp (h : IsBubbleSeq L e Ω J S ρ v w m) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    IsBubbleSeq L e Ω (J ∘ Option.map φ) S ρ (fun k => v (φ k)) w m where
  side := h.side
  pos := h.pos
  holomorphic k := h.holomorphic (φ k)
  finite k := h.finite (φ k)
  limit := h.limit
  tendsto := h.tendsto.comp_subseq hφ
  mass_pos := h.mass_pos
  mass := h.mass.comp_subseq hφ

/-- The measure of the recursion: twice the number of half quanta in `m`, and one more on the
half plane. -/
def bubbleRank (ħ : ℝ) (S : Set (ℝ × ℝ)) (m : ℝ) : ℕ :=
  open Classical in 2 * ⌊2 * m / ħ⌋₊ + if S = univ then 0 else 1

/-- The rank drops at each point of a bubble. -/
theorem bubbleRank_lt {S' : Set (ℝ × ℝ)} {z : ℝ × ℝ} {m' : ℝ} (hħ : 0 < ħ) (hm : ħ ≤ m')
    (hle : m' ≤ m) (hdrop : z ∈ scalingCentres S → m' ≤ m - ħ / 2)
    (hin : z ∈ scalingCentres S → S' = S) (hout : z ∉ scalingCentres S → S' = univ) :
    bubbleRank ħ S' m' < bubbleRank ħ S m := by
  unfold bubbleRank
  by_cases hz : z ∈ scalingCentres S
  · rw [hin hz]
    have h2 : ⌊2 * m' / ħ⌋₊ + 1 ≤ ⌊2 * m / ħ⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      have hm0 : 0 ≤ 2 * m' / ħ := div_nonneg (by linarith) hħ.le
      refine (add_le_add (Nat.floor_le hm0) le_rfl).trans ?_
      rw [div_add_one hħ.ne', div_le_div_iff_of_pos_right hħ]
      linarith [hdrop hz]
    omega
  · have hS : S ≠ univ := fun h => hz (by simp [h, scalingCentres_univ])
    have h1 : ⌊2 * m' / ħ⌋₊ ≤ ⌊2 * m / ħ⌋₊ :=
      Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hħ.le)
    rw [hout hz, if_pos rfl, if_neg hS]
    omega

/-- **The tree of bubbles.**  If every sequence with one point of concentration of at least the
quantum has a bubble along a subsequence, it has a tree of bubbles along one. -/
theorem exists_bubbleTree (hħ : 0 < ħ)
    (hset : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → IsCurveSetting L e Ω (J ∘ Option.map φ))
    (hnode : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ S ρ v w m,
      IsBubbleSeq L e Ω (J ∘ Option.map φ) S ρ v w m → ħ ≤ m →
        ∃ (ψ : ℕ → ℕ) (p : ℕ → ℝ × ℝ) (δ : ℕ → ℝ) (u : ℝ × ℝ → X) (B : Finset (ℝ × ℝ))
          (mass : ℝ × ℝ → ℝ), StrictMono ψ ∧
          IsBubbleNode L e Ω (J none) ħ S (fun k => v (ψ k)) (w 0) m p δ u B mass)
    {φ₀ : ℕ → ℕ} (hφ₀ : Tendsto φ₀ atTop atTop)
    (h : IsBubbleSeq L e Ω (J ∘ Option.map φ₀) S ρ v w m) (hm : ħ ≤ m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Nonempty (BubbleTree L e Ω (J none) ħ S (fun k => v (φ k)) w m) := by
  classical
  induction hn : bubbleRank ħ S m using Nat.strong_induction_on generalizing φ₀ S ρ v w m with
  | _ n ih =>
  obtain ⟨ψ, p, δ, u, B, mass, hψ, hnd⟩ := hnode φ₀ hφ₀ S ρ v w m h hm
  -- one subsequence for all the points
  have key : ∀ s ⊆ B, ∀ χ₀ : ℕ → ℕ, Tendsto χ₀ atTop atTop → ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∀ z ∈ s, ∃ S', (z ∈ scalingCentres S → S' = S) ∧ (z ∉ scalingCentres S → S' = univ) ∧
        Nonempty (BubbleTree L e Ω (J none) ħ S'
          (fun k => v (ψ (χ₀ (χ k))) ∘ affineMap (affineMap (p (χ₀ (χ k))) (δ (χ₀ (χ k))) z)
            (δ (χ₀ (χ k)))) (u ∘ affineMap z 1) (mass z)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ _ _ => ⟨id, strictMono_id, by simp⟩
    | @insert z s hz ihs =>
      intro hsub χ₀ hχ₀
      obtain ⟨χ₁, hχ₁, h1⟩ := ihs ((Finset.subset_insert z s).trans hsub) χ₀ hχ₀
      set a : ℕ → ℕ := χ₀ ∘ χ₁ with ha
      have hat : Tendsto a atTop atTop := hχ₀.comp hχ₁.tendsto_atTop
      have hzB : z ∈ B := hsub (Finset.mem_insert_self z s)
      have hψa : Tendsto (ψ ∘ a) atTop atTop := hψ.tendsto_atTop.comp hat
      obtain ⟨N, S', ρ', hin, hout, hchild⟩ :=
        (hnd.comp hat).exists_isBubbleSeq_child
          (J := (J ∘ Option.map φ₀) ∘ Option.map (ψ ∘ a))
          (by rw [reindex_comp]; exact hset _ (hφ₀.comp hψa))
          (h.comp hψa) hħ hzB
      rw [reindex_comp, reindex_comp] at hchild
      have hN : Tendsto (fun k => k + N) atTop atTop := tendsto_add_atTop_nat N
      have hlt : bubbleRank ħ S' (mass z) < n := hn ▸ bubbleRank_lt hħ (hnd.le_mass z hzB)
        (hnd.mass_le hħ.le hzB) (hnd.mass_le_sub z hzB) hin hout
      obtain ⟨χ₂, hχ₂, ⟨T⟩⟩ := ih _ hlt (hφ₀.comp (hψa.comp hN)) hchild (hnd.le_mass z hzB) rfl
      refine ⟨χ₁ ∘ fun k => χ₂ k + N, hχ₁.comp (hχ₂.add_const N), fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨S', hin, hout, ⟨T⟩⟩
      · obtain ⟨S'', h2, h3, ⟨T'⟩⟩ := h1 y hy
        exact ⟨S'', h2, h3, ⟨T'.comp (hχ₂.add_const N).tendsto_atTop⟩⟩
  obtain ⟨χ, hχ, hall⟩ := key B Subset.rfl id tendsto_id
  exact ⟨ψ ∘ χ, hψ.comp hχ,
    BubbleTree.exists_of_children h.side (hnd.comp hχ.tendsto_atTop) hall⟩

end Symplectic.GromovCompactness
