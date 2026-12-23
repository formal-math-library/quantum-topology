/-
The neighbours of a chamber behind its walls, up to the group of the chamber.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberWalls

/-!
# The neighbours of a chamber

Let walls of a chamber be indexed by circles and places so that two of them lie at one component
and one side exactly when the circles agree and the places are congruent, and so that every
component and side at the chamber occurs.  The neighbours behind them are then kept apart by the
group of the chamber, repeat with the periods, and make all neighbours.

## Main results

* `LowDimensionalTopology.Chambers.ChamberTree.adj_smul`: the group keeps adjacency.
* `LowDimensionalTopology.Chambers.ChamberTree.walls_facts`: the neighbours behind the walls.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut manifoldBoundary IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [PathConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] [ConnectedSpace M]
  {D : Doubling X M} {a₀ : D.seam} {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W}
  (R : ChamberTree D a₀ T)

namespace ChamberTree

omit [T2Space X] [CompactSpace X] [PathConnectedSpace X] in
include R in
/-- The group keeps adjacency. -/
theorem adj_smul {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀) (g : D.FlipGroup a₀) {v w : W}
    (h : T.Adj v w) : T.Adj (g • v) (g • w) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨P, rfl⟩ := R.bijective.2 v
  obtain ⟨P', rfl⟩ := R.bijective.2 w
  rcases ((D.doubledCut R.collar_mem_seam).graph_adj_iff hC₀.smallLoops).1
    ((R.adj_iff _ _).2 h) with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
  · obtain ⟨y, hy, q, rfl⟩ := e.exists_of
    obtain ⟨y', hy', q', -, hside⟩ := R.exists_smul_side g hy q
    rw [hside, hside, ← R.adj_iff,
      (D.doubledCut R.collar_mem_seam).graph_adj_iff hC₀.smallLoops]
    first
      | exact Or.inl ⟨_, rfl, rfl⟩
      | exact Or.inr ⟨_, rfl, rfl⟩

omit [CompactSpace X] in
/-- **The neighbours behind the walls of a chamber.** -/
theorem walls_facts {C₀ : TwoSidedCut M} (hC₀ : D.IsFlipCut a₀ C₀)
    {x : X} (hx : x ∈ cutSet R.cut.collar) (γ : Path (a₀ : X) x) (k : D.FlipGroup a₀) {w : W}
    (hk : k • R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
      Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) = w)
    {G : Type} [Group G] (e : G ≃* stabilizer (D.FlipGroup a₀) w)
    {n : ℕ} (full : Fin n → Bool) (len : Fin n → ℕ)
    (u : Fin n → ℤ → R.cut.surface) (sg : Fin n → ℤ → ℝ)
    (hsg : ∀ j i, sg j i = 1 ∨ sg j i = -1)
    (π : ∀ j i, Path x (R.cut.collar (u j i, sg j i))) (hπ : ∀ j i t, π j i t ∈ piece R.cut x)
    (hsame : ∀ j j' i i', (len j = 0 ∨ full j = false) → (len j' = 0 ∨ full j' = false) →
      (sg j i = sg j' i' ∧ (u j' i' : X) ∈ connectedComponentIn R.cut.surface (u j i) ↔
        j = j' ∧ (len j = 0 ∨ (len j : ℤ) ∣ i - i')))
    (hall : ∀ (u' : R.cut.surface) (s : ℝ), s = 1 ∨ s = -1 →
      R.cut.collar (u', s) ∈ piece R.cut x → ∃ j i, (len j = 0 ∨ full j = false) ∧
        sg j i = s ∧ (u' : X) ∈ connectedComponentIn R.cut.surface (u j i)) :
    let nb : Fin n → ℤ → W := fun j i => k • R.wallNeighbour (hsg j i) (u j i) (γ.trans (π j i))
    (∀ j j', len j = 0 → len j' = 0 →
      ∀ z, (e z : D.FlipGroup a₀) • nb j 0 = nb j' 0 → j = j') ∧
    (∀ j j', 0 < len j → 0 < len j' → full j = false → full j' = false →
      ∀ i i' z, (e z : D.FlipGroup a₀) • nb j i = nb j' i' → j = j' ∧ (len j : ℤ) ∣ i - i') ∧
    (∀ j j', len j = 0 → 0 < len j' → full j' = false →
      ∀ i z, (e z : D.FlipGroup a₀) • nb j 0 ≠ nb j' i) ∧
    (∀ j i, 0 < len j → full j = false →
      ∃ z, (e z : D.FlipGroup a₀) • nb j i = nb j (i + len j)) ∧
    ∀ w', T.Adj w w' → (∃ j, len j = 0 ∧ ∃ z, (e z : D.FlipGroup a₀) • nb j 0 = w') ∨
      ∃ j i, 0 < len j ∧ full j = false ∧ ∃ z, (e z : D.FlipGroup a₀) • nb j i = w' := by
  intro nb
  set P := R.region (D.copyPiece a₀ (Piece.of (cutSet_subset_compl R.cut hx) (qmk γ)) :
    Piece (D.base a₀) (D.fold ⁻¹' R.cut.surfaceᶜ)) with hP
  set N : Fin n → ℤ → W := fun j i => R.wallNeighbour (hsg j i) (u j i) (γ.trans (π j i)) with hN
  -- the group of the chamber, conjugated
  have hdown : ∀ (z : G) {j j' : Fin n} {i i' : ℤ}, (e z : D.FlipGroup a₀) • nb j i = nb j' i' →
      ∃ s : D.FlipGroup a₀, s • P = P ∧ s • N j i = N j' i' := fun z {j j' i i'} h => by
    refine ⟨k⁻¹ * (e z : D.FlipGroup a₀) * k, ?_, ?_⟩
    · rw [mul_smul, mul_smul, hk, mem_stabilizer_iff.1 (e z).2, inv_smul_eq_iff, hk]
    · rw [mul_smul, mul_smul, inv_smul_eq_iff]
      exact h
  have hup : ∀ (s : D.FlipGroup a₀), s • P = P → ∀ {v v' : W}, s • v = v' →
      ∃ z : G, (e z : D.FlipGroup a₀) • k • v = k • v' := fun s hs {v v'} h => by
    refine ⟨e.symm ⟨k * s * k⁻¹, mem_stabilizer_iff.2 ?_⟩, ?_⟩
    · rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hk.symm, hs, hk]
    · rw [e.apply_symm_apply, mul_smul, mul_smul, inv_smul_smul, h]
  have hsep : ∀ (z : G) {j j' : Fin n} {i i' : ℤ}, (len j = 0 ∨ full j = false) →
      (len j' = 0 ∨ full j' = false) → (e z : D.FlipGroup a₀) • nb j i = nb j' i' →
      j = j' ∧ (len j = 0 ∨ (len j : ℤ) ∣ i - i') := fun z {j j' i i'} hj hj' h => by
    obtain ⟨s, hs, hsn⟩ := hdown z h
    exact (hsame j j' i i' hj hj').1 (R.eq_of_smul_wallNeighbour hC₀ hx γ (hsg j i) (hsg j' i')
      (π j i) (hπ j i) (π j' i') (hπ j' i') s hs hsn)
  refine ⟨fun j j' hj hj' z h => (hsep z (.inl hj) (.inl hj') h).1,
    fun j j' hj _ hf hf' i i' z h => ⟨(hsep z (.inr hf) (.inr hf') h).1,
      (hsep z (.inr hf) (.inr hf') h).2.resolve_left hj.ne'⟩,
    fun j j' hj hj' hf' i z h => ?_, fun j i hj hf => ?_, fun w' hw' => ?_⟩
  · obtain rfl := (hsep z (.inl hj) (.inr hf') h).1
    omega
  · -- two walls at one component and side
    obtain ⟨hs1, hu1⟩ := (hsame j j i (i + len j) (.inr hf) (.inr hf)).2
      ⟨rfl, .inr (by simp)⟩
    obtain ⟨u₀, σ₀, hσ₀, π₀, hπ₀, hall₀⟩ := R.exists_smul_wallNeighbour hC₀ hx γ
      (R.wallNeighbour_spec hC₀ hx γ (hsg j i) (π j i) (hπ j i)).1
    obtain ⟨s₀, hs₀, hn₀⟩ := hall₀ u₀ π₀ hπ₀ (mem_connectedComponentIn u₀.2)
    obtain ⟨hσ, hcomp⟩ := R.eq_of_smul_wallNeighbour hC₀ hx γ hσ₀ (hsg j i) π₀ hπ₀ (π j i)
      (hπ j i) s₀ hs₀ hn₀
    have hreach : ∀ i', sg j i' = σ₀ →
        (u j i' : X) ∈ connectedComponentIn R.cut.surface u₀ →
        ∃ s : D.FlipGroup a₀, s • P = P ∧ s • N j i' = N j i := fun i' hi hu => by
      subst hi
      exact hall₀ (u j i') (π j i') (hπ j i') hu
    obtain ⟨s₂, hs₂, hn₂⟩ := hreach (i + len j) (hs1.symm.trans hσ.symm)
      (connectedComponentIn_eq hcomp ▸ hu1)
    exact hup s₂⁻¹ (inv_smul_eq_iff.2 hs₂.symm) (inv_smul_eq_iff.2 hn₂.symm)
  · -- every neighbour
    have hadj : T.Adj P (k⁻¹ • w') := by
      have := R.adj_smul hC₀ k⁻¹ hw'
      rwa [← hk, inv_smul_smul] at this
    obtain ⟨u₀, σ₀, hσ₀, π₀, hπ₀, hall₀⟩ := R.exists_smul_wallNeighbour hC₀ hx γ hadj
    obtain ⟨j, i, hji, hσ, hu⟩ := hall u₀ σ₀ hσ₀ (π₀.target ▸ hπ₀ 1)
    have hcomp := connectedComponentIn_eq hu
    have hreach : ∀ i', sg j i' = σ₀ →
        (u j i' : X) ∈ connectedComponentIn R.cut.surface u₀ →
        ∃ z, (e z : D.FlipGroup a₀) • nb j i' = w' := fun i' hi hu' => by
      subst hi
      obtain ⟨s, hs, hsn⟩ := hall₀ (u j i') (π j i') (hπ j i') hu'
      obtain ⟨z, hz⟩ := hup s hs hsn
      exact ⟨z, hz.trans (smul_inv_smul k w')⟩
    rcases Nat.eq_zero_or_pos (len j) with hl | hl
    · obtain ⟨hs0, hu0⟩ := (hsame j j i 0 hji hji).2 ⟨rfl, .inl hl⟩
      exact .inl ⟨j, hl, hreach 0 (hs0.symm.trans hσ) (hcomp ▸ hu0)⟩
    · exact .inr ⟨j, i, hl, hji.resolve_left hl.ne', hreach i hσ
        (hcomp ▸ mem_connectedComponentIn (u j i).2)⟩

end ChamberTree

end LowDimensionalTopology.Chambers
