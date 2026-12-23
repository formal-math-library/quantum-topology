import Canon.Lemmas.Skein.ComponentCount
import Canon.Bordism.Gluing

/-!
# The number of components of a union of framed links

Continuous injective maps between Hausdorff manifolds keep the number of components of a framed
link, and a framed link which is the union of the disjoint images of two framed links has as
many components as the two together.  The two maps of a gluing of bordisms send framed links of
the two pieces to disjoint sets, since framed links avoid the boundary.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]

/-- Every point of a framed link is an interior point of the manifold. -/
theorem isInteriorPoint_of_mem {L : FramedLink I M} {x : M} (hx : x ∈ L) :
    I.IsInteriorPoint x := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hx' : x ∈ bandSet b := hL ▸ (show x ∈ (L : Set M) from hx)
  obtain ⟨i, s, t, ht, rfl⟩ := hx'
  exact hb.2.2.2.2 i s t ht

/-- In a Hausdorff manifold a framed link is the union of finitely many pairwise disjoint compact
connected sets, as many as it has components. -/
theorem exists_pieces [T2Space M] (L : FramedLink I M) :
    ∃ (n : ℕ) (C : Fin n → Set M), (∀ i, IsConnected (C i)) ∧ (∀ i, IsCompact (C i)) ∧
      Pairwise (Disjoint on C) ∧ (L : Set M) = ⋃ i, C i ∧ L.numComponentsB = n := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  exact ⟨n, band b, hb.isConnected_band, hb.isCompact_band, hb.pairwise_disjoint_band,
    hL.trans (bandSet_eq_iUnion b), numComponents_eq hb hL⟩

/-- A framed link which is the union of the disjoint images of two framed links under continuous
injective maps of Hausdorff manifolds has as many components as the two together. -/
theorem numComponents_eq_add [T2Space M₁] [T2Space M₂] [T2Space M] {j₁ : M₁ → M} {j₂ : M₂ → M}
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hi₁ : Injective j₁) (hi₂ : Injective j₂)
    {L₁ : FramedLink I₁ M₁} {L₂ : FramedLink I₂ M₂} {L : FramedLink I M}
    (hd : Disjoint (j₁ '' (L₁ : Set M₁)) (j₂ '' (L₂ : Set M₂)))
    (hL : (L : Set M) = j₁ '' (L₁ : Set M₁) ∪ j₂ '' (L₂ : Set M₂)) :
    L.numComponentsB = L₁.numComponentsB + L₂.numComponentsB := by
  obtain ⟨n₁, C₁, hc₁, hk₁, hd₁, hu₁, hn₁⟩ := L₁.exists_pieces
  obtain ⟨n₂, C₂, hc₂, hk₂, hd₂, hu₂, hn₂⟩ := L₂.exists_pieces
  let D : Fin n₁ ⊕ Fin n₂ → Set M := Sum.elim (fun i => j₁ '' C₁ i) (fun i => j₂ '' C₂ i)
  have hD : ∀ k, IsConnected (D k) := by
    rintro (i | i)
    · exact (hc₁ i).image _ hj₁.continuousOn
    · exact (hc₂ i).image _ hj₂.continuousOn
  have hDcl : ∀ k, IsClosed (D k) := by
    rintro (i | i)
    · exact ((hk₁ i).image hj₁).isClosed
    · exact ((hk₂ i).image hj₂).isClosed
  have hsub₁ : ∀ i, j₁ '' C₁ i ⊆ j₁ '' (L₁ : Set M₁) := fun i =>
    image_mono (hu₁ ▸ subset_iUnion C₁ i)
  have hsub₂ : ∀ i, j₂ '' C₂ i ⊆ j₂ '' (L₂ : Set M₂) := fun i =>
    image_mono (hu₂ ▸ subset_iUnion C₂ i)
  have hDd : Pairwise (Disjoint on D) := by
    rintro (i | i) (k | k) hik
    · exact (disjoint_image_iff hi₁).2 (hd₁ fun h => hik (by rw [h]))
    · exact hd.mono (hsub₁ i) (hsub₂ k)
    · exact (hd.mono (hsub₁ k) (hsub₂ i)).symm
    · exact (disjoint_image_iff hi₂).2 (hd₂ fun h => hik (by rw [h]))
  have hU : (L : Set M) = ⋃ k, D k := by
    rw [hL, hu₁, hu₂, image_iUnion, image_iUnion, iUnion_sum]
    rfl
  unfold numComponentsB at hn₁ hn₂ ⊢
  rw [hU, FinitePieces.card_connectedComponents hD hDcl hDd, Nat.card_sum, Nat.card_fin,
    Nat.card_fin, hn₁, hn₂]

/-- A framed link which is the image of a framed link under a continuous injective map of
Hausdorff manifolds has as many components as that link. -/
theorem numComponents_eq_of_image_of_injective [T2Space M₁] [T2Space M] {j : M₁ → M}
    (hj : Continuous j) (hi : Injective j) {L₁ : FramedLink I₁ M₁} {L : FramedLink I M}
    (hL : (L : Set M) = j '' (L₁ : Set M₁)) : L.numComponentsB = L₁.numComponentsB := by
  obtain ⟨n₁, C₁, hc₁, hk₁, hd₁, hu₁, hn₁⟩ := L₁.exists_pieces
  have hU : (L : Set M) = ⋃ i, j '' C₁ i := by
    rw [hL, hu₁, image_iUnion]
  unfold numComponentsB at hn₁ ⊢
  rw [hU, FinitePieces.card_connectedComponents (fun i => (hc₁ i).image _ hj.continuousOn)
    (fun i => ((hk₁ i).image hj).isClosed)
    (fun i k hik => (disjoint_image_iff hi).2 (hd₁ hik)), Nat.card_fin, hn₁]

end Skein.FramedLink

namespace BordismB.IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The two maps of a gluing of bordisms send framed links of the two pieces to disjoint sets:
the images meet only along the common boundary, which framed links avoid. -/
theorem disjoint_image_framedLink (h : W₁.IsGluing W₂ X j₁ j₂)
    (L₁ : Skein.FramedLink (𝓡∂ (m + 1)) W₁.carrier)
    (L₂ : Skein.FramedLink (𝓡∂ (m + 1)) W₂.carrier) :
    Disjoint (j₁ '' (L₁ : Set W₁.carrier)) (j₂ '' (L₂ : Set W₂.carrier)) := by
  rw [Set.disjoint_left]
  rintro x ⟨w₁, hw₁, rfl⟩ ⟨w₂, -, h12⟩
  obtain ⟨y, rfl, -⟩ := (h.2.2.1.2 w₁ w₂).1 h12.symm
  have hint := Skein.FramedLink.isInteriorPoint_of_mem (show _ ∈ L₁ from hw₁)
  have hbd : W₁.outCollar (Manifold.halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary W₁.carrier := by
    rw [W₁.boundary_eq]
    exact Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], rfl⟩
  exact ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hbd

end BordismB.IsGluing
