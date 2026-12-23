import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.SlotKernel

/-!
# A conjugated tree seen in a chart on its slots

A conjugate of the braid of a tree on the first slots has an insertion that moves only in a box
met by the slots of the tree at their new places, in a ninth of their height. In the chart of
that box the insertion is one of the tree itself.

## Main results

* `Canon.SlabTangle.exists_conjChart`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N M : ℕ}

/-- An insertion of a conjugated tree is, in a chart on the slots of the tree carried along by
the conjugation, an insertion of the tree. -/
theorem exists_conjChart {t : BraidWord (N + 2)}
    (ht : BraidWord.IsTreeWord N t ∨ BraidWord.IsTreeWord N (BraidWord.invWord t))
    (hNM : N + 2 ≤ M) {v : BraidGroup M} {pos : Fin (N + 2) → Fin M}
    (hv : ∀ q, BraidGroup.toPerm v (Fin.castLE hNM q) = pos q) {obst : Finset (Fin M)}
    {obst₀ : Finset (Fin (N + 2))} (hobst₀ : ∀ p, p ∈ obst₀ ↔ pos p ∈ obst)
    (hne : obst₀ ≠ Finset.univ) :
    ∃ (j : V → V) (Z : Fin M → Set V) (X₀ : Fin (N + 2) → Set V),
      (∀ e, Skein.IsPositiveEmbedding (standardOrientation 3) e →
        Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j)) ∧
      (∀ p, ∀ z ∈ Icc (-1 : ℝ) 2, j (slotLine p z) = slotLine (pos p) ((z + 4) / 9)) ∧
      IsInsertion obst (v * BraidGroup.inclusion hNM (BraidGroup.ofWord t) * v⁻¹) Z ∧
      IsInsertion obst₀ (BraidGroup.ofWord t) X₀ ∧
      ∀ (e : V → V) (γ : SlabTangle n h), Crosses e obst γ →
        ∃ γ₁, IsInserted e obst Z γ γ₁ ∧ IsInserted (e ∘ j) obst₀ X₀ γ γ₁ := by
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective v
  set obst₁ : Finset (Fin M) :=
    Finset.univ.filter fun q => BraidGroup.toPerm (BraidGroup.ofWord a) q ∈ obst with hobst₁
  have hpos : ∀ q, bottomPerm a (pos q) = Fin.castLE hNM q := fun q => by
    show (BraidGroup.toPerm (BraidGroup.ofWord a))⁻¹ (pos q) = _
    simp [← hv]
  have hobst : ∀ p, p ∈ obst ↔ bottomPerm a p ∈ obst₁ := fun p => by
    simp [hobst₁, bottomPerm]
  obtain ⟨W, hW, hWt⟩ := exists_isCarried_castLE t hNM
  obtain ⟨j₂, X, X₀, hj₂pos, hj₂box, hj₂slot, hX, hX₀, hins⟩ := exists_shearChart (n := n)
    (h := h) ht hW (obst := obst₁) (obst₀ := obst₀) (fun p => by simp [hobst₁, hobst₀, hv]) hne
  rw [hWt] at hX
  obtain ⟨j₁, Z, hj₁pos, hj₁point, hZ, hins₁⟩ := exists_conj_inserted (n := n) (h := h) a hobst
    (BraidGroup.toPerm_inclusion hNM _ (toPerm_treeWord ht)) hX
  refine ⟨j₁ ∘ j₂, Z, X₀, fun e he => hj₂pos _ (hj₁pos e he), fun p z hz => ?_, hZ, hX₀,
    fun e γ hγ => ?_⟩
  · rw [comp_apply, hj₂slot, ← hpos p]
    exact hj₁point (pos p) z hz
  · obtain ⟨δ, hδ, hδZ⟩ := hins₁ e γ hγ
    exact ⟨δ, hδZ, hins _ _ _ hδ⟩

end Canon.SlabTangle
