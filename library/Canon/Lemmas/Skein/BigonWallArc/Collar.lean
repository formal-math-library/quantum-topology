/-
The collar of a germ beside a finger in a box at a wall.
-/
import Canon.Lemmas.Skein.BigonWallArc.Basic
import Canon.Lemmas.Skein.BigonCollarFinger

/-!
# The collar of a germ beside a finger in a box at a wall

A germ of a tangle of the thickened strip with a last arc whose core lies in a box at a wall
(`Skein.Bigon.wallBox`) which no other core meets: for small widths the collars of the other
components beside the last arc form a family of germs
(`Skein.Bigon.exists_isTangleGermFamily_collar_snoc`).  This is
`Skein.Bigon.exists_collarWidth_snoc` for boxes, along the path of collar times
`Real.smoothTransition`, which goes from the germ itself to its collar at the time `1`.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

/-- **The collar beside a finger in a box.**  A germ with a last arc whose core lies in a box
at a wall, over a closed set, which no other core meets: the collars of the other components,
of small widths, beside the last arc form a family of germs. -/
theorem exists_isTangleGermFamily_collar_snoc {n m : ℕ}
    {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {a₀ : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {φ : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {e r : ℝ} {K : Set (ℝ × ℝ)}
    (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (Fin.snoc a₀ φ))
    (he : e = 0 ∨ e = 1) (_hr : 0 < r) (hr' : r < 1 / 2) (_hK : IsClosed K)
    (hfree : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c a₀ k s ∉ wallBox e r K)
    (hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ (t, 0) ∈ wallBox e r K) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ ∈ Ioc 0 δ₀,
      IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (fun u i => collarClosed (Real.smoothTransition u) (c i))
        (fun u => Fin.snoc (fun j => collarArc δ (Real.smoothTransition u) (a₀ j)) φ) := by
  have hc : ∀ i s, ∀ t ∈ Icc (0 : ℝ) 1, (c i (s, 0)).1.2 = (φ (t, 0)).1.2 →
      (c i (s, 0)).2 = (φ (t, 0)).2 → r < |((c i (s, 0)).1.1 : ℝ) - e| := by
    intro i s t ht e1 e2
    by_contra hle
    refine hfree (Sum.inl i) s (mem_univ s) ⟨not_lt.1 hle, ?_⟩
    rw [core_inl, e1, e2]
    exact (hφ t ht).2
  have ha : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (a₀ j (τ, 0)).1.2 = (φ (t, 0)).1.2 → (a₀ j (τ, 0)).2 = (φ (t, 0)).2 →
      r < |((a₀ j (τ, 0)).1.1 : ℝ) - e| := by
    intro j τ hτ t ht e1 e2
    by_contra hle
    refine hfree (Sum.inr j) τ hτ ⟨not_lt.1 hle, ?_⟩
    rw [core_inr, e1, e2]
    exact (hφ t ht).2
  obtain ⟨δ₀, hpos, hle, hfam⟩ :=
    exists_collarWidth_snoc hg he hr' (fun t ht => (hφ t ht).1) hc ha
  exact ⟨δ₀, hpos, hle, fun δ hδ => hfam (fun _ => δ) Real.smoothTransition contDiff_const
    Real.smoothTransition.contDiff (fun _ => hδ)
    fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩⟩

end Bigon

end Skein
