/-
A stretch of any knot moved along segments of a band.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Replace

/-!
# Moves in a band of a second knot

A knot which is not the one of the band, but runs in the band on some stretches, has these
stretches moved along segments of the band. Two edge points of the segments at one point of the
knot must be one point up to periods, and the segments must avoid the rest of the moved knot.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsBandMap.exists_isotopic_bandMove`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {γ γ₂ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- **A stretch of a second knot is moved in the band.** -/
theorem IsBandMap.exists_isotopic_bandMove (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ₂) (hper : Periodic γ₂ 1)
    (hγi : ∀ s r, γ₂ s = γ₂ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ₂ s ≠ 0)
    {u₀ : ℝ} {O N : Set ℝ} (hO : IsOpen O) (hNc : IsCompact (closure N)) (hNO : closure N ⊆ O)
    (hOw : O ⊆ Ioo u₀ (u₀ + 1)) {L c : ℝ → ℝ × ℝ} (hL : ContDiffOn ℝ ∞ L O)
    (hc : ContDiffOn ℝ ∞ c O) (hbase : ∀ u ∈ O, a (L u) = γ₂ u)
    (hfix : ∀ u ∈ O, u ∉ N → c u = L u) (hL₁ : ∀ u ∈ O, |(L u).1| ≤ 1)
    (hc₁ : ∀ u ∈ O, |(c u).1| ≤ 1)
    (hedge : ∀ z ∈ image2 (movePoint L c) (Icc 0 1) O, ∀ w ∈ image2 (movePoint L c) (Icc 0 1) O,
      |z.1| = 1 → |w.1| = 1 → a z = a w → ∃ k : ℤ, w = z + (0, (k : ℝ)))
    (hoff : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ u ∈ N, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ N →
      a (movePoint L c s u) ≠ γ₂ r)
    (hinj : ∀ u ∈ N, ∀ r ∈ N, ∀ k : ℤ, c u = c r + (0, (k : ℝ)) → u = r)
    (hc' : ∀ u ∈ O, deriv c u ≠ 0) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ O, f (γ₂ u) = a (c u)) ∧ ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ₂ u) = γ₂ u := by
  have hfst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, |(movePoint L c s u).1| ≤ 1 := fun s hs u hu => by
    have h1 := abs_le.1 (hc₁ u hu)
    have h3 := abs_le.1 (hL₁ u hu)
    simp only [movePoint, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  have htrans : ∀ z ∈ image2 (movePoint L c) (Icc 0 1) O,
      ∀ w ∈ image2 (movePoint L c) (Icc 0 1) O, a z = a w → ∃ k : ℤ, w = z + (0, (k : ℝ)) := by
    intro z hz w hw he
    have hle : ∀ z ∈ image2 (movePoint L c) (Icc 0 1) O, |z.1| < 1 ∨ |z.1| = 1 := by
      rintro _ ⟨s, hs, u, hu, rfl⟩
      exact (hfst s hs u hu).lt_or_eq
    have hmem : ∀ z : ℝ × ℝ, |z.1| = 1 → a z ∈ range γ := by
      rintro ⟨x, θ⟩ hx
      rcases (abs_eq zero_le_one).1 hx with rfl | rfl
      · obtain ⟨c', hc'⟩ := B.right_edge
        exact ⟨_, (hc' θ).symm⟩
      · exact ⟨_, (B.left_edge θ).symm⟩
    rcases hle z hz with h1 | h1 <;> rcases hle w hw with h2 | h2
    · exact B.interior_injective z w h1 h2 he
    · exact absurd (he ▸ hmem w h2) (B.interior_off z h1)
    · exact absurd (he.symm ▸ hmem z h1) (B.interior_off w h2)
    · exact hedge z hz w hw h1 h2 he
  refine exists_isotopic_move o hγ hper hγi hγ' isOpen_univ B.smooth.contMDiffOn hO hNc hNO hOw
    hL hc hbase hfix (fun _ _ _ _ => mem_univ _) (fun z hz w hw he => ?_) ?_ hoff ?_ hc'
  · obtain ⟨k, hk⟩ := htrans z hz w hw he
    refine Eventually.of_forall fun y => ?_
    show a (y + (w - z)) = a y
    rw [hk, add_sub_cancel_left]
    simpa using B.period.zsmul k y
  · rintro _ ⟨s, hs, u, hu, rfl⟩
    exact B.immersed _ (hfst s hs u hu)
  · intro u hu v hv he
    have hend : ∀ u ∈ N, c u ∈ image2 (movePoint L c) (Icc 0 1) O := fun u hu =>
      ⟨1, right_mem_Icc.2 zero_le_one, u, hNO (subset_closure hu), by simp [movePoint]⟩
    obtain ⟨k, hk⟩ := htrans _ (hend u hu) _ (hend v hv) he
    exact (hinj v hv u hu k hk).symm

end Manifold3.SeifertIsotopy.Thin
