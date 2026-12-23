/-
The old circle of a flat pair may be taken to run up on its first line.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Orientations.FlatPairs

/-!
# Upward flat pairs

In the coordinate of a flat pair the old circle runs up on one of its lines and down on the other.
Reversing it, if need be, one may suppose that it runs up on the line `0`.

## Main results

* `RefinedNotions.SignedNaturality.IsFlatPair.exists_upward`: the pair with this direction.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {a b : Fin d → Circle → S}
  {κ ς : Fin d} {δ : ℝ} {χ : OpenPartialHomeomorph S ℂ}

/-- **The old circle runs up on the line `0`** after a change of its direction at most. -/
theorem IsFlatPair.exists_upward (h : IsFlatPair a b κ ς δ χ) (ha : IsSmoothFamily a)
    (hab : Crosses a b) : ∃ a' : Fin d → Circle → S, IsSmoothFamily a' ∧ Crosses a' b ∧
      range ∘ a' = range ∘ a ∧ IsFlatPair a' b κ ς δ χ ∧
      ∀ s, a' ς s ∈ χ.symm '' flatWindow δ → (χ (a' ς s)).re = 0 →
        0 < (chartVelocity χ (a' ς) s).im := by
  have hδ := h.pos
  have h2 : (⟨2, 0⟩ : ℂ) ∈ flatWindow δ :=
    ⟨⟨by simp; linarith, by simpa using hδ⟩, by simpa using hδ, by simp; linarith⟩
  obtain ⟨s₂, hs₂⟩ := (h.old _ h2).2 (.inr rfl)
  have hturn (s : Circle) (hs : a ς s ∈ χ.symm '' flatWindow δ) (h0 : (χ (a ς s)).re = 0) :=
    h.old_turn s s₂ hs ⟨_, h2, hs₂.symm⟩ h0 (by rw [hs₂, χ.right_inv (h.subset_target h2)])
  by_cases hneg : (chartVelocity χ (a ς) s₂).im < 0
  · exact ⟨a, ha, hab, rfl, h, fun s hs h0 => (pos_iff_neg_of_mul_neg (hturn s hs h0)).2 hneg⟩
  set σ : Fin d → Circle → Circle := fun k u => if k = ς then u⁻¹ else u with hσ
  have hσσ (k : Fin d) : Involutive (σ k) := fun u => by by_cases hk : k = ς <;> simp [hσ, hk]
  have hd {c : Circle → S} {φ : S → ℂ} (s : Circle) :
      deriv (fun θ : ℝ => φ (c (s * Circle.exp θ)⁻¹)) 0 =
        -deriv (fun θ : ℝ => φ (c (s⁻¹ * Circle.exp θ))) 0 := by
    have h1 := deriv_comp_neg (fun θ : ℝ => φ (c (s⁻¹ * Circle.exp θ))) 0
    simpa [mul_comm, Circle.exp_neg] using h1
  have hv (k : Fin d) (u : Circle) : velocity (a k ∘ σ k) u =
      (if k = ς then -1 else 1 : ℝ) * velocity (a k) (σ k u) := by
    by_cases hk : k = ς
    · simpa [hσ, hk, velocity] using hd (c := a ς) (φ := chartAt ℂ (a ς u⁻¹)) u
    · simp [hσ, hk, velocity]
  have hc (k : Fin d) (u : Circle) : chartVelocity χ (a k ∘ σ k) u =
      (if k = ς then -1 else 1 : ℝ) * chartVelocity χ (a k) (σ k u) := by
    by_cases hk : k = ς
    · simpa [hσ, hk, chartVelocity] using hd (c := a ς) (φ := χ) u
    · simp [hσ, hk, chartVelocity]
  have hr (k : Fin d) : range (a k ∘ σ k) = range (a k) := (hσσ k).surjective.range_comp _
  have hsm (n : ℕ∞) (k : Fin d)
      (hak : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun θ : ℝ => a k (Circle.exp θ)) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun θ : ℝ => (a k ∘ σ k) (Circle.exp θ) := by
    by_cases hk : k = ς
    · simpa [hσ, hk, ← Circle.exp_neg, comp_def] using (hk ▸ hak).comp contDiff_neg.contMDiff
    · simpa [hσ, hk] using hak
  refine ⟨fun k => a k ∘ σ k, ⟨⟨fun k => (ha.1.injective k).comp (hσσ k).injective,
    fun i j hij => ?_, fun k => hsm 1 k (ha.1.contMDiff k), fun k s => ?_⟩,
    fun k => hsm ⊤ k (ha.2 k)⟩, fun i j s t e => ?_, funext hr, { h with
      kept := fun z hz => hr κ ▸ h.kept z hz
      old := fun z hz => hr ς ▸ h.old z hz
      crossing := fun j k s t hj hk e => h.crossing j k (σ j s) t hj hk e
      eq_or := fun j k s t e => h.eq_or j k (σ j s) t e
      disjoint := fun k h1 h2 => hr k ▸ h.disjoint k h1 h2
      kept_turn := fun s t hs ht h1 h1' => ?_
      old_turn := fun s t hs ht h1 h1' => ?_ }, fun s hs h0 => ?_⟩
  · show Disjoint (range (a i ∘ σ i)) (range (a j ∘ σ j))
    rw [hr, hr]
    exact ha.1.disjoint hij
  · rw [hv]
    exact mul_ne_zero (by split_ifs <;> simp) (ha.1.velocity_ne_zero _ _)
  · have h1 := hab i j (σ i s) t e
    rw [hv]
    split_ifs
    · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, map_neg, neg_mul, Complex.neg_im]
      exact neg_ne_zero.2 h1
    · simpa using h1
  · rw [hc, hc, if_neg h.ne, Complex.ofReal_one, one_mul, one_mul]
    exact h.kept_turn _ _ hs ht h1 h1'
  · rw [hc, hc, if_pos rfl]
    simpa using h.old_turn _ _ hs ht h1 h1'
  · have h1 := (neg_iff_pos_of_mul_neg (hturn _ hs h0)).2 (lt_of_le_of_ne (not_lt.1 hneg) ?_)
    · rw [hc, if_pos rfl]
      simpa using h1
    · exact (right_ne_zero_of_mul (hturn _ hs h0).ne).symm

end RefinedNotions.SignedNaturality
