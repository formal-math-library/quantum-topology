/-
Multiples of one holonomy perturbation as perturbation terms of a cylinder.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.InstantonFloer.PieceBumps

/-!
# Multiples of one perturbation on a cylinder

In a cylinder over a link a holonomy perturbation may be switched on and off smoothly.

## Main result

* `RefinedNotions.InstantonFloer.isSmoothTerm_of_mul`
-/

open SingularInstanton TranslationFamily
open scoped ContDiff Quaternion Topology

namespace RefinedNotions.InstantonFloer

variable {N n : ℕ} {W : (Fin N → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin N → ℝ) → Gram4}
  {P : (Fin N → ℝ) → ℝ → Form → Form}
  {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form}

/-- **Multiples of one perturbation.**  The gradients of `k p`, for a smooth function `k` and a
holonomy perturbation `p` of a link, are smooth perturbation terms of the cylinder over this link. -/
theorem isSmoothTerm_of_mul (a : AuxData Γ M) {p : Form → ℝ} {k : (Fin N → ℝ) × ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) {q₀ : (Fin N → ℝ) × ℝ}
    (h : (∀ᶠ q in 𝓝 q₀, ∀ B l, ∀ x ∈ W q.1 q.2, P q.1 q.2 B l x = 0) ∨
      ∀ᶠ q in 𝓝 q₀, W q.1 q.2 = Γ.complement ∧
        ∀ x ∈ Γ.complement, G q.1 q.2 x = productGram (a.metric x) ∧
          ∀ B ∈ configurationSpace Γ.complement a.metric M, ∀ l, P q.1 q.2 B l x =
            k q • starTwo a.metric (variation Γ.complement p B) l x) :
    IsSmoothTermAt (W := W) (G := G) (P := P) (τ := q₀.1) (t := q₀.2) := by
  rcases h with h | h
  · exact Or.inl h
  obtain ⟨hW, hG⟩ := h.self_of_nhds
  refine Or.inr ⟨n, Γ, M, a, ⟨hW, fun x hx => (hG x (hW ▸ hx)).1⟩, fun B hB l x hx => ?_⟩
  have hx' : x ∈ Γ.complement := hW ▸ hx
  have h1 : ContDiffAt ℝ ∞ (fun q : (Fin N → ℝ) × ℝ =>
      k q • starTwo a.metric (variation Γ.complement p B) l x) q₀ :=
    hk.contDiffAt.smul contDiffAt_const
  exact h1.congr_of_eventuallyEq (h.mono fun q hq => (hq.2 x hx').2 B hB l)

end RefinedNotions.InstantonFloer
