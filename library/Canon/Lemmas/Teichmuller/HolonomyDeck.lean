import Canon.Lemmas.Teichmuller.ShearHolonomy

/-!
# The canonical lift covers the holonomy

* `Teichmuller.IsHolonomyLift.exists_deck`: the canonical lift of the holonomy along an immersed
  closed curve acts on the upper half-plane as the holonomy of the curve.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {π : X → S} {dev : X → ℍ}

/-- **The canonical lift covers the holonomy.** The covering transformation `φ` that carries a lift
of the closed curve `γ` to its next period changes the developing map by the matrix `M`. -/
theorem IsHolonomyLift.exists_deck {γ : ℝ → S} {M : SL(2, ℝ)} (h : IsHolonomyLift π dev γ M) :
    ∃ (κ : ℝ → X) (φ : X ≃ₜ X), Continuous κ ∧ (∀ t, π (κ t) = γ t) ∧
      (∀ t, φ (κ t) = κ (t + 1)) ∧ (∀ a, π (φ a) = π a) ∧ ∀ a, dev (φ a) = M • dev a := by
  obtain ⟨hdev, hγ, κ, hκ, hπ, hc, hd, hM⟩ := h
  obtain ⟨φ, A, hφ, hφπ, hA⟩ := hdev.2.2.2 (κ 0) (κ 1) (by rw [hπ, hπ, ← hγ 0, zero_add])
  have hs : φ ∘ κ = fun t => κ (t + 1) := hdev.1.eq_of_comp_eq (φ.continuous.comp hκ)
    (hκ.comp (continuous_id.add continuous_const))
    (funext fun t => by simp [hφπ, hπ, hγ t]) 0 (by simp [hφ])
  refine ⟨κ, φ, hκ, hπ, congrFun hs, hφπ, fun a => ?_⟩
  rcases hM.eq_or_eq_neg_of_smul_eq (fun t => (hA _).symm.trans (congrArg dev (congrFun hs t)))
    (hc.differentiable one_ne_zero 0) (hd 0) with rfl | rfl
  · exact hA a
  · rw [hA a, neg_smul_eq]

end Teichmuller
