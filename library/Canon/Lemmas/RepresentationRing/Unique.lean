/-
The irreducible representation of `U_h(sl₂)` of a given rank is unique.
-/
import Canon.Lemmas.RepresentationRing.Semisimple

/-!
# Uniqueness of the irreducible representation of rank `n + 1`

A finite-dimensional representation `V` of `U_h(sl₂)` is a direct sum of modules `V_m`.  The kernel
of the projection to a summand is a subrepresentation with a torsion-free quotient, so that it
vanishes when `V` is irreducible.  Hence an irreducible representation of rank `n + 1` is isomorphic
to `V_n`.

## Main results

* `ComparisonTheorems.RepresentationRing.exists_equiv_of_irreducible`: the isomorphism.
-/

open PowerSeries QuantumSl2 QuantumSl2.UhRibbon SharedLemmasB.HadicSlTwo

noncomputable section

namespace ComparisonTheorems.RepresentationRing

variable {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V] [Module.Free ℚ⟦X⟧ V] [Module.Finite ℚ⟦X⟧ V]

/-- **Uniqueness of `V_n`**: a representation of rank `n + 1` whose only subrepresentations with a
torsion-free quotient are `0` and everything is isomorphic to `V_n`. -/
theorem exists_equiv_of_irreducible {a : Generator → Module.End ℚ⟦X⟧ V}
    (t : IsTriple (a .E) (a .F) (a .H)) {n : ℕ} (hn : Module.finrank ℚ⟦X⟧ V = n + 1)
    (hV : ∀ W : Submodule ℚ⟦X⟧ V, (∀ x, (X : ℚ⟦X⟧) • x ∈ W → x ∈ W) →
      (∀ g, ∀ x ∈ W, a g x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ θ : V ≃ₗ[ℚ⟦X⟧] (Fin (n + 1) → ℚ⟦X⟧), ∀ g x, θ (a g x) = (repGen n (0, g)).mulVec (θ x) := by
  classical
  obtain ⟨ι, _, m, Φ, hΦ⟩ := decomposes t
  have hι : Nonempty ι := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Φ.finrank_eq, Module.finrank_zero_of_subsingleton] at hn
    exact absurd hn (Nat.succ_ne_zero n).symm
  obtain ⟨i⟩ := hι
  let π : V →ₗ[ℚ⟦X⟧] Fin (m i + 1) → ℚ⟦X⟧ := LinearMap.proj i ∘ₗ Φ.toLinearMap
  have hπ : Function.Surjective π := (Function.surjective_eval i).comp Φ.surjective
  have hker : LinearMap.ker π = ⊥ := by
    refine (hV (LinearMap.ker π) (fun x hx => ?_) fun g x hx => ?_).resolve_right fun h0 => ?_
    · rw [LinearMap.mem_ker, map_smul] at hx
      exact (smul_eq_zero.1 hx).resolve_left X_ne_zero
    · rw [LinearMap.mem_ker] at hx ⊢
      exact (hΦ g x i).trans (by rw [show Φ x i = 0 from hx, Matrix.mulVec_zero])
    · obtain ⟨x, hx⟩ := hπ 1
      exact one_ne_zero (hx.symm.trans (LinearMap.mem_ker.1 (h0 ▸ Submodule.mem_top)))
  let θ := LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.1 hker, hπ⟩
  obtain rfl : m i = n := by
    rw [θ.finrank_eq, Module.finrank_fin_fun] at hn
    exact Nat.succ_injective hn
  exact ⟨θ, fun g x => hΦ g x i⟩

end ComparisonTheorems.RepresentationRing

end
