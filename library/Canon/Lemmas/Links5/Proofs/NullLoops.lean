/-
Maps that are trivial on loops, seen by path transports.
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.FiniteGauge.HolonomyTransport

/-!
# Maps that make loops null-homotopic

A map of spaces sends every loop to a null-homotopic one exactly when the pull-backs of all path
transports have potentials.

## Main results

* `Links5.forall_loop_map_homotopic_refl_iff`.
-/

open Set

namespace Links5

variable {R S : Type} [TopologicalSpace R] [TopologicalSpace S]

/-- A path transport that is trivial on loops has a potential. -/
theorem exists_isPotentialOn_univ {G : Type*} [Group G] {τ : PathTransport R G}
    (h : ∀ x (γ : Path x x), τ.toFun γ = 1) : ∃ g, τ.IsPotentialOn univ g := by
  obtain ⟨φ, hφ⟩ := τ.exists_gauge_eq_of_conj (PathTransport.trivial R G) fun x =>
    ⟨x, Joined.refl x, 1, fun p => by rw [h]; simp [PathTransport.trivial]⟩
  refine ⟨fun x => (φ x)⁻¹, fun a b γ _ => ?_⟩
  have e : (φ a)⁻¹ * τ.toFun γ * φ b = 1 := congrArg (fun τ => τ.toFun γ) hφ
  rw [inv_inv, eq_mul_inv_iff_mul_eq]
  rwa [mul_assoc, inv_mul_eq_one, eq_comm] at e

/-- **A map sends loops to null-homotopic loops exactly when the pull-backs of path transports have
potentials.** -/
theorem forall_loop_map_homotopic_refl_iff (ρ : C(R, S)) :
    (∀ x (γ : Path x x), (γ.map ρ.continuous).Homotopic (Path.refl (ρ x))) ↔
      ∀ (G : Type) [Group G] (τ : PathTransport S G), ∃ g, (τ.comap ρ).IsPotentialOn univ g := by
  refine ⟨fun h G _ τ => exists_isPotentialOn_univ fun x γ =>
    (τ.map_homotopic (h x γ)).trans (τ.map_refl _), fun h x γ => ?_⟩
  obtain ⟨τ, hτ⟩ := FiniteGauge.exists_pathTransport_holonomy (ρ x)
    (MonoidHom.id (FundamentalGroup S (ρ x)))
  obtain ⟨g, hg⟩ := h _ τ
  have e : τ.toFun (γ.map ρ.continuous) = 1 := (hg γ fun _ => mem_univ _).trans (inv_mul_cancel _)
  have e' := hτ (γ.map ρ.continuous)
  rw [e, inv_one] at e'
  exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath e')

end Links5
