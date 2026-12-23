/-
Torsors of Type P are those with a fixed point.
-/
import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Lemmas.StableHomotopy.ExpTorsor

/-!
# Torsors of Type P and fixed points

A `ℤ(1)`-torsor with involution has Type P exactly when its involution has a fixed point.
-/

namespace Complex

variable {K M : Type*} [Group K] [Group M] {d : K →* M} {θ : M → M} {L : Set M}

/-- **Type P is the type with a fixed point.** Let `L` be a torsor under a group isomorphic to
`ℤ(1)`, and let `θ` be an involution of `L` that turns the action of an element into the action of
its inverse. The torsor has Type P exactly when `θ` fixes a point of `L`. -/
theorem isTypePTorsor_iff_exists_fixed (hd : Function.Injective d) {κ : K →* Multiplicative ℂ}
    (hκ : Function.Injective κ)
    (hκr : Set.range κ = {ζ | exp (Multiplicative.toAdd ζ) = 1}) {x : M}
    (hL : ∀ y, y ∈ L ↔ ∃ a, d a * x = y) (hθ : ∀ a, θ (d a * x) = d a⁻¹ * θ x) :
    IsTypePTorsor d θ L ↔ ∃ y ∈ L, θ y = y := by
  refine ⟨fun ⟨r, _, e, hr, _, _, he, h⟩ =>
    (existsUnique_fixed_of_bijOn_exp_fiber hr he fun y hy => (h y hy).1).exists, ?_⟩
  rintro ⟨_, hy, hfix⟩
  obtain ⟨b, rfl⟩ := (hL _).1 hy
  have hL' (y : M) : y ∈ L ↔ ∃ a, d a * (d b * x) = y := by
    simp_rw [hL, ← mul_assoc, ← map_mul]
    exact (Equiv.mulRight b).surjective.exists
  have hθ' (a : K) : θ (d a * (d b * x)) = d a⁻¹ * (d b * x) := by
    have hab : a * b = b * a := hκ (by rw [map_mul, map_mul, mul_comm])
    rw [← mul_assoc, ← map_mul, hab, hθ, mul_inv_rev, map_mul, mul_assoc, ← hθ, hfix]
  obtain ⟨e, he, h⟩ := exists_bijOn_exp_fiber_of_fixed d θ L hd κ hκ hκr _ hL' hθ' one_pos
  exact ⟨1, κ, e, one_pos, hκ, hκr, he, h⟩

end Complex
