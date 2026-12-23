/-
Heegaard diagrams and their codes when some of the lower circles are run backwards.
-/
import Canon.Lemmas.Manifold3.HeegaardReverse

/-!
# Running some lower circles of a Heegaard diagram backwards

A family of signs `σ` chooses the lower circles of a Heegaard diagram which are run backwards: the
circle `i` becomes `u ↦ α i (u ^ σ i)`. The diagram stays a Heegaard diagram, and the crossings on
the circle `i` get the sign `σ i` as a factor.

## Main results

* `Manifold3.IsHeegaardDiagram.turn_lower`, `Manifold3.IsHeegaardCode.turn_lower`: the diagram and
  its code after the change of directions.
-/

open scoped Manifold ContDiff Real
open Set Topology

namespace Manifold3

/-- A closed curve which is run in the direction `σ` is the curve itself for `σ = 1`, and the curve
run backwards for `σ = -1`. -/
theorem comp_zpow_unit {M : Type*} (c : Circle → M) (σ : ℤˣ) :
    σ = 1 ∧ (fun u => c (u ^ (σ : ℤ))) = c ∨ σ = -1 ∧ (fun u => c (u ^ (σ : ℤ))) = fun u => c u⁻¹ :=
  (Int.units_eq_one_or σ).imp (fun h => ⟨h, by simp [h]⟩) fun h => ⟨h, by simp [h]⟩

/-- A Heegaard diagram stays a Heegaard diagram when some lower circles are run backwards. -/
theorem IsHeegaardDiagram.turn_lower {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} (h : IsHeegaardDiagram g H₁ H₂ α β)
    (σ : Fin g → ℤˣ) : IsHeegaardDiagram g H₁ H₂ (fun i u => α i (u ^ (σ i : ℤ))) β := by
  have hr : ∀ i, range (fun u => α i (u ^ (σ i : ℤ))) = range (α i) := fun i => by
    rcases comp_zpow_unit (α i) (σ i) with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    exact (Equiv.inv Circle).surjective.range_comp (α i)
  refine ⟨h.isHeegaardSplitting, fun i => ?_, h.upper_isEmbedding,
    fun i => by rw [hr]; exact h.lower_subset i, h.upper_subset,
    fun i i' hii => by simpa only [Function.onFun, hr] using h.lower_disjoint hii,
    h.upper_disjoint, fun i => ?_, h.upper_bounds, by simpa only [hr] using h.lower_connected,
    h.upper_connected⟩
  · rcases comp_zpow_unit (α i) (σ i) with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1]
    exacts [h.lower_isEmbedding i, h.reverse_lower.lower_isEmbedding i]
  · rcases comp_zpow_unit (α i) (σ i) with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa only [congrFun h1] using h.lower_bounds i
    · simpa only [congrFun h1] using h.reverse_lower.lower_bounds i

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A code of a Heegaard diagram gives a code of the diagram where some lower circles are run
backwards: the crossings on the circle `i` get the sign `σ i` as a factor. -/
theorem IsHeegaardCode.turn_lower {o : Manifold.Orientation I M} {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → List X} {ε : X → ℤˣ}
    (h : IsHeegaardCode o H₁ H₂ α β lower upper ε) (σ : Fin g → ℤˣ) :
    ∃ (lower' : Fin g → List X) (ε' : X → ℤˣ),
      IsHeegaardCode o H₁ H₂ (fun i u => α i (u ^ (σ i : ℤ))) β lower' upper ε' ∧
      ∀ i x, (x ∈ lower' i ↔ x ∈ lower i) ∧ (x ∈ lower i → ε' x = σ i * ε x) := by
  obtain ⟨hd, i, j, s, t, hst, hcr, hinj, hsurj, hlow, hup⟩ := h
  let s' : X → ℝ := fun x => if σ (i x) = 1 then s x else 2 * π - s x
  have hs' : ∀ x, s' x ∈ Ioo 0 (2 * π) := fun x => by
    by_cases h1 : σ (i x) = 1
    · simpa only [s', h1, if_true] using (hst x).1
    · simp only [s', h1, if_false]
      exact ⟨by linarith [(hst x).1.2], by linarith [(hst x).1.1]⟩
  have hexp : ∀ x, Circle.exp (s' x) ^ (σ (i x) : ℤ) = Circle.exp (s x) := fun x => by
    rcases Int.units_eq_one_or (σ (i x)) with h1 | h1
    · simp [s', h1]
    · simp [s', h1, circle_exp_two_pi_sub, -Circle.exp_sub]
  have hmem : ∀ i₀ x, x ∈ (if σ i₀ = 1 then lower i₀ else (lower i₀).reverse) ↔ x ∈ lower i₀ :=
    fun i₀ x => by split_ifs <;> simp
  refine ⟨fun i₀ => if σ i₀ = 1 then lower i₀ else (lower i₀).reverse, fun x => σ (i x) * ε x,
    ⟨hd.turn_lower σ, i, j, s', t, fun x => ⟨hs' x, (hst x).2⟩, fun x => ?_,
      fun x y hxy => hinj x y ?_, fun i₀ j₀ u v huv => ?_,
      fun i₀ => ⟨?_, fun x => (hmem i₀ x).trans ((hlow i₀).2 x)⟩, hup⟩,
    fun i₀ x => ⟨hmem i₀ x, fun hx => by beta_reduce; rw [((hlow i₀).2 x).1 hx]⟩⟩
  · beta_reduce
    rcases comp_zpow_unit (α (i x)) (σ (i x)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2, h1, one_mul]
      simpa only [s', h1, if_true] using hcr x
    · rw [h2, h1, neg_one_mul]
      have h3 : s' x = 2 * π - s x := by simp [s', h1]
      rw [h3, circle_exp_two_pi_sub]
      exact (hcr x).reverse_lower
  · simpa only [hexp] using hxy
  · obtain ⟨x, hx⟩ := hsurj i₀ j₀ _ v huv
    exact ⟨x, by simpa only [hexp] using hx⟩
  · beta_reduce
    by_cases h1 : σ i₀ = 1
    · rw [if_pos h1]
      refine (hlow i₀).1.imp_of_mem fun {x y} hx hy hxy => ?_
      rw [(hlow i₀).2] at hx hy
      simpa only [s', hx, hy, h1, if_true] using hxy
    · rw [if_neg h1, List.pairwise_reverse]
      refine (hlow i₀).1.imp_of_mem fun {x y} hx hy hxy => ?_
      rw [(hlow i₀).2] at hx hy
      simp only [s', hx, hy, h1, if_false]
      linarith

end Manifold3
