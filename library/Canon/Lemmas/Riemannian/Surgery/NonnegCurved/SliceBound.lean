/-
A bound at every point from small separators.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.Separators

/-!
# A uniform bound from separators

Let `R` be a function on an enlargement `X'` of a non-negatively curved space `X` such that where
`R` is large the point is within `c / √R` of a separating set of at most this size, with points
deeper than its width on both sides, and such that a bound on `R` at a point bounds it at bounded
distance. Then `R` is bounded, by a number that depends on `X`, on how much the distances grew and
on these bounds alone. With the scalar curvature of a limit of
blow-ups at an earlier time for `R` this is what makes the backward continuation uniform.

* `LocalModels.IsNonnegCurved.exists_le_of_separators`: the bound.
-/

open Filter Metric Set
open scoped Topology

namespace LocalModels

universe v

variable {X : Type*} [MetricSpace X] [ProperSpace X] [NoncompactSpace X]

/-- **A bound from separators.** -/
theorem IsNonnegCurved.exists_le_of_separators (hX : IsNonnegCurved X) {o m : X}
    (hmin : ∀ x, farFunction o m ≤ farFunction o x) {T : Set X} (hT : IsConnected T) {ι : X → X}
    (hι : ContinuousOn ι T) (hmaps : MapsTo ι T T) (hinv : ∀ p ∈ T, ι (ι p) = p) {s : ℝ}
    (hs0 : 0 < s) (hs : ∀ p ∈ T, s ≤ dist p (ι p)) {ρ : ℝ} (hTm : T ⊆ closedBall m ρ)
    (c D Q₀ : ℝ) (K : ℝ → ℝ → ℝ) :
    ∃ B : ℝ, ∀ (X' : Type v) [MetricSpace X'] [ProperSpace X'] [NoncompactSpace X'],
      IsNonnegCurved X' → ∀ (e : X' ≃ₜ X), (∀ a b, dist (e a) (e b) ≤ dist a b) →
      (∀ a b, dist a b ≤ dist (e a) (e b) + D) → ∀ R : X' → ℝ,
      (∀ y z A B', R y ≤ B' → dist z y ≤ A → R z ≤ K B' A) →
      (∀ x, Q₀ ≤ R x → ∃ S A A' : Set X', IsOpen A ∧ IsOpen A' ∧ Disjoint A A' ∧ A ∪ A' = Sᶜ ∧
        Bornology.IsBounded S ∧ S.Nonempty ∧ diam S ≤ c / √(R x) ∧ infDist x S ≤ c / √(R x) ∧
        (∃ a ∈ A, diam S < infDist a S) ∧ ∃ b ∈ A', diam S < infDist b S) →
      ∀ x, R x ≤ B := by
  obtain ⟨η, hη0, hηs, hη1⟩ : ∃ η : ℝ, 0 < η ∧ η < s ∧ η < 1 / 7 :=
    ⟨min s (1 / 7) / 2, by positivity, by linarith [min_le_left s (1 / 7)],
      by linarith [min_le_right s (1 / 7)]⟩
  set B₀ := max (max Q₀ 1) ((c / η) ^ 2)
  set B₁ := max B₀ (K B₀ (1 + D))
  refine ⟨max B₁ (K B₁ (2 * ρ + 9 + D)), fun X' _ _ _ hX' e hle hD R hK hsep => ?_⟩
  have hρ : 0 ≤ ρ := dist_nonneg.trans (mem_closedBall.1 (hTm hT.nonempty.some_mem))
  -- a point at a given distance along a ray
  have hray : ∀ (p : X) (d : ℝ), 0 ≤ d → ∃ q : X', dist p (e q) = d := fun p d hd => by
    obtain ⟨σ, h0, hσ, -⟩ := hX.exists_farFunction_ray o p
    refine ⟨e.symm (σ d), ?_⟩
    rw [e.apply_symm_apply, ← h0, hσ 0 le_rfl d hd, zero_sub, abs_neg, abs_of_nonneg hd]
  have hwidth : ∀ x, B₀ < R x → c / √(R x) ≤ η := fun x hx => by
    have hB0 : 1 ≤ B₀ := (le_max_right _ _).trans (le_max_left _ _)
    have hR : 0 < √(R x) := Real.sqrt_pos.2 (by linarith)
    rw [div_le_iff₀ hR]
    have h2 : c / η ≤ √(R x) := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hx.le)
    rw [div_le_iff₀ hη0] at h2
    linarith
  have hfar : ∀ x, ρ + 3 < dist m (e x) → R x ≤ B₁ := by
    intro x hx
    by_contra! hlt
    obtain ⟨x₂, hx₂⟩ := hray (e x) 1 zero_le_one
    have hfar₂ : ρ + 2 < dist m (e x₂) := by
      linarith [dist_triangle m (e x₂) (e x), dist_comm (e x) (e x₂)]
    have hd : dist x x₂ ≤ 1 + D := hx₂ ▸ hD x x₂
    have hbig₂ : B₀ < R x₂ := by
      by_contra! hle₂
      exact hlt.not_ge ((hK x₂ x (1 + D) B₀ hle₂ hd).trans (le_max_right _ _))
    have hbig : B₀ < R x := (le_max_left _ _).trans_lt hlt
    have hQ₀ : Q₀ ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
    -- both separators, at the common width
    have key : ∀ p ∈ ({x, x₂} : Set X'), ρ + 2 * η < dist m (e p) ∧ ∃ S A A' : Set X',
        IsOpen A ∧ IsOpen A' ∧ Disjoint A A' ∧ A ∪ A' = Sᶜ ∧ Bornology.IsBounded S ∧ S.Nonempty ∧
          diam S ≤ max (c / √(R x)) (c / √(R x₂)) ∧ infDist p S ≤ max (c / √(R x)) (c / √(R x₂)) ∧
          (∃ a ∈ A, diam S < infDist a S) ∧ ∃ b ∈ A', diam S < infDist b S := by
      intro p hp
      have hp' : ρ + 2 < dist m (e p) ∧ B₀ < R p ∧
          c / √(R p) ≤ max (c / √(R x)) (c / √(R x₂)) := by
        rcases hp with rfl | rfl
        · exact ⟨by linarith, hbig, le_max_left _ _⟩
        · exact ⟨hfar₂, hbig₂, le_max_right _ _⟩
      obtain ⟨S, A, A', h1, h2, h3, h4, h5, h6, h7, h8, ⟨a, ha, had⟩, b, hb, hbd⟩ :=
        hsep p (hQ₀.trans hp'.2.1.le)
      exact ⟨by linarith [hp'.1], S, A, A', h1, h2, h3, h4, h5, h6, h7.trans hp'.2.2,
        h8.trans hp'.2.2, ⟨a, ha, had⟩, b, hb, hbd⟩
    have hw : max (c / √(R x)) (c / √(R x₂)) ≤ η := max_le (hwidth x hbig) (hwidth x₂ hbig₂)
    have h6 := hX.dist_le_of_two_separators hX' e hle hmin hT hι hmaps hinv hs hTm hηs
      (x₁ := x) (x₂ := x₂) fun p hp => by
        obtain ⟨h0, S, A, A', h1, h2, h3, h4, h5, h6, h7, h8, ha, hb⟩ := key p hp
        exact ⟨h0, S, A, A', h1, h2, h3, h4, h5, h6, h7.trans hw, h8.trans hw, ha, hb⟩
    linarith [hx₂]
  intro x
  rcases lt_or_ge (ρ + 3) (dist m (e x)) with hx | hx
  · exact (hfar x hx).trans (le_max_left _ _)
  obtain ⟨x₁, hx₁⟩ := hray m (ρ + 4) (by linarith)
  refine le_trans ?_ (le_max_right _ _)
  refine hK x₁ x _ B₁ (hfar x₁ (by linarith [hx₁])) ?_
  linarith [hD x x₁, dist_triangle (e x) m (e x₁), dist_comm (e x) m]

end LocalModels
