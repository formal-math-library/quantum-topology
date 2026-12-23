/-
Axes with a long overlap belong to elements with commuting powers.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.AxisPeriod

/-!
# Overlaps of axes

Two lines of a space with the four-point condition that are close at two points are close between
them, with matching parameters.  In a group acting properly and coboundedly, two elements whose
axes stay close along many of their periods have commuting powers: otherwise the commutators of
the powers of one with the other would be too many elements that move one point a bounded amount.

## Main results

* `LowDimensionalTopology.Lerf.exists_line_near`: two lines close at two points fellow travel between them.
* `LowDimensionalTopology.Lerf.exists_pow_commute_of_long_overlap`: long overlaps give commuting powers.
-/

open Set Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- A line close at two parameters to another line fellow travels with it between them, in one of
the two directions. -/
theorem exists_line_near
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    {γ γ' : ℝ → X} (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|)
    (hγ' : ∀ s t, dist (γ' s) (γ' t) = |s - t|) {u u' a a' E : ℝ} (huu : u ≤ u')
    (h₀ : dist (γ u) (γ' a) ≤ E) (h₁ : dist (γ u') (γ' a') ≤ E) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ t ∈ Icc u u', dist (γ t) (γ' (a + σ * (t - u))) ≤ 5 * E + 2 * δ := by
  obtain ⟨σ, hσ, hσa⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ a' = a + σ * |a' - a| := by
    rcases le_total a a' with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg (by linarith)]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos (by linarith)]; ring⟩
  have hσ1 : ∀ x : ℝ, |σ * x| = |x| := fun x => by rcases hσ with rfl | rfl <;> simp
  refine ⟨σ, hσ, fun t ht => ?_⟩
  have hp : product (γ t) (γ u) (γ u') = 0 := by
    simp only [product, hγ]
    rw [abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t - u),
      abs_of_nonpos (by linarith [ht.2] : t - u' ≤ 0), abs_of_nonpos (by linarith : u - u' ≤ 0)]
    ring
  have hp' := product_le_add_of_dist_le (p := γ t) h₀ h₁
  rw [hp, zero_add] at hp'
  have hd : dist (γ' a) (γ' a') = |a' - a| := by rw [hγ', abs_sub_comm]
  obtain ⟨r, hr, hrd⟩ := exists_dist_le_product hδ (γ t) (γ' a) (γ' a')
    (f := fun r => γ' (a + σ * r)) (by simp) (by simp only [hd, ← hσa])
    (fun x _ y _ => by rw [hγ', show a + σ * x - (a + σ * y) = σ * (x - y) by ring, hσ1])
  have hr0 : dist (γ' a) (γ' (a + σ * r)) = r := by
    rw [hγ', show a - (a + σ * r) = σ * (-r) by ring, hσ1, abs_neg, abs_of_nonneg hr.1]
  have hu0 : dist (γ u) (γ t) = t - u := by
    rw [hγ, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
  have hclose : |r - (t - u)| ≤ 3 * E + δ := by
    rw [abs_le]
    constructor
    · linarith [dist_triangle4 (γ u) (γ' a) (γ' (a + σ * r)) (γ t),
        dist_comm (γ' (a + σ * r)) (γ t)]
    · linarith [dist_triangle4 (γ' a) (γ u) (γ t) (γ' (a + σ * r)), dist_comm (γ' a) (γ u)]
  have h2 := dist_triangle (γ t) (γ' (a + σ * r)) (γ' (a + σ * (t - u)))
  rw [hγ' (a + σ * r), show a + σ * r - (a + σ * (t - u)) = σ * (r - (t - u)) by ring, hσ1] at h2
  linarith

variable {G : Type*} [Group G] (ρ : G →* (X ≃ᵢ X)) {o : X}

/-- Elements whose axes are close along many periods have commuting powers. -/
theorem exists_pow_commute_of_long_overlap
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (ρ g o) ≤ r}.Finite) (E : ℝ) :
    ∃ N : ℕ, ∀ (g h : G) (γ γ' : ℝ → X) (ℓ ℓ' : ℝ), IsAxis (ρ g) γ ℓ → IsAxis (ρ h) γ' ℓ' →
      ∀ u u' a a', dist (γ u) (γ' a) ≤ E → dist (γ u') (γ' a') ≤ E →
        N * ℓ + 2 * ℓ' ≤ u' - u → ∃ m : ℕ, 0 < m ∧ Commute (g ^ m) h := by
  set F := 5 * E + 2 * δ with hF
  have hS := hfin (4 * F + 2 * D)
  refine ⟨hS.toFinset.card, fun g h γ γ' ℓ ℓ' hγ hγ' u u' a a' h₀ h₁ hlong => ?_⟩
  set N := hS.toFinset.card
  have hN0 : 0 ≤ N * ℓ := mul_nonneg N.cast_nonneg hγ.pos.le
  obtain ⟨σ, hσ, hnear⟩ := exists_line_near hδ hγ.dist_eq hγ'.dist_eq
    (by linarith [hγ'.pos]) h₀ h₁
  -- `k` translates the second axis along the direction of the first
  obtain ⟨k, hk, hkc⟩ : ∃ k : G, (∀ x, ρ k (γ' x) = γ' (x + σ * ℓ')) ∧
      ∀ m : ℕ, Commute (g ^ m) k → Commute (g ^ m) h := by
    rcases hσ with rfl | rfl
    · exact ⟨h, fun x => by rw [hγ'.apply_eq, one_mul], fun m hm => hm⟩
    · refine ⟨h⁻¹, fun x => ?_, fun m hm => by simpa using hm.inv_right⟩
      rw [map_inv, neg_one_mul, ← sub_eq_add_neg]
      simpa using hγ'.inv_pow_apply 1 x
  have hshift : ∀ t ∈ Icc u u', t + ℓ' ∈ Icc u u' → dist (ρ k (γ t)) (γ (t + ℓ')) ≤ 2 * F := by
    intro t ht ht'
    have h1 := hnear t ht
    have h2 := hnear _ ht'
    rw [← (ρ k).dist_eq, hk, show a + σ * (t - u) + σ * ℓ' = a + σ * (t + ℓ' - u) by ring] at h1
    linarith [dist_triangle_right (ρ k (γ t)) (γ (t + ℓ')) (γ' (a + σ * (t + ℓ' - u)))]
  set z := γ (u' - ℓ') with hz
  obtain ⟨e, he⟩ := hD z
  have hgoal : ∀ i : ℕ, i ≤ N →
      dist z (ρ (g ^ i * k * (g ^ i)⁻¹ * k⁻¹) z) ≤ 4 * F := by
    intro i hi
    have hiN : (i : ℝ) * ℓ ≤ N * ℓ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hγ.pos.le
    have hi0 : 0 ≤ i * ℓ := mul_nonneg i.cast_nonneg hγ.pos.le
    have e1 := hshift (u' - 2 * ℓ') ⟨by linarith, by linarith [hγ'.pos]⟩
      ⟨by linarith [hγ'.pos], by linarith [hγ'.pos]⟩
    have e2 := hshift (u' - 2 * ℓ' - i * ℓ) ⟨by linarith, by linarith [hγ'.pos]⟩
      ⟨by linarith [hγ'.pos], by linarith [hγ'.pos]⟩
    rw [show u' - 2 * ℓ' + ℓ' = u' - ℓ' by ring, ← hz, ← (ρ k⁻¹).dist_eq, ← IsometryEquiv.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, IsometryEquiv.coe_one, id_eq] at e1
    rw [show u' - 2 * ℓ' - i * ℓ + ℓ' = u' - ℓ' - i * ℓ by ring] at e2
    -- follow the point through the four factors
    have p1 : dist (ρ (g ^ i)⁻¹ (ρ k⁻¹ z)) (γ (u' - 2 * ℓ' - i * ℓ)) ≤ 2 * F := by
      rw [← hγ.inv_pow_apply i, ← map_pow, ← map_inv, IsometryEquiv.dist_eq, dist_comm]
      exact e1
    have p2 : dist (ρ k (ρ (g ^ i)⁻¹ (ρ k⁻¹ z))) (γ (u' - ℓ' - i * ℓ)) ≤ 4 * F := by
      have p := p1
      rw [← (ρ k).dist_eq] at p
      linarith [dist_triangle (ρ k (ρ (g ^ i)⁻¹ (ρ k⁻¹ z))) (ρ k (γ (u' - 2 * ℓ' - i * ℓ)))
        (γ (u' - ℓ' - i * ℓ))]
    rw [← (ρ (g ^ i)).dist_eq] at p2
    rw [dist_comm]
    simp only [map_mul, IsometryEquiv.mul_apply]
    have hzi : ρ (g ^ i) (γ (u' - ℓ' - i * ℓ)) = z := by
      rw [map_pow, hγ.pow_apply, hz]
      ring_nf
    rwa [hzi] at p2
  have hmem : ∀ i ∈ Finset.range (N + 1),
      e⁻¹ * (g ^ i * k * (g ^ i)⁻¹ * k⁻¹) * e ∈ hS.toFinset := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mul_assoc, ← Group.dist_orbit_eq, map_mul,
      IsometryEquiv.mul_apply]
    set w := g ^ i * k * (g ^ i)⁻¹ * k⁻¹
    linarith [dist_triangle4 (ρ e o) z (ρ w z) (ρ w (ρ e o)), (ρ w).dist_eq z (ρ e o), hgoal i hi,
      dist_comm (ρ e o) z]
  obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp [N]) hmem
  have heq' : g ^ i * k * (g ^ i)⁻¹ = g ^ j * k * (g ^ j)⁻¹ := by simpa using heq
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm heq'.symm (by omega)
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ j = i + m := ⟨j - i, by omega, by omega⟩
  refine ⟨m, hm, hkc m ?_⟩
  rw [pow_add] at heq'
  have h1 : g ^ m * k * (g ^ m)⁻¹ = k := by
    have := congrArg (fun x => (g ^ i)⁻¹ * x * g ^ i) heq'.symm
    simpa [mul_assoc] using this
  exact mul_inv_eq_iff_eq_mul.1 h1

end LowDimensionalTopology.Lerf
