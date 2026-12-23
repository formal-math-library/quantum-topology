/-
Periods of short elements with a segment near a subgroup.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Polygon
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor

/-!
# Periods of short elements

In a space with the four-point condition the segment from a point to its image under an isometry
passes near a point that the isometry moves little more than it moves any other point.  So an
element of `B` that moves some point a bounded amount, and one of whose roots in `B` has a segment
from a point to its image near the orbit of `B`, is conjugate in `B` to one of finitely many, and
its period on the plane is bounded.

## Main results

* `LowDimensionalTopology.Lerf.exists_point_dist_apply_le`: a point of the segment that is moved little.
* `LowDimensionalTopology.Lerf.exists_period_bound`: the bound on periods.
-/

open Set Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- A segment from a point to its image has a point that is moved little more than any other
point. -/
theorem exists_point_dist_apply_le
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) (g : X ≃ᵢ X) (P q : X)
    {f : ℝ → X} (hf0 : f 0 = P) (hf1 : f (dist P (g P)) = g P)
    (hf : ∀ s ∈ Icc 0 (dist P (g P)), ∀ t ∈ Icc 0 (dist P (g P)), dist (f s) (f t) = |s - t|) :
    ∃ t ∈ Icc 0 (dist P (g P)), dist (f t) (g (f t)) ≤ dist q (g q) + 10 * δ := by
  set d := dist P (g P) with hd
  set t := product P q (g P) with ht
  have ht0 : 0 ≤ t := by
    simp only [ht, product]; linarith [dist_triangle q P (g P), dist_comm P q]
  have htd : t ≤ d := by
    simp only [ht, product, hd]
    linarith [dist_triangle P (g P) q, dist_comm (g P) q]
  refine ⟨t, ⟨ht0, htd⟩, ?_⟩
  set z := f t
  have e1 : dist z P = t := by
    rw [← hf0, hf t ⟨ht0, htd⟩ 0 ⟨le_rfl, dist_nonneg⟩, sub_zero, abs_of_nonneg ht0]
  have e2 : dist z (g P) = d - t := by
    rw [← hf1, hf t ⟨ht0, htd⟩ d ⟨dist_nonneg, le_rfl⟩, abs_sub_comm,
      abs_of_nonneg (by linarith)]
  have hgq := g.dist_eq z q
  have hgP := g.dist_eq z P
  have hqP := g.dist_eq q P
  -- `z` is the centre of the triangle on `q`, `P`, `g P`
  have htq : t = (dist P q + d - dist q (g P)) / 2 := by simp only [ht, product, hd]
  have hlo : dist P q - t ≤ dist z q := by
    linarith [dist_triangle P z q, dist_comm z P]
  have hup : dist z q ≤ dist P q - t + δ := by
    have h := hδ P q (g P) z
    rw [← hd, dist_comm P z, e1, dist_comm (g P) z, e2, dist_comm q z] at h
    have hm : max (dist P q + (d - t)) (t + dist q (g P)) ≤ dist P q + (d - t) :=
      max_le le_rfl (by linarith)
    linarith
  have hcentre : product z q (g P) ≤ δ / 2 := by
    simp only [product, e2]
    linarith
  rcases min_le_iff.1 (min_product_le hδ z q (g q) (g P)) with h | h
  · simp only [product] at h hcentre
    linarith [dist_triangle z (g q) (g z), dist_comm (g z) (g q)]
  · have hgqlo : dist P q - (d - t) ≤ dist z (g q) := by
      linarith [dist_triangle (g q) z (g P), dist_comm z (g q), dist_comm q P]
    have hgqup : dist z (g q) ≤ dist P q - (d - t) + 2 * δ := by
      simp only [product, e2] at h hcentre
      linarith [dist_comm q P]
    have hk := hδ z (g P) (g z) (g q)
    rw [dist_comm (g P) (g q), hqP, e2, hgq, dist_comm (g P) (g z), hgP, e1] at hk
    have e3 : dist z q - dist q (g q) ≤ dist z (g q) := by
      linarith [dist_triangle z (g q) q, dist_comm (g q) q]
    have e4 : dist z (g q) ≤ dist z q + dist q (g q) := dist_triangle z q (g q)
    have hm : max (d - t + dist z q) (dist z (g q) + t) ≤ dist P q + dist q (g q) + 4 * δ :=
      max_le (by linarith) (by linarith)
    linarith [dist_comm P q]

variable {K Y : Type*} [Group K] [PseudoMetricSpace Y] (φ : K →* (X ≃ᵢ X)) (o : X)
  {S : Subgroup K} (ρ : S →* (Y ≃ᵢ Y)) (B : Subgroup S)

/-- An axis has period at most the displacement of any point. -/
theorem IsAxis.period_le {f : Y ≃ᵢ Y} {γ : ℝ → Y} {ℓ : ℝ} (h : IsAxis f γ ℓ) (y : Y) :
    ℓ ≤ dist y (f y) := by
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist y (γ 0) / (ℓ - dist y (f y)))
  rw [div_lt_iff₀ (by linarith)] at hn
  have hpow : ∀ k : ℕ, dist y ((f ^ k) y) ≤ k * dist y (f y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, IsometryEquiv.mul_apply]
      push_cast
      linarith [dist_triangle y ((f ^ k) y) ((f ^ k) (f y)), (f ^ k).dist_eq y (f y)]
  have h1 := dist_triangle4 (γ 0) y ((f ^ n) y) ((f ^ n) (γ 0))
  rw [(f ^ n).dist_eq, h.pow_apply, h.dist_eq, zero_add, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg n.cast_nonneg h.pos.le)] at h1
  linarith [hpow n, dist_comm y (γ 0)]

/-- **Periods of short elements.**  If `b ∈ B` moves a point at most `T₀`, and a root of `b` in `B`
has a segment from a point to its image within `D` of the orbit of `B`, the period of `b` is
bounded. -/
theorem exists_period_bound
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    (hfinX : ∀ r : ℝ, {g : K | dist o (φ g o) ≤ r}.Finite)
    (hgrow : ∃ ε : ℝ, 0 < ε ∧ ∀ g : K, g ≠ 1 → ∀ (m : ℕ) (q : X), ε * m ≤ dist q (φ (g ^ m) q))
    (p : Y) (T₀ D : ℝ) :
    ∃ L : ℝ, ∀ b ∈ B, ∀ (γ : ℝ → Y) (ℓ : ℝ), IsAxis (ρ b) γ ℓ →
      (∃ q, dist q (φ b q) ≤ T₀) → ∀ b₀ ∈ B, ∀ k : ℕ, b₀ ^ k = b → ∀ x : K,
        (∀ f : ℝ → X, f 0 = φ x o → f (dist (φ x o) (φ (b₀ * x) o)) = φ (b₀ * x) o →
          (∀ s ∈ Icc 0 (dist (φ x o) (φ (b₀ * x) o)), ∀ t ∈ Icc 0 (dist (φ x o) (φ (b₀ * x) o)),
            dist (f s) (f t) = |s - t|) →
          ∀ t ∈ Icc 0 (dist (φ x o) (φ (b₀ * x) o)), ∃ c ∈ B, dist (f t) (φ c o) ≤ D) →
        ℓ ≤ L := by
  obtain ⟨ε, hε, hεm⟩ := hgrow
  obtain ⟨N, hN⟩ := exists_nat_ge (T₀ / ε)
  rw [div_le_iff₀ hε] at hN
  set R := T₀ + 10 * δ + 2 * (N * δ / 2 + δ + D) with hR
  obtain ⟨L, hL⟩ := (((hfinX R).preimage Subtype.val_injective.injOn).image
    fun g : S => dist p (ρ g p)).bddAbove
  refine ⟨L, fun b hb γ ℓ hγ ⟨q, hq⟩ b₀ hb₀ k hk x hx => ?_⟩
  have hb1 : b ≠ 1 := by
    rintro rfl
    have := hγ.apply_eq 0
    simp only [map_one, IsometryEquiv.coe_one, id_eq, zero_add] at this
    have h := hγ.dist_eq 0 ℓ
    rw [← this, dist_self, zero_sub, abs_neg, abs_of_pos hγ.pos] at h
    linarith [hγ.pos]
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hb1 (by rw [← hk, h, pow_zero])
  have hkN : k ≤ N := by
    have h1 : (b₀ : K) ≠ 1 := fun h => hb1 (by
      rw [← hk, show b₀ = 1 from OneMemClass.coe_eq_one.1 h, one_pow])
    have h2 := hεm _ h1 k q
    rw [← Subgroup.coe_pow, hk] at h2
    have h3 : ε * k ≤ ε * N := by linarith [mul_comm (N : ℝ) ε]
    exact_mod_cast le_of_mul_le_mul_left h3 hε
  obtain ⟨f, hf0, hf1, hf⟩ := hseg (φ x o) (φ b (φ x o))
  obtain ⟨t, ht, htd⟩ := exists_point_dist_apply_le hδ hδ0 (φ b) (φ x o) q hf0 hf1 hf
  -- the point is near the segment of some step of the root, hence near the orbit
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set v : ℕ → X := fun i => φ ((b₀ : K) ^ i) (φ x o)
  obtain ⟨i, hi, hle⟩ := exists_side_product_le hδ hδ0 (f t) v m
  have hv : v (m + 1) = φ b (φ x o) := by simp only [v, ← Subgroup.coe_pow, hk]
  have h0 : product (f t) (v 0) (v (m + 1)) = 0 := by
    have e1 := hf t ht 0 ⟨le_rfl, dist_nonneg⟩
    have e2 := hf t ht _ ⟨dist_nonneg, le_rfl⟩
    rw [hf0, sub_zero, abs_of_nonneg ht.1] at e1
    rw [hf1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at e2
    rw [show v 0 = φ x o by simp [v], hv]
    simp only [product, e1, e2]
    ring
  obtain ⟨g, hg0, hg1, hg⟩ := hseg (φ x o) (φ (b₀ * x) o)
  have hd : dist (v i) (v (i + 1)) = dist (φ x o) (φ (b₀ * x) o) := by
    simp only [v, pow_succ, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
  obtain ⟨r, hr, hrd⟩ := exists_dist_le_product hδ (f t) (v i) (v (i + 1))
    (f := fun r => φ ((b₀ : K) ^ i) (g r)) (by simp only [v, hg0])
    (by rw [hd, hg1]; simp only [v, pow_succ, map_mul, IsometryEquiv.mul_apply])
    (fun a ha a' ha' => by
      rw [IsometryEquiv.dist_eq]
      exact hg a (hd ▸ ha) a' (hd ▸ ha'))
  obtain ⟨c, hc, hcd⟩ := hx g hg0 hg1 hg r (hd ▸ hr)
  set e := b₀ ^ i * c
  have he : e ∈ B := B.mul_mem (B.pow_mem hb₀ i) hc
  have hnear : dist (f t) (φ e o) ≤ N * δ / 2 + δ + D := by
    have h4 : (m : ℝ) * δ ≤ N * δ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) hδ0
    have h5 : φ (e : K) o = φ ((b₀ : K) ^ i) (φ c o) := by
      simp only [e, Subgroup.coe_mul, Subgroup.coe_pow, map_mul, IsometryEquiv.mul_apply]
    rw [h5]
    linarith [dist_triangle (f t) (φ ((b₀ : K) ^ i) (g r)) (φ ((b₀ : K) ^ i) (φ c o)),
      (φ ((b₀ : K) ^ i)).dist_eq (g r) (φ c o)]
  -- a conjugate of `b` is one of finitely many
  set c' := e⁻¹ * b * e with hc'
  have hc'R : dist o (φ c' o) ≤ R := by
    have h6 : dist o (φ c' o) = dist (φ e o) (φ b (φ e o)) := by
      rw [← (φ (e : K)).dist_eq o, hc']
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, IsometryEquiv.mul_apply,
        IsometryEquiv.apply_inv_self]
    rw [h6]
    linarith [dist_triangle4 (φ e o) (f t) (φ b (f t)) (φ b (φ e o)),
      (φ b).dist_eq (f t) (φ e o), dist_comm (f t) (φ e o)]
  have hax : IsAxis (ρ c') (fun u => ρ e⁻¹ (γ u)) ℓ := by
    refine ⟨fun u u' => by rw [IsometryEquiv.dist_eq, hγ.dist_eq], hγ.pos, fun u => ?_⟩
    simp only [hc', map_mul, IsometryEquiv.mul_apply, map_inv, IsometryEquiv.apply_inv_self,
      hγ.apply_eq]
  exact (hax.period_le p).trans (hL ⟨c', hc'R, rfl⟩)

end LowDimensionalTopology.Lerf
