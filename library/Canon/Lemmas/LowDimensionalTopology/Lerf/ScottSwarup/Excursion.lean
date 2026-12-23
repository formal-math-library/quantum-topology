/-
Orbits joined by chains of polynomial length are quasiconvex.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Sets of polynomial distortion

In a space with the four-point condition let the points of a set be joined inside the set by
chains with bounded steps whose number is at most cubic in the distance of their ends.  A chain
passes within a logarithm of its length of a segment, and the excursion of a segment away from the
set has length linear in its height, so the height is bounded: the set is quasiconvex.

## Main results

* `LowDimensionalTopology.Lerf.exists_near_of_cubic_chains`: sets.
* `LowDimensionalTopology.Lerf.exists_near_orbit_of_cubic_chains`: orbits of subgroups.
-/

open Set Metric Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- **Cubic chains give quasiconvexity**: every point of a segment between points of a set whose
points are joined in it by chains of cubic length is at bounded distance from the set. -/
theorem exists_near_of_cubic_chains
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) (A : ℝ) :
    ∃ D : ℝ, ∀ Z : Set X,
      (∀ x ∈ Z, ∀ y ∈ Z, ∃ (n : ℕ) (c : ℕ → X), c 0 = x ∧ c n = y ∧ (∀ i ≤ n, c i ∈ Z) ∧
        (n : ℝ) ≤ A * (dist x y + 1) ^ 3 ∧ ∀ i < n, dist (c i) (c (i + 1)) ≤ A) →
      ∀ x ∈ Z, ∀ y ∈ Z, ∀ f : ℝ → X, f 0 = x → f (dist x y) = y →
        (∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (f s) (f t) = |s - t|) →
        ∀ t ∈ Icc 0 (dist x y), ∃ z ∈ Z, dist (f t) z ≤ D := by
  obtain ⟨B, hB⟩ := exists_bound_of_log (a := 3 * δ / 2) (b := δ + |A| + 2)
    (c := 6 * (|A| + 1)) (e := |A| + 1) (by positivity)
  refine ⟨B, fun Z hZ x hx y hy f hf0 hf1 hf t ht => ?_⟩
  set L := dist x y with hL
  set T := (fun s => infDist (f s) Z) '' Icc 0 L
  have hTb : BddAbove T := ⟨L, by
    rintro _ ⟨s, hs, rfl⟩
    refine (infDist_le_dist_of_mem hx).trans ?_
    rw [← hf0, hf s hs 0 ⟨le_rfl, dist_nonneg⟩, sub_zero, abs_of_nonneg hs.1]
    exact hs.2⟩
  set E := sSup T + 1 with hE
  have hnear : ∀ s ∈ Icc 0 L, ∃ z ∈ Z, dist (f s) z ≤ E := fun s hs => by
    obtain ⟨z, hz, hd⟩ := (infDist_lt_iff ⟨x, hx⟩).1
      ((le_csSup hTb ⟨s, hs, rfl⟩).trans_lt (lt_add_one (sSup T)))
    exact ⟨z, hz, hd.le⟩
  obtain ⟨-, ⟨u, hu, rfl⟩, hu'⟩ := exists_lt_of_lt_csSup (s := T) ⟨_, t, ht, rfl⟩
    (sub_one_lt (sSup T))
  have hfar : ∀ z ∈ Z, E - 2 ≤ dist (f u) z := fun z hz => by
    linarith [infDist_le_dist_of_mem (x := f u) hz]
  have hE0 : 0 ≤ E := by
    obtain ⟨z, hz, hd⟩ := hnear t ht
    exact dist_nonneg.trans hd
  suffices hEB : E ≤ B by
    obtain ⟨z, hz, hd⟩ := hnear t ht
    exact ⟨z, hz, hd.trans hEB⟩
  refine hB E fun k hk => ?_
  -- the two ends of the excursion
  obtain ⟨s₁, s₂, hs₁, hs₂, h1u, h2u, h12, z₁, hz₁, d₁, P₁, z₂, hz₂, d₂, P₂⟩ :
      ∃ s₁ s₂, s₁ ∈ Icc 0 L ∧ s₂ ∈ Icc 0 L ∧ s₁ ≤ u ∧ u ≤ s₂ ∧ s₂ - s₁ ≤ 4 * E ∧
        ∃ z₁ ∈ Z, dist (f s₁) z₁ ≤ E ∧ E - 2 ≤ product (f u) (f s₁) z₁ ∧
          ∃ z₂ ∈ Z, dist (f s₂) z₂ ≤ E ∧ E - 2 ≤ product (f u) z₂ (f s₂) := by
    have hend : ∀ s ∈ Icc 0 L, 2 * E ≤ |u - s| ∨ f s ∈ Z → ∃ z ∈ Z, dist (f s) z ≤ E ∧
        E - 2 ≤ product (f u) (f s) z := by
      rintro s hs (h | h)
      · obtain ⟨z, hz, hd⟩ := hnear s hs
        refine ⟨z, hz, hd, ?_⟩
        have h1 : dist (f u) (f s) = |u - s| := hf u hu s hs
        simp only [product]
        linarith [dist_triangle (f u) z (f s), dist_comm z (f s)]
      · refine ⟨f s, h, by rw [dist_self]; exact hE0, ?_⟩
        simp only [product, dist_self]
        linarith [hfar _ h]
    obtain ⟨z₁, hz₁, d₁, P₁⟩ := hend (max 0 (u - 2 * E))
      ⟨le_max_left _ _, max_le dist_nonneg (by linarith [hu.2])⟩ (by
        rcases le_total (u - 2 * E) 0 with h | h
        · rw [max_eq_left h, hf0]; exact Or.inr hx
        · rw [max_eq_right h]; left; rw [sub_sub_cancel]; exact le_abs_self _)
    obtain ⟨z₂, hz₂, d₂, P₂⟩ := hend (min L (u + 2 * E))
      ⟨le_min dist_nonneg (by linarith [hu.1]), min_le_left _ _⟩ (by
        rcases le_total L (u + 2 * E) with h | h
        · rw [min_eq_left h, hf1]; exact Or.inr hy
        · rw [min_eq_right h]; left; rw [sub_add_cancel_left, abs_neg]; exact le_abs_self _)
    exact ⟨_, _, ⟨le_max_left _ _, max_le dist_nonneg (by linarith [hu.2])⟩,
      ⟨le_min dist_nonneg (by linarith [hu.1]), min_le_left _ _⟩,
      max_le hu.1 (by linarith), le_min hu.2 (by linarith),
      by linarith [min_le_right L (u + 2 * E), le_max_right 0 (u - 2 * E)],
      z₁, hz₁, d₁, P₁, z₂, hz₂, d₂, product_comm (f u) (f _) z₂ ▸ P₂⟩
  have hzero : product (f u) (f s₁) (f s₂) = 0 := by
    simp only [product]
    rw [hf u hu s₁ hs₁, hf u hu s₂ hs₂, hf s₁ hs₁ s₂ hs₂, abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  obtain ⟨n, c, hc0, hcn, hcZ, hn, hc⟩ := hZ z₁ hz₁ z₂ hz₂
  have hk0 : (0 : ℝ) ≤ k * (3 * δ / 2) := by positivity
  rcases le_or_gt (E - 2) δ with hsmall | hbig
  · nlinarith [abs_nonneg A]
  have hprod : product (f u) z₁ z₂ ≤ δ := by
    have m1 := min_product_le hδ (f u) (f s₁) z₁ (f s₂)
    rw [hzero, zero_add] at m1
    rcases min_le_iff.1 m1 with h | h
    · linarith
    rcases min_le_iff.1 (min_product_le hδ (f u) z₁ z₂ (f s₂)) with h' | h' <;> linarith
  have hd12 : dist z₁ z₂ ≤ 6 * E := by
    have h := dist_triangle4 z₁ (f s₁) (f s₂) z₂
    rw [dist_comm z₁ (f s₁), hf s₁ hs₁ s₂ hs₂, abs_of_nonpos (by linarith)] at h
    linarith
  have hnk : n ≤ 2 ^ (3 * k) := by
    have h1 : (n : ℝ) ≤ ((|A| + 1) * (6 * E + 1)) ^ 3 := by
      refine hn.trans ?_
      rw [mul_pow]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity)
        (by positivity)
      calc A ≤ |A| + 1 := by linarith [le_abs_self A]
        _ ≤ (|A| + 1) ^ 3 := le_self_pow₀ (by linarith [abs_nonneg A]) (by norm_num)
    have h2 : ((|A| + 1) * (6 * E + 1)) ^ 3 ≤ ((2 : ℝ) ^ k) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    rw [← pow_mul, mul_comm k] at h2
    exact_mod_cast h1.trans h2
  obtain ⟨i, hi, hdist⟩ := exists_near_chain hδ (f u) (abs_nonneg A) (3 * k) n c hnk
    fun i hi => (hc i hi).trans (le_abs_self A)
  rw [hc0, hcn] at hdist
  push_cast at hdist
  linarith [hfar _ (hcZ i hi)]

/-- **Cubic chains in an orbit give quasiconvexity of the orbit.** -/
theorem exists_near_orbit_of_cubic_chains {K : Type*} [Group K] (φ : K →* (X ≃ᵢ X)) (o : X)
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ) (A : ℝ) :
    ∃ D : ℝ, ∀ B : Set K,
      (∀ a ∈ B, ∀ b ∈ B, ∃ (n : ℕ) (c : ℕ → K), c 0 = a ∧ c n = b ∧ (∀ i ≤ n, c i ∈ B) ∧
        (n : ℝ) ≤ A * (dist (φ a o) (φ b o) + 1) ^ 3 ∧
        ∀ i < n, dist (φ (c i) o) (φ (c (i + 1)) o) ≤ A) →
      ∀ a ∈ B, ∀ b ∈ B, ∀ f : ℝ → X, f 0 = φ a o → f (dist (φ a o) (φ b o)) = φ b o →
        (∀ s ∈ Icc 0 (dist (φ a o) (φ b o)), ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)),
          dist (f s) (f t) = |s - t|) →
        ∀ t ∈ Icc 0 (dist (φ a o) (φ b o)), ∃ c ∈ B, dist (f t) (φ c o) ≤ D := by
  obtain ⟨D, hD⟩ := exists_near_of_cubic_chains hδ hδ0 A
  refine ⟨D, fun B hB a ha b hb f h0 h1 hf t ht => ?_⟩
  obtain ⟨_, ⟨c, hc, rfl⟩, hd⟩ := hD ((fun g => φ g o) '' B) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨n, c, h0, hn, hm, hle, hs⟩ := hB a ha b hb
    exact ⟨n, fun i => φ (c i) o, congrArg (φ · o) h0, congrArg (φ · o) hn,
      fun i hi => ⟨c i, hm i hi, rfl⟩, hle, hs⟩)
    _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) f h0 h1 hf t ht
  exact ⟨c, hc, hd⟩

end LowDimensionalTopology.Lerf
