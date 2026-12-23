/-
Periods of axes under automorphisms of a cocompact group.
-/
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.SvarcMilnor

/-!
# Periods of axes

Let a group act properly and coboundedly on a geodesic space with the four-point condition.  An
axis of an element `h` is a line on which `h` translates.  An automorphism `ψ` moves the orbit
points along one period of an axis of `h` to within a bound of one period of any axis of `ψ h`;
the bound depends on `ψ` alone and not on `h`.

## Main results

* `LowDimensionalTopology.Lerf.exists_dist_hom_le`: homomorphisms are coarsely Lipschitz on orbits.
* `LowDimensionalTopology.Lerf.exists_period_step`: one period goes near one period.

## Main definitions

* `LowDimensionalTopology.Lerf.IsAxis`: a line along which an isometry translates.
* `LowDimensionalTopology.Lerf.Crosses`: two different lines with a common point.
-/

open Set Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- An axis of the isometry `f`: a line along which `f` translates by `ℓ > 0`. -/
structure IsAxis (f : X ≃ᵢ X) (γ : ℝ → X) (ℓ : ℝ) : Prop where
  /-- The axis is parametrised by arc length. -/
  dist_eq : ∀ s t, dist (γ s) (γ t) = |s - t|
  /-- The translation length is positive. -/
  pos : 0 < ℓ
  /-- The isometry translates along the axis. -/
  apply_eq : ∀ u, f (γ u) = γ (u + ℓ)

/-- Powers translate along an axis by multiples of its period. -/
theorem IsAxis.pow_apply {f : X ≃ᵢ X} {γ : ℝ → X} {ℓ : ℝ} (h : IsAxis f γ ℓ) (n : ℕ) (u : ℝ) :
    (f ^ n) (γ u) = γ (u + n * ℓ) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, IsometryEquiv.mul_apply, h.apply_eq, ih]
    push_cast
    ring_nf

/-- Inverse powers translate backwards along an axis. -/
theorem IsAxis.inv_pow_apply {f : X ≃ᵢ X} {γ : ℝ → X} {ℓ : ℝ} (h : IsAxis f γ ℓ) (n : ℕ) (u : ℝ) :
    (f ^ n)⁻¹ (γ u) = γ (u - n * ℓ) := by
  conv_lhs => rw [show u = (u - n * ℓ) + n * ℓ by ring, ← h.pow_apply n]
  exact IsometryEquiv.inv_apply_self _ _

/-- Two lines cross if they meet and have different images. -/
def Crosses (γ γ' : ℝ → X) : Prop :=
  range γ ≠ range γ' ∧ (range γ ∩ range γ').Nonempty

omit [PseudoMetricSpace X] in
/-- Crossing is symmetric. -/
theorem Crosses.symm {γ γ' : ℝ → X} (h : Crosses γ γ') : Crosses γ' γ :=
  ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩

/-- Moving both end points by at most `d` changes a Gromov product by at most `2 d`. -/
theorem product_le_add_of_dist_le {p a a' b b' : X} {d : ℝ} (ha : dist a a' ≤ d)
    (hb : dist b b' ≤ d) : product p a' b' ≤ product p a b + 2 * d := by
  simp only [product]
  linarith [dist_triangle p a a', dist_triangle p b b', dist_triangle4 a a' b' b,
    dist_comm b' b]

/-- Moving far end points by at most `d` changes a small Gromov product by at most `δ`. -/
theorem product_le_of_far_dist_le
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    {p a a' b b' : X} {R d : ℝ} (h : product p a b ≤ R) (ha : dist a a' ≤ d) (hb : dist b b' ≤ d)
    (hpa : R + δ + d < dist p a) (hpb : R + δ + d < dist p b) :
    product p a' b' ≤ R + δ := by
  have k1 : product p a' b ≤ R + δ / 2 := by
    rcases min_le_iff.1 (min_product_le hδ p a a' b) with h5 | h5
    · simp only [product] at h h5 ⊢
      linarith [dist_triangle p a' a, dist_comm a a']
    · linarith
  rcases min_le_iff.1 (min_product_le hδ p a' b' b) with h5 | h5
  · linarith
  · simp only [product] at k1 h5 ⊢
    linarith [dist_triangle p b' b, dist_comm b b']

variable {G H Y : Type*} [Group G] [Group H] [PseudoMetricSpace Y] (ρ : G →* (X ≃ᵢ X)) {o : X}

/-- A homomorphism is coarsely Lipschitz between orbits, when the source acts properly and
coboundedly on a geodesic space. -/
theorem exists_dist_hom_le
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (ρ g o) ≤ r}.Finite)
    (σ : H →* (Y ≃ᵢ Y)) (ψ : G →* H) (p : Y) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ a b, dist (σ (ψ a) p) (σ (ψ b) p) ≤ A * (dist (ρ a o) (ρ b o) + 2) := by
  obtain ⟨A, hA⟩ := ((hfin (2 * |D| + 1)).image fun g => dist p (σ (ψ g) p)).bddAbove
  refine ⟨|A|, abs_nonneg A, fun a b => ?_⟩
  obtain ⟨c, n, h0, hn, hle, hs⟩ := Group.exists_steps ρ hseg hD a b
  have hstep : ∀ i < n, dist (σ (ψ (c i)) p) (σ (ψ (c (i + 1))) p) ≤ |A| := fun i hi => by
    rw [Group.dist_orbit_eq, ← map_inv, ← map_mul ψ]
    exact (hA ⟨_, hs i hi, rfl⟩).trans (le_abs_self A)
  have htot := dist_le_range_sum_of_dist_le (f := fun i => σ (ψ (c i)) p) n (d := fun _ => |A|)
    (fun {k} hk => hstep k hk)
  simp only [h0, hn, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  refine htot.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg A)

/-- The images of orbit points along a line lie in order between the images of the end points: the
Gromov product is bounded in terms of the Lipschitz constants of the automorphism alone. -/
theorem exists_product_image_le
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (ρ g o) ≤ r}.Finite) (ψ : G ≃* G) (E : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ γ : ℝ → X, (∀ s t, dist (γ s) (γ t) = |s - t|) → ∀ a b u : ℝ,
      u ∈ Icc a b → ∀ s₀ s₁ s : G, dist (ρ s₀ o) (γ a) ≤ E → dist (ρ s₁ o) (γ b) ≤ E →
        dist (ρ s o) (γ u) ≤ E →
          product (ρ (ψ s) o) (ρ (ψ s₀) o) (ρ (ψ s₁) o) ≤ M := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_dist_hom_le ρ hseg hD hfin ρ ψ.toMonoidHom o
  obtain ⟨A', hA'0, hA'⟩ := exists_dist_hom_le ρ hseg hD hfin ρ ψ.symm.toMonoidHom o
  simp only [MulEquiv.coe_toMonoidHom] at hA hA'
  set F := |D| + |E|
  obtain ⟨R, hR⟩ := exists_morse_bound hδ hδ0 hseg (A * (2 * F + 3)) (L := A')
    (C := 2 * A' + 2 * F + 2) hA'0
  refine ⟨|R| + A * (2 * F + 3) + 2 * A, by positivity, fun γ hγ a b u hu s₀ s₁ s h₀ h₁ hs => ?_⟩
  choose e he using fun v : ℝ => hD (γ v)
  set n := ⌈b - a⌉₊ with hn
  let v : ℕ → ℝ := fun i => min (a + i) b
  let c : ℕ → G := fun i => if i = 0 then s₀ else if i = n then s₁ else e (v i)
  have hab : a ≤ b := hu.1.trans hu.2
  have hba : b ≤ a + n := by linarith [Nat.le_ceil (b - a)]
  have hv : ∀ i, i ≤ n → dist (ρ (c i) o) (γ (v i)) ≤ F := by
    intro i hi
    simp only [c, v]
    split_ifs with h0 h1
    · subst h0
      simp only [Nat.cast_zero, add_zero, min_eq_left hab]
      linarith [le_abs_self E, abs_nonneg D]
    · subst h1
      rw [min_eq_right hba]
      linarith [le_abs_self E, abs_nonneg D]
    · rw [dist_comm]
      linarith [he (min (a + i) b), le_abs_self D, abs_nonneg E]
  have hc0 : c 0 = s₀ := by simp [c]
  have hcn : ρ (ψ (c n)) o = ρ (ψ s₁) o ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (by simp [c, h.ne'])
  have hv1 : ∀ i, |v i - v (i + 1)| ≤ 1 := fun i => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp
  have hstep : ∀ i, i < n → dist (ρ (ψ (c i)) o) (ρ (ψ (c (i + 1))) o) ≤ A * (2 * F + 3) := by
    intro i hi
    refine (hA _ _).trans (mul_le_mul_of_nonneg_left ?_ hA0)
    have h := dist_triangle4 (ρ (c i) o) (γ (v i)) (γ (v (i + 1))) (ρ (c (i + 1)) o)
    rw [hγ, dist_comm (γ (v (i + 1)))] at h
    linarith [hv i (by omega), hv (i + 1) hi, hv1 i]
  have hqg : ∀ i j, i ≤ j → j ≤ n → ((j - i : ℕ) : ℝ) ≤
      A' * dist (ρ (ψ (c i)) o) (ρ (ψ (c j)) o) + (2 * A' + 2 * F + 2) := by
    intro i j hij hj
    have h1 := hA' (ψ (c i)) (ψ (c j))
    simp only [MulEquiv.symm_apply_apply] at h1
    have h2 := dist_triangle4 (γ (v i)) (ρ (c i) o) (ρ (c j) o) (γ (v j))
    rw [hγ, dist_comm (γ (v i))] at h2
    have h3 : ((j - i : ℕ) : ℝ) ≤ |v i - v j| + 1 := by
      rw [Nat.cast_sub hij, abs_sub_comm]
      have hj' : (j : ℝ) ≤ n := Nat.cast_le.2 hj
      have hnb : a + n < b + 1 := by linarith [Nat.ceil_lt_add_one (show 0 ≤ b - a by linarith)]
      have hvj : a + j - 1 ≤ v j := le_min (by linarith) (by linarith)
      have hvi : v i ≤ a + i := min_le_left _ _
      linarith [le_abs_self (v j - v i)]
    linarith [hv i (by omega), hv j hj]
  obtain ⟨i, hi, hnear⟩ : ∃ i, i ≤ n ∧ dist (ρ s o) (ρ (c i) o) ≤ 2 * F + 1 := by
    refine ⟨min ⌊u - a⌋₊ n, min_le_right _ _, ?_⟩
    set i := min ⌊u - a⌋₊ n
    have hua : 0 ≤ u - a := by linarith [hu.1]
    have h1 : |u - v i| ≤ 1 := by
      have hfl := Nat.floor_le hua
      have hfl' := Nat.lt_floor_add_one (u - a)
      rcases min_choice ⌊u - a⌋₊ n with h | h <;> simp only [v, i, h]
      · rw [min_eq_left (by linarith [hu.2]), abs_le]
        constructor <;> linarith
      · have h5 : (n : ℝ) ≤ ⌊u - a⌋₊ := by
          exact_mod_cast h ▸ min_le_left ⌊u - a⌋₊ n
        rw [min_eq_right hba, abs_le]
        constructor <;> linarith [hu.2]
    have h2 := dist_triangle4 (ρ s o) (γ u) (γ (v i)) (ρ (c i) o)
    rw [hγ, dist_comm (γ (v i))] at h2
    linarith [hv i (min_le_right _ _), le_abs_self E, abs_nonneg D]
  have hs' : dist (ρ (ψ s) o) (ρ (ψ (c i)) o) ≤ A * (2 * F + 3) :=
    (hA _ _).trans (mul_le_mul_of_nonneg_left (by linarith) hA0)
  rcases hcn with hcn | hn0
  · obtain ⟨f, hf0, hf1, hf⟩ := hseg (ρ (ψ (c 0)) o) (ρ (ψ (c n)) o)
    obtain ⟨t, ht, hti⟩ := (hR n (fun j => ρ (ψ (c j)) o) hstep hqg f hf0 hf1 hf).2 i hi
    simp only [hc0, hcn] at hf0 hf1 hf ht hti
    set L := dist (ρ (ψ s₀) o) (ρ (ψ s₁) o) with hL
    have e1 := hf 0 ⟨le_rfl, dist_nonneg⟩ t ht
    have e2 := hf t ht L ⟨dist_nonneg, le_rfl⟩
    rw [hf0, abs_sub_comm, sub_zero, abs_of_nonneg ht.1] at e1
    rw [hf1, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at e2
    simp only [product, ← hL]
    linarith [dist_triangle4 (ρ (ψ s) o) (ρ (ψ (c i)) o) (f t) (ρ (ψ s₀) o),
      dist_triangle4 (ρ (ψ s) o) (ρ (ψ (c i)) o) (f t) (ρ (ψ s₁) o), le_abs_self R,
      dist_comm (ρ (ψ s₀) o) (f t), mul_nonneg hA0 (show (0 : ℝ) ≤ 2 by norm_num)]
  · have hi0 : i = 0 := by omega
    rw [hi0, hc0] at hs'
    simp only [product]
    linarith [dist_triangle (ρ (ψ s) o) (ρ (ψ s₀) o) (ρ (ψ s₁) o), abs_nonneg R,
      mul_nonneg hA0 (show (0 : ℝ) ≤ 2 by norm_num)]

/-- An automorphism moves the orbit points near one period of an axis of `h` to within a bound of
one period of any axis of the image of `h`; the bound does not depend on `h`. -/
theorem exists_period_step
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    {D : ℝ} (hD : ∀ x : X, ∃ g : G, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : G | dist o (ρ g o) ≤ r}.Finite) (ψ : G ≃* G) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : G) (γ γ' : ℝ → X) (ℓ ℓ' : ℝ), IsAxis (ρ h) γ ℓ →
      IsAxis (ρ (ψ h)) γ' ℓ' → ∀ a, ∃ a', ∀ s : G, ∀ u ∈ Icc a (a + ℓ),
        dist (ρ s o) (γ u) ≤ D → ∃ u' ∈ Icc a' (a' + ℓ'), dist (ρ (ψ s) o) (γ' u') ≤ M := by
  obtain ⟨M₀, hM₀, hprod⟩ := exists_product_image_le ρ hδ hδ0 hseg hD hfin ψ D
  refine ⟨3 * M₀ + 5 * δ, by positivity, fun h γ γ' ℓ ℓ' hγ hγ' a => ?_⟩
  obtain ⟨sa, hsa⟩ := hD (γ a)
  rw [dist_comm] at hsa
  set y := ρ (ψ sa) o with hy
  -- the first end point is near the axis of the image
  obtain ⟨a', ha'⟩ : ∃ a', dist y (γ' a') ≤ M₀ + 2 * δ := by
    set d := dist y (γ' 0)
    obtain ⟨n, hn⟩ := exists_nat_gt ((M₀ + δ + 2 * d) / ℓ')
    rw [div_lt_iff₀ hγ'.pos] at hn
    have hmem : a ∈ Icc (a - n * ℓ) (a + n * ℓ) := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hγ.pos.le
      constructor <;> linarith
    have h1 := hprod γ hγ.dist_eq (a - n * ℓ) (a + n * ℓ) a hmem ((h ^ n)⁻¹ * sa) (h ^ n * sa) sa
      (by rw [map_mul, map_inv, map_pow, IsometryEquiv.mul_apply, ← hγ.inv_pow_apply n a,
        IsometryEquiv.dist_eq]; exact hsa)
      (by rw [map_mul, map_pow, IsometryEquiv.mul_apply, ← hγ.pow_apply n a,
        IsometryEquiv.dist_eq]; exact hsa) hsa
    simp only [map_mul, map_inv, map_pow, IsometryEquiv.mul_apply, ← hy] at h1
    set P := (ρ (ψ h) ^ n)⁻¹ y
    set Q := (ρ (ψ h) ^ n) y
    have hP : dist P (γ' (0 - n * ℓ')) ≤ d := by
      rw [← hγ'.inv_pow_apply n 0, IsometryEquiv.dist_eq]
    have hQ : dist Q (γ' (0 + n * ℓ')) ≤ d := by
      rw [← hγ'.pow_apply n 0, IsometryEquiv.dist_eq]
    have hn0 : 0 ≤ n * ℓ' := mul_nonneg n.cast_nonneg hγ'.pos.le
    have ePQ : dist (γ' (0 - n * ℓ')) (γ' (0 + n * ℓ')) = 2 * (n * ℓ') := by
      rw [hγ'.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
    have eP : dist y P = dist y Q := by
      rw [← (ρ (ψ h) ^ n).dist_eq y P, IsometryEquiv.apply_inv_self, dist_comm]
    have hfar : M₀ + δ + d < dist y Q := by
      have := dist_triangle4 (γ' (0 - n * ℓ')) P Q (γ' (0 + n * ℓ'))
      have := dist_triangle P y Q
      linarith [dist_comm P (γ' (0 - n * ℓ')), dist_comm P y]
    have h2 := product_le_of_far_dist_le hδ hδ0 h1 hP hQ (by linarith) hfar
    obtain ⟨t, -, ht⟩ := exists_dist_le_product hδ y (γ' (0 - n * ℓ')) (γ' (0 + n * ℓ'))
      (f := fun t => γ' (0 - n * ℓ' + t)) (by simp)
      (by simp only [ePQ]; ring_nf)
      (fun p _ q _ => by rw [hγ'.dist_eq]; ring_nf)
    exact ⟨_, ht.trans (by linarith)⟩
  refine ⟨a', fun s u hu hs => ?_⟩
  have h1 := hprod γ hγ.dist_eq a (a + ℓ) u hu sa (h * sa) s hsa
    (by rw [map_mul, IsometryEquiv.mul_apply, ← hγ.apply_eq a, IsometryEquiv.dist_eq]; exact hsa) hs
  simp only [map_mul, IsometryEquiv.mul_apply, ← hy] at h1
  have h2 : dist (ρ (ψ h) y) (γ' (a' + ℓ')) ≤ M₀ + 2 * δ := by
    rw [← hγ'.apply_eq, IsometryEquiv.dist_eq]; exact ha'
  have h3 := product_le_add_of_dist_le (p := ρ (ψ s) o) ha' h2
  have eL : dist (γ' a') (γ' (a' + ℓ')) = ℓ' := by
    rw [hγ'.dist_eq, abs_sub_comm, add_sub_cancel_left, abs_of_pos hγ'.pos]
  obtain ⟨t, ht, htd⟩ := exists_dist_le_product hδ (ρ (ψ s) o) (γ' a') (γ' (a' + ℓ'))
    (f := fun t => γ' (a' + t)) (by simp) (by simp only [eL])
    (fun p _ q _ => by rw [hγ'.dist_eq]; ring_nf)
  rw [eL] at ht
  exact ⟨a' + t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, htd.trans (by linarith)⟩

end LowDimensionalTopology.Lerf
