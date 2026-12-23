/-
Pieces of axes near a subgroup of infinite index.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Periods

/-!
# Pieces of axes near a subgroup

Let `B` be a subgroup of `S` with quasiconvex orbit in `Y`.  Either a bounded power of an element
`h` is in `B`, or the points of an axis of `h` near the orbit of `B` are within boundedly many
periods.  In the first case a bound on translation lengths bounds the period; in the second a
bound on lines whose translates do not cross bounds the piece.  So a piece near `B` of an axis of a
conjugate of `β` is bounded linearly in the length of the conjugator and the orbit distances of
its end points.

## Main results

* `LowDimensionalTopology.Lerf.exists_dist_le_of_segments_near`: segments near an orbit give undistortion.
* `LowDimensionalTopology.Lerf.exists_piece_bound`: the bound on pieces.
-/

open Set Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {K X Y : Type*} [Group K] [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ D : ℝ}

/-- An axis of an element is an axis of its powers. -/
theorem IsAxis.pow {f : X ≃ᵢ X} {γ : ℝ → X} {ℓ : ℝ} (h : IsAxis f γ ℓ) {m : ℕ} (hm : 0 < m) :
    IsAxis (f ^ m) γ (m * ℓ) :=
  ⟨h.dist_eq, mul_pos (Nat.cast_pos.2 hm) h.pos, h.pow_apply m⟩

variable (φ : K →* (X ≃ᵢ X)) (o : X) {S : Subgroup K} (ρ : S →* (Y ≃ᵢ Y)) {p : Y} (B : Subgroup S)

/-- If the segment between two orbit points of `B` in `X` stays near the orbit, their distance in
`Y` is at most linear in their distance in `X`. -/
theorem exists_dist_le_of_segments_near
    (hsegX : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    (hfinX : ∀ r : ℝ, {g : K | dist o (φ g o) ≤ r}.Finite) (D : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ b₀ ∈ B, ∀ b₁ ∈ B,
      (∀ f : ℝ → X, f 0 = φ b₀ o → f (dist (φ b₀ o) (φ b₁ o)) = φ b₁ o →
        (∀ s ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)),
          dist (f s) (f t) = |s - t|) →
        ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∃ b ∈ B, dist (f t) (φ b o) ≤ D) →
      dist (ρ b₀ p) (ρ b₁ p) ≤ A * (dist (φ b₀ o) (φ b₁ o) + 2) := by
  obtain ⟨A, hA⟩ := (((hfinX (2 * |D| + 1)).preimage Subtype.val_injective.injOn).image
    fun g : S => dist p (ρ g p)).bddAbove
  refine ⟨max A 0, le_max_right _ _, fun b₀ h₀ b₁ h₁ hnear => ?_⟩
  obtain ⟨f, hf0, hf1, hf⟩ := hsegX (φ b₀ o) (φ b₁ o)
  set L := dist (φ b₀ o) (φ b₁ o) with hL
  set n := ⌈L⌉₊ + 1 with hn
  have hmem : ∀ k : ℕ, min (k : ℝ) L ∈ Icc 0 L := fun k =>
    ⟨le_min k.cast_nonneg dist_nonneg, min_le_right _ _⟩
  choose e heB he using fun k : ℕ => hnear f hf0 hf1 hf _ (hmem k)
  let c : ℕ → S := fun k => if k = 0 then b₀ else if n ≤ k then b₁ else e k
  have hc : ∀ k : ℕ, dist (f (min (k : ℝ) L)) (φ (c k) o) ≤ |D| := by
    intro k
    simp only [c]
    split_ifs with h0 h1
    · subst h0
      simp [hL, hf0]
    · have h2 : L ≤ k := (Nat.le_ceil L).trans (by exact_mod_cast (show ⌈L⌉₊ ≤ k by omega))
      simp [min_eq_right h2, hf1]
    · exact (he k).trans (le_abs_self D)
  have hstep : ∀ k < n, dist (ρ (c k) p) (ρ (c (k + 1)) p) ≤ max A 0 := by
    intro k _
    rw [Group.dist_orbit_eq]
    refine le_trans (hA ⟨_, ?_, rfl⟩) (le_max_left _ _)
    have h2 := dist_triangle4 (φ (c k) o) (f (min (k : ℝ) L)) (f (min ((k + 1 : ℕ) : ℝ) L))
      (φ (c (k + 1)) o)
    rw [hf _ (hmem k) _ (hmem (k + 1))] at h2
    have h3 : |min (k : ℝ) L - min ((k + 1 : ℕ) : ℝ) L| ≤ 1 := by
      refine le_trans (abs_min_sub_min_le_max _ _ _ _) ?_
      simp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv,
      ← Group.dist_orbit_eq]
    linarith [hc k, hc (k + 1), dist_comm (φ (c k) o) (f (min (k : ℝ) L))]
  have htot := dist_le_range_sum_of_dist_le (f := fun k => ρ (c k) p) n (d := fun _ => max A 0)
    (fun {k} hk => hstep k hk)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  rw [show c 0 = b₀ from rfl, show c n = b₁ by simp [c, hn]] at htot
  refine htot.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  rw [hn, Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one (dist_nonneg : 0 ≤ L)]

variable (hδ : ∀ x y z w : Y, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ)
  (hseg : ∀ a b : Y, ∃ g : ℝ → Y, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
  (hD : ∀ y : Y, ∃ g : S, dist y (ρ g p) ≤ D)
  (hfin : ∀ r : ℝ, {g : S | dist p (ρ g p) ≤ r}.Finite)
  {R₀ : ℝ} (hqc : ∀ a ∈ B, ∀ b ∈ B, ∀ f : ℝ → Y, f 0 = ρ a p →
      f (dist (ρ a p) (ρ b p)) = ρ b p →
      (∀ s ∈ Icc 0 (dist (ρ a p) (ρ b p)), ∀ t ∈ Icc 0 (dist (ρ a p) (ρ b p)),
        dist (f s) (f t) = |s - t|) →
      ∀ t ∈ Icc 0 (dist (ρ a p) (ρ b p)), ∃ c ∈ B, dist (f t) (ρ c p) ≤ R₀)

include hδ hseg hqc

/-- Between two points of a line near the orbit of `B` the line stays near it. -/
theorem near_between {γ : ℝ → Y} (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|) {u v R : ℝ}
    (hu : ∃ b ∈ B, dist (γ u) (ρ b p) ≤ R) (hv : ∃ b ∈ B, dist (γ v) (ρ b p) ≤ R) {t : ℝ}
    (ht : t ∈ Icc u v) : ∃ b ∈ B, dist (γ t) (ρ b p) ≤ R₀ + 2 * R + δ := by
  obtain ⟨a, ha, hau⟩ := hu
  obtain ⟨b, hb, hbv⟩ := hv
  obtain ⟨f, hf0, hf1, hf⟩ := hseg (ρ a p) (ρ b p)
  have hp : product (γ t) (γ u) (γ v) = 0 := by
    simp only [product, hγ]
    rw [abs_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ t - u),
      abs_of_nonpos (by linarith [ht.2] : t - v ≤ 0),
      abs_of_nonpos (by linarith [ht.1, ht.2] : u - v ≤ 0)]
    ring
  have hp' := product_le_add_of_dist_le (p := γ t) hau hbv
  obtain ⟨r, hr, hrd⟩ := exists_dist_le_product hδ (γ t) _ _ hf0 hf1 hf
  obtain ⟨c, hc, hcd⟩ := hqc a ha b hb f hf0 hf1 hf r hr
  exact ⟨c, hc, by linarith [dist_triangle (γ t) (f r) (ρ c p)]⟩

include hD hfin

/-- Two points near `B` many periods apart on an axis put a power into `B`. -/
theorem exists_pow_mem_of_far (R : ℝ) :
    ∃ N : ℕ, ∀ (h : S) (γ : ℝ → Y) (ℓ : ℝ), IsAxis (ρ h) γ ℓ → ∀ u v,
      (∃ b ∈ B, dist (γ u) (ρ b p) ≤ R) → (∃ b ∈ B, dist (γ v) (ρ b p) ≤ R) →
        N * ℓ ≤ v - u → ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ h ^ m ∈ B := by
  have hS := hfin (R₀ + 2 * R + δ + D)
  refine ⟨hS.toFinset.card, fun h γ ℓ hγ u v hu hv hlong => ?_⟩
  set N := hS.toFinset.card
  obtain ⟨e, he⟩ := hD (γ u)
  have hmem : ∀ i ∈ Finset.range (N + 1), ∃ b ∈ B, b⁻¹ * (h ^ i * e) ∈ hS.toFinset := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    have hiN : (i : ℝ) * ℓ ≤ N * ℓ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hγ.pos.le
    have hi0 : 0 ≤ i * ℓ := mul_nonneg i.cast_nonneg hγ.pos.le
    obtain ⟨b, hb, hbd⟩ := near_between ρ B hδ hseg hqc hγ.dist_eq hu hv
      (t := u + i * ℓ) ⟨by linarith, by linarith⟩
    refine ⟨b, hb, ?_⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← Group.dist_orbit_eq, map_mul,
      IsometryEquiv.mul_apply, map_pow]
    rw [← (ρ h ^ i).dist_eq, hγ.pow_apply] at he
    linarith [dist_triangle_left (ρ b p) ((ρ h ^ i) (ρ e p)) (γ (u + i * ℓ))]
  choose! b hbB hb using hmem
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i => (b i)⁻¹ * (h ^ i * e)) (by simp [N]) hb
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm heq.symm (by omega)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  obtain ⟨m, hm, rfl⟩ : ∃ m, 0 < m ∧ j = i + m := ⟨j - i, by omega, by omega⟩
  refine ⟨m, hm, by omega, ?_⟩
  have h1 : h ^ m = b (i + m) * (b i)⁻¹ := by
    rw [add_comm i m] at heq ⊢
    rw [pow_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_left_inj, mul_left_inj] at heq
    rw [heq, mul_inv_cancel_left]
  rw [h1]
  exact B.mul_mem (hbB _ (Finset.mem_range.2 (by omega))) (B.inv_mem (hbB _ hi))

variable [S.Normal] (hδ0 : 0 ≤ δ) (hax : ∀ s : S, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ)
  (T : Finset K) (β : S)
  (hsegX : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
  (hfinX : ∀ r : ℝ, {g : K | dist o (φ g o) ≤ r}.Finite)

include hδ0 hax hsegX hfinX

/-- **Pieces near a subgroup.**  Given a bound for lines whose translates do not cross and a bound
for short elements of `B`, the part near `B` of the axis of a conjugate of `β`, between two labelled
points, is bounded linearly in the length of the conjugator and the distances of the labels. -/
theorem exists_piece_bound
    (hgrow : ∃ ε : ℝ, 0 < ε ∧ ∀ (m : ℕ) (q : X), ε * m ≤ dist q (φ ((β : K) ^ m) q))
    (harc : ∀ R, R₀ ≤ R → ∃ D' : ℝ, ∀ γ : ℝ → Y, (∀ s t, dist (γ s) (γ t) = |s - t|) →
      (∀ b ∈ B, ¬Crosses γ fun t => ρ b (γ t)) →
      (∃ M : ℝ, ∀ t, (∃ b ∈ B, dist (γ t) (ρ b p) ≤ R) → |t| ≤ M) →
      ∀ t₀ t₁, t₀ ≤ t₁ → (∃ b ∈ B, dist (γ t₀) (ρ b p) ≤ R) →
        (∃ b ∈ B, dist (γ t₁) (ρ b p) ≤ R) →
        ∃ τ₀ τ₁ : ℝ, τ₀ ≤ t₀ ∧ t₁ ≤ τ₁ ∧ ∃ b₀ ∈ B, ∃ b₁ ∈ B, dist (ρ b₀ p) (γ τ₀) ≤ D' ∧
          dist (ρ b₁ p) (γ τ₁) ≤ D' ∧ ∀ f : ℝ → X, f 0 = φ b₀ o →
            f (dist (φ b₀ o) (φ b₁ o)) = φ b₁ o →
            (∀ s ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)),
              dist (f s) (f t) = |s - t|) →
            ∀ t ∈ Icc 0 (dist (φ b₀ o) (φ b₁ o)), ∃ b ∈ B, dist (f t) (φ b o) ≤ D')
    (hclosed : ∀ T₀ : ℝ, ∃ L : ℝ, ∀ b ∈ B, ∀ γ ℓ, IsAxis (ρ b) γ ℓ →
      (∀ b' ∈ B, ¬Crosses γ fun t => ρ b' (γ t)) →
      (∃ q, dist q (φ b q) ≤ T₀) → ℓ ≤ L)
    (huncr : ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ ℓ,
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ → ∀ b ∈ B, ¬Crosses γ fun t => ρ b (γ t))
    (R E : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ ℓ,
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ → ∀ (e e' : S) (t t' Q : ℝ),
        dist (ρ e p) (γ t) ≤ E → dist (ρ e' p) (γ t') ≤ E →
        dist (φ e o) (φ w.prod o) ≤ Q → dist (φ e' o) (φ w.prod o) ≤ Q →
        ∀ u v, u ∈ uIcc t t' → v ∈ uIcc t t' → (∃ b ∈ B, dist (γ u) (ρ b p) ≤ R) →
          (∃ b ∈ B, dist (γ v) (ρ b p) ≤ R) → |u - v| ≤ A * (w.length + 1 + Q) := by
  set R₁ := max R R₀ with hR₁
  obtain ⟨D', hD'⟩ := harc R₁ (le_max_right _ _)
  set R₂ := max R₁ D' with hR₂
  obtain ⟨N, hN⟩ := exists_pow_mem_of_far ρ B hδ hseg hD hfin hqc R₂
  obtain ⟨ε, hε, hεm⟩ := hgrow
  obtain ⟨T₀, hT₀⟩ := ((Finset.range (N + 1)).image fun m => dist o (φ ((β : K) ^ m) o)).bddAbove
  obtain ⟨L, hL⟩ := hclosed T₀
  obtain ⟨C, hC0, hC⟩ := exists_period_diam φ o ρ hδ hδ0 hseg hD hfin hax T β E 0
  obtain ⟨C', hC'0, hC'⟩ := exists_period_diam φ o ρ hδ hδ0 hseg hD hfin hax T β R₂ 0
  obtain ⟨A, hA0, hA⟩ := exists_dist_le_of_segments_near φ o ρ (p := p) B hsegX hfinX D'
  set k₁ := |L| * (2 + 2 * C) / ε + |L|
  set k₂ := A * (C' * (N + 1) + 2) + 2 * |D'|
  refine ⟨k₁ + k₂, by positivity, fun w hw γ ℓ hγ e e' t t' Q he he' hQ hQ' u v hu hv hnu hnv => ?_⟩
  have hk₁ : 0 ≤ k₁ := by positivity
  have hk₂ : 0 ≤ k₂ := by positivity
  have hQ0 : 0 ≤ Q := dist_nonneg.trans hQ
  set n : ℝ := (w.length : ℝ) + 1
  have hn : 1 ≤ n := by simp [n]
  set c := MulAut.conjNormal w.prod β with hc
  have hmono : ∀ {r : ℝ} {R' R'' : ℝ}, R' ≤ R'' → (∃ b ∈ B, dist (γ r) (ρ b p) ≤ R') →
      ∃ b ∈ B, dist (γ r) (ρ b p) ≤ R'' := fun h ⟨b, hb, hbd⟩ => ⟨b, hb, hbd.trans h⟩
  by_cases hcl : ∃ m : ℕ, 0 < m ∧ m ≤ N ∧ c ^ m ∈ B
  · -- a bounded power is in `B`: the period is bounded
    obtain ⟨m, hm, hmN, hmB⟩ := hcl
    have hℓ : ℓ ≤ |L| := by
      have h1 : m * ℓ ≤ L := by
        refine hL _ hmB γ (m * ℓ) (by rw [map_pow]; exact hγ.pow hm) (huncr w hw γ ℓ hγ)
          ⟨φ w.prod o, ?_⟩
        have h2 : ((c ^ m : S) : K) = w.prod * (β : K) ^ m * w.prod⁻¹ := by
          rw [← conj_pow, Subgroup.coe_pow, hc, MulAut.conjNormal_apply]
        rw [h2, map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, map_inv,
          IsometryEquiv.inv_apply_self, IsometryEquiv.dist_eq]
        exact hT₀ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
      have h3 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
      linarith [le_abs_self L, le_mul_of_one_le_left hγ.pos.le h3]
    have hspan : ∀ (e₁ e₂ : S) (t₁ t₂ : ℝ), dist (ρ e₁ p) (γ t₁) ≤ E →
        dist (ρ e₂ p) (γ t₂) ≤ E → dist (φ e₁ o) (φ w.prod o) ≤ Q →
        dist (φ e₂ o) (φ w.prod o) ≤ Q → t₁ ≤ t₂ → t₂ - t₁ ≤ k₁ * (n + Q) := by
      intro e₁ e₂ t₁ t₂ h1 h2 q1 q2 ht
      set k := ⌊(t₂ - t₁) / ℓ⌋₊
      have hfl := Nat.floor_le (show 0 ≤ (t₂ - t₁) / ℓ from div_nonneg (by linarith) hγ.pos.le)
      have hfl' := Nat.lt_floor_add_one ((t₂ - t₁) / ℓ)
      rw [le_div_iff₀ hγ.pos] at hfl
      rw [div_lt_iff₀ hγ.pos] at hfl'
      have h3 : dist (ρ (c ^ k * e₁) p) (γ (t₁ + k * ℓ)) ≤ E := by
        rw [map_mul, map_pow, IsometryEquiv.mul_apply, ← hγ.pow_apply, IsometryEquiv.dist_eq]
        exact h1
      have h4 := hC w hw γ ℓ hγ (c ^ k * e₁) e₂ _ t₂ 1 h3 h2
        (by rw [Nat.cast_one, one_mul, add_zero, abs_le]; constructor <;> linarith)
      set y := φ w.prod⁻¹ (φ e₁ o) with hy
      have h5 : dist (φ e₁ o) (φ (c ^ k * e₁ : S) o) = dist y (φ ((β : K) ^ k) y) := by
        have h6 : ((c ^ k * e₁ : S) : K) = w.prod * (β : K) ^ k * (w.prod⁻¹ * e₁) := by
          rw [Subgroup.coe_mul, Subgroup.coe_pow, hc, MulAut.conjNormal_apply, conj_pow]
          simp [mul_assoc]
        rw [h6, map_mul, map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
          IsometryEquiv.mul_apply, ← (φ w.prod).dist_eq y, hy, map_inv,
          IsometryEquiv.apply_inv_self]
      have h7 := hεm k y
      rw [← h5] at h7
      have h8 : ε * k ≤ (2 + 2 * C) * (n + Q) := by
        have h9 := dist_triangle4 (φ e₁ o) (φ w.prod o) (φ e₂ o) (φ (c ^ k * e₁ : S) o)
        rw [Nat.cast_one] at h4
        linarith [dist_comm (φ w.prod o) (φ e₂ o), dist_comm (φ e₂ o) (φ (c ^ k * e₁ : S) o),
          mul_nonneg hC0 hQ0]
      have h10 : (k : ℝ) ≤ (2 + 2 * C) * (n + Q) / ε := by
        rw [le_div_iff₀ hε]; linarith
      calc t₂ - t₁ ≤ (k + 1) * ℓ := hfl'.le
        _ ≤ (k + 1) * |L| := mul_le_mul_of_nonneg_left hℓ (by positivity)
        _ ≤ ((2 + 2 * C) * (n + Q) / ε + (n + Q)) * |L| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg L)
        _ = k₁ * (n + Q) := by simp only [k₁]; ring
    have huv : |u - v| ≤ |t' - t| := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hv hu)
    have hle : k₁ * (n + Q) ≤ (k₁ + k₂) * (n + Q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rcases le_total t t' with h | h
    · rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t' - t)] at huv
      linarith [hspan e e' t t' he he' hQ hQ' h]
    · rw [abs_of_nonpos (by linarith : t' - t ≤ 0)] at huv
      linarith [hspan e' e t' t he' he hQ' hQ h]
  · -- no bounded power is in `B`: the piece is inside boundedly many periods
    have hgap : ∀ r r', (∃ b ∈ B, dist (γ r) (ρ b p) ≤ R₂) →
        (∃ b ∈ B, dist (γ r') (ρ b p) ≤ R₂) → |r - r'| ≤ N * ℓ := fun r r' hr hr' => by
      by_contra h
      rw [not_le, lt_abs] at h
      rcases h with h | h
      · exact hcl (hN c γ ℓ hγ r' r hr' hr (by linarith))
      · exact hcl (hN c γ ℓ hγ r r' hr hr' (by linarith))
    have h12 : R ≤ R₁ := le_max_left _ _
    have h22 : R₁ ≤ R₂ := le_max_left _ _
    have hbdd : ∃ M : ℝ, ∀ r, (∃ b ∈ B, dist (γ r) (ρ b p) ≤ R₁) → |r| ≤ M :=
      ⟨|u| + N * ℓ, fun r hr => by
        linarith [hgap r u (hmono h22 hr) (hmono (h12.trans h22) hnu),
          abs_sub_abs_le_abs_sub r u]⟩
    have hfinal : ∀ r r', r ≤ r' → (∃ b ∈ B, dist (γ r) (ρ b p) ≤ R₁) →
        (∃ b ∈ B, dist (γ r') (ρ b p) ≤ R₁) → r' - r ≤ k₂ * (n + Q) := by
      intro r r' hrr hr hr'
      obtain ⟨τ₀, τ₁, hτ₀, hτ₁, b₀, hb₀, b₁, hb₁, hd₀, hd₁, hseg'⟩ :=
        hD' γ hγ.dist_eq (huncr w hw γ ℓ hγ) hbdd r r' hrr hr hr'
      have hD₂ : D' ≤ R₂ := le_max_right _ _
      have h1 := hgap τ₀ τ₁ ⟨b₀, hb₀, by rw [dist_comm]; linarith⟩
        ⟨b₁, hb₁, by rw [dist_comm]; linarith⟩
      have h2 := hC' w hw γ ℓ hγ b₀ b₁ τ₀ τ₁ N (hd₀.trans hD₂) (hd₁.trans hD₂) (by linarith)
      have h3 := hA b₀ hb₀ b₁ hb₁ hseg'
      have h4 := dist_triangle4 (γ τ₀) (ρ b₀ p) (ρ b₁ p) (γ τ₁)
      rw [hγ.dist_eq, dist_comm (γ τ₀)] at h4
      have h5 : r' - r ≤ |τ₀ - τ₁| := by
        rw [abs_sub_comm]
        linarith [le_abs_self (τ₁ - τ₀)]
      have h6 : A * (dist (φ b₀ o) (φ b₁ o) + 2) ≤ A * ((C' * (N + 1) + 2) * (n + Q)) :=
        mul_le_mul_of_nonneg_left (by
          have := mul_le_mul_of_nonneg_left (show n ≤ n + Q by linarith)
            (show 0 ≤ C' * (N + 1) by positivity)
          linarith) hA0
      linarith [le_abs_self D', mul_le_mul_of_nonneg_left (show 1 ≤ n + Q by linarith)
        (abs_nonneg D')]
    have hle : k₂ * (n + Q) ≤ (k₁ + k₂) * (n + Q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    rcases le_total u v with h | h
    · rw [abs_of_nonpos (by linarith : u - v ≤ 0)]
      linarith [hfinal u v h (hmono h12 hnu) (hmono h12 hnv)]
    · rw [abs_of_nonneg (by linarith : 0 ≤ u - v)]
      linarith [hfinal v u h (hmono h12 hnv) (hmono h12 hnu)]

end LowDimensionalTopology.Lerf
