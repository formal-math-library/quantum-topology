/-
Chains of crossing axes in a cocompact Fuchsian group.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.CrossingInvariance
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Overlap
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Piece
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.Chain

/-!
# Chains of crossing axes

Let a group act properly and coboundedly on the hyperbolic plane, each nontrivial element with an
axis.  Between elements whose orbit points are near the ends of a long piece of a line, one of three
fixed long elements can be inserted so that the product moves the base point almost straight; hence
every line has long pieces near axes.  A line through two points then gives an axis that crosses
two given axes.

## Main results

* `LowDimensionalTopology.Lerf.exists_axis_near_line`: every long piece of a line is near an axis.
* `LowDimensionalTopology.Lerf.exists_crossing_chain`: two elements are joined by a chain of crossing axes.
-/

open Set Real Metric.FourPoint
open scoped MatrixGroups UpperHalfPlane

noncomputable section

namespace LowDimensionalTopology.Lerf

/-- The two Gromov products at the ends of a segment add up to its length. -/
theorem product_add_product {X : Type*} [PseudoMetricSpace X] (a b c : X) :
    product a b c + product b a c = dist a b := by
  simp only [product]
  linarith [dist_comm a b]

/-- The hyperbolicity inequality for Gromov products in the plane, with constant three. -/
theorem min_product_le_three (p x y z : ℍ) :
    min (product p x y) (product p y z) ≤ product p x z + 3 := by
  linarith [min_product_le UpperHalfPlane.dist_add_dist_le_max p x y z]

/-- An axis moved by an isometry is an axis of the conjugate. -/
theorem IsAxis.conj {X : Type*} [PseudoMetricSpace X] {f : X ≃ᵢ X} {γ : ℝ → X} {ℓ : ℝ}
    (h : IsAxis f γ ℓ) (g : X ≃ᵢ X) : IsAxis (g * f * g⁻¹) (fun t => g (γ t)) ℓ :=
  ⟨fun s t => by rw [IsometryEquiv.dist_eq, h.dist_eq], h.pos, fun u => by
    simp only [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self, h.apply_eq]⟩

/-- Commuting isometries with axes have the same axis. -/
theorem IsAxis.range_eq_of_commute {f g : ℍ ≃ᵢ ℍ} {γ η : ℝ → ℍ} {ℓ m : ℝ} (hγ : IsAxis f γ ℓ)
    (hη : IsAxis g η m) (h : Commute f g) : range γ = range η := by
  have hgγ : IsAxis f (fun t => g (γ t)) ℓ := by
    have h2 := hγ.conj g
    rwa [← h.eq, mul_inv_cancel_right] at h2
  have hr := hgγ.range_eq_range hγ
  have hv : ∀ u, ∃ v, γ v = g (γ u) := fun u =>
    show g (γ u) ∈ range γ from hr ▸ mem_range_self (f := fun t => g (γ t)) u
  choose v hv using hv
  have hiso : ∀ s t, |v s - v t| = |s - t| := fun s t => by
    rw [← hγ.dist_eq, hv, hv, IsometryEquiv.dist_eq, hγ.dist_eq]
  have hshift : ∀ u, v (u + ℓ) = v u + ℓ := fun u => by
    have h1 : γ (v (u + ℓ)) = γ (v u + ℓ) := by
      rw [hv, ← hγ.apply_eq, ← hγ.apply_eq, hv, ← IsometryEquiv.mul_apply,
        ← IsometryEquiv.mul_apply, h.eq]
    have h2 := hγ.dist_eq (v (u + ℓ)) (v u + ℓ)
    rw [h1, dist_self] at h2
    exact sub_eq_zero.1 (abs_eq_zero.1 h2.symm)
  have hlin : ∀ u, v u = u + v 0 := fun u => by
    have e1 := (sq_abs _).symm.trans ((congrArg (· ^ 2) (hiso u 0)).trans (sq_abs _))
    have e2 := (sq_abs _).symm.trans ((congrArg (· ^ 2) (hiso u (0 + ℓ))).trans (sq_abs _))
    rw [hshift] at e2
    have : 2 * ℓ * ((v u - v 0) - u) = 0 := by linear_combination e1 - e2
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hγ.pos.ne')
    linarith
  rcases lt_trichotomy (v 0) 0 with hτ | hτ | hτ
  · have hax : IsAxis g (fun t => γ (-t)) (-(v 0)) :=
      ⟨fun s t => by rw [hγ.dist_eq, ← abs_neg]; ring_nf, neg_pos.2 hτ, fun u => by
        show g (γ (-u)) = γ (-(u + -(v 0)))
        rw [← hv, hlin]
        ring_nf⟩
    rw [← hη.range_eq_range hax |>.symm]
    exact (neg_surjective.range_comp γ).symm
  · exfalso
    have hfix : g (γ 0) = γ 0 := by rw [← hv, hlin, hτ, add_zero]
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * dist (γ 0) (η 0) / m)
    rw [div_lt_iff₀ hη.pos] at hn
    have hpow : (g ^ n) (γ 0) = γ 0 := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, IsometryEquiv.mul_apply, hfix, ih]
    have h1 : dist (η 0) (η (n * m)) = n * m := by
      rw [hη.dist_eq, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg n.cast_nonneg hη.pos.le)]
    have h2 : dist (γ 0) (η (n * m)) = dist (γ 0) (η 0) := by
      rw [← (g ^ n).dist_eq (γ 0) (η 0), hpow, hη.pow_apply, zero_add]
    linarith [dist_triangle_left (η 0) (η (n * m)) (γ 0)]
  · refine (hη.range_eq_range (γ' := γ) ⟨hγ.dist_eq, hτ, fun u => ?_⟩).symm
    rw [← hv, hlin]

/-- A line that passes near far points of a line crossing `γ`, one on each side, crosses `γ`. -/
theorem exists_forall_crosses {γ η : ℝ → ℍ} (hγ : ∀ s t, dist (γ s) (γ t) = |s - t|)
    (hη : ∀ s t, dist (η s) (η t) = |s - t|) (hc : Crosses γ η) (E : ℝ) :
    ∃ T, ∀ t, T ≤ t → ∀ ξ : ℝ → ℍ, (∀ s t, dist (ξ s) (ξ t) = |s - t|) →
      ∀ u u', dist (ξ u) (η t) ≤ E → dist (ξ u') (η (-t)) ≤ E → Crosses γ ξ := by
  obtain ⟨P, hP⟩ := exists_axisCoord_re_eq_zero_iff hγ
  have hzero : ∃ t, (axisCoord (P • η t)).re = 0 := by
    obtain ⟨z, hz, t, rfl⟩ := hc.2
    exact ⟨t, (hP _).2 hz⟩
  have hne : ∃ t, (axisCoord (P • η t)).re ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc.1 (range_eq_range_of_subset hγ hη
      (range_subset_iff.2 fun t => (hP _).1 (hall t))).symm
  obtain ⟨T, hT⟩ := exists_axisCoord_tendsto_both (η := fun t => P • η t)
    (fun s t => by rw [dist_smul, hη]) hzero hne (sinh E)
  refine ⟨T, fun t ht ξ hξ u u' hu hu' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT t ht
  have hsame : ∀ {x z : ℍ}, sinh E < |(axisCoord (P • x)).re| → dist z x ≤ E →
      0 < (axisCoord (P • x)).re * (axisCoord (P • z)).re := by
    intro x z hx hz
    by_contra hle
    obtain ⟨c, hc, hcd⟩ := exists_dist_axis_le_dist (not_lt.1 hle)
    refine hx.not_ge ((abs_axisCoord_re_le hc).trans (sinh_le_sinh.2 ?_))
    rw [dist_comm c]
    exact hcd.trans (by rwa [dist_smul, dist_comm])
  have hs := mul_pos (hsame h1 hu) (hsame h2 hu')
  have hopp : (axisCoord (P • ξ u)).re * (axisCoord (P • ξ u')).re < 0 := by
    by_contra hge
    nlinarith [mul_nonneg (not_lt.1 hge) (neg_nonneg.2 h3.le)]
  refine ⟨fun he => ?_, ?_⟩
  · have := (hP (ξ u)).2 (he ▸ mem_range_self u)
    rw [this, zero_mul] at hopp
    exact lt_irrefl 0 hopp
  have hcont : Continuous fun s => (axisCoord (P • ξ s)).re :=
    continuous_axisCoord_re.comp ((isometry_smul ℍ P).continuous.comp
      (Isometry.of_dist_eq fun s t => by rw [hξ, Real.dist_eq]).continuous)
  obtain ⟨s, -, hs0⟩ := intermediate_value_uIcc hcont.continuousOn (a := u) (b := u')
    (show (0 : ℝ) ∈ uIcc _ _ by
      rcases mul_neg_iff.1 hopp with ⟨a, b⟩ | ⟨a, b⟩
      · exact mem_uIcc.2 (Or.inr ⟨b.le, a.le⟩)
      · exact mem_uIcc.2 (Or.inl ⟨a.le, b.le⟩))
  exact ⟨ξ s, (hP _).1 hs0, mem_range_self s⟩

/-- Two points lie on a line. -/
theorem exists_line_mem (a b : ℍ) :
    ∃ η : ℝ → ℍ, (∀ s t, dist (η s) (η t) = |s - t|) ∧ a ∈ range η ∧ b ∈ range η := by
  obtain ⟨M, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I a
  obtain ⟨θ, hθ⟩ := Teichmuller.exists_rot_re_eq_zero (M⁻¹ • b)
  refine ⟨fun t => (M * (Teichmuller.rot θ)⁻¹) • UpperHalfPlane.imAxis t, fun s t => ?_, ?_, ?_⟩
  · rw [dist_smul, UpperHalfPlane.isometry_imAxis.dist_eq, Real.dist_eq]
  · refine ⟨0, ?_⟩
    show (M * (Teichmuller.rot θ)⁻¹) • UpperHalfPlane.imAxis 0 = M • UpperHalfPlane.I
    rw [mul_smul, show UpperHalfPlane.imAxis 0 = UpperHalfPlane.I from UpperHalfPlane.ext
      (Complex.ext (by simp [UpperHalfPlane.imAxis]) (by simp [UpperHalfPlane.imAxis]))]
    congr 1
    rw [inv_smul_eq_iff, Teichmuller.rot_smul_I]
  · refine ⟨Real.log (Teichmuller.rot θ • M⁻¹ • b).im, ?_⟩
    show (M * (Teichmuller.rot θ)⁻¹) • UpperHalfPlane.imAxis _ = b
    rw [← UpperHalfPlane.eq_imAxis_of_re_eq_zero hθ, mul_smul, inv_smul_smul, smul_inv_smul]

/-- A point that an isometry moves far, almost straight, is near any axis of it. -/
theorem exists_dist_axis_le_of_product_le {f : ℍ ≃ᵢ ℍ} {γ : ℝ → ℍ} {ℓ : ℝ} (hγ : IsAxis f γ ℓ)
    {x : ℍ} {c : ℝ} (hc : product x (f⁻¹ x) (f x) ≤ c) (hlong : 2 * c + 9 < dist x (f x)) :
    ∃ u, dist x (γ u) ≤ c + 18 := by
  set L := dist x (f x) with hL
  have hL' : dist x (f⁻¹ x) = L := by
    rw [← f.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
  -- from one neighbour of `x` the point `x` and all later points make a small product
  have key : ∀ g : ℍ ≃ᵢ ℍ, product x (g⁻¹ x) (g x) ≤ c → dist x (g x) = L →
      ∀ n : ℕ, product (g x) x ((g ^ (n + 1)) x) ≤ c + 3 := by
    intro g hg hgL n
    induction n with
    | zero =>
      simp only [zero_add, pow_one, product, dist_self, add_zero, dist_comm (g x) x, sub_self]
      linarith [show 0 ≤ c from le_trans (by
        simp only [product]
        linarith [dist_triangle_left (g⁻¹ x) (g x) x]) hg]
    | succ n ih =>
      have h1 : product (g x) x (g (g x)) ≤ c := by
        refine le_of_eq_of_le ?_ hg
        simp only [product]
        rw [← g.dist_eq x (g⁻¹ x), ← g.dist_eq x (g x), ← g.dist_eq (g⁻¹ x) (g x),
          IsometryEquiv.apply_inv_self]
      have h2 : product (g (g x)) (g x) ((g ^ (n + 1 + 1)) x) ≤ c + 3 := by
        refine le_of_eq_of_le ?_ ih
        simp only [product, pow_succ' g (n + 1), IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
      have h3 := product_add_product (g x) (g (g x)) ((g ^ (n + 1 + 1)) x)
      rw [IsometryEquiv.dist_eq, hgL] at h3
      have h4 := min_product_le_three (g x) x ((g ^ (n + 1 + 1)) x) (g (g x))
      rw [product_comm (g x) ((g ^ (n + 1 + 1)) x)] at h4
      rcases min_le_iff.1 (h4.trans (add_le_add_left h1 3)) with h | h
      · exact h
      · linarith
  set d := dist x (γ 0)
  obtain ⟨n, hn⟩ := exists_nat_gt ((c + 6 + 6 + d + 2 * d) / ℓ)
  rw [div_lt_iff₀ hγ.pos] at hn
  have hn' : c + 6 + 6 + d + 2 * d < ((n + 1 : ℕ) : ℝ) * ℓ := by
    push_cast
    linarith [hγ.pos, add_mul (n : ℝ) 1 ℓ]
  set N := n + 1
  have hprod : product x ((f ^ N)⁻¹ x) ((f ^ N) x) ≤ c + 6 := by
    have e1 := key f hc rfl n
    have e2 := key f⁻¹ (by rwa [inv_inv, product_comm]) hL' n
    have s1 := product_add_product x (f x) ((f ^ N) x)
    have s2 := product_add_product x (f⁻¹ x) ((f ^ N)⁻¹ x)
    rw [inv_pow] at e2
    rw [hL'] at s2
    have m1 : product x ((f ^ N)⁻¹ x) (f x) ≤ c + 3 := by
      have h := min_product_le_three x (f⁻¹ x) ((f ^ N)⁻¹ x) (f x)
      rcases min_le_iff.1 (h.trans (add_le_add_left hc 3)) with h' | h'
      · linarith
      · exact h'
    have h := min_product_le_three x ((f ^ N)⁻¹ x) ((f ^ N) x) (f x)
    rw [product_comm x ((f ^ N) x) (f x)] at h
    rcases min_le_iff.1 (h.trans (add_le_add_left m1 3)) with h' | h'
    · linarith
    · linarith
  have ha : dist ((f ^ N)⁻¹ x) (γ (0 - N * ℓ)) ≤ d := by
    rw [← hγ.inv_pow_apply N 0, IsometryEquiv.dist_eq]
  have hb : dist ((f ^ N) x) (γ (0 + N * ℓ)) ≤ d := by
    rw [← hγ.pow_apply N 0, IsometryEquiv.dist_eq]
  have hpos : 0 ≤ (N : ℝ) * ℓ := mul_nonneg N.cast_nonneg hγ.pos.le
  have e0 : ∀ t, dist (γ 0) (γ t) = |t| := fun t => by rw [hγ.dist_eq, zero_sub, abs_neg]
  have hfar : c + 6 + 6 + d < dist x ((f ^ N) x) := by
    have := dist_triangle4 (γ 0) x ((f ^ N) x) (γ (0 + N * ℓ))
    rw [e0, zero_add, abs_of_nonneg hpos] at this
    rw [zero_add] at hb
    linarith [dist_comm (γ 0) x]
  have hfar' : c + 6 + 6 + d < dist x ((f ^ N)⁻¹ x) := by
    rwa [← (f ^ N).dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
  have h2 := product_le_of_far_dist_le UpperHalfPlane.dist_add_dist_le_max (by norm_num) hprod
    ha hb hfar' hfar
  have ed : dist (γ (0 - N * ℓ)) (γ (0 + N * ℓ)) = 2 * (N * ℓ) := by
    rw [hγ.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; ring
  obtain ⟨t, -, ht⟩ := exists_dist_le_product UpperHalfPlane.dist_add_dist_le_max x
    (γ (0 - N * ℓ)) (γ (0 + N * ℓ)) (f := fun t => γ (0 - N * ℓ + t)) (by simp)
    (by simp only [ed]; ring_nf) (fun a _ b _ => by rw [hγ.dist_eq]; ring_nf)
  exact ⟨_, ht.trans (by linarith)⟩

variable {S : Type*} [Group S] {ρ : S →* (ℍ ≃ᵢ ℍ)} {o : ℍ} {D : ℝ}

/-- If axes differ, no power of one element commutes with the other. -/
theorem not_commute_pow_of_range_ne {a b : S} {γ η : ℝ → ℍ} {ℓ m : ℝ} (hγ : IsAxis (ρ a) γ ℓ)
    (hη : IsAxis (ρ b) η m) (hne : range γ ≠ range η) {k : ℕ} (hk : 0 < k) :
    ¬Commute (a ^ k) b := fun h =>
  hne ((hγ.pow hk).range_eq_of_commute hη (by rw [← map_pow]; exact h.map ρ))

/-- Points along two axes with different images make bounded products. -/
theorem exists_product_axes_le (hD : ∀ x : ℍ, ∃ g : S, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : S | dist o (ρ g o) ≤ r}.Finite) {a b : S} {γ η : ℝ → ℍ} {ℓ m : ℝ}
    (hγ : IsAxis (ρ a) γ ℓ) (hη : IsAxis (ρ b) η m) (hne : range γ ≠ range η) :
    ∃ c, ∀ t t', product (γ 0) (γ t) (η t') ≤ c := by
  set e := dist (γ 0) (η 0) with he
  obtain ⟨N, hN⟩ := exists_pow_commute_of_long_overlap ρ UpperHalfPlane.dist_add_dist_le_max
    hD hfin (3 * e + 12)
  refine ⟨e + (N * ℓ + 2 * m), fun t t' => ?_⟩
  by_contra hlt
  push Not at hlt
  set P := product (γ 0) (γ t) (η t') with hP
  set r := P - e with hr
  have hr0 : N * ℓ + 2 * m < r := by linarith
  have hNl : 0 ≤ N * ℓ := mul_nonneg N.cast_nonneg hγ.pos.le
  have hrpos : 0 < r := by linarith [hη.pos]
  have hPt : P ≤ |t| ∧ P ≤ dist (γ 0) (η t') := by
    have ht : dist (γ 0) (γ t) = |t| := by rw [hγ.dist_eq, zero_sub, abs_neg]
    simp only [hP, product]
    constructor <;> linarith [dist_triangle (γ 0) (γ t) (η t'),
      dist_triangle_right (γ 0) (γ t) (η t')]
  have hPt' : r ≤ |t'| := by
    have := dist_triangle (γ 0) (η 0) (η t')
    rw [hη.dist_eq 0 t', zero_sub, abs_neg] at this
    linarith [hPt.2]
  -- the points at distance `r` towards the two far points
  have hex : ∀ s : ℝ, r ≤ |s| → ∃ s', |s'| = r ∧ |s - s'| = |s| - r := fun s hs => by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at hs ⊢
      exact ⟨r, abs_of_pos hrpos, abs_of_nonneg (by linarith)⟩
    · rw [abs_of_nonpos h] at hs ⊢
      exact ⟨-r, by rw [abs_neg, abs_of_pos hrpos],
        by rw [abs_of_nonpos (by linarith)]; ring⟩
  obtain ⟨u, hu, hu'⟩ := hex t (by linarith [hPt.1, dist_nonneg (x := γ 0) (y := η 0)])
  obtain ⟨v, hv, hv'⟩ := hex t' hPt'
  have p1 : product (γ 0) (γ u) (γ t) = r := by
    simp only [product, hγ.dist_eq, zero_sub, abs_neg, abs_sub_comm u t, hu, hu']
    ring
  have p2 : r - e ≤ product (γ 0) (η t') (η v) := by
    simp only [product, hη.dist_eq t' v, hv']
    have h1 := dist_triangle (η 0) (γ 0) (η t')
    have h2 := dist_triangle (η 0) (γ 0) (η v)
    rw [hη.dist_eq, zero_sub, abs_neg, dist_comm] at h1 h2
    linarith [hv]
  have hclose : dist (γ u) (η v) ≤ 3 * e + 12 := by
    have m1 := min_product_le_three (γ 0) (γ u) (γ t) (η t')
    rw [p1, ← hP, min_eq_left (by linarith [dist_nonneg (x := γ 0) (y := η 0)])] at m1
    have m2 := min_product_le_three (γ 0) (γ u) (η t') (η v)
    have m3 : r - e - 3 ≤ min (product (γ 0) (γ u) (η t')) (product (γ 0) (η t') (η v)) :=
      le_min (by linarith [dist_nonneg (x := γ 0) (y := η 0)]) (by linarith)
    have h1 : dist (γ 0) (γ u) = r := by rw [hγ.dist_eq, zero_sub, abs_neg, hu]
    have h2 := dist_triangle (γ 0) (η 0) (η v)
    rw [hη.dist_eq 0 v, zero_sub, abs_neg, hv] at h2
    have h3 := m3.trans m2
    simp only [product] at h3
    linarith
  have h0 : dist (γ 0) (η 0) ≤ 3 * e + 12 := by linarith [dist_nonneg (x := γ 0) (y := η 0)]
  obtain ⟨k, hk, hcomm⟩ : ∃ k : ℕ, 0 < k ∧ Commute (a ^ k) b := by
    rcases le_total 0 u with h | h
    · exact hN a b γ η ℓ m hγ hη 0 u 0 v h0 hclose (by rw [abs_of_nonneg h] at hu; linarith)
    · exact hN a b γ η ℓ m hγ hη u 0 v 0 hclose h0 (by rw [abs_of_nonpos h] at hu; linarith)
  exact not_commute_pow_of_range_ne hγ hη hne hk hcomm

/-- Three long elements whose orbit points, and those of their inverses, make bounded products. -/
theorem exists_three_directions (hD : ∀ x : ℍ, ∃ g : S, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : S | dist o (ρ g o) ≤ r}.Finite) {a : S} {γ : ℝ → ℍ} {ℓ : ℝ}
    (hγ : IsAxis (ρ a) γ ℓ) :
    ∃ C, 0 ≤ C ∧ ∀ M, ∃ B, ∀ x y : ℍ, ∃ w : S, M < dist (γ 0) (ρ w (γ 0)) ∧
      dist (γ 0) (ρ w (γ 0)) ≤ B ∧ product (γ 0) x (ρ w (γ 0)) ≤ C ∧
        product (γ 0) (ρ w⁻¹ (γ 0)) y ≤ C := by
  -- a second axis, through an orbit point far from the first
  obtain ⟨P, hP⟩ := exists_axisCoord_re_eq_zero_iff hγ.dist_eq
  set R := sinh (D + dist o (γ 0)) + 1
  set q := P⁻¹ • UpperHalfPlane.mk ⟨R, 1⟩ one_pos with hq
  obtain ⟨s, hs⟩ := hD q
  obtain ⟨hη, hne⟩ : IsAxis (ρ (s * a * s⁻¹)) (fun t => ρ s (γ t)) ℓ ∧
      range γ ≠ range (fun t => ρ s (γ t)) := by
    refine ⟨by simpa using hγ.conj (ρ s), fun he => ?_⟩
    have hmem : ρ s (γ 0) ∈ range γ := he ▸ mem_range_self (f := fun t => ρ s (γ t)) 0
    have h0 : (P • ρ s (γ 0)).re = 0 :=
      (div_eq_zero_iff.1 ((hP _).2 hmem)).resolve_right (UpperHalfPlane.im_pos _).ne'
    have h1 := abs_axisCoord_re_le (z := P • q) h0
    rw [dist_smul, hq, smul_inv_smul] at h1
    have h2 : |(axisCoord (UpperHalfPlane.mk ⟨R, 1⟩ one_pos)).re| = |R| := by simp [axisCoord]
    rw [h2] at h1
    have h3 : sinh (dist (ρ s (γ 0)) q) ≤ sinh (D + dist o (γ 0)) := sinh_le_sinh.2 (by
      rw [← (ρ s).dist_eq o (γ 0)]
      linarith [dist_triangle_left (ρ s (γ 0)) q (ρ s o), dist_comm q (ρ s o)])
    rw [hq] at h3
    linarith [le_abs_self R]
  set η : ℝ → ℍ := fun t => ρ s (γ t)
  set b := s * a * s⁻¹
  obtain ⟨c, hc⟩ := exists_product_axes_le hD hfin hγ hη hne
  set e := dist (γ 0) (η 0) with he
  refine ⟨|c| + e + 3, by positivity, fun M => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((|M| + 2 * e) / ℓ)
  rw [div_lt_iff₀ hγ.pos] at hn
  refine ⟨n * ℓ + 2 * e, fun x y => ?_⟩
  -- the three elements, with their orbit points
  have hneg : dist (γ 0) (γ (-(n * ℓ))) = n * ℓ := by
    rw [hγ.dist_eq, zero_sub, neg_neg, abs_of_nonneg (mul_nonneg n.cast_nonneg hγ.pos.le)]
  have hposd : dist (γ 0) (γ (n * ℓ)) = n * ℓ := by
    rw [hγ.dist_eq, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg n.cast_nonneg hγ.pos.le)]
  have ha1 : ρ (a ^ n) (γ 0) = γ (n * ℓ) := by rw [map_pow, hγ.pow_apply, zero_add]
  have ha2 : ρ (a ^ n)⁻¹ (γ 0) = γ (-(n * ℓ)) := by
    rw [map_inv, map_pow, hγ.inv_pow_apply, zero_sub]
  have hb1 : dist (ρ (b ^ n) (γ 0)) (η (n * ℓ)) ≤ e := by
    rw [map_pow, show (n : ℝ) * ℓ = 0 + n * ℓ by ring, ← hη.pow_apply n 0, IsometryEquiv.dist_eq]
  have hb2 : dist (ρ (b ^ n)⁻¹ (γ 0)) (η (-(n * ℓ))) ≤ e := by
    rw [map_inv, map_pow, show -((n : ℝ) * ℓ) = 0 - n * ℓ by ring, ← hη.inv_pow_apply n 0,
      IsometryEquiv.dist_eq]
  have hbd : dist (γ 0) (ρ (b ^ n) (γ 0)) ≤ n * ℓ + 2 * e ∧
      n * ℓ - 2 * e ≤ dist (γ 0) (ρ (b ^ n) (γ 0)) := by
    have h := hη.dist_eq 0 (n * ℓ)
    rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg n.cast_nonneg hγ.pos.le)] at h
    constructor
    · linarith [dist_triangle4 (γ 0) (η 0) (η (n * ℓ)) (ρ (b ^ n) (γ 0)),
        dist_comm (η (n * ℓ)) (ρ (b ^ n) (γ 0))]
    · linarith [dist_triangle4 (η 0) (γ 0) (ρ (b ^ n) (γ 0)) (η (n * ℓ)),
        dist_comm (η 0) (γ 0)]
  have hself : product (γ 0) (γ (n * ℓ)) (γ (-(n * ℓ))) ≤ |c| + e := by
    simp only [product, hneg, hposd, hγ.dist_eq (n * ℓ)]
    have h : 0 ≤ (n : ℝ) * ℓ := mul_nonneg n.cast_nonneg hγ.pos.le
    rw [abs_of_nonneg (by linarith)]
    linarith [abs_nonneg c, dist_nonneg (x := γ 0) (y := η 0)]
  have hmix : ∀ t z t', dist z (η t') ≤ e → product (γ 0) (γ t) z ≤ |c| + e := fun t z t' h => by
    have := product_le_product_add (γ 0) (γ t) (γ t) z (η t')
    linarith [hc t t', dist_self (γ t), le_abs_self c]
  -- at most one direction is bad for `x`, and at most one for `y`
  have hone : ∀ z p₁ p₂ : ℍ, product (γ 0) p₁ p₂ ≤ |c| + e →
      product (γ 0) z p₁ ≤ |c| + e + 3 ∨ product (γ 0) z p₂ ≤ |c| + e + 3 := by
    intro z p₁ p₂ h
    have h' := min_product_le_three (γ 0) p₁ z p₂
    rw [product_comm (γ 0) p₁ z] at h'
    exact min_le_iff.1 (h'.trans (add_le_add_left h 3))
  have f12 := hone x _ _ hself
  have f13 := hone x _ _ (hmix (n * ℓ) _ _ hb1)
  have f23 := hone x _ _ (hmix (-(n * ℓ)) _ _ hb1)
  have g12 := hone y _ _ (show product (γ 0) (γ (-(n * ℓ))) (γ (n * ℓ)) ≤ _ by
    rwa [product_comm])
  have g13 := hone y _ _ (hmix (-(n * ℓ)) _ _ hb2)
  have g23 := hone y _ _ (hmix (n * ℓ) _ _ hb2)
  have hM := le_abs_self M
  have he0 : 0 ≤ e := dist_nonneg
  rcases (show (product (γ 0) x (γ (n * ℓ)) ≤ |c| + e + 3 ∧
        product (γ 0) y (γ (-(n * ℓ))) ≤ |c| + e + 3) ∨
      (product (γ 0) x (γ (-(n * ℓ))) ≤ |c| + e + 3 ∧
        product (γ 0) y (γ (n * ℓ)) ≤ |c| + e + 3) ∨
      (product (γ 0) x (ρ (b ^ n) (γ 0)) ≤ |c| + e + 3 ∧
        product (γ 0) y (ρ (b ^ n)⁻¹ (γ 0)) ≤ |c| + e + 3) by tauto)
    with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨a ^ n, ?_⟩
    rw [ha1, ha2, hposd, product_comm (γ 0) (γ (-(n * ℓ)))]
    exact ⟨by linarith, by linarith, h₁, h₂⟩
  · refine ⟨(a ^ n)⁻¹, ?_⟩
    rw [inv_inv, ha1, ha2, hneg, product_comm (γ 0) (γ (n * ℓ))]
    exact ⟨by linarith, by linarith, h₁, h₂⟩
  · refine ⟨b ^ n, ?_⟩
    rw [product_comm (γ 0) (ρ (b ^ n)⁻¹ (γ 0))]
    exact ⟨by linarith [hbd.2], hbd.1, h₁, h₂⟩

/-- **Every long piece of a line is near an axis.** -/
theorem exists_axis_near_line (hD : ∀ x : ℍ, ∃ g : S, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : S | dist o (ρ g o) ≤ r}.Finite)
    (hax : ∀ s : S, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ) {a : S} (ha : a ≠ 1) :
    ∃ E T₀, ∀ η : ℝ → ℍ, (∀ s t, dist (η s) (η t) = |s - t|) → ∀ T, T₀ ≤ T →
      ∃ (β : S) (ξ : ℝ → ℍ) (m : ℝ), β ≠ 1 ∧ IsAxis (ρ β) ξ m ∧
        ∃ u u', dist (ξ u) (η T) ≤ E ∧ dist (ξ u') (η (-T)) ≤ E := by
  obtain ⟨γ, ℓ, hγ⟩ := hax a ha
  obtain ⟨C, hC0, hC⟩ := exists_three_directions hD hfin hγ
  obtain ⟨B, hB⟩ := hC (2 * C + 6)
  set o' := γ 0 with ho'
  set D' := D + dist o o'
  have hD' : ∀ x : ℍ, ∃ g : S, dist x (ρ g o') ≤ D' := fun x => by
    obtain ⟨g, hg⟩ := hD x
    refine ⟨g, (dist_triangle _ (ρ g o) _).trans (add_le_add hg ?_)⟩
    rw [IsometryEquiv.dist_eq]
  refine ⟨C + 24 + |B| + D', 2 * |B| + 2 * D' + 3 * C + 30, fun η hη T hT => ?_⟩
  obtain ⟨sp, hsp⟩ := hD' (η T)
  obtain ⟨sm, hsm⟩ := hD' (η (-T))
  obtain ⟨Y, hY⟩ : ∃ Y, Y = sm⁻¹ * sp := ⟨_, rfl⟩
  have hD0 : 0 ≤ D' := dist_nonneg.trans hsp
  have hYfar : 2 * T - 2 * D' ≤ dist o' (ρ Y o') := by
    have e1 : dist o' (ρ Y o') = dist (ρ sm o') (ρ sp o') := by
      rw [hY, map_mul, IsometryEquiv.mul_apply, ← (ρ sm).dist_eq, ← IsometryEquiv.mul_apply,
        ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one, id_eq]
    have e2 := dist_triangle4 (η (-T)) (ρ sm o') (ρ sp o') (η T)
    rw [hη, dist_comm (ρ sp o')] at e2
    linarith [le_abs_self (T - -T), abs_sub_comm T (-T)]
  obtain ⟨w, hwl, hwB, hw₁, hw₂⟩ := hB (ρ Y⁻¹ o') (ρ Y o')
  have hB0 : 0 ≤ B := dist_nonneg.trans hwB
  rw [abs_of_nonneg hB0] at hT
  -- the turns of the broken line through the orbit points
  have hYw : dist o' (ρ Y o') - C ≤ product o' (ρ (Y * w) o') (ρ Y o') := by
    have h := product_add_product o' (ρ Y o') (ρ (Y * w) o')
    rw [product_comm o' (ρ Y o')] at h
    have hturn : product (ρ Y o') o' (ρ (Y * w) o') = product o' (ρ Y⁻¹ o') (ρ w o') := by
      simp only [product, map_mul, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
      rw [← (ρ Y).dist_eq o' ((ρ Y)⁻¹ o'), ← (ρ Y).dist_eq ((ρ Y)⁻¹ o') (ρ w o'),
        IsometryEquiv.apply_inv_self]
    linarith
  have hwY : dist o' (ρ w o') - C ≤ product o' (ρ w⁻¹ o') (ρ (Y * w)⁻¹ o') := by
    have h := product_add_product o' (ρ w⁻¹ o') (ρ (Y * w)⁻¹ o')
    have hd : dist o' (ρ w⁻¹ o') = dist o' (ρ w o') := by
      rw [map_inv, ← (ρ w).dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
    have hturn : product (ρ w⁻¹ o') o' (ρ (Y * w)⁻¹ o') = product o' (ρ w o') (ρ Y⁻¹ o') := by
      simp only [product, _root_.mul_inv_rev, map_mul, map_inv, IsometryEquiv.mul_apply,
        IsometryEquiv.dist_eq]
      rw [← (ρ w).dist_eq ((ρ w)⁻¹ o') o', ← (ρ w).dist_eq o' ((ρ w)⁻¹ ((ρ Y)⁻¹ o')),
        IsometryEquiv.apply_inv_self, IsometryEquiv.apply_inv_self]
    rw [hd, hturn, product_comm o' (ρ w o')] at h
    linarith
  have hlong : 2 * (C + 6) + 9 < dist o' (ρ (Y * w) o') := by
    have := dist_triangle o' (ρ (Y * w) o') (ρ Y o')
    rw [map_mul, IsometryEquiv.mul_apply, (ρ Y).dist_eq, dist_comm (ρ w o')] at this
    rw [map_mul, IsometryEquiv.mul_apply]
    linarith
  have hne : Y * w ≠ 1 := fun h => by
    rw [h, map_one, IsometryEquiv.coe_one, id_eq, dist_self] at hlong
    linarith
  obtain ⟨ξ, m, hξ⟩ := hax _ hne
  have hturn : product o' ((ρ (Y * w))⁻¹ o') (ρ (Y * w) o') ≤ C + 6 := by
    rw [← map_inv]
    have m1 : product o' (ρ w⁻¹ o') (ρ (Y * w) o') ≤ C + 3 := by
      have h := (min_product_le_three o' (ρ w⁻¹ o') (ρ (Y * w) o') (ρ Y o')).trans
        (add_le_add_left hw₂ 3)
      rcases min_le_iff.1 h with h' | h'
      · exact h'
      · linarith [hYfar]
    have h := (min_product_le_three o' (ρ w⁻¹ o') (ρ (Y * w)⁻¹ o') (ρ (Y * w) o')).trans
      (add_le_add_left m1 3)
    rcases min_le_iff.1 h with h' | h'
    · linarith
    · linarith
  obtain ⟨u₀, hu₀⟩ := exists_dist_axis_le_of_product_le hξ hturn hlong
  refine ⟨sm * (Y * w) * sm⁻¹, fun t => ρ sm (ξ t), m, fun h => hne ?_,
    by simpa using hξ.conj (ρ sm), u₀ + m, u₀, ?_, ?_⟩
  · simpa [mul_inv_eq_one] using h
  · show dist (ρ sm (ξ (u₀ + m))) (η T) ≤ _
    have h1 : dist (ρ sm (ξ (u₀ + m))) (ρ sp o') ≤ C + 24 + B := by
      rw [← hξ.apply_eq, ← IsometryEquiv.mul_apply, ← map_mul, hY, ← mul_assoc,
        mul_inv_cancel_left, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
      refine (dist_triangle _ (ρ w o') _).trans (add_le_add ?_ (by rwa [dist_comm]))
      rw [IsometryEquiv.dist_eq, dist_comm]
      linarith
    rw [abs_of_nonneg hB0]
    linarith [dist_triangle_right (ρ sm (ξ (u₀ + m))) (η T) (ρ sp o')]
  · show dist (ρ sm (ξ u₀)) (η (-T)) ≤ _
    have h1 : dist (ρ sm (ξ u₀)) (ρ sm o') ≤ C + 24 := by
      rw [IsometryEquiv.dist_eq, dist_comm]
      linarith
    linarith [dist_triangle_right (ρ sm (ξ u₀)) (η (-T)) (ρ sm o'), abs_nonneg B]

/-- **Chains of crossing axes.**  Two nontrivial elements are joined by a chain in which the axes of
neighbours cross; no power of an element then commutes with its neighbour. -/
theorem exists_crossing_chain (hD : ∀ x : ℍ, ∃ g : S, dist x (ρ g o) ≤ D)
    (hfin : ∀ r : ℝ, {g : S | dist o (ρ g o) ≤ r}.Finite)
    (hax : ∀ s : S, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ) :
    ∀ α α' : S, α ≠ 1 → α' ≠ 1 → ∃ (r : ℕ) (f : ℕ → S), 0 < r ∧ f 0 = α ∧ f r = α' ∧
      ∀ i < r, (∀ m, 0 < m → ¬Commute (f i ^ m) (f (i + 1))) ∧
        ∀ γ γ' ℓ ℓ', IsAxis (ρ (f i)) γ ℓ → IsAxis (ρ (f (i + 1))) γ' ℓ' → Crosses γ γ' := by
  intro α α' hα hα'
  -- crossing of one pair of axes gives both properties
  have hlink : ∀ {x y : S} {γ γ' : ℝ → ℍ} {ℓ ℓ' : ℝ}, IsAxis (ρ x) γ ℓ → IsAxis (ρ y) γ' ℓ' →
      Crosses γ γ' → (∀ m, 0 < m → ¬Commute (x ^ m) y) ∧
        ∀ η η' k k', IsAxis (ρ x) η k → IsAxis (ρ y) η' k' → Crosses η η' :=
    fun hγ hγ' hc => ⟨fun m hm => not_commute_pow_of_range_ne hγ hγ' hc.1 hm,
      fun η η' k k' hη hη' => by
        rw [Crosses, hη.range_eq_range hγ, hη'.range_eq_range hγ']
        exact hc⟩
  obtain ⟨γ, ℓ, hγ⟩ := hax α hα
  obtain ⟨γ', ℓ', hγ'⟩ := hax α' hα'
  by_cases hc : Crosses γ γ'
  · refine ⟨1, fun i => if i = 0 then α else α', one_pos, rfl, rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact hlink hγ hγ' hc
  -- a line that crosses both axes
  obtain ⟨η, hη, hc₁, hc₂⟩ : ∃ η : ℝ → ℍ, (∀ s t, dist (η s) (η t) = |s - t|) ∧
      Crosses γ η ∧ Crosses γ' η := by
    by_cases he : range γ = range γ'
    · obtain ⟨P, hP⟩ := exists_axisCoord_re_eq_zero_iff hγ.dist_eq
      obtain ⟨η, hη, h0, h1⟩ := exists_line_mem (γ 0) (P⁻¹ • UpperHalfPlane.mk ⟨1, 1⟩ one_pos)
      have hcr : Crosses γ η := by
        refine ⟨fun h => ?_, γ 0, mem_range_self 0, h0⟩
        have := (hP _).2 (h ▸ h1)
        simp [axisCoord] at this
      exact ⟨η, hη, hcr, by rw [Crosses, ← he]; exact hcr⟩
    · obtain ⟨η, hη, h0, h1⟩ := exists_line_mem (γ 0) (γ' 0)
      have hdis : ∀ z ∈ range γ, z ∉ range γ' := fun z hz hz' => hc ⟨he, z, hz, hz'⟩
      exact ⟨η, hη, ⟨fun h => hdis _ (h ▸ h1) (mem_range_self 0), γ 0, mem_range_self 0, h0⟩,
        fun h => hdis _ (mem_range_self 0) (h ▸ h0), γ' 0, mem_range_self 0, h1⟩
  obtain ⟨E, T₀, hnear⟩ := exists_axis_near_line hD hfin hax hα
  obtain ⟨T₁, hT₁⟩ := exists_forall_crosses hγ.dist_eq hη hc₁ E
  obtain ⟨T₂, hT₂⟩ := exists_forall_crosses hγ'.dist_eq hη hc₂ E
  obtain ⟨β, ξ, m, -, hξ, u, u', hu, hu'⟩ := hnear η hη (max T₀ (max T₁ T₂)) (le_max_left _ _)
  have hβ₁ := hT₁ _ ((le_max_left _ _).trans (le_max_right _ _)) ξ hξ.dist_eq u u' hu hu'
  have hβ₂ := hT₂ _ ((le_max_right _ _).trans (le_max_right _ _)) ξ hξ.dist_eq u u' hu hu'
  refine ⟨2, fun i => if i = 0 then α else if i = 1 then β else α', two_pos, rfl, rfl,
    fun i hi => ?_⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact hlink hγ hξ hβ₁
  · exact hlink hξ hγ' hβ₂.symm

end LowDimensionalTopology.Lerf
