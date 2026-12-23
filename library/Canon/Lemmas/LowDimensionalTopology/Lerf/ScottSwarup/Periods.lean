/-
Orbit points along the axes of conjugates.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Overlap
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Orbit points along the axes of conjugates

A normal subgroup `S` of a group `K` acts properly and coboundedly on a hyperbolic space `Y`, and
`K` acts on a space `X`.  For a fixed element `β` of `S` and a product `k` of `n` letters from a
finite set, the orbit points in `X` of the elements of `S` along `m` periods of an axis in `Y` of
`k β k⁻¹` are within a multiple of `(m + 1) (n + 1)` of one another.  Those of the elements near two
meeting axes of such conjugates are within a multiple of `(n + 1) ^ 2` of the orbit point of `k`.

## Main results

* `LowDimensionalTopology.Lerf.exists_period_diam`: along periods of one axis.
* `LowDimensionalTopology.Lerf.exists_meet_label`: near two meeting axes.
-/

open Set Metric.FourPoint

namespace LowDimensionalTopology.Lerf

variable {K X Y : Type*} [Group K] [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ D : ℝ}

/-- Integral powers translate along an axis by multiples of its period. -/
theorem IsAxis.zpow_apply {f : X ≃ᵢ X} {γ : ℝ → X} {ℓ : ℝ} (h : IsAxis f γ ℓ) (i : ℤ) (u : ℝ) :
    (f ^ i) (γ u) = γ (u + i * ℓ) := by
  cases i with
  | ofNat n => simpa using h.pow_apply n u
  | negSucc n =>
    rw [zpow_negSucc, h.inv_pow_apply, Int.cast_negSucc]
    push_cast
    ring_nf

variable (φ : K →* (X ≃ᵢ X)) (o : X) {S : Subgroup K} [S.Normal] (ρ : S →* (Y ≃ᵢ Y)) {p : Y}

omit [S.Normal] in
/-- Elements that are close in `Y` are close in `X`. -/
theorem exists_dist_le_of_dist_le (hfin : ∀ r : ℝ, {g : S | dist p (ρ g p) ≤ r}.Finite) (F : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a b : S, dist (ρ a p) (ρ b p) ≤ F → dist (φ a o) (φ b o) ≤ C := by
  obtain ⟨C, hC⟩ := ((hfin F).image fun g : S => dist o (φ g o)).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun a b hab => ?_⟩
  rw [Group.dist_orbit_eq]
  rw [Group.dist_orbit_eq] at hab
  refine (le_of_eq ?_).trans ((hC ⟨a⁻¹ * b, hab, rfl⟩).trans (le_max_left _ _))
  simp

omit [PseudoMetricSpace Y] in
/-- The orbit point of `s` through its conjugate by `x⁻¹`. -/
theorem apply_conjNormal_inv (x : K) (s : S) :
    φ s o = φ x (φ (MulAut.conjNormal x⁻¹ s : S) (φ x⁻¹ o)) := by
  simp only [← IsometryEquiv.mul_apply, ← map_mul]
  congr 2
  simp [mul_assoc]

omit [PseudoMetricSpace Y] in
/-- Conjugation by `x` moves orbit distances by at most twice the displacement of `x`. -/
theorem dist_le_dist_conjNormal_inv (x : K) (s t : S) :
    dist (φ s o) (φ t o) ≤ dist (φ (MulAut.conjNormal x⁻¹ s : S) o)
      (φ (MulAut.conjNormal x⁻¹ t : S) o) + 2 * dist o (φ x⁻¹ o) := by
  set u := (MulAut.conjNormal x⁻¹ s : S) with hu
  set v := (MulAut.conjNormal x⁻¹ t : S) with hv
  rw [apply_conjNormal_inv φ o x s, apply_conjNormal_inv φ o x t, IsometryEquiv.dist_eq, ← hu,
    ← hv]
  linarith [dist_triangle4 (φ u (φ x⁻¹ o)) (φ u o) (φ v o) (φ v (φ x⁻¹ o)),
    (φ u).dist_eq (φ x⁻¹ o) o, (φ v).dist_eq o (φ x⁻¹ o), dist_comm o (φ x⁻¹ o)]

omit [PseudoMetricSpace X] [PseudoMetricSpace Y] in
/-- Conjugation by a product, one letter taken off. -/
theorem conjNormal_inv_cons (x : K) (w : List K) (β : S) :
    MulAut.conjNormal x⁻¹ (MulAut.conjNormal (x :: w).prod β) = MulAut.conjNormal w.prod β := by
  rw [List.prod_cons, map_mul, MulAut.mul_apply, map_inv, MulAut.inv_apply,
    MulEquiv.symm_apply_apply]

variable (hδ : ∀ x y z w : Y, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
  (hseg : ∀ a b : Y, ∃ g : ℝ → Y, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
  (hD : ∀ y : Y, ∃ g : S, dist y (ρ g p) ≤ D)
  (hfin : ∀ r : ℝ, {g : S | dist p (ρ g p) ≤ r}.Finite)
  (hax : ∀ s : S, s ≠ 1 → ∃ γ ℓ, IsAxis (ρ s) γ ℓ) (T : Finset K) (β : S)

include hδ hδ0 hseg hD hfin hax

/-- The orbit points along one period. -/
theorem exists_one_period_diam :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ ℓ,
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ → ∀ a, ∀ s s' : S,
        ∀ u ∈ Icc a (a + ℓ), ∀ u' ∈ Icc a (a + ℓ), dist (ρ s p) (γ u) ≤ D →
          dist (ρ s' p) (γ u') ≤ D → dist (φ s o) (φ s' o) ≤ C * (w.length + 1) := by
  rcases eq_or_ne β 1 with rfl | hβ
  · refine ⟨0, le_rfl, fun w _ γ ℓ hγ => absurd (hγ.apply_eq 0) ?_⟩
    intro h
    have h' := congrArg (dist (γ 0)) h
    simp only [map_one, IsometryEquiv.coe_one, id_eq, dist_self, hγ.dist_eq, zero_sub, zero_add,
      abs_neg, abs_of_pos hγ.pos] at h'
    linarith [hγ.pos]
  choose M hM0 hM using fun x : K => exists_period_step ρ hδ hδ0 hseg hD hfin
    (MulAut.conjNormal x⁻¹ : S ≃* S)
  choose A hA0 hA using fun F : ℝ => exists_dist_le_of_dist_le φ o ρ hfin F
  obtain ⟨γ₀, ℓ₀, h₀⟩ := hax β hβ
  obtain ⟨M₀, hM₀, hstep₀⟩ := exists_period_step ρ hδ hδ0 hseg hD hfin (MulEquiv.refl S)
  obtain ⟨C₀, hC₀0, hC₀⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ s : S,
      dist p (ρ s p) ≤ dist p (γ₀ 0) + 2 * ℓ₀ + M₀ → dist o (φ s o) ≤ C₀ := by
    obtain ⟨C, hC0, hC⟩ := exists_dist_le_of_dist_le φ o ρ hfin (dist p (γ₀ 0) + 2 * ℓ₀ + M₀)
    exact ⟨C, hC0, fun s hs => by simpa using hC 1 s (by simpa using hs)⟩
  set c : K → ℝ := fun x => 2 * A (M x + D) + 2 * dist o (φ x⁻¹ o) with hc
  have hc0 : ∀ x, 0 ≤ c x := fun x => by
    have := hA0 (M x + D)
    positivity
  refine ⟨2 * C₀ + ∑ x ∈ T, c x, add_nonneg (by linarith) (Finset.sum_nonneg fun x _ => hc0 x),
    fun w => ?_⟩
  set C := 2 * C₀ + ∑ x ∈ T, c x
  have hC : 0 ≤ C := add_nonneg (by linarith) (Finset.sum_nonneg fun x _ => hc0 x)
  induction w with
  | nil =>
    intro _ γ ℓ hγ a s s' u hu u' hu' hs hs'
    simp only [List.prod_nil, map_one, MulAut.one_apply] at hγ
    obtain ⟨a', ha'⟩ := hstep₀ β γ γ₀ ℓ ℓ₀ hγ h₀ a
    obtain ⟨v, hv, hvd⟩ := ha' s u hu hs
    obtain ⟨v', hv', hvd'⟩ := ha' s' u' hu' hs'
    set i : ℤ := -⌊a' / ℓ₀⌋ with hi
    have hfl := Int.floor_le (a' / ℓ₀)
    have hfl' := Int.lt_floor_add_one (a' / ℓ₀)
    rw [le_div_iff₀ h₀.pos] at hfl
    rw [div_lt_iff₀ h₀.pos] at hfl'
    have key : ∀ (t : S) (x : ℝ), x ∈ Icc a' (a' + ℓ₀) → dist (ρ t p) (γ₀ x) ≤ M₀ →
        dist o (φ (β ^ i * t : S) o) ≤ C₀ := by
      intro t x hx ht
      refine hC₀ _ ?_
      rw [← (ρ β ^ i).dist_eq, h₀.zpow_apply] at ht
      rw [map_mul, map_zpow, IsometryEquiv.mul_apply]
      have hb : |0 - (x + i * ℓ₀)| ≤ 2 * ℓ₀ := by
        rw [abs_le]
        constructor <;> (rw [hi]; push_cast; linarith [hx.1, hx.2, h₀.pos])
      linarith [dist_triangle4 p (γ₀ 0) (γ₀ (x + i * ℓ₀)) ((ρ β ^ i) (ρ t p)), h₀.dist_eq 0
        (x + i * ℓ₀), dist_comm (γ₀ (x + i * ℓ₀)) ((ρ β ^ i) (ρ t p))]
    have h2 : dist (φ s o) (φ s' o) = dist (φ (β ^ i * s : S) o) (φ (β ^ i * s' : S) o) := by
      simp only [Subgroup.coe_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.dist_eq]
    rw [h2]
    have hsum : 0 ≤ ∑ x ∈ T, c x := Finset.sum_nonneg fun x _ => hc0 x
    simp only [List.length_nil, Nat.cast_zero, zero_add, mul_one, C]
    linarith [dist_triangle_left (φ (β ^ i * s : S) o) (φ (β ^ i * s' : S) o) o,
      key s v hv hvd, key s' v' hv' hvd']
  | cons x w ih =>
    intro hw γ ℓ hγ a s s' u hu u' hu' hs hs'
    rw [List.forall_mem_cons] at hw
    obtain ⟨γ', ℓ', hγ'⟩ := hax (MulAut.conjNormal w.prod β) (by simpa using hβ)
    obtain ⟨a', ha'⟩ := hM x _ γ γ' ℓ ℓ' hγ ((conjNormal_inv_cons x w β).symm ▸ hγ') a
    obtain ⟨v, hv, hvd⟩ := ha' s u hu hs
    obtain ⟨v', hv', hvd'⟩ := ha' s' u' hu' hs'
    obtain ⟨t, ht⟩ := hD (γ' v)
    obtain ⟨t', ht'⟩ := hD (γ' v')
    rw [dist_comm] at ht ht'
    have h1 := dist_le_dist_conjNormal_inv φ o x s s'
    have h2 := ih hw.2 γ' ℓ' hγ' a' t t' v hv v' hv' ht ht'
    have h3 := hA (M x + D) (MulAut.conjNormal x⁻¹ s) t (by
      linarith [dist_triangle_right (ρ (MulAut.conjNormal x⁻¹ s) p) (ρ t p) (γ' v)])
    have h4 := hA (M x + D) (MulAut.conjNormal x⁻¹ s') t' (by
      linarith [dist_triangle_right (ρ (MulAut.conjNormal x⁻¹ s') p) (ρ t' p) (γ' v')])
    have hcx : c x ≤ C := le_trans (Finset.single_le_sum (fun y _ => hc0 y) hw.1)
      (by linarith [hC₀0])
    simp only [hc] at hcx
    have := dist_triangle4 (φ (MulAut.conjNormal x⁻¹ s : S) o) (φ t o) (φ t' o)
      (φ (MulAut.conjNormal x⁻¹ s' : S) o)
    rw [List.length_cons, Nat.cast_succ]
    linarith [dist_comm (φ t' o) (φ (MulAut.conjNormal x⁻¹ s' : S) o)]

/-- The orbit points along `m` periods and a bounded further piece. -/
theorem exists_period_diam (E F : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ ℓ,
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ → ∀ (s s' : S) (u u' : ℝ) (m : ℕ),
        dist (ρ s p) (γ u) ≤ E → dist (ρ s' p) (γ u') ≤ E → |u - u'| ≤ m * ℓ + F →
          dist (φ s o) (φ s' o) ≤ C * ((m + 1) * (w.length + 1)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_one_period_diam φ o ρ hδ hδ0 hseg hD hfin hax T β
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_dist_le_of_dist_le φ o ρ hfin (E + D + |F|)
  refine ⟨C₁ + 2 * C₂, by positivity, fun w hw γ ℓ hγ s s' u u' m hs hs' huu => ?_⟩
  have hℓ := hγ.pos
  set v := max (u - (m + 1) * ℓ) (min u' (u + (m + 1) * ℓ)) with hvdef
  have hm0 : 0 ≤ m * ℓ := by positivity
  obtain ⟨hlo, hhi⟩ := abs_le.1 huu
  have hvu : |v - u| ≤ (m + 1) * ℓ := by
    rw [hvdef, abs_le]
    constructor
    · linarith [le_max_left (u - (m + 1) * ℓ) (min u' (u + (m + 1) * ℓ))]
    · linarith [max_le (show u - (m + 1) * ℓ ≤ u + (m + 1) * ℓ by linarith)
        (min_le_right u' (u + (m + 1) * ℓ))]
  have hvu' : |v - u'| ≤ |F| := by
    rw [hvdef, abs_le]
    constructor
    · have h1 : u' - |F| ≤ min u' (u + (m + 1) * ℓ) :=
        le_min (by linarith [abs_nonneg F]) (by linarith [le_abs_self F])
      linarith [le_max_right (u - (m + 1) * ℓ) (min u' (u + (m + 1) * ℓ))]
    · linarith [max_le (show u - (m + 1) * ℓ ≤ u' + |F| by linarith [le_abs_self F])
        ((min_le_left u' (u + (m + 1) * ℓ)).trans (by linarith [abs_nonneg F]))]
  set h := (v - u) / (m + 1) with hh
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hstep : |h| ≤ ℓ := by
    rw [hh, abs_div, abs_of_pos hm1, div_le_iff₀ hm1]
    linarith
  choose e he using fun i : ℕ => hD (γ (u + i * h))
  have hchain : ∀ i, i ≤ m + 1 → dist (φ (e 0) o) (φ (e i) o) ≤ i * (C₁ * (w.length + 1)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hi' : u + i * h ∈ Icc (min (u + i * h) (u + (i + 1 : ℕ) * h))
          (min (u + i * h) (u + (i + 1 : ℕ) * h) + ℓ) ∧
          u + (i + 1 : ℕ) * h ∈ Icc (min (u + i * h) (u + (i + 1 : ℕ) * h))
          (min (u + i * h) (u + (i + 1 : ℕ) * h) + ℓ) := by
        obtain ⟨h1, h2⟩ := abs_le.1 hstep
        refine ⟨⟨min_le_left _ _, ?_⟩, ⟨min_le_right _ _, ?_⟩⟩ <;>
          (rw [← sub_le_iff_le_add]; push_cast; exact le_min (by linarith) (by linarith))
      have h1 := hC₁ w hw γ ℓ hγ _ (e i) (e (i + 1)) _ hi'.1 _ hi'.2
        ((dist_comm _ _).trans_le (he i)) ((dist_comm _ _).trans_le (he (i + 1)))
      push_cast
      linarith [ih (by omega), dist_triangle (φ (e 0) o) (φ (e i) o) (φ (e (i + 1)) o)]
  have h0 := he 0
  have h1 := he (m + 1)
  rw [Nat.cast_zero, zero_mul, add_zero] at h0
  rw [hh, Nat.cast_succ, mul_div_cancel₀ _ hm1.ne', add_sub_cancel] at h1
  have hs0 := hC₂ s (e 0) (by linarith [dist_triangle (ρ s p) (γ u) (ρ (e 0) p), abs_nonneg F])
  have hs1 := hC₂ s' (e (m + 1))
    (by linarith [dist_triangle4 (ρ s' p) (γ u') (γ v) (ρ (e (m + 1)) p), hγ.dist_eq u' v,
      abs_sub_comm u' v])
  have hch := hchain (m + 1) le_rfl
  push_cast at hch
  have hbig : 1 ≤ ((m : ℝ) + 1) * (w.length + 1) :=
    one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  linarith [dist_triangle4 (φ s o) (φ (e 0) o) (φ (e (m + 1)) o) (φ s' o),
    dist_comm (φ s' o) (φ (e (m + 1)) o), mul_le_mul_of_nonneg_left hbig hC₂0]

variable {β' : S} (hnc : ∀ m : ℕ, 0 < m → ¬Commute (β ^ m) β')

include hnc

/-- Elements near two axes of conjugates of elements without commuting powers. -/
theorem exists_near_both_diam (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ γ' ℓ ℓ',
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ →
      IsAxis (ρ (MulAut.conjNormal w.prod β')) γ' ℓ' → ∀ (s s' : S) (u u' a a' : ℝ),
        dist (ρ s p) (γ u) ≤ E → dist (ρ s p) (γ' a) ≤ E → dist (ρ s' p) (γ u') ≤ E →
          dist (ρ s' p) (γ' a') ≤ E → dist (φ s o) (φ s' o) ≤ C * (w.length + 1) := by
  obtain ⟨N, hN⟩ := exists_pow_commute_of_long_overlap ρ hδ hD hfin (2 * E)
  obtain ⟨C, hC0, hC⟩ := exists_period_diam φ o ρ hδ hδ0 hseg hD hfin hax T β E 0
  obtain ⟨C', hC'0, hC'⟩ := exists_period_diam φ o ρ hδ hδ0 hseg hD hfin hax T β' E (4 * E)
  refine ⟨(C + C') * (N + 3), by positivity,
    fun w hw γ γ' ℓ ℓ' hγ hγ' s s' u u' a a' h1 h2 h3 h4 => ?_⟩
  have hpos := hγ.pos
  have hpos' := hγ'.pos
  have hno : ∀ m : ℕ, 0 < m →
      ¬Commute ((MulAut.conjNormal w.prod β) ^ m) (MulAut.conjNormal w.prod β') := by
    intro m hm hcomm
    rw [← map_pow] at hcomm
    exact hnc m hm ((commute_map_iff (MulAut.conjNormal w.prod).injective).1 hcomm)
  have d1 : dist (γ u) (γ' a) ≤ 2 * E := by linarith [dist_triangle_left (γ u) (γ' a) (ρ s p)]
  have d2 : dist (γ u') (γ' a') ≤ 2 * E := by linarith [dist_triangle_left (γ u') (γ' a') (ρ s' p)]
  have hover : |u - u'| ≤ N * ℓ + 2 * ℓ' := by
    rw [abs_le]
    constructor
    · by_contra h
      obtain ⟨m, hm, hc⟩ := hN _ _ γ γ' ℓ ℓ' hγ hγ' u u' a a' d1 d2 (by linarith)
      exact hno m hm hc
    · by_contra h
      obtain ⟨m, hm, hc⟩ := hN _ _ γ γ' ℓ ℓ' hγ hγ' u' u a' a d2 d1 (by linarith)
      exact hno m hm hc
  have hw0 : (0 : ℝ) ≤ (N + 3) * (w.length + 1) := by positivity
  rcases le_total ℓ' ℓ with h | h
  · have := hC w hw γ ℓ hγ s s' u u' (N + 2) h1 h3 (by push_cast; linarith)
    push_cast at this
    linarith [mul_nonneg hC'0 hw0]
  · have hNl : N * ℓ ≤ N * ℓ' := mul_le_mul_of_nonneg_left h N.cast_nonneg
    have haa : |a - a'| ≤ (N + 2 : ℕ) * ℓ' + 4 * E := by
      rw [← hγ'.dist_eq]
      push_cast
      linarith [dist_triangle4 (γ' a) (γ u) (γ u') (γ' a'), hγ.dist_eq u u',
        dist_comm (γ' a) (γ u)]
    have := hC' w hw γ' ℓ' hγ' s s' a a' (N + 2) h2 h4 haa
    push_cast at this
    linarith [mul_nonneg hC0 hw0]

/-- Elements near two meeting axes of conjugates by `k` are near `k`, up to a quadratic bound. -/
theorem exists_meet_label
    (hmeet : ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ γ' ℓ ℓ',
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ →
        IsAxis (ρ (MulAut.conjNormal w.prod β')) γ' ℓ' → ∃ u a, γ u = γ' a) (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ γ' ℓ ℓ',
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ →
      IsAxis (ρ (MulAut.conjNormal w.prod β')) γ' ℓ' → ∀ (s : S) (u a : ℝ),
        dist (ρ s p) (γ u) ≤ E → dist (ρ s p) (γ' a) ≤ E →
          dist (φ s o) (φ w.prod o) ≤ C * (w.length + 1) ^ 2 := by
  have hβ : β ≠ 1 := by
    rintro rfl
    exact hnc 1 one_pos (by simp)
  have hβ' : β' ≠ 1 := by
    rintro rfl
    exact hnc 1 one_pos (Commute.one_right _)
  have hD0 : 0 ≤ D := by
    obtain ⟨g, hg⟩ := hD p
    exact dist_nonneg.trans hg
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List K, (∀ x ∈ w, x ∈ T) → ∀ γ γ' ℓ ℓ',
      IsAxis (ρ (MulAut.conjNormal w.prod β)) γ ℓ →
      IsAxis (ρ (MulAut.conjNormal w.prod β')) γ' ℓ' → ∀ (s : S) (u a : ℝ),
        dist (ρ s p) (γ u) ≤ D → dist (ρ s p) (γ' a) ≤ D →
          dist (φ s o) (φ w.prod o) ≤ C * (w.length + 1) ^ 2 by
    obtain ⟨C, hC0, hC⟩ := h
    obtain ⟨C', hC'0, hC'⟩ :=
      exists_near_both_diam φ o ρ hδ hδ0 hseg hD hfin hax T β hnc (max E D)
    refine ⟨C + C', by positivity, fun w hw γ γ' ℓ ℓ' hγ hγ' s u a h1 h2 => ?_⟩
    obtain ⟨u₀, a₀, heq⟩ := hmeet w hw γ γ' ℓ ℓ' hγ hγ'
    obtain ⟨t, ht⟩ := hD (γ u₀)
    rw [dist_comm] at ht
    have e1 := hC w hw γ γ' ℓ ℓ' hγ hγ' t u₀ a₀ ht (heq ▸ ht)
    have e2 := hC' w hw γ γ' ℓ ℓ' hγ hγ' s t u u₀ a a₀ (h1.trans (le_max_left _ _))
      (h2.trans (le_max_left _ _)) (ht.trans (le_max_right _ _))
      ((heq ▸ ht : dist (ρ t p) (γ' a₀) ≤ D).trans (le_max_right _ _))
    have e3 : C' * ((w.length : ℝ) + 1) ≤ C' * ((w.length : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (by simp) two_ne_zero) hC'0
    linarith [dist_triangle (φ s o) (φ t o) (φ w.prod o)]
  choose M hM0 hM using fun x : K => exists_period_step ρ hδ hδ0 hseg hD hfin
    (MulAut.conjNormal x⁻¹ : S ≃* S)
  obtain ⟨M₀, hM₀, hstep₀⟩ := exists_period_step ρ hδ hδ0 hseg hD hfin (MulEquiv.refl S)
  choose B hB0 hB using fun R : ℝ =>
    exists_near_both_diam φ o ρ hδ hδ0 hseg hD hfin hax T β hnc R
  obtain ⟨γ₀, ℓ₀, h₀⟩ := hax β hβ
  obtain ⟨γ₁, ℓ₁, h₁⟩ := hax β' hβ'
  obtain ⟨u₀, a₀, heq₀⟩ := hmeet [] (by simp) γ₀ γ₁ ℓ₀ ℓ₁ (by simpa using h₀) (by simpa using h₁)
  obtain ⟨e₀, he₀⟩ := hD (γ₀ u₀)
  rw [dist_comm] at he₀
  set c : K → ℝ := fun x => B (M x + D) + 2 * dist o (φ x⁻¹ o) with hc
  have hc0 : ∀ x, 0 ≤ c x := fun x => by
    have := hB0 (M x + D)
    positivity
  have hsum : 0 ≤ ∑ x ∈ T, c x := Finset.sum_nonneg fun x _ => hc0 x
  set C := B (M₀ + D) + dist o (φ e₀ o) + ∑ x ∈ T, c x with hCdef
  have hC : 0 ≤ C := by
    have := hB0 (M₀ + D)
    positivity
  refine ⟨C, hC, fun w => ?_⟩
  induction w with
  | nil =>
    intro _ γ γ' ℓ ℓ' hγ hγ' s u a h1 h2
    simp only [List.prod_nil, map_one, MulAut.one_apply] at hγ hγ'
    obtain ⟨b, hb⟩ := hstep₀ β γ γ₀ ℓ ℓ₀ hγ h₀ u
    obtain ⟨v, -, hv⟩ := hb s u ⟨le_rfl, by linarith [hγ.pos]⟩ h1
    obtain ⟨b', hb'⟩ := hstep₀ β' γ' γ₁ ℓ' ℓ₁ hγ' h₁ a
    obtain ⟨v', -, hv'⟩ := hb' s a ⟨le_rfl, by linarith [hγ'.pos]⟩ h2
    have hle : D ≤ M₀ + D := by linarith
    have hle' : M₀ ≤ M₀ + D := by linarith
    have := hB (M₀ + D) [] (by simp) γ₀ γ₁ ℓ₀ ℓ₁ (by simpa using h₀) (by simpa using h₁) s e₀
      v u₀ v' a₀ (le_trans hv hle') (le_trans hv' hle') (he₀.trans hle)
      ((heq₀ ▸ he₀ : dist (ρ e₀ p) (γ₁ a₀) ≤ D).trans hle)
    simp only [List.length_nil, Nat.cast_zero, zero_add, mul_one] at this
    simp only [List.prod_nil, map_one, IsometryEquiv.coe_one, id_eq, List.length_nil,
      Nat.cast_zero, zero_add, one_pow, mul_one]
    linarith [dist_triangle (φ s o) (φ e₀ o) o, dist_comm (φ e₀ o) o]
  | cons x w ih =>
    intro hw γ γ' ℓ ℓ' hγ hγ' s u a h1 h2
    rw [List.forall_mem_cons] at hw
    obtain ⟨η, k, hη⟩ := hax (MulAut.conjNormal w.prod β) (by simpa using hβ)
    obtain ⟨η', k', hη'⟩ := hax (MulAut.conjNormal w.prod β') (by simpa using hβ')
    obtain ⟨b, hb⟩ := hM x _ γ η ℓ k hγ ((conjNormal_inv_cons x w β).symm ▸ hη) u
    obtain ⟨v, -, hv⟩ := hb s u ⟨le_rfl, by linarith [hγ.pos]⟩ h1
    obtain ⟨b', hb'⟩ := hM x _ γ' η' ℓ' k' hγ' ((conjNormal_inv_cons x w β').symm ▸ hη') a
    obtain ⟨v', -, hv'⟩ := hb' s a ⟨le_rfl, by linarith [hγ'.pos]⟩ h2
    obtain ⟨v₀, v₁, hvv⟩ := hmeet w hw.2 η η' k k' hη hη'
    obtain ⟨t, ht⟩ := hD (η v₀)
    rw [dist_comm] at ht
    have hle : D ≤ M x + D := by linarith [hM0 x]
    have hle' : M x ≤ M x + D := by linarith
    have e1 := hB (M x + D) w hw.2 η η' k k' hη hη' (MulAut.conjNormal x⁻¹ s) t v v₀ v' v₁
      (hv.trans hle') (hv'.trans hle') (ht.trans hle)
      ((hvv ▸ ht : dist (ρ t p) (η' v₁) ≤ D).trans hle)
    have e2 := ih hw.2 η η' k k' hη hη' t v₀ v₁ ht (hvv ▸ ht)
    have e3 : dist (φ s o) (φ (x :: w).prod o) ≤
        dist (φ (MulAut.conjNormal x⁻¹ s : S) o) (φ w.prod o) + dist o (φ x⁻¹ o) := by
      rw [apply_conjNormal_inv φ o x s, List.prod_cons, map_mul, IsometryEquiv.mul_apply,
        IsometryEquiv.dist_eq]
      linarith [dist_triangle (φ (MulAut.conjNormal x⁻¹ s : S) (φ x⁻¹ o))
        (φ (MulAut.conjNormal x⁻¹ s : S) o) (φ w.prod o),
        (φ (MulAut.conjNormal x⁻¹ s : S)).dist_eq (φ x⁻¹ o) o, dist_comm (φ x⁻¹ o) o]
    have hcx : c x ≤ C := by
      have := hB0 (M₀ + D)
      linarith [Finset.single_le_sum (fun y _ => hc0 y) hw.1, dist_nonneg (x := o) (y := φ e₀ o)]
    simp only [hc] at hcx
    set n : ℝ := (w.length : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    rw [List.length_cons, Nat.cast_succ, ← hn]
    have f1 : B (M x + D) * (n + 1) + dist o (φ x⁻¹ o) ≤ C * (n + 1) := by
      have h5 := mul_le_mul_of_nonneg_right hcx (show (0 : ℝ) ≤ n + 1 by linarith)
      linarith [mul_nonneg (dist_nonneg (x := o) (y := φ x⁻¹ o)) hn0,
        dist_nonneg (x := o) (y := φ x⁻¹ o)]
    linarith [dist_triangle (φ (MulAut.conjNormal x⁻¹ s : S) o) (φ t o) (φ w.prod o),
      mul_nonneg hC hn0]

end LowDimensionalTopology.Lerf
