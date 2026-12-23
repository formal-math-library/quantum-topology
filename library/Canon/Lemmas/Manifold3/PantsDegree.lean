/-
Winding numbers along the three boundary circles of the disc with two holes.
-/
import Canon.Lemmas.Topology.CircleWinding
import Canon.Manifold3.Handlebody
import Mathlib.Topology.TietzeExtension

/-!
# Winding numbers on the disc with two holes

For a continuous map `F` from the disc with two holes to the circle, the degree of `F` along the
outer boundary circle is the sum of its degrees along the two inner boundary circles.  So three
loops whose degrees are `0`, `0` and `±1` in some order are not the boundary of a pair of pants.

## Main definitions and results

* `Manifold3.pantsOuter`, `Manifold3.pantsInner₀`, `Manifold3.pantsInner₁`: the three boundary
  circles of the disc with two holes, parametrised by the unit circle.
* `Manifold3.degree_comp_pantsOuter`: the degree along the outer circle is the sum of the
  degrees along the inner circles.
-/

open Set Metric Topology unitInterval

noncomputable section

namespace Circle

/-- The winding number about the origin is constant in a continuous family of loops in the plane
without the origin. -/
theorem degree_direction_eq_of_homotopy {G : I × Circle → ℂ} (hG : Continuous G)
    (h0 : ∀ p, G p ≠ 0) :
    degree ⟨fun u => direction (G (0, u)) (h0 _),
        continuous_direction (G := fun u : Circle => G (0, u)) (hG.comp (by fun_prop)) _⟩ =
      degree ⟨fun u => direction (G (1, u)) (h0 _),
        continuous_direction (G := fun u : Circle => G (1, u)) (hG.comp (by fun_prop)) _⟩ :=
  degree_eq_of_homotopic ⟨⟨⟨fun p => direction (G p) (h0 p), continuous_direction hG h0⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- The direction of a positive multiple of a point of the circle is that point. -/
theorem direction_mul_coe {r : ℝ} (hr : 0 < r) (u : Circle) (h : (r : ℂ) * (u : ℂ) ≠ 0) :
    direction ((r : ℂ) * (u : ℂ)) h = u := by
  refine Subtype.ext ?_
  rw [coe_direction, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe,
    mul_one, mul_div_assoc, mul_comm, div_mul_cancel₀]
  exact Complex.ofReal_ne_zero.2 hr.ne'

/-- Equal non-zero complex numbers have the same direction. -/
theorem direction_congr {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : z = w) :
    direction z hz = direction w hw := by
  subst h
  rfl

/-- A number that is a positive multiple of a point of the circle has that point as its
direction. -/
theorem direction_eq_of_eq_mul {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) {u : Circle}
    (h : z = (r : ℂ) * (u : ℂ)) : direction z hz = u :=
  (direction_congr hz (h ▸ hz) h).trans (direction_mul_coe hr u _)

end Circle

namespace Manifold3

open Circle

/-- The disc with two holes consists of the points of norm at most `3` at distance at least
`1 / 4` from `0` and from `1`. -/
theorem mem_discWithHoles_two_iff {z : ℂ} :
    z ∈ discWithHoles 2 ↔ ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := by
  constructor
  · rintro ⟨h, hk⟩
    have h0 := hk 0 (by norm_num)
    have h1 := hk 1 (by norm_num)
    rw [Nat.cast_zero, sub_zero] at h0
    rw [Nat.cast_one] at h1
    exact ⟨by norm_num at h; linarith, h0, h1⟩
  · rintro ⟨h, h0, h1⟩
    refine ⟨by norm_num; linarith, fun k hk => ?_⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [Nat.cast_zero, sub_zero]
      exact h0
    · rw [Nat.cast_one]
      exact h1

/-- The outer boundary circle `u ↦ 3 u` of the disc with two holes. -/
def pantsOuter : C(Circle, discWithHoles 2) where
  toFun u := ⟨((3 : ℝ) : ℂ) * (u : ℂ), mem_discWithHoles_two_iff.2 (by
    have h3 : ‖((3 : ℝ) : ℂ) * (u : ℂ)‖ = 3 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have h1 := norm_sub_norm_le (((3 : ℝ) : ℂ) * (u : ℂ)) 1
    rw [h3, norm_one] at h1
    exact ⟨h3.le, by rw [h3]; norm_num, by linarith⟩)⟩
  continuous_toFun := by fun_prop

/-- The boundary circle `u ↦ u / 4` of the hole about `0` of the disc with two holes. -/
def pantsInner₀ : C(Circle, discWithHoles 2) where
  toFun u := ⟨((1 / 4 : ℝ) : ℂ) * (u : ℂ), mem_discWithHoles_two_iff.2 (by
    have h3 : ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have h1 := norm_sub_norm_le (1 : ℂ) (((1 / 4 : ℝ) : ℂ) * (u : ℂ))
    rw [h3, norm_one, norm_sub_rev] at h1
    exact ⟨by rw [h3]; norm_num, h3.ge, by linarith⟩)⟩
  continuous_toFun := by fun_prop

/-- The boundary circle `u ↦ 1 + u / 4` of the hole about `1` of the disc with two holes. -/
def pantsInner₁ : C(Circle, discWithHoles 2) where
  toFun u := ⟨1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ), mem_discWithHoles_two_iff.2 (by
    have h3 : ‖((1 / 4 : ℝ) : ℂ) * (u : ℂ)‖ = 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have h1 := norm_add_le (1 : ℂ) (((1 / 4 : ℝ) : ℂ) * (u : ℂ))
    have h2 := norm_sub_norm_le (1 : ℂ) (-(((1 / 4 : ℝ) : ℂ) * (u : ℂ)))
    rw [h3, norm_one] at h1
    rw [norm_neg, h3, norm_one, sub_neg_eq_add] at h2
    exact ⟨by linarith, by linarith, by rw [add_sub_cancel_left, h3]⟩)⟩
  continuous_toFun := by fun_prop

/-- A point of the disc with two holes is not `0`. -/
theorem ne_zero_of_mem_discWithHoles_two (z : discWithHoles 2) : (z : ℂ) ≠ 0 := fun h => by
  have h0 := (mem_discWithHoles_two_iff.1 z.2).2.1
  rw [h, norm_zero] at h0
  norm_num at h0

/-- A point of the disc with two holes is not `1`. -/
theorem sub_one_ne_zero_of_mem_discWithHoles_two (z : discWithHoles 2) : (z : ℂ) - 1 ≠ 0 :=
  fun h => by
    have h1 := (mem_discWithHoles_two_iff.1 z.2).2.2
    rw [h, norm_zero] at h1
    norm_num at h1

/-- The direction seen from `0`, on the disc with two holes. -/
def pantsDirection₀ : C(discWithHoles 2, Circle) :=
  ⟨fun z => direction (z : ℂ) (ne_zero_of_mem_discWithHoles_two z),
    continuous_direction continuous_subtype_val _⟩

/-- The direction seen from `1`, on the disc with two holes. -/
def pantsDirection₁ : C(discWithHoles 2, Circle) :=
  ⟨fun z => direction ((z : ℂ) - 1) (sub_one_ne_zero_of_mem_discWithHoles_two z),
    continuous_direction (G := fun z : discWithHoles 2 => (z : ℂ) - 1) (by fun_prop) _⟩

/-- Seen from `0`, the circle about the hole at `0` winds once. -/
theorem pantsDirection₀_comp_pantsInner₀ :
    pantsDirection₀.comp pantsInner₀ = ContinuousMap.id Circle :=
  ContinuousMap.ext fun u =>
    direction_eq_of_eq_mul (ne_zero_of_mem_discWithHoles_two (pantsInner₀ u))
      (by norm_num : (0 : ℝ) < 1 / 4) rfl

/-- Seen from `0`, the outer circle winds once. -/
theorem pantsDirection₀_comp_pantsOuter :
    pantsDirection₀.comp pantsOuter = ContinuousMap.id Circle :=
  ContinuousMap.ext fun u =>
    direction_eq_of_eq_mul (ne_zero_of_mem_discWithHoles_two (pantsOuter u))
      (by norm_num : (0 : ℝ) < 3) rfl

/-- Seen from `1`, the circle about the hole at `1` winds once. -/
theorem pantsDirection₁_comp_pantsInner₁ :
    pantsDirection₁.comp pantsInner₁ = ContinuousMap.id Circle :=
  ContinuousMap.ext fun u =>
    direction_eq_of_eq_mul (sub_one_ne_zero_of_mem_discWithHoles_two (pantsInner₁ u))
      (by norm_num : (0 : ℝ) < 1 / 4) (add_sub_cancel_left (1 : ℂ) _)

/-- Seen from `0`, the circle about the hole at `1` does not wind. -/
theorem degree_pantsDirection₀_comp_pantsInner₁ :
    degree (pantsDirection₀.comp pantsInner₁) = 0 := by
  have h0 : ∀ u : Circle, (1 : ℂ) + ((1 / 4 : ℝ) : ℂ) * (u : ℂ) ≠ 0 := fun u =>
    ne_zero_of_mem_discWithHoles_two (pantsInner₁ u)
  refine (congrArg degree (ContinuousMap.ext fun u => ?_)).trans
    (degree_direction_eq_zero_of_re_pos (g := fun u : Circle => 1 + ((1 / 4 : ℝ) : ℂ) * (u : ℂ))
      (by fun_prop) h0 fun u => ?_)
  · rfl
  · have h1 := Complex.abs_re_le_norm (u : ℂ)
    rw [Circle.norm_coe] at h1
    have h2 := (abs_le.1 h1).1
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith

/-- Seen from `1`, the circle about the hole at `0` does not wind. -/
theorem degree_pantsDirection₁_comp_pantsInner₀ :
    degree (pantsDirection₁.comp pantsInner₀) = 0 := by
  let G : I × Circle → ℂ := fun p => ((1 - (p.1 : ℝ)) * (1 / 4) : ℝ) * (p.2 : ℂ) - 1
  have hG : Continuous G := by fun_prop
  have h0 : ∀ p, G p ≠ 0 := fun p h => by
    have h1 := Complex.abs_re_le_norm (p.2 : ℂ)
    rw [Circle.norm_coe] at h1
    have h2 := (abs_le.1 h1).2
    have h3 := congrArg Complex.re h
    simp only [G, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.one_re, Complex.zero_re] at h3
    have h4 : (0 : ℝ) ≤ 1 - (p.1 : ℝ) := sub_nonneg.2 p.1.2.2
    have h5 : (1 : ℝ) - (p.1 : ℝ) ≤ 1 := by linarith [p.1.2.1]
    nlinarith
  have e0 : pantsDirection₁.comp pantsInner₀ = ⟨fun u => direction (G (0, u)) (h0 _),
      continuous_direction (G := fun u : Circle => G (0, u)) (hG.comp (by fun_prop)) _⟩ :=
    ContinuousMap.ext fun u =>
      direction_congr (sub_one_ne_zero_of_mem_discWithHoles_two (pantsInner₀ u)) (h0 (0, u))
        (by simp [G, pantsInner₀])
  have e1 : (⟨fun u => direction (G (1, u)) (h0 _),
      continuous_direction (G := fun u : Circle => G (1, u)) (hG.comp (by fun_prop)) _⟩ :
      C(Circle, Circle)) = ContinuousMap.const Circle (direction (-1) (by norm_num)) :=
    ContinuousMap.ext fun u =>
      direction_congr (h0 (1, u)) (by norm_num) (by simp [G])
  rw [e0, degree_direction_eq_of_homotopy hG h0, e1, degree_const]

/-- Seen from `1`, the outer circle winds once. -/
theorem degree_pantsDirection₁_comp_pantsOuter :
    degree (pantsDirection₁.comp pantsOuter) = 1 := by
  let G : I × Circle → ℂ := fun p => ((3 : ℝ) : ℂ) * (p.2 : ℂ) - ((1 - (p.1 : ℝ) : ℝ) : ℂ)
  have hG : Continuous G := by fun_prop
  have h0 : ∀ p, G p ≠ 0 := fun p h => by
    have h1 : ‖((3 : ℝ) : ℂ) * (p.2 : ℂ)‖ = 3 := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
      norm_num
    have h2 : ‖((1 - (p.1 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
      linarith [p.1.2.1]
    rw [sub_eq_zero.1 h] at h1
    linarith
  have e0 : pantsDirection₁.comp pantsOuter = ⟨fun u => direction (G (0, u)) (h0 _),
      continuous_direction (G := fun u : Circle => G (0, u)) (hG.comp (by fun_prop)) _⟩ :=
    ContinuousMap.ext fun u =>
      direction_congr (sub_one_ne_zero_of_mem_discWithHoles_two (pantsOuter u)) (h0 (0, u))
        (by simp [G, pantsOuter])
  have e1 : (⟨fun u => direction (G (1, u)) (h0 _),
      continuous_direction (G := fun u : Circle => G (1, u)) (hG.comp (by fun_prop)) _⟩ :
      C(Circle, Circle)) = ContinuousMap.id Circle :=
    ContinuousMap.ext fun u =>
      direction_eq_of_eq_mul (h0 (1, u)) (by norm_num : (0 : ℝ) < 3) (by simp [G])
  rw [e0, degree_direction_eq_of_homotopy hG h0, e1, degree_id]

/-- A map from the disc with two holes to the circle that does not wind along the two inner
boundary circles does not wind along the outer boundary circle: it extends over the two holes,
and the outer circle is contracted in the full disc. -/
theorem degree_comp_pantsOuter_eq_zero (G : C(discWithHoles 2, Circle))
    (h₀ : degree (G.comp pantsInner₀) = 0) (h₁ : degree (G.comp pantsInner₁) = 0) :
    degree (G.comp pantsOuter) = 0 := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_exp_comp_of_degree_eq_zero h₀
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_eq_exp_comp_of_degree_eq_zero h₁
  -- the two lifts, on the two boundary circles of the holes, extended to the plane
  have hS₀ : ∀ z : sphere (0 : ℂ) (1 / 4), (z : ℂ) ≠ 0 := fun z h => by
    have hz := mem_sphere_zero_iff_norm.1 z.2
    rw [h, norm_zero] at hz
    norm_num at hz
  have hS₁ : ∀ z : sphere (1 : ℂ) (1 / 4), (z : ℂ) - 1 ≠ 0 := fun z h => by
    have hz := mem_sphere_iff_norm.1 z.2
    rw [h, norm_zero] at hz
    norm_num at hz
  obtain ⟨L₀, hL₀⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := (0 : ℂ)) (ε := 1 / 4))
    ⟨fun z => ℓ₀ (direction (z : ℂ) (hS₀ z)),
      ℓ₀.continuous.comp (continuous_direction continuous_subtype_val hS₀)⟩
  obtain ⟨L₁, hL₁⟩ := ContinuousMap.exists_restrict_eq (isClosed_sphere (x := (1 : ℂ)) (ε := 1 / 4))
    ⟨fun z => ℓ₁ (direction ((z : ℂ) - 1) (hS₁ z)),
      ℓ₁.continuous.comp (continuous_direction
        (G := fun z : sphere (1 : ℂ) (1 / 4) => (z : ℂ) - 1) (by fun_prop) hS₁)⟩
  -- the extension of `G` over the two holes
  classical
  let Ĝ : ℂ → Circle := fun z =>
    if ‖z‖ ≤ 1 / 4 then Circle.exp (L₀ z)
    else if ‖z - 1‖ ≤ 1 / 4 then Circle.exp (L₁ z)
    else if h : z ∈ discWithHoles 2 then G ⟨z, h⟩ else 1
  have hĜ : ∀ z : discWithHoles 2, Ĝ z = G z := fun z => by
    obtain ⟨-, hz0, hz1⟩ := mem_discWithHoles_two_iff.1 z.2
    by_cases c0 : ‖(z : ℂ)‖ ≤ 1 / 4
    · have hn : ‖(z : ℂ)‖ = 1 / 4 := le_antisymm c0 hz0
      have hm : (z : ℂ) ∈ sphere (0 : ℂ) (1 / 4) := mem_sphere_zero_iff_norm.2 hn
      have e1 : L₀ z = ℓ₀ (direction (z : ℂ) (hS₀ ⟨z, hm⟩)) :=
        congrArg (fun k : C(sphere (0 : ℂ) (1 / 4), ℝ) => k ⟨z, hm⟩) hL₀
      have e2 : pantsInner₀ (direction (z : ℂ) (hS₀ ⟨z, hm⟩)) = z := by
        refine Subtype.ext ?_
        change ((1 / 4 : ℝ) : ℂ) * ((z : ℂ) / ‖(z : ℂ)‖) = z
        rw [hn, mul_div_cancel₀]
        norm_num
      change (if ‖(z : ℂ)‖ ≤ 1 / 4 then Circle.exp (L₀ z) else _) = G z
      rw [if_pos c0, e1, ← hℓ₀]
      exact congrArg G e2
    · by_cases c1 : ‖(z : ℂ) - 1‖ ≤ 1 / 4
      · have hn : ‖(z : ℂ) - 1‖ = 1 / 4 := le_antisymm c1 hz1
        have hm : (z : ℂ) ∈ sphere (1 : ℂ) (1 / 4) := mem_sphere_iff_norm.2 hn
        have e1 : L₁ z = ℓ₁ (direction ((z : ℂ) - 1) (hS₁ ⟨z, hm⟩)) :=
          congrArg (fun k : C(sphere (1 : ℂ) (1 / 4), ℝ) => k ⟨z, hm⟩) hL₁
        have e2 : pantsInner₁ (direction ((z : ℂ) - 1) (hS₁ ⟨z, hm⟩)) = z := by
          refine Subtype.ext ?_
          change 1 + ((1 / 4 : ℝ) : ℂ) * (((z : ℂ) - 1) / ‖(z : ℂ) - 1‖) = z
          rw [hn, mul_div_cancel₀]
          · ring
          · norm_num
        change (if ‖(z : ℂ)‖ ≤ 1 / 4 then _ else if ‖(z : ℂ) - 1‖ ≤ 1 / 4 then
          Circle.exp (L₁ z) else _) = G z
        rw [if_neg c0, if_pos c1, e1, ← hℓ₁]
        exact congrArg G e2
      · change (if ‖(z : ℂ)‖ ≤ 1 / 4 then _ else if ‖(z : ℂ) - 1‖ ≤ 1 / 4 then _ else
          if h : (z : ℂ) ∈ discWithHoles 2 then G ⟨z, h⟩ else 1) = G z
        rw [if_neg c0, if_neg c1, dif_pos z.2]
  have hc₀ : ContinuousOn Ĝ (closedBall (0 : ℂ) (1 / 4)) :=
    (Circle.exp.continuous.comp L₀.continuous).continuousOn.congr fun z hz =>
      if_pos (mem_closedBall_zero_iff.1 hz)
  have hc₁ : ContinuousOn Ĝ (closedBall (1 : ℂ) (1 / 4)) :=
    (Circle.exp.continuous.comp L₁.continuous).continuousOn.congr fun z hz => by
      have hz1 : ‖z - 1‖ ≤ 1 / 4 := mem_closedBall_iff_norm.1 hz
      have h1 := norm_sub_norm_le (1 : ℂ) z
      rw [norm_one, norm_sub_rev] at h1
      change (if ‖z‖ ≤ 1 / 4 then _ else if ‖z - 1‖ ≤ 1 / 4 then Circle.exp (L₁ z) else _) = _
      rw [if_neg (by linarith), if_pos hz1]
      rfl
  have hc₂ : ContinuousOn Ĝ (discWithHoles 2) :=
    continuousOn_iff_continuous_domRestrict.2 (G.continuous.congr fun z => (hĜ z).symm)
  have hclosed : IsClosed (discWithHoles 2) := by
    have e : discWithHoles 2 = closedBall (0 : ℂ) 3 ∩ ((ball (0 : ℂ) (1 / 4))ᶜ ∩
        (ball (1 : ℂ) (1 / 4))ᶜ) := by
      ext z
      rw [mem_discWithHoles_two_iff, mem_inter_iff, mem_inter_iff, mem_compl_iff,
        mem_compl_iff, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_ball_iff_norm, not_lt,
        not_lt]
    rw [e]
    exact isClosed_closedBall.inter (isOpen_ball.isClosed_compl.inter isOpen_ball.isClosed_compl)
  have hc : ContinuousOn Ĝ (closedBall (0 : ℂ) (1 / 4) ∪ closedBall (1 : ℂ) (1 / 4) ∪
      discWithHoles 2) :=
    (hc₀.union_of_isClosed hc₁ isClosed_closedBall isClosed_closedBall).union_of_isClosed hc₂
      (isClosed_closedBall.union isClosed_closedBall) hclosed
  -- the contraction of the outer circle
  have hmem : ∀ p : I × Circle, ((3 * (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) ∈
      closedBall (0 : ℂ) (1 / 4) ∪ closedBall (1 : ℂ) (1 / 4) ∪ discWithHoles 2 := fun p => by
    by_cases c0 : ‖((3 * (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)‖ ≤ 1 / 4
    · exact Or.inl (Or.inl (mem_closedBall_zero_iff.2 c0))
    · by_cases c1 : ‖((3 * (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) - 1‖ ≤ 1 / 4
      · exact Or.inl (Or.inr (mem_closedBall_iff_norm.2 c1))
      · refine Or.inr (mem_discWithHoles_two_iff.2 ⟨?_, (not_le.1 c0).le, (not_le.1 c1).le⟩)
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (mul_nonneg (by norm_num) p.1.2.1)]
        linarith [p.1.2.2]
  have hK : Continuous fun p : I × Circle => Ĝ (((3 * (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)) :=
    hc.comp_continuous (by fun_prop) hmem
  have hhom : (ContinuousMap.const Circle (Ĝ 0)).Homotopic (G.comp pantsOuter) := by
    refine ⟨⟨⟨fun p => Ĝ (((3 * (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)), hK⟩, fun u => ?_, fun u => ?_⟩⟩
    · change Ĝ (((3 * ((0 : I) : ℝ) : ℝ) : ℂ) * (u : ℂ)) = Ĝ 0
      rw [Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul]
    · change Ĝ (((3 * ((1 : I) : ℝ) : ℝ) : ℂ) * (u : ℂ)) = G (pantsOuter u)
      rw [Icc.coe_one, mul_one]
      exact hĜ (pantsOuter u)
  rw [← degree_eq_of_homotopic hhom, degree_const]

/-- The degree along a loop of the product of a map to the circle with powers of the two
directions. -/
theorem degree_mul_zpow_pantsDirection (F : C(discWithHoles 2, Circle)) (a b : ℤ)
    (c : C(Circle, discWithHoles 2)) :
    degree ((⟨fun z => F z * (pantsDirection₀ z ^ a * pantsDirection₁ z ^ b),
        F.continuous.mul (((continuous_zpow a).comp pantsDirection₀.continuous).mul
          ((continuous_zpow b).comp pantsDirection₁.continuous))⟩ :
        C(discWithHoles 2, Circle)).comp c) =
      degree (F.comp c) + a * degree (pantsDirection₀.comp c) +
        b * degree (pantsDirection₁.comp c) := by
  have h1 := degree_zpow_mul_zpow (pantsDirection₀.comp c) (pantsDirection₁.comp c) a b
  have h2 := degree_zpow_mul_zpow (F.comp c) ⟨fun z => (pantsDirection₀.comp c) z ^ a *
    (pantsDirection₁.comp c) z ^ b, ((continuous_zpow a).comp
      (pantsDirection₀.comp c).continuous).mul ((continuous_zpow b).comp
      (pantsDirection₁.comp c).continuous)⟩ 1 1
  rw [h1] at h2
  refine (congrArg degree (ContinuousMap.ext fun u => ?_)).trans (h2.trans (by ring))
  change F (c u) * (pantsDirection₀ (c u) ^ a * pantsDirection₁ (c u) ^ b) =
    F (c u) ^ (1 : ℤ) * (pantsDirection₀ (c u) ^ a * pantsDirection₁ (c u) ^ b) ^ (1 : ℤ)
  rw [zpow_one, zpow_one]

/-- **Winding numbers on a pair of pants.** For a continuous map from the disc with two holes to
the circle, the degree along the outer boundary circle is the sum of the degrees along the two
inner boundary circles. -/
theorem degree_comp_pantsOuter (F : C(discWithHoles 2, Circle)) :
    degree (F.comp pantsOuter) =
      degree (F.comp pantsInner₀) + degree (F.comp pantsInner₁) := by
  have h0 := degree_mul_zpow_pantsDirection F (-degree (F.comp pantsInner₀))
    (-degree (F.comp pantsInner₁)) pantsInner₀
  have h1 := degree_mul_zpow_pantsDirection F (-degree (F.comp pantsInner₀))
    (-degree (F.comp pantsInner₁)) pantsInner₁
  have h2 := degree_mul_zpow_pantsDirection F (-degree (F.comp pantsInner₀))
    (-degree (F.comp pantsInner₁)) pantsOuter
  rw [pantsDirection₀_comp_pantsInner₀, degree_id, degree_pantsDirection₁_comp_pantsInner₀] at h0
  rw [pantsDirection₁_comp_pantsInner₁, degree_id, degree_pantsDirection₀_comp_pantsInner₁] at h1
  rw [pantsDirection₀_comp_pantsOuter, degree_id, degree_pantsDirection₁_comp_pantsOuter,
    degree_comp_pantsOuter_eq_zero _ (h0.trans (by ring)) (h1.trans (by ring))] at h2
  linarith

end Manifold3

end
