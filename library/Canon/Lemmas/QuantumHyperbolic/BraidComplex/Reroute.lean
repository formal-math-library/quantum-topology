/-
An edge of the diagram rerouted through the two poles.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.QuarterSphere
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.SuspensionHomeo
import Canon.Lemmas.SpineCalculus.AlexanderTrick
import Canon.QuantumHyperbolic.StateSum

/-!
# The cut edge through the poles

An arc over the diagram is carried, by a homeomorphism that fixes a closed set and is isotopic to
the identity, to the path up a wall to the upper pole, along the outer meridian and down a wall
from the lower pole.  The closed set may meet the region between the arc and the outer point of
the sphere of the diagram at the ends of the arc, and on the verticals over the ends on the sides
from which the path bends away.

## Main results

* `QuantumHyperbolic.BraidComplex.exists_pinch`: angles squeezed height by height.
* `QuantumHyperbolic.BraidComplex.bendAway`: the shift that bends the verticals away.
* `QuantumHyperbolic.BraidComplex.exists_reroute`: the homeomorphism.
-/

noncomputable section

open Metric Real Set Function unitInterval

namespace QuantumHyperbolic.BraidComplex

/-- The map of `[-2, 2]`, linear between `-2`, `u - 1`, `0`, `1 - v`, `2`, that takes these points
to `-2`, `-1`, `0`, `1`, `2`. -/
def unpinch (u v s : ℝ) : ℝ := bend u 0 (min s 0 + 1) + bend (-v) 0 (max s 0 - 1)

/-- The inverse of `unpinch u v`. -/
def pinch (u v s : ℝ) : ℝ := bend 0 u (min s 0 + 1) + bend 0 (-v) (max s 0 - 1)

variable {u v s : ℝ}

/-- A pair of bends on the two halves of `[-2, 2]`, each keeping its half. -/
theorem bend_halves {u u' v v' : ℝ} (hu : |u| < 1) (hu' : |u'| < 1) (hv : |v| < 1) (hv' : |v'| < 1)
    (hs : |s| ≤ 2) :
    (s ≤ 0 → bend u u' (min s 0 + 1) + bend v v' (max s 0 - 1) = bend u u' (s + 1) - 1 ∧
      |bend u u' (s + 1)| ≤ 1) ∧
    (0 ≤ s → bend u u' (min s 0 + 1) + bend v v' (max s 0 - 1) = bend v v' (s - 1) + 1 ∧
      |bend v v' (s - 1)| ≤ 1) := by
  obtain ⟨a, b⟩ := abs_le.1 hs
  refine ⟨fun h => ⟨?_, abs_bend_le_one hu hu' (abs_le.2 ⟨by linarith, by linarith⟩)⟩,
    fun h => ⟨?_, abs_bend_le_one hv hv' (abs_le.2 ⟨by linarith, by linarith⟩)⟩⟩
  · rw [min_eq_left h, max_eq_right h, bend_of_abs_eq_one hv (by norm_num)]
    ring
  · rw [min_eq_right h, max_eq_left h, bend_of_abs_eq_one hu (by norm_num)]
    ring

/-- Two such pairs that undo each other. -/
theorem bend_halves_bend_halves {u u' v v' : ℝ} (hu : |u| < 1) (hu' : |u'| < 1) (hv : |v| < 1)
    (hv' : |v'| < 1) (hs : |s| ≤ 2) :
    |bend u u' (min s 0 + 1) + bend v v' (max s 0 - 1)| ≤ 2 ∧
      bend u' u (min (bend u u' (min s 0 + 1) + bend v v' (max s 0 - 1)) 0 + 1) +
        bend v' v (max (bend u u' (min s 0 + 1) + bend v v' (max s 0 - 1)) 0 - 1) = s := by
  obtain ⟨hn, hp⟩ := bend_halves hu hu' hv hv' hs
  rcases le_total s 0 with h | h
  · obtain ⟨e, he⟩ := hn h
    obtain ⟨c, d⟩ := abs_le.1 he
    have ht : |bend u u' (s + 1) - 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e]
    refine ⟨ht, ?_⟩
    rw [((bend_halves hu' hu hv' hv ht).1 (by linarith)).1, sub_add_cancel, bend_bend hu hu']
    ring
  · obtain ⟨e, he⟩ := hp h
    obtain ⟨c, d⟩ := abs_le.1 he
    have ht : |bend v v' (s - 1) + 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e]
    refine ⟨ht, ?_⟩
    rw [((bend_halves hu' hu hv' hv ht).2 (by linarith)).1, add_sub_cancel_right,
      bend_bend hv hv']
    ring

theorem unpinch_spec (hu : |u| < 1) (hv : |v| < 1) (hs : |s| ≤ 2) :
    |unpinch u v s| ≤ 2 ∧ pinch u v (unpinch u v s) = s :=
  bend_halves_bend_halves hu (by simp) (by rwa [abs_neg]) (by simp) hs

theorem pinch_spec (hu : |u| < 1) (hv : |v| < 1) (hs : |s| ≤ 2) :
    |pinch u v s| ≤ 2 ∧ unpinch u v (pinch u v s) = s :=
  bend_halves_bend_halves (by simp) hu (by simp) (by rwa [abs_neg]) hs

/-- The middle interval is squeezed between the new ends. -/
theorem pinch_mem (hu : |u| < 1) (hv : |v| < 1) (hs : |s| ≤ 1) :
    u - 1 ≤ pinch u v s ∧ pinch u v s ≤ 1 - v := by
  obtain ⟨a, b⟩ := abs_le.1 hs
  obtain ⟨hu0, hu1⟩ := abs_lt.1 hu
  obtain ⟨hv0, hv1⟩ := abs_lt.1 hv
  have hv' : |(-v)| < 1 := by rwa [abs_neg]
  obtain ⟨hn, hp⟩ := bend_halves (u := 0) (v := 0) (by simp) hu (by simp) hv'
    (show |s| ≤ 2 by linarith)
  unfold pinch
  rcases le_total s 0 with h | h
  · obtain ⟨e, he⟩ := hn h
    have := le_bend (u := 0) (v := u) (by simp) hu (show 0 ≤ s + 1 by linarith)
    rw [e]
    constructor <;> linarith [(abs_le.1 he).2]
  · obtain ⟨e, he⟩ := hp h
    have := bend_le (u := 0) (v := -v) (by simp) hv' (show s - 1 ≤ 0 by linarith)
    rw [e]
    constructor <;> linarith [(abs_le.1 he).1]

theorem unpinch_ends (hu : |u| < 1) (hv : |v| < 1) :
    unpinch u v (u - 1) = -1 ∧ unpinch u v (1 - v) = 1 ∧
      unpinch u v (-2) = -2 ∧ unpinch u v 2 = 2 ∧
      pinch u v (-2) = -2 ∧ pinch u v 2 = 2 := by
  obtain ⟨hu0, hu1⟩ := abs_lt.1 hu
  obtain ⟨hv0, hv1⟩ := abs_lt.1 hv
  have hv' : |(-v)| < 1 := by rwa [abs_neg]
  have h0 : |(0 : ℝ)| < 1 := by simp
  have h2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have h2' : |(-2 : ℝ)| ≤ 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [unpinch, pinch]
  · rw [((bend_halves hu h0 hv' h0 (abs_le.2 ⟨by linarith, by linarith⟩)).1 (by linarith)).1,
      sub_add_cancel, bend_apply_self hu, zero_sub]
  · rw [((bend_halves hu h0 hv' h0 (abs_le.2 ⟨by linarith, by linarith⟩)).2 (by linarith)).1,
      show (1 : ℝ) - v - 1 = -v by ring, bend_apply_self hv', zero_add]
  · rw [((bend_halves hu h0 hv' h0 h2').1 (by norm_num)).1, bend_of_abs_eq_one hu (by norm_num)]
    norm_num
  · rw [((bend_halves hu h0 hv' h0 h2).2 (by norm_num)).1, bend_of_abs_eq_one hv' (by norm_num)]
    norm_num
  · rw [((bend_halves h0 hu h0 hv' h2').1 (by norm_num)).1, bend_of_abs_eq_one h0 (by norm_num)]
    norm_num
  · rw [((bend_halves h0 hu h0 hv' h2).2 (by norm_num)).1, bend_of_abs_eq_one h0 (by norm_num)]
    norm_num

theorem unpinch_zero_zero (s : ℝ) : unpinch 0 0 s = s := by
  rw [unpinch, neg_zero, bend_zero_zero, bend_zero_zero]
  linarith [min_add_max s 0]

/-- **Squeezing the angle height by height.** A homeomorphism of `S³` takes the verticals of the
angles `-π/2 (1 - p h)`, `π/2 (1 - q h)` over the equator of the diagram to those of `∓ π/2`. -/
theorem exists_pinch {p q : ℝ → ℝ} (hpc : Continuous p) (hqc : Continuous q)
    (hp : ∀ h, |h| ≤ 1 → |p h| < 1) (hq : ∀ h, |h| ≤ 1 → |q h| < 1) (hp0 : p 0 = 0)
    (hq0 : q 0 = 0) :
    ∃ T : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ h, |h| ≤ 1 →
        T (suspensionPoint (-(π / 2) * (1 - p h)) 0 h) = suspensionPoint (-(π / 2)) 0 h ∧
        T (suspensionPoint (π / 2 * (1 - q h)) 0 h) = suspensionPoint (π / 2) 0 h) ∧
      (∀ y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), y.1 2 = 0 → T y = y) ∧
      (∀ y ∈ outerMeridian, T y = y) ∧
      ∀ y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), 0 ≤ y.1 0 → 0 ≤ y.1 3 →
        ∃ ψ c h, -(π / 2) * (1 - p h) ≤ ψ ∧ ψ ≤ π / 2 * (1 - q h) ∧ 0 ≤ c ∧ c ≤ 1 ∧ |h| ≤ 1 ∧
          T.symm y = suspensionPoint ψ c h := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (π / 2 * unpinch (p x.2.2) (q x.2.2) (x.1 / (π / 2)), x.2)
  let g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (π / 2 * pinch (p x.2.2) (q x.2.2) (x.1 / (π / 2)), x.2)
  have hs : ∀ x ∈ cube, |x.1 / (π / 2)| ≤ 2 := fun x hx => by
    rw [abs_div, abs_of_pos hπ, div_le_iff₀ hπ]
    linarith [(mem_cube.1 hx).1]
  have hscale : ∀ t, |t| ≤ 2 → |π / 2 * t| ≤ π := fun t ht => by
    rw [abs_mul, abs_of_pos hπ]
    nlinarith
  have hf : MapsTo f cube cube := fun x hx => by
    obtain ⟨-, b, c⟩ := mem_cube.1 hx
    exact mem_cube.2 ⟨hscale _ (unpinch_spec (hp _ c) (hq _ c) (hs x hx)).1, b, c⟩
  have hg : MapsTo g cube cube := fun x hx => by
    obtain ⟨-, b, c⟩ := mem_cube.1 hx
    exact mem_cube.2 ⟨hscale _ (pinch_spec (hp _ c) (hq _ c) (hs x hx)).1, b, c⟩
  have hh : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 := by fun_prop
  have hp' : ∀ x ∈ cube, |p x.2.2| < 1 := fun x hx => hp _ (mem_cube.1 hx).2.2
  have hq' : ∀ x ∈ cube, |-q x.2.2| < 1 := fun x hx => by
    rw [abs_neg]; exact hq _ (mem_cube.1 hx).2.2
  have hfc : ContinuousOn f cube := by
    refine (continuousOn_const.mul (ContinuousOn.add ?_ ?_)).prodMk continuous_snd.continuousOn
    · exact continuousOn_bend (hpc.comp hh).continuousOn continuousOn_const
        (by fun_prop) hp'
    · exact continuousOn_bend (hqc.comp hh).neg.continuousOn continuousOn_const
        (by fun_prop) hq'
  have hgc : ContinuousOn g cube := by
    refine (continuousOn_const.mul (ContinuousOn.add ?_ ?_)).prodMk continuous_snd.continuousOn
    · exact continuousOn_bend continuousOn_const (hpc.comp hh).continuousOn
        (by fun_prop) fun _ _ => by simp
    · exact continuousOn_bend continuousOn_const (hqc.comp hh).neg.continuousOn
        (by fun_prop) fun _ _ => by simp
  have e2 : π / (π / 2) = 2 := by field_simp
  have e2' : -π / (π / 2) = -2 := by field_simp
  have hseam : ∀ c h, cubePoint 0 (π, c, h) = cubePoint 0 (-π, c, h) := fun c h => by
    rw [cubePoint, cubePoint, show (0 : ℝ) + π = 0 + -π + 2 * π by ring, suspensionPoint_add_two_pi]
  have e3 : π / 2 * 2 = π := by ring
  have e3' : π / 2 * -2 = -π := by ring
  have hfπ : ∀ c h, (π, c, h) ∈ cube →
      cubePoint 0 (f (π, c, h)) = cubePoint 0 (f (-π, c, h)) := fun c h hm => by
    obtain ⟨-, -, c'⟩ := mem_cube.1 hm
    obtain ⟨-, -, a, b, -, -⟩ := unpinch_ends (hp h c') (hq h c')
    simp only [f, e2, e2', a, b, e3, e3']
    exact hseam c h
  have hgπ : ∀ c h, (π, c, h) ∈ cube →
      cubePoint 0 (g (π, c, h)) = cubePoint 0 (g (-π, c, h)) := fun c h hm => by
    obtain ⟨-, -, c'⟩ := mem_cube.1 hm
    obtain ⟨-, -, -, -, a, b⟩ := unpinch_ends (hp h c') (hq h c')
    simp only [g, e2, e2', a, b, e3, e3']
    exact hseam c h
  obtain ⟨F, hF⟩ := exists_continuous_descend 0 0 hfc hf (fun _ _ _ => rfl) (fun _ _ _ => rfl) hfπ
  obtain ⟨G, hG⟩ := exists_continuous_descend 0 0 hgc hg (fun _ _ _ => rfl) (fun _ _ _ => rfl) hgπ
  have hgf : ∀ x ∈ cube, g (f x) = x := fun x hx => by
    obtain ⟨-, -, c⟩ := mem_cube.1 hx
    simp only [f, g, mul_div_cancel_left₀ _ hπ.ne',
      (unpinch_spec (hp _ c) (hq _ c) (hs x hx)).2, mul_div_cancel₀ _ hπ.ne']
  have hfg : ∀ x ∈ cube, f (g x) = x := fun x hx => by
    obtain ⟨-, -, c⟩ := mem_cube.1 hx
    simp only [f, g, mul_div_cancel_left₀ _ hπ.ne',
      (pinch_spec (hp _ c) (hq _ c) (hs x hx)).2, mul_div_cancel₀ _ hπ.ne']
  refine ⟨{ toFun := F, invFun := G, left_inv := fun y => ?_, right_inv := fun y => ?_,
            continuous_toFun := F.continuous, continuous_invFun := G.continuous },
    ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq 0 y
    rw [hF x hx, hG _ (hf hx), hgf x hx]
  · obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq 0 y
    rw [hG x hx, hF _ (hg hx), hfg x hx]
  · intro h hh'
    obtain ⟨a, b, -⟩ := unpinch_ends (hp h hh') (hq h hh')
    have hP := abs_lt.1 (hp h hh')
    have hQ := abs_lt.1 (hq h hh')
    constructor <;> change F _ = _
    · have hm : (-(π / 2) * (1 - p h), (0 : ℝ), h) ∈ cube :=
        mem_cube.2 ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by simp, hh'⟩
      have := hF _ hm
      simp only [f, cubePoint, zero_add] at this
      rw [this, show -(π / 2) * (1 - p h) / (π / 2) = p h - 1 by field_simp; ring, a, mul_neg_one]
    · have hm : (π / 2 * (1 - q h), (0 : ℝ), h) ∈ cube :=
        mem_cube.2 ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, by simp, hh'⟩
      have := hF _ hm
      simp only [f, cubePoint, zero_add] at this
      rw [this, mul_div_cancel_left₀ _ hπ.ne', b, mul_one]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq 0 y
    obtain ⟨-, b, c⟩ := mem_cube.1 hx
    rw [cubePoint, suspensionPoint_val b c] at hy
    simp [suspensionVec] at hy
    change F _ = _
    rw [hF x hx]
    simp only [f, hy, hp0, hq0, unpinch_zero_zero, mul_div_cancel₀ _ hπ.ne']
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq 0 y
    obtain ⟨-, b, c⟩ := mem_cube.1 hx
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [cubePoint, suspensionPoint_val b c] at hy0 hy1
    change F _ = _
    rw [hF x hx, cubePoint, cubePoint]
    rcases c.eq_or_lt with hc | hc
    · exact suspensionPoint_eq_of_abs_height b b hc _ _
    rcases b.eq_or_lt with hb | hb
    · exact suspensionPoint_eq_of_abs_colat hb hc.le _ _
    exfalso
    simp [suspensionVec, (sqrt_one_sub_sq_pos hc).ne', (sqrt_one_sub_sq_pos hb).ne'] at hy0 hy1
    have := cos_sq_add_sin_sq x.1
    rw [hy0, hy1] at this
    norm_num at this
  · intro y hy0 hy3
    obtain ⟨x', hx', hψ', hc', hxy'⟩ :
        ∃ x' ∈ cube, |x'.1| ≤ π / 2 ∧ 0 ≤ x'.2.1 ∧ cubePoint 0 x' = y := by
      obtain ⟨x, hx, rfl⟩ := exists_cubePoint_eq 0 y
      obtain ⟨-, b, c⟩ := mem_cube.1 hx
      rw [cubePoint, suspensionPoint_val b c] at hy0 hy3
      simp [suspensionVec] at hy0 hy3
      rcases c.eq_or_lt with hc | hc
      · exact ⟨(0, 0, x.2.2), mem_cube.2 ⟨by simp [pi_nonneg], by simp, c⟩, by simp [hπ.le],
          le_rfl, suspensionPoint_eq_of_abs_height (by simp) b hc _ _⟩
      have hsh := sqrt_one_sub_sq_pos hc
      have hxc : 0 ≤ x.2.1 := nonneg_of_mul_nonneg_right hy3 hsh
      rcases b.eq_or_lt with hb | hb
      · exact ⟨(0, x.2.1, x.2.2), mem_cube.2 ⟨by simp [pi_nonneg], b, c⟩, by simp [hπ.le],
          hxc, suspensionPoint_eq_of_abs_colat hb c _ _⟩
      refine ⟨x, hx, ?_, hxc, rfl⟩
      by_contra hlt
      rw [not_le] at hlt
      have hcos : 0 ≤ cos x.1 :=
        nonneg_of_mul_nonneg_right hy0 (mul_pos hsh (sqrt_one_sub_sq_pos hb))
      rw [← cos_abs] at hcos
      linarith [cos_neg_of_pi_div_two_lt_of_lt hlt
        (by linarith [(mem_cube.1 hx).1, pi_pos] : |x.1| < π + π / 2)]
    obtain ⟨-, b', c'⟩ := mem_cube.1 hx'
    obtain ⟨l, r⟩ := pinch_mem (hp _ c') (hq _ c') (s := x'.1 / (π / 2)) (by
      rwa [abs_div, abs_of_pos hπ, div_le_one hπ])
    refine ⟨(g x').1, x'.2.1, x'.2.2, ?_, ?_, hc', (abs_le.1 b').2, c', ?_⟩
    · simp only [g]
      nlinarith
    · simp only [g]
      nlinarith
    · show G y = _
      rw [← hxy', hG x' hx', cubePoint, zero_add]

/-- The path through the poles that replaces the arc. -/
def reroutedPath (a b dX dY : ℝ) (γ η : ℝ → ℝ) :
    Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  (fun t => suspensionPoint (a + t * (1 - t) * dX) (γ (a + t * (1 - t) * dX))
      (η (a + t * (1 - t) * dX) + (1 - η (a + t * (1 - t) * dX)) * t)) '' Icc 0 1 ∪ outerMeridian ∪
    (fun t => suspensionPoint (b - t * (1 - t) * dY) (γ (b - t * (1 - t) * dY))
      (η (b - t * (1 - t) * dY) - (1 + η (b - t * (1 - t) * dY)) * t)) '' Icc 0 1

theorem bend_up {u t : ℝ} (hu : |u| < 1) (ht : 0 ≤ t) : bend u 0 (u + (1 - u) * t) = t := by
  have h := one_sub_bend (v := 0) hu (x := u + (1 - u) * t) (by nlinarith [(abs_lt.1 hu).2])
  have e : (1 - (u + (1 - u) * t)) * ((1 - 0) / (1 - u)) = 1 - t := by
    have : (1 : ℝ) - u ≠ 0 := by linarith [(abs_lt.1 hu).2]
    field_simp
    ring
  linarith

theorem bend_down {u t : ℝ} (hu : |u| < 1) (ht : 0 ≤ t) : bend u 0 (u - (1 + u) * t) = -t := by
  have h := bend_add_one (v := 0) hu (x := u - (1 + u) * t) (by nlinarith [(abs_lt.1 hu).1])
  have e : (u - (1 + u) * t + 1) * ((0 + 1) / (u + 1)) = 1 - t := by
    have : u + 1 ≠ 0 := by linarith [(abs_lt.1 hu).1]
    field_simp
    ring
  linarith

/-- Bending to zero keeps the strict sides. -/
theorem bend_sign {u h : ℝ} (hu : |u| < 1) (hh : |h| < 1) :
    |bend u 0 h| < 1 ∧ (h < u → bend u 0 h < 0) ∧ (u < h → 0 < bend u 0 h) := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  have hne : ∀ x, bend u 0 h = x → h = bend 0 u x := fun x e => by rw [← e, bend_bend hu h0]
  refine ⟨(abs_bend_le_one hu h0 hh.le).lt_of_ne fun e => ?_, fun hl => ?_, fun hl => ?_⟩
  · rw [hne _ rfl, bend_of_abs_eq_one h0 e, e] at hh
    exact lt_irrefl _ hh
  · refine (bend_le hu h0 hl.le).lt_of_ne fun e => hl.ne ?_
    rw [hne _ e, bend_apply_self h0]
  · refine (le_bend hu h0 hl.le).lt_of_ne fun e => hl.ne ?_
    rw [hne _ e.symm, bend_apply_self h0]

theorem image_upperArc_param :
    (fun t => suspensionPoint (-(π / 2)) 0 t) '' Icc 0 1 = upperArc := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hval := suspensionPoint_val (c := 0) (h := t) (by simp)
      (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (-(π / 2))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hval] <;> simp [suspensionVec, ht.1]
  · rintro ⟨h0, h3, h1, h2⟩
    have hle : p.1 2 ≤ 1 := by nlinarith [sum_sq_coord p]
    refine ⟨p.1 2, ⟨h2, hle⟩, ?_⟩
    apply Subtype.ext
    rw [suspensionPoint_val (by simp) (abs_le.2 ⟨by linarith, hle⟩)]
    have hs := sum_sq_coord p
    rw [h0, h3] at hs
    have : √(1 - p.1 2 ^ 2) = -p.1 1 := by
      rw [show 1 - p.1 2 ^ 2 = (-p.1 1) ^ 2 by linarith [neg_sq (p.1 1)], sqrt_sq (by linarith)]
    ext i
    fin_cases i <;> simp [suspensionVec, h0, h3, this]

theorem image_lowerArc_param :
    (fun t => suspensionPoint (π / 2) 0 (-t)) '' Icc 0 1 = lowerArc := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hval := suspensionPoint_val (c := 0) (h := -t) (by simp)
      (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩) (π / 2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hval] <;> simp [suspensionVec, ht.1]
  · rintro ⟨h0, h3, h1, h2⟩
    have hle : -1 ≤ p.1 2 := by nlinarith [sum_sq_coord p]
    refine ⟨-p.1 2, ⟨by linarith, by linarith⟩, ?_⟩
    apply Subtype.ext
    simp only [neg_neg]
    rw [suspensionPoint_val (by simp) (abs_le.2 ⟨hle, by linarith⟩)]
    have hs := sum_sq_coord p
    rw [h0, h3] at hs
    have : √(1 - p.1 2 ^ 2) = p.1 1 := by
      rw [show 1 - p.1 2 ^ 2 = p.1 1 ^ 2 by linarith, sqrt_sq h1]
    ext i
    fin_cases i <;> simp [suspensionVec, h0, h3, this]

/-- How far the verticals at an end are bent away at the height `h`: fully below, and by the
share `k` above. -/
def bendAway (k h : ℝ) : ℝ := max 0 (-(2 * h * (1 + h))) + k * max 0 (2 * h * (1 - h))

theorem bendAway_spec {k h : ℝ} (k0 : 0 ≤ k) (k1 : k ≤ 1) (hh : |h| ≤ 1) :
    0 ≤ bendAway k h ∧ |bendAway k h| < 1 ∧
      (0 ≤ h → bendAway k h = k * (2 * h * (1 - h))) ∧
      (|h| < 1 → h < 0 ∨ 0 < h ∧ 0 < k → 0 < bendAway k h) := by
  obtain ⟨c, d⟩ := abs_le.1 hh
  have e1 : 0 ≤ h → max 0 (-(2 * h * (1 + h))) = 0 ∧ max 0 (2 * h * (1 - h)) = 2 * h * (1 - h) :=
    fun h0 => ⟨max_eq_left (by nlinarith), max_eq_right (by nlinarith)⟩
  have e2 : h ≤ 0 →
      max 0 (-(2 * h * (1 + h))) = -(2 * h * (1 + h)) ∧ max 0 (2 * h * (1 - h)) = 0 :=
    fun h0 => ⟨max_eq_right (by nlinarith), max_eq_left (by nlinarith)⟩
  have hup : 0 ≤ h → bendAway k h = k * (2 * h * (1 - h)) := fun h0 => by
    rw [bendAway, (e1 h0).1, (e1 h0).2, zero_add]
  have hdown : h ≤ 0 → bendAway k h = -(2 * h * (1 + h)) := fun h0 => by
    rw [bendAway, (e2 h0).1, (e2 h0).2, mul_zero, add_zero]
  have hnn : 0 ≤ bendAway k h := add_nonneg (le_max_left _ _) (mul_nonneg k0 (le_max_left _ _))
  refine ⟨hnn, ?_, hup, fun hlt hs => ?_⟩
  · rw [abs_of_nonneg hnn]
    rcases le_total 0 h with h0 | h0
    · rw [hup h0]
      have h2 : 2 * h * (1 - h) ≤ 1 / 2 := by nlinarith [sq_nonneg (h - 1 / 2)]
      nlinarith [mul_le_mul_of_nonneg_right k1 (show 0 ≤ 2 * h * (1 - h) by nlinarith)]
    · rw [hdown h0]
      nlinarith [sq_nonneg (h + 1 / 2)]
  · obtain ⟨u, u'⟩ := abs_lt.1 hlt
    rcases hs with h0 | ⟨h0, hk⟩
    · rw [hdown h0.le]
      nlinarith
    · rw [hup h0.le]
      exact mul_pos hk (mul_pos (by linarith) (by linarith))

theorem continuous_bendAway (k : ℝ) : Continuous (bendAway k) := by unfold bendAway; fun_prop

/-- The coordinates of a point of a rim vertical over the quarter are its own. -/
theorem eq_of_vertical {φ ψ c h h₁ : ℝ} (hφ : φ = π / 2 ∨ φ = -(π / 2)) (hh₁ : |h₁| < 1)
    (hψ : |ψ| ≤ π / 2) (hc : |c| ≤ 1) (hh : |h| ≤ 1)
    (e : suspensionPoint φ 0 h₁ = suspensionPoint ψ c h) : h = h₁ ∧ ψ = φ := by
  have hval := congrArg Subtype.val e
  rw [suspensionPoint_val (by simp) hh₁.le, suspensionPoint_val hc hh] at hval
  have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 1) hval
  have e2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 2) hval
  have e3 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z 3) hval
  simp [suspensionVec] at e1 e2 e3
  subst e2
  have hs := sqrt_one_sub_sq_pos hh₁
  have hc0 : c = 0 := e3.resolve_left hs.ne'
  subst hc0
  have hsin : sin φ = sin ψ := mul_left_cancel₀ hs.ne' (by simpa using e1)
  refine ⟨rfl, ?_⟩
  rw [← arcsin_sin (abs_le.1 hψ).1 (abs_le.1 hψ).2, ← hsin]
  rcases hφ with rfl | rfl <;> simp

/-- The straightened arc is the equator. -/
theorem image_arc_eq_equatorArc {a b : ℝ} (hab : a < b) {γ η : ℝ → ℝ}
    (hη1 : ∀ θ, |η θ| < 1)
    {Ψ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hΨ : ∀ θ ∈ Icc a b, ∀ h, |h| ≤ 1 → Ψ (suspensionPoint θ (γ θ) h) =
      suspensionPoint ((θ - (a + b) / 2) * (π / 2 / ((b - a) / 2))) 0 (bend (η θ) 0 h)) :
    Ψ '' ((fun θ => suspensionPoint θ (γ θ) (η θ)) '' Icc a b) = equatorArc := by
  set m := (a + b) / 2
  set β := (b - a) / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hπ : 0 < π / 2 / β := by positivity
  have hcan : β * (π / 2 / β) = π / 2 := mul_div_cancel₀ _ hβ.ne'
  ext y
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    rw [hΨ θ hθ _ (hη1 θ).le, bend_apply_self (hη1 θ)]
    have hang : |(θ - m) * (π / 2 / β)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos hπ]
      refine (mul_le_mul_of_nonneg_right ?_ hπ.le).trans_eq hcan
      rw [abs_le]
      simp only [m, β]
      constructor <;> linarith [hθ.1, hθ.2]
    refine ⟨?_, ?_, ?_⟩ <;> rw [suspensionPoint_val (by simp) (by simp)] <;>
      simp [suspensionVec]
    exact cos_nonneg_of_mem_Icc (abs_le.1 hang)
  · rintro ⟨h0, h2, h3⟩
    have hs := sum_sq_coord y
    rw [h2, h3] at hs
    have hy1 : |y.1 1| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith)
    have hcos : cos (arcsin (y.1 1)) = y.1 0 := by
      rw [cos_arcsin, show 1 - y.1 1 ^ 2 = y.1 0 ^ 2 by linarith, sqrt_sq h0]
    have hsin : sin (arcsin (y.1 1)) = y.1 1 :=
      sin_arcsin (abs_le.1 hy1).1 (abs_le.1 hy1).2
    have hθ : m + arcsin (y.1 1) / (π / 2 / β) ∈ Icc a b := by
      have : |arcsin (y.1 1) / (π / 2 / β)| ≤ β := by
        rw [abs_div, abs_of_pos hπ, div_le_iff₀ hπ, hcan]
        exact abs_le.2 (arcsin_mem_Icc _)
      obtain ⟨c, d⟩ := abs_le.1 this
      constructor <;> simp only [m, β] at * <;> linarith
    refine ⟨_, ⟨_, hθ, rfl⟩, ?_⟩
    rw [hΨ _ hθ _ (hη1 _).le, bend_apply_self (hη1 _), add_sub_cancel_left,
      div_mul_cancel₀ _ hπ.ne']
    apply Subtype.ext
    rw [suspensionPoint_val (by simp) (by simp)]
    ext i
    fin_cases i <;> simp [suspensionVec, hcos, hsin, h2, h3]

/-- **The cut edge through the poles.** -/
theorem exists_reroute {a b : ℝ} (hab : a < b) (hba : b < a + 2 * π) {γ η : ℝ → ℝ}
    (hγ : Continuous γ) (hη : Continuous η) (hγ1 : ∀ θ, |γ θ| < 1) (hη1 : ∀ θ, |η θ| < 1)
    {dX dY : ℝ} (hdX : dX ∈ Icc 0 (b - a)) (hdY : dY ∈ Icc 0 (b - a))
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsClosed C)
    (hfree : ∀ θ ∈ Icc a b, ∀ c ∈ Icc (γ θ) 1, ∀ h ∈ Icc (-1 : ℝ) 1, suspensionPoint θ c h ∈ C →
      suspensionPoint θ c h = suspensionPoint a (γ a) (η a) ∨
      suspensionPoint θ c h = suspensionPoint b (γ b) (η b) ∨
      (θ = a ∧ c = γ a ∧ |h| < 1 ∧ (h < η a ∨ η a < h ∧ 0 < dX)) ∨
      (θ = b ∧ c = γ b ∧ |h| < 1 ∧ (η b < h ∨ h < η b ∧ 0 < dY))) :
    ∃ Φ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₜ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ μ, IsOrientationPreserving μ μ Φ) ∧ (∀ p ∈ C, Φ p = p) ∧
      Φ '' ((fun θ => suspensionPoint θ (γ θ) (η θ)) '' Icc a b) = reroutedPath a b dX dY γ η := by
  set m := (a + b) / 2
  set β := (b - a) / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hβπ : β < π := by rw [hβdef]; linarith
  have hπ : 0 < π / 2 / β := by positivity
  have hcan : β * (π / 2 / β) = π / 2 := mul_div_cancel₀ _ hβ.ne'
  have ham : a - m = -β := by simp only [m, β]; ring
  have hbm : b - m = β := by simp only [m, β]; ring
  obtain ⟨Ψ, hΨ, hΨM, hΨR⟩ := exists_straighten (m := m) hβ hβπ hγ hη hγ1 hη1
  -- the image of a point over the graph of `γ`
  have hΨ' : ∀ θ ∈ Icc a b, ∀ h, |h| ≤ 1 → Ψ (suspensionPoint θ (γ θ) h) =
      suspensionPoint ((θ - m) * (π / 2 / β)) 0 (bend (η θ) 0 h) := by
    intro θ hθ h hh
    have hψ : |θ - m| ≤ β := abs_le.2
      ⟨by rw [hβdef]; simp only [m]; linarith [hθ.1], by rw [hβdef]; simp only [m]; linarith [hθ.2]⟩
    simpa using hΨ (θ - m) h hψ hh
  have hends : ∀ θ, θ = a ∨ θ = b → Ψ (suspensionPoint θ (γ θ) (η θ)) ∈ arcEnds := by
    intro θ hθ
    have hmem : θ ∈ Icc a b := by rcases hθ with e | e <;> simp [e, hab.le]
    rw [hΨ' θ hmem (η θ) (hη1 θ).le, bend_apply_self (hη1 θ)]
    have : (θ - m) * (π / 2 / β) = π / 2 ∨ (θ - m) * (π / 2 / β) = -(π / 2) := by
      rcases hθ with e | e <;> rw [e]
      · exact Or.inr (by rw [ham, neg_mul, hcan])
      · exact Or.inl (by rw [hbm, hcan])
    refine ⟨?_, ?_, ?_⟩ <;> rw [suspensionPoint_val (by simp) (by simp)] <;>
      rcases this with e | e <;> simp [suspensionVec, e]
  -- the squeeze of the angle
  set kX := dX / (b - a)
  set kY := dY / (b - a)
  have hk : ∀ d, d ∈ Icc 0 (b - a) → 0 ≤ d / (b - a) ∧ d / (b - a) ≤ 1 := fun d hd =>
    ⟨div_nonneg hd.1 (by linarith), (div_le_one (by linarith)).2 hd.2⟩
  have hbX := fun (h : ℝ) (hh : |h| ≤ 1) => bendAway_spec (hk dX hdX).1 (hk dX hdX).2 hh
  have hbY := fun (h : ℝ) (hh : |h| ≤ 1) =>
    bendAway_spec (hk dY hdY).1 (hk dY hdY).2 (h := -h) (by rwa [abs_neg])
  obtain ⟨T, hT, hT0, hTM, hTR⟩ := exists_pinch (continuous_bendAway kX)
    ((continuous_bendAway kY).comp continuous_neg) (fun h hh => (hbX h hh).2.1)
    (fun h hh => (hbY h hh).2.1) (by simp [bendAway]) (by simp [bendAway])
  simp only [Function.comp_apply] at hT hTR
  set Θ := Ψ.trans T with hΘdef
  have hC' : IsClosed (Θ '' C) := Θ.isClosed_image.2 hC
  have hCq : Θ '' C ∩ quarterSphere ⊆ arcEnds := by
    rintro _ ⟨⟨x, hx, rfl⟩, h0, h3⟩
    obtain ⟨ψ, c, h, hl, hr, hc0, hc1, hh, e⟩ := hTR (Θ x) h0 h3
    simp only [hΘdef, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at e
    obtain ⟨hp0, hp1, -⟩ := hbX h hh
    obtain ⟨hq0, hq1, -⟩ := hbY h hh
    have hψ : |ψ| ≤ π / 2 :=
      abs_le.2 ⟨by nlinarith [(abs_lt.1 hp1).2], by nlinarith [(abs_lt.1 hq1).2]⟩
    have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc1⟩
    have hval : (Ψ x).1 = suspensionVec ψ c h := by rw [e, suspensionPoint_val hc hh]
    obtain ⟨ψ', c', h', hψ', hc', hc1', hh', e'⟩ := hΨR (Ψ x)
      (by rw [hval]; simp [suspensionVec]
          exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
            (cos_nonneg_of_mem_Icc (abs_le.1 hψ)))
      (by rw [hval]; simp [suspensionVec]; exact mul_nonneg (sqrt_nonneg _) hc0)
    rw [Ψ.symm_apply_apply] at e'
    have hθ : m + ψ' ∈ Icc a b := by
      obtain ⟨u, u'⟩ := abs_le.1 hψ'
      exact ⟨by linarith, by linarith⟩
    rcases hfree _ hθ c' ⟨hc', hc1'⟩ h' (abs_le.1 hh') (e' ▸ hx) with
      ee | ee | ⟨hθa, hca, hh1, hside⟩ | ⟨hθb, hcb, hh1, hside⟩
    · have hm := hends a (Or.inl rfl)
      rw [← ee, ← e'] at hm
      show T (Ψ x) ∈ arcEnds
      rwa [hT0 _ hm.2.1]
    · have hm := hends b (Or.inr rfl)
      rw [← ee, ← e'] at hm
      show T (Ψ x) ∈ arcEnds
      rwa [hT0 _ hm.2.1]
    · exfalso
      rw [e', hθa, hca, hΨ' a ⟨le_rfl, hab.le⟩ h' hh1.le, ham, neg_mul, hcan] at e
      obtain ⟨hb1, hneg, hpos⟩ := bend_sign (hη1 a) hh1
      obtain ⟨eh, es⟩ := eq_of_vertical (Or.inr rfl) hb1 hψ hc hh e
      have hpp : 0 < bendAway kX h := (hbX h hh).2.2.2 (eh ▸ hb1) (by
        rcases hside with hlt | ⟨hgt, hd⟩
        · exact Or.inl (eh ▸ hneg hlt)
        · exact Or.inr ⟨eh ▸ hpos hgt, div_pos hd (by linarith)⟩)
      nlinarith
    · exfalso
      rw [e', hθb, hcb, hΨ' b ⟨hab.le, le_rfl⟩ h' hh1.le, hbm, hcan] at e
      obtain ⟨hb1, hneg, hpos⟩ := bend_sign (hη1 b) hh1
      obtain ⟨eh, es⟩ := eq_of_vertical (Or.inl rfl) hb1 hψ hc hh e
      have hqq : 0 < bendAway kY (-h) := (hbY h hh).2.2.2 (by rw [abs_neg, eh]; exact hb1) (by
        rw [eh]
        rcases hside with hgt | ⟨hlt, hd⟩
        · exact Or.inl (neg_lt_zero.2 (hpos hgt))
        · exact Or.inr ⟨neg_pos.2 (hneg hlt), div_pos hd (by linarith)⟩)
      nlinarith
  obtain ⟨S₀, hS₀C, hS₀cap, hS₀i⟩ := exists_equator_to_poles hC' hCq
  refine ⟨Θ.trans (S₀.trans Θ.symm), fun μ x => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨H, hH, hH0, hH1⟩ := SpineCalculus.exists_isotopy_of_eqOn_cap S₀ (by norm_num) hS₀cap
    refine SpineCalculus.rOrientation_map_of_isotopy μ
      ⟨fun z => Θ.symm (H (Θ z.1, z.2)), by fun_prop⟩ (fun s => ?_) (fun w => by simp [hH0])
      (Θ.trans (S₀.trans Θ.symm)) (fun w => by simp [hH1]) x
    exact Θ.symm.isHomeomorph.comp ((hH s).comp Θ.isHomeomorph)
  · simp [hS₀C _ (mem_image_of_mem Θ hx)]
  · have hA : Θ '' ((fun θ => suspensionPoint θ (γ θ) (η θ)) '' Icc a b) = equatorArc := by
      have hA' := image_arc_eq_equatorArc hab hη1 hΨ'
      rw [show ⇑Θ = ⇑T ∘ ⇑Ψ from rfl, image_comp, hA']
      exact (image_congr fun y hy => hT0 y hy.2.1).trans (image_id' _)
    have hmargin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ d ∈ Icc 0 (b - a),
        0 ≤ t * (1 - t) * d ∧ t * (1 - t) * d ≤ b - a := fun t ht d hd => by
      have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
      exact ⟨mul_nonneg h0 hd.1, (mul_le_of_le_one_left hd.1
        (by nlinarith [ht.1, ht.2])).trans hd.2⟩
    have hP : Θ '' reroutedPath a b dX dY γ η = upperArc ∪ outerMeridian ∪ lowerArc := by
      rw [reroutedPath, image_union, image_union, image_image, image_image,
        ← image_upperArc_param, ← image_lowerArc_param]
      congr 1
      · congr 1
        · refine image_congr fun t ht => ?_
          have hθ : a + t * (1 - t) * dX ∈ Icc a b :=
            ⟨le_add_of_nonneg_right (hmargin t ht dX hdX).1,
              by linarith [(hmargin t ht dX hdX).2]⟩
          have hu := abs_lt.1 (hη1 (a + t * (1 - t) * dX))
          have habs : |t| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
          rw [hΘdef, Homeomorph.trans_apply,
            hΨ' _ hθ _ (abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩),
            bend_up (hη1 _) ht.1]
          refine Eq.trans ?_ (hT t habs).1
          rw [(hbX t habs).2.2.1 ht.1]
          congr 2
          rw [show a + t * (1 - t) * dX - m = t * (1 - t) * dX - β by linarith,
            show b - a = 2 * β by linarith]
          field_simp
          ring
        · refine (image_congr fun y hy => ?_).trans (image_id' _)
          rw [hΘdef, Homeomorph.trans_apply, hΨM y hy, hTM y hy]
      · refine image_congr fun t ht => ?_
        have hθ : b - t * (1 - t) * dY ∈ Icc a b :=
          ⟨by linarith [(hmargin t ht dY hdY).2],
            sub_le_self _ (hmargin t ht dY hdY).1⟩
        have hu := abs_lt.1 (hη1 (b - t * (1 - t) * dY))
        have habs : |(-t)| ≤ 1 := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
        rw [hΘdef, Homeomorph.trans_apply,
          hΨ' _ hθ _ (abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩),
          bend_down (hη1 _) ht.1]
        refine Eq.trans ?_ (hT (-t) habs).2
        rw [(hbY (-t) habs).2.2.1 (by simpa using ht.1), neg_neg]
        congr 2
        rw [show b - t * (1 - t) * dY - m = β - t * (1 - t) * dY by linarith,
          show b - a = 2 * β by linarith]
        field_simp
    rw [show ⇑(Θ.trans (S₀.trans Θ.symm)) = ⇑Θ.symm ∘ ⇑S₀ ∘ ⇑Θ from rfl, image_comp, image_comp,
      hA, hS₀i, ← hP, image_image]
    simp

end QuantumHyperbolic.BraidComplex

end
