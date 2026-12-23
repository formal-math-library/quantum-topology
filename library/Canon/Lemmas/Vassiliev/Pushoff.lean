/-
Existence of unfoldings of curves with transversal double points: the push-off.
-/
import Canon.Lemmas.Vassiliev.Perturbation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unfolding a curve with transversal double points

Let `K` be an immersion of `c` circles into a normed space whose only multiple points are `k`
transversal double points, the `j`-th one at the parameter points `br j true` and `br j false`,
and let `N j` be a vector that is linearly independent of the two velocities of `K` at the
`j`-th double point.  This file constructs a smooth family `F u`, `u ∈ ℝ ^ k`, with `F 0 = K`,
in which the coordinate `u j` controls the `j`-th double point alone: `F u` is an immersion for
every `u`, its multiple points are exactly the double points with `u j = 0`, the velocities at
the parameter points `br j b` are those of `K`, and the branch through `br j true` moves with
velocity `N j` as `u j` passes zero while the other branch stays where it is.

The family is the push-off `K + ∑ j, s (u j) • β j • N j`, where `β j` is a periodic bump function
that equals `1` at `br j true` and vanishes near the other `2k - 1` parameter points, and `s` is
a bounded reparametrisation of the line; that small parameters create no new multiple points is
the perturbation lemma `Vassiliev.Perturbation.exists_pos_forall_abs_le`.

## Main results

* `Vassiliev.Pushoff.exists_unfolding`: the family exists.
-/

open scoped ContDiff Topology
open Real Filter Set

namespace Vassiliev.Pushoff

/-! ### A periodic bump function -/

/-- A smooth `2π`-periodic function that equals `1` at the points `c + 2πm` and vanishes at all
points at distance at least `3r` from them. -/
noncomputable def bump (r c x : ℝ) : ℝ :=
  Real.smoothTransition (1 - (1 - Real.cos (x - c)) / r ^ 2)

/-- The bump has period `2π`. -/
theorem bump_add_int_mul (r c x : ℝ) (m : ℤ) : bump r c (x + m * (2 * π)) = bump r c x := by
  unfold bump
  have : x + m * (2 * π) - c = (x - c) + m * (2 * π) := by ring
  rw [this, Real.cos_add_int_mul_two_pi]

/-- The bump equals `1` at its centre. -/
theorem bump_center (r c : ℝ) : bump r c c = 1 := by
  unfold bump
  simp [Real.smoothTransition.one]

/-- The bump is smooth. -/
theorem contDiff_bump (r c : ℝ) : ContDiff ℝ ∞ (bump r c) := by
  unfold bump
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.sub (Real.contDiff_cos.comp
      (contDiff_id.sub contDiff_const))).div_const _))

/-- The bump is differentiable. -/
theorem differentiable_bump (r c : ℝ) : Differentiable ℝ (bump r c) :=
  (contDiff_bump r c).differentiable (by simp)

/-- The bump vanishes away from the points `c + 2πm`. -/
theorem bump_eq_zero {r c x : ℝ} (hr : 0 < r) (h : ∀ m : ℤ, 3 * r ≤ |x - c - m * (2 * π)|) :
    bump r c x = 0 := by
  unfold bump
  apply Real.smoothTransition.zero_of_nonpos
  obtain ⟨m, hm⟩ : ∃ m : ℤ, |x - c - m * (2 * π)| ≤ π := by
    refine ⟨round ((x - c) / (2 * π)), ?_⟩
    have h1 := abs_sub_round ((x - c) / (2 * π))
    have hpi : 0 < 2 * π := by positivity
    have h2 : x - c - round ((x - c) / (2 * π)) * (2 * π) =
        ((x - c) / (2 * π) - round ((x - c) / (2 * π))) * (2 * π) := by
      field_simp
    rw [h2, abs_mul, abs_of_pos hpi]
    nlinarith [abs_nonneg ((x - c) / (2 * π) - round ((x - c) / (2 * π)))]
  have hcos : Real.cos (x - c) = Real.cos (x - c - m * (2 * π)) := by
    rw [Real.cos_sub_int_mul_two_pi]
  have h3 := Real.cos_le_one_sub_mul_cos_sq hm
  have h4 := h m
  have hpi3 : π ^ 2 < 18 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  have hpos : 0 < π ^ 2 := by positivity
  have hy : (3 * r) ^ 2 ≤ (x - c - m * (2 * π)) ^ 2 := by
    rw [← sq_abs (x - c - m * (2 * π))]
    exact pow_le_pow_left₀ (by positivity) h4 2
  rw [sub_nonpos, hcos, le_div_iff₀ (by positivity)]
  have h5 : r ^ 2 ≤ 2 / π ^ 2 * (x - c - m * (2 * π)) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    nlinarith
  linarith

/-- The derivative of the bump vanishes away from the points `c + 2πm`. -/
theorem deriv_bump_eq_zero {r c x : ℝ} (hr : 0 < r)
    (h : ∀ m : ℤ, 4 * r ≤ |x - c - m * (2 * π)|) : deriv (bump r c) x = 0 := by
  have : bump r c =ᶠ[𝓝 x] fun _ => 0 := by
    have hball : Metric.ball x r ∈ 𝓝 x := Metric.ball_mem_nhds x hr
    filter_upwards [hball] with y hy
    apply bump_eq_zero hr
    intro m
    have h1 := h m
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have h2 : |x - c - m * (2 * π)| ≤ |y - c - m * (2 * π)| + |y - x| := by
      have : x - c - m * (2 * π) = (y - c - m * (2 * π)) - (y - x) := by ring
      rw [this]
      exact abs_sub _ _
    linarith
  rw [this.deriv_eq]
  simp

/-- The derivative of the bump vanishes at its centre. -/
theorem deriv_bump_center (r c : ℝ) : deriv (bump r c) c = 0 := by
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x - c)) 0 c := by
    have h2 := ((hasDerivAt_id' c).sub_const c).cos
    simpa using h2
  have h1 : HasDerivAt (fun x : ℝ => 1 - (1 - Real.cos (x - c)) / r ^ 2) 0 c := by
    have h3 := ((hcos.const_sub 1).div_const (r ^ 2)).const_sub 1
    simpa using h3
  have h5 : DifferentiableAt ℝ Real.smoothTransition (1 - (1 - Real.cos (c - c)) / r ^ 2) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _
  have h6 := h5.hasDerivAt.comp c h1
  have h7 : HasDerivAt (bump r c) 0 c := by
    have h8 : bump r c =
        Real.smoothTransition ∘ fun x : ℝ => 1 - (1 - Real.cos (x - c)) / r ^ 2 := rfl
    rw [h8]
    simpa using h6
  exact h7.deriv

/-! ### A bounded reparametrisation of the line -/

/-- The function `x ↦ x / (1 + x² / c²)`: smooth, bounded by `c / 2`, zero only at zero, with
derivative `1` at zero. -/
noncomputable def squash (c x : ℝ) : ℝ := x / (1 + x ^ 2 / c ^ 2)

/-- The reparametrisation fixes zero. -/
theorem squash_zero (c : ℝ) : squash c 0 = 0 := by simp [squash]

/-- The reparametrisation vanishes only at zero. -/
theorem squash_eq_zero_iff {c x : ℝ} : squash c x = 0 ↔ x = 0 := by
  have h : 1 + x ^ 2 / c ^ 2 ≠ 0 := by positivity
  simp [squash, h]

/-- The reparametrisation is bounded by `c / 2`. -/
theorem abs_squash_le {c : ℝ} (hc : 0 < c) (x : ℝ) : |squash c x| ≤ c / 2 := by
  have h : 0 < 1 + x ^ 2 / c ^ 2 := by positivity
  rw [squash, abs_div, abs_of_pos h, div_le_iff₀ h]
  have h1 : c / 2 * (1 + x ^ 2 / c ^ 2) = (c ^ 2 + x ^ 2) / (2 * c) := by
    field_simp
  rw [h1, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (|x| - c), sq_abs x, abs_nonneg x]

/-- The reparametrisation is smooth. -/
theorem contDiff_squash (c : ℝ) : ContDiff ℝ ∞ (squash c) := by
  unfold squash
  exact contDiff_id.div (contDiff_const.add ((contDiff_id.pow 2).div_const _))
    fun x => by positivity

/-- The reparametrisation has derivative `1` at zero. -/
theorem hasDerivAt_squash_zero (c : ℝ) : HasDerivAt (squash c) 1 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / c ^ 2) 0 0 := by
    have := (((hasDerivAt_id' (0 : ℝ)).pow 2).div_const (c ^ 2)).const_add 1
    simpa using this
  have h2 : HasDerivAt (fun x : ℝ => x / (1 + x ^ 2 / c ^ 2))
      ((1 * (1 + (0 : ℝ) ^ 2 / c ^ 2) - 0 * 0) / (1 + (0 : ℝ) ^ 2 / c ^ 2) ^ 2) 0 :=
    (hasDerivAt_id' (0 : ℝ)).fun_div h1 (by simp)
  have h3 : (1 * (1 + (0 : ℝ) ^ 2 / c ^ 2) - 0 * 0) / (1 + (0 : ℝ) ^ 2 / c ^ 2) ^ 2 = 1 := by
    simp
  rw [h3] at h2
  exact h2

/-! ### The push-off -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c k : ℕ}

/-- The push-off of the curves `K`: around the parameter point `a l` the curve is moved by
`u l` times a bump function of radius about `3r` in the direction `N l`. -/
noncomputable def pushoff (K : Fin c → ℝ → E) (a : Fin k → Fin c × ℝ) (N : Fin k → E) (r : ℝ)
    (u : Fin k → ℝ) (i : Fin c) (t : ℝ) : E :=
  K i t + ∑ l, (if (a l).1 = i then u l * bump r (a l).2 t else 0) • N l

/-- The push-off with all parameters zero is the given curve. -/
theorem pushoff_zero (K : Fin c → ℝ → E) (a : Fin k → Fin c × ℝ) (N : Fin k → E) (r : ℝ) :
    pushoff K a N r 0 = K := by
  funext i t
  simp [pushoff]

/-- The push-off of periodic curves is periodic. -/
theorem pushoff_add_two_pi {K : Fin c → ℝ → E} (hper : ∀ i, Function.Periodic (K i) (2 * π))
    (a : Fin k → Fin c × ℝ) (N : Fin k → E) (r : ℝ) (u : Fin k → ℝ) (i : Fin c) (t : ℝ) :
    pushoff K a N r u i (t + 2 * π) = pushoff K a N r u i t := by
  unfold pushoff
  have h : ∀ l, bump r (a l).2 (t + 2 * π) = bump r (a l).2 t := fun l => by
    simpa using bump_add_int_mul r (a l).2 t 1
  simp only [h]
  rw [hper i t]

/-- The push-off is smooth in the deformation parameters and the parameter of the curve. -/
theorem contDiff_pushoff {K : Fin c → ℝ → E} (hK : ∀ i, ContDiff ℝ ∞ (K i))
    (a : Fin k → Fin c × ℝ) (N : Fin k → E) (r : ℝ) (i : Fin c) :
    ContDiff ℝ ∞ (fun p : (Fin k → ℝ) × ℝ => pushoff K a N r p.1 i p.2) := by
  unfold pushoff
  refine ((hK i).comp contDiff_snd).add (ContDiff.sum fun l _ => ?_)
  refine ContDiff.smul ?_ contDiff_const
  by_cases h : (a l).1 = i
  · simp only [h, if_true]
    exact ((contDiff_apply ℝ ℝ l).comp contDiff_fst).mul
      ((contDiff_bump r (a l).2).comp contDiff_snd)
  · simp only [h, if_false]
    exact contDiff_const

/-- The velocity of the push-off. -/
theorem hasDerivAt_pushoff {K : Fin c → ℝ → E} (hK : ∀ i, ContDiff ℝ ∞ (K i))
    (a : Fin k → Fin c × ℝ) (N : Fin k → E) (r : ℝ) (u : Fin k → ℝ) (i : Fin c) (t : ℝ) :
    HasDerivAt (pushoff K a N r u i)
      (deriv (K i) t +
        ∑ l, (if (a l).1 = i then u l * deriv (bump r (a l).2) t else 0) • N l) t := by
  have h1 : HasDerivAt (K i) (deriv (K i) t) t :=
    (((hK i).differentiable (by simp)) t).hasDerivAt
  have h2 : HasDerivAt (fun t => ∑ l, (if (a l).1 = i then u l * bump r (a l).2 t else 0) • N l)
      (∑ l, (if (a l).1 = i then u l * deriv (bump r (a l).2) t else 0) • N l) t := by
    refine HasDerivAt.fun_sum fun l _ => HasDerivAt.smul_const ?_ (N l)
    by_cases h : (a l).1 = i
    · simp only [h, if_true]
      exact ((differentiable_bump r (a l).2) t).hasDerivAt.const_mul (u l)
    · simp only [h, if_false]
      exact hasDerivAt_const t 0
  exact h1.add h2

/-! ### Separation of finitely many points of the circles -/

/-- A real number that is not an integer multiple of `2π` has positive distance from the set of
these multiples. -/
theorem exists_pos_le_abs_sub_int_mul {x : ℝ} (h : ∀ m : ℤ, x ≠ m * (2 * π)) :
    ∃ ε > 0, ∀ m : ℤ, ε ≤ |x - m * (2 * π)| := by
  have hpi : 0 < 2 * π := by positivity
  have h1 : |x - round (x / (2 * π)) * (2 * π)| ≤ π := by
    have h1 := abs_sub_round (x / (2 * π))
    have h2 : x - round (x / (2 * π)) * (2 * π) =
        (x / (2 * π) - round (x / (2 * π))) * (2 * π) := by field_simp
    rw [h2, abs_mul, abs_of_pos hpi]
    nlinarith [abs_nonneg (x / (2 * π) - round (x / (2 * π)))]
  have h0 : 0 < |x - round (x / (2 * π)) * (2 * π)| :=
    abs_pos.2 (sub_ne_zero.2 (h (round (x / (2 * π)))))
  refine ⟨min π |x - round (x / (2 * π)) * (2 * π)|, lt_min Real.pi_pos h0, fun m => ?_⟩
  by_cases hm : m = round (x / (2 * π))
  · subst hm
    exact min_le_right _ _
  · have h3 : (1 : ℝ) ≤ |(m : ℝ) - round (x / (2 * π))| := by
      have : (1 : ℤ) ≤ |m - round (x / (2 * π))| := Int.one_le_abs (sub_ne_zero.2 hm)
      exact_mod_cast this
    have h5 : |((m : ℝ) - round (x / (2 * π))) * (2 * π)| ≤
        |x - round (x / (2 * π)) * (2 * π)| + |x - m * (2 * π)| := by
      have : ((m : ℝ) - round (x / (2 * π))) * (2 * π) =
          (x - round (x / (2 * π)) * (2 * π)) - (x - m * (2 * π)) := by ring
      rw [this]
      exact abs_sub _ _
    rw [abs_mul, abs_of_pos hpi] at h5
    have h6 : π ≤ |x - m * (2 * π)| := by nlinarith
    exact le_trans (min_le_left _ _) h6

/-- Finitely many pairwise distinct points of the circles are separated by a positive
distance. -/
theorem exists_pos_separation {ι : Type*} [Finite ι] {c : ℕ} (z : ι → Fin c × ℝ)
    (hz : ∀ x y, ((z x).1 = (z y).1 ∧ ∃ m : ℤ, (z x).2 - (z y).2 = m * (2 * π)) → x = y) :
    ∃ r > 0, ∀ x y, x ≠ y → (z x).1 = (z y).1 → ∀ m : ℤ, r ≤ |(z x).2 - (z y).2 - m * (2 * π)| := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ x y, ∃ ε > 0, x ≠ y → (z x).1 = (z y).1 →
      ∀ m : ℤ, ε ≤ |(z x).2 - (z y).2 - m * (2 * π)| := by
    intro x y
    by_cases hxy : x ≠ y ∧ (z x).1 = (z y).1
    · obtain ⟨ε, hε, hε'⟩ := exists_pos_le_abs_sub_int_mul (x := (z x).2 - (z y).2)
        fun m hm => hxy.1 (hz x y ⟨hxy.2, m, hm⟩)
      exact ⟨ε, hε, fun _ _ => hε'⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hxy⟩
  choose ε hε hε' using h
  have hsum : ∀ x y, (ε x y)⁻¹ ≤ ∑ x', ∑ y', (ε x' y')⁻¹ := by
    intro x y
    calc (ε x y)⁻¹ ≤ ∑ y', (ε x y')⁻¹ :=
          Finset.single_le_sum (f := fun y' => (ε x y')⁻¹)
            (fun y' _ => (inv_pos.2 (hε x y')).le) (Finset.mem_univ y)
      _ ≤ ∑ x', ∑ y', (ε x' y')⁻¹ :=
          Finset.single_le_sum (f := fun x' => ∑ y', (ε x' y')⁻¹)
            (fun x' _ => Finset.sum_nonneg fun y' _ => (inv_pos.2 (hε x' y')).le)
            (Finset.mem_univ x)
  have hS : 0 ≤ ∑ x', ∑ y', (ε x' y')⁻¹ :=
    Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun y' _ => (inv_pos.2 (hε x' y')).le
  refine ⟨(1 + ∑ x', ∑ y', (ε x' y')⁻¹)⁻¹, by positivity, fun x y hxy hc m => ?_⟩
  refine le_trans ?_ (hε' x y hxy hc m)
  rw [inv_le_comm₀ (by positivity) (hε x y)]
  linarith [hsum x y]

/-! ### The push-off at the double points -/

variable {K : Fin c → ℝ → E} {br : Fin k → Bool → Fin c × ℝ} {r : ℝ}

/-- At the parameter points of the double points the push-off centred at the points
`br l true` moves only the point `br j true`, by `u j • N j`. -/
theorem pushoff_branch (hr : 0 < r)
    (hsep : ∀ x y : Fin k × Bool, x ≠ y → (br x.1 x.2).1 = (br y.1 y.2).1 →
      ∀ m : ℤ, 4 * r ≤ |(br x.1 x.2).2 - (br y.1 y.2).2 - m * (2 * π)|)
    (N : Fin k → E) (u : Fin k → ℝ) (j : Fin k) (b : Bool) :
    pushoff K (fun l => br l true) N r u (br j b).1 (br j b).2 =
      K (br j b).1 (br j b).2 + (if b then u j else 0) • N j := by
  have hz : ∀ l, (l, true) ≠ (j, b) →
      (if (br l true).1 = (br j b).1 then u l * bump r (br l true).2 (br j b).2 else 0) = 0 := by
    intro l hl
    split_ifs with hc
    · rw [bump_eq_zero hr fun m => ?_, mul_zero]
      have := hsep (j, b) (l, true) (Ne.symm hl) hc.symm m
      linarith
    · rfl
  unfold pushoff
  congr 1
  rw [Finset.sum_eq_single j]
  · cases b
    · rw [hz j (by simp)]
      simp
    · simp [bump_center]
  · intro l _ hl
    rw [hz l (by simp [hl]), zero_smul]
  · simp

/-- At the parameter points of the double points the push-off has the velocity of the given
curve. -/
theorem deriv_pushoff_branch (hK : ∀ i, ContDiff ℝ ∞ (K i)) (hr : 0 < r)
    (hsep : ∀ x y : Fin k × Bool, x ≠ y → (br x.1 x.2).1 = (br y.1 y.2).1 →
      ∀ m : ℤ, 4 * r ≤ |(br x.1 x.2).2 - (br y.1 y.2).2 - m * (2 * π)|)
    (N : Fin k → E) (u : Fin k → ℝ) (j : Fin k) (b : Bool) :
    deriv (pushoff K (fun l => br l true) N r u (br j b).1) (br j b).2 =
      deriv (K (br j b).1) (br j b).2 := by
  have hz : ∀ l, (if (br l true).1 = (br j b).1 then
      u l * deriv (bump r (br l true).2) (br j b).2 else 0) = 0 := by
    intro l
    split_ifs with hc
    · by_cases hl : (l, true) = (j, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hl
        rw [deriv_bump_center, mul_zero]
      · rw [deriv_bump_eq_zero hr fun m => ?_, mul_zero]
        exact hsep (j, b) (l, true) (Ne.symm hl) hc.symm m
    · rfl
  rw [(hasDerivAt_pushoff hK (fun l => br l true) N r u (br j b).1 (br j b).2).deriv]
  simp only [hz, zero_smul, Finset.sum_const_zero, add_zero]

/-! ### Existence of unfoldings -/

/-- **Existence of unfoldings.**  Let `K` be a smooth immersion of `c` circles (each the line
modulo `2π`) into a normed space whose only multiple points are `k` double points, the `j`-th
one at the two distinct parameter points `br j true` and `br j false`, and let `N j` be linearly
independent of the two velocities of `K` at the `j`-th double point.  Then there is a smooth
family `F u`, `u ∈ ℝ ^ k`, of immersions with `F 0 = K` such that two parameter points have the
same image under `F u` exactly when they are the same point of the circles or the two parameter
points of a double point with `u j = 0`; moreover at the parameter points `br j b` every `F u`
has the velocity of `K`, and as `u j` varies the point of `F u` at `br j true` moves with
velocity `N j` through `u j = 0`, while the point at `br j false` does not move. -/
theorem exists_unfolding {N : Fin k → E} (hK : ∀ i, ContDiff ℝ ∞ (K i))
    (himm : ∀ i t, deriv (K i) t ≠ 0)
    (heq : ∀ p q : Fin c × ℝ, K p.1 p.2 = K q.1 q.2 ↔
      (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
        ∃ j b, (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * π)) ∧
          q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * π))
    (hbr : ∀ j b j' b', ((br j b).1 = (br j' b').1 ∧
      ∃ m : ℤ, (br j b).2 - (br j' b').2 = m * (2 * π)) → j = j' ∧ b = b')
    (hN : ∀ j, LinearIndependent ℝ ![deriv (K (br j true).1) (br j true).2,
      deriv (K (br j false).1) (br j false).2, N j]) :
    ∃ F : (Fin k → ℝ) → Fin c → ℝ → E,
      (∀ i, ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => F x.1 i x.2) ∧
      (∀ i t, F 0 i t = K i t) ∧
      (∀ u i t, deriv (F u i) t ≠ 0) ∧
      (∀ (u : Fin k → ℝ) (p q : Fin c × ℝ), F u p.1 p.2 = F u q.1 q.2 ↔
        (p.1 = q.1 ∧ ∃ m : ℤ, p.2 - q.2 = m * (2 * π)) ∨
          ∃ j b, u j = 0 ∧ (p.1 = (br j b).1 ∧ ∃ m : ℤ, p.2 - (br j b).2 = m * (2 * π)) ∧
            q.1 = (br j !b).1 ∧ ∃ m : ℤ, q.2 - (br j !b).2 = m * (2 * π)) ∧
      ∀ (u : Fin k → ℝ) (j : Fin k),
        (∀ b, deriv (F u (br j b).1) (br j b).2 = deriv (K (br j b).1) (br j b).2) ∧
        deriv (fun s => F (Function.update u j s) (br j true).1 (br j true).2) 0 = N j ∧
        deriv (fun s => F (Function.update u j s) (br j false).1 (br j false).2) 0 = 0 := by
  -- periodicity of `K`
  have hper : ∀ i, Function.Periodic (K i) (2 * π) := fun i t =>
    (heq (i, t + 2 * π) (i, t)).2 (Or.inl ⟨rfl, 1, by simp⟩)
  -- a radius separating the parameter points of the double points
  obtain ⟨r4, hr4, hsep4⟩ := exists_pos_separation (fun x : Fin k × Bool => br x.1 x.2)
    fun x y h => Prod.ext (hbr x.1 x.2 y.1 y.2 h).1 (hbr x.1 x.2 y.1 y.2 h).2
  have hr : 0 < r4 / 4 := by positivity
  have hsep : ∀ x y : Fin k × Bool, x ≠ y → (br x.1 x.2).1 = (br y.1 y.2).1 →
      ∀ m : ℤ, 4 * (r4 / 4) ≤ |(br x.1 x.2).2 - (br y.1 y.2).2 - m * (2 * π)| := by
    intro x y hxy hc m
    have := hsep4 x y hxy hc m
    linarith
  set X : (Fin k → ℝ) → Fin c → ℝ → E := pushoff K (fun l => br l true) N (r4 / 4) with hXdef
  have hXbr : ∀ (u : Fin k → ℝ) (j : Fin k) (b : Bool),
      X u (br j b).1 (br j b).2 = K (br j b).1 (br j b).2 + (if b then u j else 0) • N j :=
    pushoff_branch hr hsep N
  have hdXbr : ∀ (u : Fin k → ℝ) (j : Fin k) (b : Bool),
      deriv (X u (br j b).1) (br j b).2 = deriv (K (br j b).1) (br j b).2 :=
    deriv_pushoff_branch hK hr hsep N
  have hX0 : X 0 = K := pushoff_zero K _ N _
  have hdbl : ∀ j, K (br j true).1 (br j true).2 = K (br j false).1 (br j false).2 := fun j =>
    (heq _ _).2 (Or.inr ⟨j, true, ⟨rfl, 0, by simp⟩, rfl, 0, by simp⟩)
  -- the perturbation lemma
  obtain ⟨δ, hδ, H⟩ := Perturbation.exists_pos_forall_abs_le
    (X := fun (_ : ℝ) u => X u) (T := {0}) (br := br)
    (fun i => ((contDiff_pushoff hK _ N _ i).comp contDiff_snd).of_le (by simp))
    (fun _ u i t => pushoff_add_two_pi hper _ N _ u i t) isCompact_singleton
    (fun _ _ i t => by rw [hX0]; exact himm i t)
    (fun _ _ p q h => by rw [hX0] at h; exact (heq p q).1 h)
    (Filter.Eventually.of_forall fun u _ _ j hj => by
      rw [hXbr, hXbr, hj, hdbl j]
      simp)
    (fun _ _ j => by
      have h1 : deriv (fun x => X (Function.update 0 j x) (br j true).1 (br j true).2) 0 = N j := by
        have e : (fun x => X (Function.update 0 j x) (br j true).1 (br j true).2) =
            fun x : ℝ => K (br j true).1 (br j true).2 + x • N j := by
          funext x
          rw [hXbr]
          simp
        rw [e]
        have := ((hasDerivAt_id (0 : ℝ)).smul_const (N j)).const_add
          (K (br j true).1 (br j true).2)
        simpa using this.deriv
      have h2 : deriv (fun x => X (Function.update 0 j x) (br j false).1 (br j false).2) 0 = 0 := by
        have e : (fun x => X (Function.update 0 j x) (br j false).1 (br j false).2) =
            fun _ : ℝ => K (br j false).1 (br j false).2 := by
          funext x
          rw [hXbr]
          simp
        rw [e]
        simp
      rw [h1, h2, sub_zero, hX0]
      exact hN j)
  -- the family, reparametrised so that all parameters are allowed
  have hsq : ∀ (u : Fin k → ℝ) (j : Fin k), |squash (2 * δ) (u j)| ≤ δ := fun u j => by
    have := abs_squash_le (c := 2 * δ) (by positivity) (u j)
    linarith
  refine ⟨fun u => X fun l => squash (2 * δ) (u l), fun i => ?_, fun i t => ?_, fun u i t => ?_,
    fun u p q => ?_, fun u j => ⟨fun b => ?_, ?_, ?_⟩⟩
  · exact (contDiff_pushoff hK _ N _ i).comp (ContDiff.prodMk
      (contDiff_pi.2 fun l => (contDiff_squash _).comp ((contDiff_apply ℝ ℝ l).comp contDiff_fst))
      contDiff_snd)
  · have e : (fun l => squash (2 * δ) ((0 : Fin k → ℝ) l)) = 0 := by
      funext l
      simp [squash_zero]
    show X (fun l => squash (2 * δ) ((0 : Fin k → ℝ) l)) i t = K i t
    rw [e, hX0]
  · exact (H _ (hsq u) 0 rfl).1 i t
  · have := (H _ (hsq u) 0 rfl).2.1 p q
    simpa only [squash_eq_zero_iff] using this
  · exact hdXbr _ j b
  · have e : (fun s => X (fun l => squash (2 * δ) (Function.update u j s l)) (br j true).1
        (br j true).2) = fun s : ℝ => K (br j true).1 (br j true).2 + squash (2 * δ) s • N j := by
      funext s
      rw [hXbr]
      simp
    rw [e]
    have := ((hasDerivAt_squash_zero (2 * δ)).smul_const (N j)).const_add
      (K (br j true).1 (br j true).2)
    simpa using this.deriv
  · have e : (fun s => X (fun l => squash (2 * δ) (Function.update u j s l)) (br j false).1
        (br j false).2) = fun _ : ℝ => K (br j false).1 (br j false).2 := by
      funext s
      rw [hXbr]
      simp
    rw [e]
    simp

end Vassiliev.Pushoff
