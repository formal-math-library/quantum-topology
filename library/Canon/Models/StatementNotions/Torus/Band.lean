/-
Thick tori in `ℝ⁴`, and the long barrel that a neck leaves of their core torus.
-/
import Canon.Lemmas.Lasagna.Twist.Neck.Models
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls

/-!
# Thick tori

A thick torus is an oriented embedding of a solid tube, closed up with the period `2π` along its
axis.  The round torus in it is the tube of a neck together with the middle of a long barrel.

## Main definitions and results

* `StatementNotions.IsThickTorus`: thick tori.
* `StatementNotions.IsThickTorus.exists_ball`: balls in them.
* `StatementNotions.long_iff`: near either end the long barrel is a short one.
* `StatementNotions.IsThickTorus.fold`: the torus and the barrel inside and outside the neck.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Lasagna Lasagna.TubeNeck Metric Set Function Filter

noncomputable section

namespace StatementNotions

/-- The solid tube about the axis. -/
def thick : Set Space := {x | x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9}

theorem isOpen_thick : IsOpen thick := isOpen_lt (by fun_prop) continuous_const

/-- The period of a thick torus. -/
def turn : Space := (2 * Real.pi) • axis

theorem turn_apply : turn 0 = 2 * Real.pi ∧ turn 1 = 0 ∧ turn 2 = 0 ∧ turn 3 = 0 := by
  simp [turn, axis]

/-- **A thick torus**: an oriented embedding of the solid tube, but for the period `2π` along the
axis. -/
structure IsThickTorus (q : Space → Space) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ q
  /-- It has the period `2π` along the axis. -/
  periodic : Periodic q turn
  /-- It is injective but for the period. -/
  injective : ∀ x ∈ thick, ∀ y ∈ thick, q x = q y → ∃ n : ℤ, x = y + n • turn
  /-- It preserves orientation. -/
  preservesAt : ∀ x ∈ thick,
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) q x

/-- The part of the tube of length `2π` about a point of the axis. -/
def window (a : ℝ) : Set Space := {x | x ∈ thick ∧ |x 0 - a| < Real.pi}

theorem isOpen_window (a : ℝ) : IsOpen (window a) :=
  isOpen_thick.inter (isOpen_lt (f := fun x : Space => |x 0 - a|) (by fun_prop) continuous_const)

theorem zsmul_turn_apply (n : ℤ) (i : Fin 4) : (n • turn) i = n * turn i := by
  rw [← Int.cast_smul_eq_zsmul ℝ n turn]
  simp

namespace IsThickTorus

variable {q : Space → Space} (hq : IsThickTorus q)
include hq

theorem injOn_window (a : ℝ) : InjOn q (window a) := by
  intro x hx y hy e
  obtain ⟨n, rfl⟩ := hq.injective x hx.1 y hy.1 e
  have h1 := abs_lt.1 hx.2
  have h2 := abs_lt.1 hy.2
  have e0 : (y + n • turn) 0 = y 0 + n * (2 * Real.pi) := by
    rw [PiLp.add_apply, zsmul_turn_apply, turn_apply.1]
  rw [e0] at h1
  have hπ := Real.pi_pos
  have h3 : (n : ℝ) < 1 := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : (-1 : ℝ) < n := by nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  obtain rfl : n = 0 := by omega
  simp

/-- **Balls in a thick torus.** -/
theorem exists_ball (a : ℝ) (B : Ball (Manifold.Orientation.euclidean 4))
    (hB : B.image ⊆ window a) :
    ∃ b : Ball (Manifold.Orientation.euclidean 4), b.toFun = q ∘ B.toFun :=
  Ball.exists_comp (isOpen_window a) hq.contDiff.contMDiff.contMDiffOn (hq.injOn_window a)
    (fun x hx => hq.preservesAt x hx.1) (fun _ _ => BoundarylessManifold.isInteriorPoint) B hB

end IsThickTorus

/-- Half the length of the cylinder that a neck leaves of the torus. -/
def longHalf : ℝ := Real.pi - 4 / 5

theorem longHalf_nonneg : 0 ≤ longHalf := by
  have := Real.pi_gt_three
  unfold longHalf
  linarith

/-- Positive bases depend on the place in the cross section and on the slope. -/
theorem isBarrelBasis_congr {l l' : ℝ} {x y u v : Space} (h1 : x 1 = y 1) (h2 : x 2 = y 2)
    (hd : deriv (profile l) (x 0) = deriv (profile l') (y 0)) :
    IsBarrelBasis l x u v ↔ IsBarrelBasis l' y u v := by
  have e : outward l x = outward l' y := by simp only [outward, h1, h2, hd]
  rw [IsBarrelBasis, IsBarrelBasis, e]

/-- Before the middle of the short barrel the long one has its profile. -/
theorem profile_long {b : Bool} {t : ℝ} (ht : sideSign b * t ≤ 4 / 5) :
    profile longHalf (t - sideSign b * Real.pi) = profile 0 (t - sideSign b * (4 / 5)) := by
  have hπ := Real.pi_gt_three
  have e1 : |t - sideSign b * Real.pi| = Real.pi - sideSign b * t := by
    rcases sideSign_cases b with h | h <;> rw [h] at ht ⊢
    · rw [one_mul] at ht ⊢; rw [one_mul, abs_of_neg (by linarith)]; ring
    · rw [neg_one_mul] at ht ⊢; rw [neg_one_mul, abs_of_pos (by linarith)]; ring
  have e2 : |t - sideSign b * (4 / 5)| = 4 / 5 - sideSign b * t := by
    rcases sideSign_cases b with h | h <;> rw [h] at ht ⊢
    · rw [one_mul] at ht ⊢; rw [one_mul, abs_of_nonpos (by linarith)]; ring
    · rw [neg_one_mul] at ht ⊢; rw [neg_one_mul, abs_of_nonneg (by linarith)]; ring
  rw [profile_eq_abs longHalf_nonneg, profile_eq_abs le_rfl, e1, e2, longHalf]
  ring_nf

theorem deriv_profile_long {b : Bool} {t : ℝ} (ht : sideSign b * t ≤ 4 / 5) :
    deriv (profile longHalf) (t - sideSign b * Real.pi) =
      deriv (profile 0) (t - sideSign b * (4 / 5)) := by
  have hπ := Real.pi_gt_three
  rcases ht.lt_or_eq with h | h
  · rw [← deriv_comp_sub_const, ← deriv_comp_sub_const]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt (continuous_const.mul continuous_id) continuous_const).mem_nhds h]
      with s hs using profile_long (le_of_lt hs)
  · have e : t = sideSign b * (4 / 5) := by
      rcases sideSign_cases b with hb | hb <;> rw [hb] at h ⊢ <;> linarith
    rw [e, sub_self, deriv_profile_eq_zero le_rfl (by simp),
      deriv_profile_eq_zero longHalf_nonneg]
    rcases sideSign_cases b with hb | hb <;> rw [hb, longHalf, abs_le] <;> constructor <;> linarith

/-- **Near either end the long barrel is a short one**, with the same positive bases. -/
theorem long_iff {b : Bool} {x : Space} (ht : sideSign b * x 0 ≤ 4 / 5) :
    (x - (sideSign b * Real.pi) • axis ∈ barrel longHalf ↔ x ∈ sideBarrel b) ∧
      ∀ u v, IsBarrelBasis longHalf (x - (sideSign b * Real.pi) • axis) u v ↔
        IsBarrelBasis 0 (x - (sideSign b * (4 / 5)) • axis) u v := by
  obtain ⟨a0, a1, a2, a3⟩ := axis_apply
  refine ⟨?_, fun u v => isBarrelBasis_congr (by simp [a1]) (by simp [a2])
    (by simpa [a0] using deriv_profile_long ht)⟩
  rw [mem_sideBarrel_iff]
  have e := profile_long ht
  simp only [barrel, mem_ofPred_eq, PiLp.sub_apply, PiLp.smul_apply, a0, a1, a2, a3, smul_eq_mul,
    mul_zero, sub_zero, mul_one, e]

/-- A point of the tube with its height moved by the period. -/
theorem add_zsmul_turn_apply (x : Space) (n : ℤ) :
    (x + n • turn) 0 = x 0 + n * (2 * Real.pi) ∧ (x + n • turn) 1 = x 1 ∧
      (x + n • turn) 2 = x 2 ∧ (x + n • turn) 3 = x 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := turn_apply
  simp only [PiLp.add_apply, zsmul_turn_apply, h0, h1, h2, h3, mul_zero, add_zero, and_self]

theorem norm_sq_space (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

theorem closedBall_subset_thick : closedBall (0 : Space) 1 ⊆ thick := fun x hx => by
  have h := norm_sq_space x
  have h1 := mem_closedBall_zero_iff.1 hx
  show x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9
  nlinarith [norm_nonneg x, sq_nonneg (x 0)]

/-- The heights, the cross sections and the cylinder of the long barrel about the middle of the
period. -/
theorem long_bounds {x : Space} (hx : x - Real.pi • axis ∈ barrel longHalf) :
    x ∈ thick ∧ 3 / 10 ≤ x 0 ∧ x 0 ≤ 2 * Real.pi - 3 / 10 ∧ x 3 = 0 ∧
      x 1 ^ 2 + x 2 ^ 2 ≤ 9 / 25 ∧
      (4 / 5 ≤ x 0 → x 0 ≤ 2 * Real.pi - 4 / 5 → x 1 ^ 2 + x 2 ^ 2 = 9 / 25) := by
  obtain ⟨a0, a1, a2, a3⟩ := axis_apply
  have h := abs_le.1 (abs_le_of_mem_barrel longHalf_nonneg hx)
  obtain ⟨h3, hp⟩ := hx
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a0, a1, a2, a3, mul_zero, sub_zero,
    mul_one] at h h3 hp
  have hle := profile_le longHalf (x 0 - Real.pi)
  rw [longHalf] at h
  refine ⟨?_, by linarith, by linarith, h3, hp.trans_le hle, fun h1 h2 => hp.trans
    (profile_of_abs_le longHalf_nonneg ?_)⟩
  · show x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9
    rw [h3]
    linarith
  · rw [longHalf, abs_le]
    constructor <;> linarith

/-- **The torus and the long barrel inside and outside the neck.**  The data `F x v` over the
thick torus are its points, bases or framing vectors; those of the torus are given by `R` and those
of the barrel by `B`. -/
theorem IsThickTorus.fold {q : Space → Space} (hq : IsThickTorus q) {V Y : Type*}
    {F : Space → V → Y} {pr : Y → Space} (hpr : ∀ x v, pr (F x v) = q x)
    (hF : ∀ v, Periodic (F · v) turn) {S₁ : Set Y} (hS₁ : ∀ y ∈ S₁, pr y ∉ q '' thick)
    {R B : Space → V → Prop} (hR : ∀ x v, R x v → x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 = 9 / 25)
    (hRt : ∀ v, Periodic (R · v) turn)
    (hB : ∀ x v, B x v → x - Real.pi • axis ∈ barrel longHalf)
    (hBR : ∀ x v, 4 / 5 ≤ x 0 → x 0 ≤ 2 * Real.pi - 4 / 5 → (B x v ↔ R x v)) :
    {y | y ∈ S₁ ∪ {y | ∃ x v, R x v ∧ F x v = y} ∧ pr y ∈ q '' closedBall 0 1} =
        {y | ∃ x v, R x v ∧ |x 0| ≤ 4 / 5 ∧ F x v = y} ∧
      {y | y ∈ S₁ ∪ {y | ∃ x v, B x v ∧ F x v = y} ∧ pr y ∈ q '' closedBall 0 1} =
        {y | ∃ x v, (B x v ∨ B (x + turn) v) ∧ |x 0| ≤ 4 / 5 ∧ F x v = y} ∧
      {y | y ∈ S₁ ∪ {y | ∃ x v, R x v ∧ F x v = y} ∧ pr y ∉ q '' ball 0 1} =
        {y | y ∈ S₁ ∪ {y | ∃ x v, B x v ∧ F x v = y} ∧ pr y ∉ q '' ball 0 1} := by
  have hπ := Real.pi_gt_three
  have hFn : ∀ x v (n : ℤ), F (x + n • turn) v = F x v := fun x v n => (hF v).zsmul n x
  have hRn : ∀ x v (n : ℤ), R (x + n • turn) v = R x v := fun x v n => (hRt v).zsmul n x
  have hqn : ∀ x (n : ℤ), q (x + n • turn) = q x := fun x n => hq.periodic.zsmul n x
  have hthick : ∀ x v, R x v → x ∈ thick := fun x v h => by
    obtain ⟨h3, h⟩ := hR x v h
    show x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 < 9
    rw [h3, h]
    norm_num
  have hS₁' : ∀ y ∈ S₁, pr y ∉ q '' closedBall 0 1 := fun y hy h =>
    hS₁ y hy (image_mono closedBall_subset_thick h)
  refine ⟨?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨hy | ⟨x, v, hx, rfl⟩, h⟩
      · exact absurd h (hS₁' y hy)
      · rw [hpr] at h
        obtain ⟨z, hz, e⟩ := h
        obtain ⟨n, rfl⟩ := hq.injective z (closedBall_subset_thick hz) x (hthick x v hx) e
        have hz' : R (x + n • turn) v := (hRn x v n).symm ▸ hx
        refine ⟨_, v, hz', ?_, hFn x v n⟩
        obtain ⟨h3, h⟩ := hR _ _ hz'
        have hn := norm_sq_space (x + n • turn)
        rw [h3, h] at hn
        have h1 := mem_closedBall_zero_iff.1 hz
        refine abs_le_of_sq_le_sq (by nlinarith [norm_nonneg (x + n • turn)]) (by norm_num)
    · rintro ⟨x, v, hx, h, rfl⟩
      refine ⟨.inr ⟨x, v, hx, rfl⟩, hpr x v ▸ mem_image_of_mem q (mem_closedBall_zero_iff.2 ?_)⟩
      obtain ⟨h3, h'⟩ := hR _ _ hx
      have hn := norm_sq_space x
      rw [h3, h'] at hn
      have := sq_le_sq' (by linarith [abs_nonneg (x 0)]) h
      rw [sq_abs] at this
      nlinarith [norm_nonneg x]
  · ext y
    constructor
    · rintro ⟨hy | ⟨x, v, hx, rfl⟩, h⟩
      · exact absurd h (hS₁' y hy)
      · rw [hpr] at h
        obtain ⟨z, hz, e⟩ := h
        obtain ⟨ht, h1, h2, h3, -, hcyl⟩ := long_bounds (hB x v hx)
        obtain ⟨n, hn⟩ := hq.injective x ht z (closedBall_subset_thick hz) e.symm
        obtain ⟨e0, e1, e2, e3⟩ := add_zsmul_turn_apply z n
        rw [← hn] at e0 e1 e2 e3
        have hz1 := mem_closedBall_zero_iff.1 hz
        have hnz := norm_sq_space z
        rw [← e1, ← e2, ← e3, h3] at hnz
        have hz0 : |z 0| ≤ 1 := abs_le_of_sq_le_sq
          (by nlinarith [norm_nonneg z, sq_nonneg (x 1), sq_nonneg (x 2)]) zero_le_one
        obtain ⟨hz2, hz3⟩ := abs_le.1 hz0
        have hn1 : (n : ℝ) < 2 := by nlinarith
        have hn2 : (-1 : ℝ) < n := by nlinarith
        have hn3 : n < 2 := by exact_mod_cast hn1
        have hn4 : -1 < n := by exact_mod_cast hn2
        have hz45 : |z 0| ≤ 4 / 5 := by
          by_contra hlt
          rw [not_le] at hlt
          have h9 := hcyl ?_ ?_
          · rw [h9] at hnz
            have := mul_self_lt_mul_self (by norm_num) hlt
            rw [abs_mul_abs_self] at this
            nlinarith [norm_nonneg z]
          all_goals
            obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
            all_goals
              push_cast at e0
              rcases lt_abs.1 hlt with h | h <;> linarith
        refine ⟨z, v, ?_, hz45, by rw [hn, hFn]⟩
        obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
        · left
          simpa [hn] using hx
        · right
          simpa [hn] using hx
    · rintro ⟨x, v, hx, h, rfl⟩
      have hsq := sq_le_sq' (by linarith [abs_nonneg (x 0)]) h
      rw [sq_abs] at hsq
      have hn := norm_sq_space x
      refine ⟨.inr ?_, hpr x v ▸ mem_image_of_mem q (mem_closedBall_zero_iff.2 ?_)⟩
      · rcases hx with hx | hx
        exacts [⟨x, v, hx, rfl⟩, ⟨_, v, hx, hF v x⟩]
      · obtain ⟨t1, t2, t3⟩ := (add_zsmul_turn_apply x 1).2
        rw [one_zsmul] at t1 t2 t3
        have h' : x 3 = 0 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 9 / 25 := by
          rcases hx with hx | hx
          · exact ⟨(long_bounds (hB _ _ hx)).2.2.2.1, (long_bounds (hB _ _ hx)).2.2.2.2.1⟩
          · have := long_bounds (hB _ _ hx)
            rw [t1, t2, t3] at this
            exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
        rw [h'.1] at hn
        nlinarith [norm_nonneg x, h'.2]
  · ext y
    constructor
    · rintro ⟨hy | ⟨x, v, hx, rfl⟩, h⟩
      · exact ⟨.inl hy, h⟩
      · refine ⟨.inr ?_, h⟩
        rw [hpr] at h
        obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, -(4 / 5) < (x + n • turn) 0 ∧
            (x + n • turn) 0 ≤ 2 * Real.pi - 4 / 5 := by
          have h1 := toIocMod_mem_Ioc Real.two_pi_pos (-(4 / 5)) (x 0)
          refine ⟨-toIocDiv Real.two_pi_pos (-(4 / 5)) (x 0), ?_⟩
          have h2 := self_sub_toIocDiv_zsmul Real.two_pi_pos (-(4 / 5)) (x 0)
          rw [zsmul_eq_mul] at h2
          rw [(add_zsmul_turn_apply x _).1]
          push_cast
          constructor <;> linarith [h1.1, h1.2]
        have hx' : R (x + n • turn) v := (hRn x v n).symm ▸ hx
        refine ⟨_, v, (hBR _ v ?_ hn2).2 hx', hFn x v n⟩
        by_contra hlt
        rw [not_le] at hlt
        refine h ⟨_, mem_ball_zero_iff.2 ?_, hqn x n⟩
        obtain ⟨h3, h'⟩ := hR _ _ hx'
        have hnn := norm_sq_space (x + n • turn)
        rw [h3, h'] at hnn
        nlinarith [norm_nonneg (x + n • turn)]
    · rintro ⟨hy | ⟨x, v, hx, rfl⟩, h⟩
      · exact ⟨.inl hy, h⟩
      · refine ⟨.inr ⟨x, v, (hBR x v ?_ ?_).1 hx, rfl⟩, h⟩
        all_goals
          rw [hpr] at h
          obtain ⟨ht, h1, h2, h3, h4, -⟩ := long_bounds (hB x v hx)
          by_contra hlt
          rw [not_le] at hlt
        · refine h ⟨x, mem_ball_zero_iff.2 ?_, rfl⟩
          have hnn := norm_sq_space x
          rw [h3] at hnn
          nlinarith [norm_nonneg x]
        · refine h ⟨_, mem_ball_zero_iff.2 ?_, hqn x (-1)⟩
          have hnn := norm_sq_space (x + (-1 : ℤ) • turn)
          obtain ⟨t0, t1, t2, t3⟩ := add_zsmul_turn_apply x (-1)
          push_cast at t0
          rw [t1, t2, t3, h3, t0] at hnn
          nlinarith [norm_nonneg (x + (-1 : ℤ) • turn)]

end StatementNotions

end
