import Canon.Other.Proofs.Lemmas.Knot.WhiteheadPattern
import Canon.Other.Proofs.Lemmas.Topology.FlowLevel

/-!
# The cable space and the functions that cut out its surfaces

In coordinates `(u, w)` on `S¹ × ℂ` the map `(u, w) ↦ ζ = (2w)^q u^(-p)` is constant on the orbits
of the rotation with speeds `(q, p)`, and the pattern is where it is `1`. The cable space is the
part of the solid torus with `1 / 2 ≤ ‖ζ - 1‖`. The angle of a bent copy `gap ζ` of `ζ - 1` is
linear on both boundary tori, and `u ^ k` times its `m`-th power turns at the rate `q k` along the
rotation, so for `k ≠ 0` its level sets are injective on fundamental groups.
-/

noncomputable section

open Set Topology

namespace Canon.CableSurface

variable (p : ℤ) (q : ℕ)

/-- The coordinate on the orbit space. -/
def orbitCoord (x : Circle × ℂ) : ℂ := (2 * x.2) ^ q * ((x.1 ^ (-p) : Circle) : ℂ)

/-- A quarter turn is `i`. -/
theorem coe_exp_pi_div_two : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]

theorem continuous_orbitCoord : Continuous (orbitCoord p q) := by
  exact ((continuous_const.mul continuous_snd).pow q).mul
    ((continuous_fst.zpow (-p) : Continuous fun x : Circle × ℂ => x.1 ^ (-p)).subtype_val)

theorem norm_orbitCoord (x : Circle × ℂ) : ‖orbitCoord p q x‖ = (2 * ‖x.2‖) ^ q := by
  rw [orbitCoord, norm_mul, norm_pow, norm_mul, Circle.norm_coe, mul_one, Complex.norm_ofNat]

/-- The rotation with speed `q` along the core and `p` around it. -/
def rotation : Flow ℝ (Circle × ℂ) where
  toFun t x := (Circle.exp (q * t) * x.1, (Circle.exp (p * t) : ℂ) * x.2)
  cont' := by fun_prop
  map_add' s t x := by
    simp only [mul_add, Circle.exp_add, Circle.coe_mul, mul_assoc]
  map_zero' x := by simp

theorem orbitCoord_rotation (t : ℝ) (x : Circle × ℂ) :
    orbitCoord p q (rotation p q t x) = orbitCoord p q x := by
  have h : (((Circle.exp (p * t)) ^ q * Circle.exp (q * t) ^ (-p) : Circle) : ℂ) = 1 := by
    rw [zpow_neg, ← Circle.exp_intCast_mul, ← Circle.exp_natCast_mul, ← div_eq_mul_inv,
      ← Circle.coe_one]
    refine congrArg _ (div_eq_one.2 ?_)
    congr 1
    ring
  show (2 * ((Circle.exp (p * t) : ℂ) * x.2)) ^ q *
    (((Circle.exp (q * t) * x.1) ^ (-p) : Circle) : ℂ) = _
  rw [mul_zpow, orbitCoord, Circle.coe_mul, mul_pow, mul_pow, mul_pow]
  rw [Circle.coe_mul, Circle.coe_pow] at h
  linear_combination (2 ^ q * x.2 ^ q * ((x.1 ^ (-p) : Circle) : ℂ)) * h

/-- The cable space: the solid torus less a tube about the pattern. -/
def space : Set (Circle × ℂ) := {x | ‖x.2‖ ≤ 1 ∧ 1 / 2 ≤ ‖orbitCoord p q x - 1‖}

theorem isInvariant_space : IsInvariant (rotation p q) (space p q) := by
  intro t x hx
  refine ⟨?_, by rw [orbitCoord_rotation]; exact hx.2⟩
  simpa [rotation] using hx.1

theorem isClosed_space : IsClosed (space p q) :=
  (isClosed_le continuous_snd.norm continuous_const).inter (isClosed_le continuous_const
    ((continuous_orbitCoord p q).sub continuous_const).norm)

theorem orbitCoord_ne_one (x : space p q) : orbitCoord p q x ≠ 1 := fun h => by
  have := x.2.2
  rw [h, sub_self, norm_zero] at this
  norm_num at this

/-- From `0` at `a` to `1` at `b`. -/
def rise (a b r : ℝ) : ℝ := max 0 (min 1 ((r - a) / (b - a)))

theorem rise_of_le {a b r : ℝ} (hab : a < b) (h : r ≤ a) : rise a b r = 0 := by
  have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 hab.le)
  exact max_eq_left ((min_le_right _ _).trans this)

theorem rise_of_ge {a b r : ℝ} (hab : a < b) (h : b ≤ r) : rise a b r = 1 := by
  have : 1 ≤ (r - a) / (b - a) := by rw [le_div_iff₀ (sub_pos.2 hab)]; linarith
  rw [rise, min_eq_left this, max_eq_right zero_le_one]

theorem rise_mem (a b r : ℝ) : rise a b r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `ζ - 1` bent to be `-1` near the origin and `ζ` far from it. -/
def gap (ζ : ℂ) : ℂ := rise (1 / 8) (1 / 4) ‖ζ‖ * ζ - (1 - rise (7 / 4) 2 ‖ζ‖ : ℝ)

theorem continuous_gap : Continuous gap := by
  unfold gap rise; fun_prop

theorem gap_of_small {ζ : ℂ} (h : ‖ζ‖ ≤ 1 / 8) : gap ζ = -1 := by
  rw [gap, rise_of_le (by norm_num) h,
    rise_of_le (a := 7 / 4) (b := 2) (by norm_num) (by linarith)]
  simp

theorem gap_of_middle {ζ : ℂ} (h : 1 / 4 ≤ ‖ζ‖) (h' : ‖ζ‖ ≤ 7 / 4) : gap ζ = ζ - 1 := by
  rw [gap, rise_of_ge (a := 1 / 8) (by norm_num) h, rise_of_le (b := 2) (by norm_num) h']
  simp

theorem gap_of_large {ζ : ℂ} (h : 2 ≤ ‖ζ‖) : gap ζ = ζ := by
  rw [gap, rise_of_ge (a := 7 / 4) (by norm_num) h,
    rise_of_ge (a := 1 / 8) (b := 1 / 4) (by norm_num) (by linarith)]
  simp

theorem gap_ne_zero {ζ : ℂ} (h : ζ ≠ 1) : gap ζ ≠ 0 := by
  intro h0
  have h1 := rise_mem (1 / 8) (1 / 4) ‖ζ‖
  have h2 := rise_mem (7 / 4) 2 ‖ζ‖
  have hn : rise (1 / 8) (1 / 4) ‖ζ‖ * ‖ζ‖ = 1 - rise (7 / 4) 2 ‖ζ‖ := by
    have := congrArg norm (sub_eq_zero.1 h0)
    rwa [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h1.1,
      Real.norm_of_nonneg (sub_nonneg.2 h2.2)] at this
  rcases le_or_gt ‖ζ‖ (7 / 4) with hρ | hρ
  · rw [rise_of_le (a := 7 / 4) (b := 2) (by norm_num) hρ, sub_zero] at hn
    rcases le_or_gt (1 / 4) ‖ζ‖ with hl | hl
    · exact h (sub_eq_zero.1 (gap_of_middle hl hρ ▸ h0))
    · nlinarith [h1.2, norm_nonneg ζ]
  · rw [rise_of_ge (a := 1 / 8) (b := 1 / 4) (by norm_num) (by linarith), one_mul] at hn
    linarith [h2.1]

/-- The angle of the bent coordinate. -/
def gapAngle : C(space p q, Circle) :=
  unitDirection.comp ⟨fun x => ⟨gap (orbitCoord p q x), gap_ne_zero (orbitCoord_ne_one p q x)⟩,
    ((continuous_gap.comp (continuous_orbitCoord p q)).comp continuous_subtype_val).subtype_mk _⟩

/-- The function whose level sets are the surfaces in the cable space. -/
def levelMap (k m : ℤ) : C(space p q, Circle) :=
  ⟨fun x => x.1.1 ^ k * gapAngle p q x ^ m, by fun_prop⟩

theorem levelMap_rotation (k m : ℤ) (t : ℝ) (x : space p q) :
    levelMap p q k m ((rotation p q).restrict (isInvariant_space p q) t x) =
      Circle.exp ((q * k : ℤ) * t) * levelMap p q k m x := by
  have hg : gapAngle p q ((rotation p q).restrict
      (isInvariant_space p q) t x) = gapAngle p q x := by
    refine congrArg unitDirection (Subtype.ext ?_)
    exact congrArg gap (orbitCoord_rotation p q t x.1)
  show (Circle.exp (q * t) * x.1.1) ^ k * gapAngle p q _ ^ m = _
  rw [hg, mul_zpow, ← Circle.exp_intCast_mul, levelMap, ContinuousMap.coe_mk, mul_assoc]
  push_cast
  rw [show (q : ℝ) * k * t = k * (q * t) by ring]
  rfl

/-- Where `‖ζ‖ ≥ 2` the level function is linear in the angles. -/
theorem levelMap_of_large (k m : ℤ) (x : space p q) (hx : 2 ≤ ‖orbitCoord p q x‖) (w : Circle)
    (hw : x.1.2 = (‖x.1.2‖ : ℂ) * w) :
    levelMap p q k m x = x.1.1 ^ (k - p * m) * w ^ (q * m) := by
  have h0 : (2 * ‖x.1.2‖) ^ q ≠ 0 := by
    rw [← norm_orbitCoord p]
    linarith
  have hg : gapAngle p q x = x.1.1 ^ (-p) * w ^ (q : ℤ) := by
    refine Circle.ext ?_
    show gap (orbitCoord p q x) / (‖gap (orbitCoord p q x)‖ : ℂ) = _
    rw [gap_of_large hx, norm_orbitCoord, orbitCoord]
    conv_lhs => arg 1; rw [hw, ← mul_assoc, mul_pow]
    have : ((2 * ‖x.1.2‖ : ℝ) : ℂ) ^ q ≠ 0 := by exact_mod_cast h0
    push_cast at this ⊢
    rw [mul_assoc, mul_div_cancel_left₀ _ this, mul_comm]
    norm_cast
  show x.1.1 ^ k * gapAngle p q x ^ m = _
  rw [hg, mul_zpow, ← zpow_mul, ← zpow_mul, ← mul_assoc, ← zpow_add]
  ring_nf

/-- On the outer torus the level function is linear. -/
theorem levelMap_outer (hq : 1 ≤ q) (k m : ℤ) (x : space p q) (hx : ‖x.1.2‖ = 1) (w : Circle)
    (hw : x.1.2 = w) : levelMap p q k m x = x.1.1 ^ (k - p * m) * w ^ (q * m) :=
  levelMap_of_large p q k m x (by
    rw [norm_orbitCoord, hx, mul_one]
    exact le_self_pow₀ one_le_two (by omega)) w (by rw [hx, hw, Complex.ofReal_one, one_mul])

/-- A level set is injective on fundamental groups when its rate is not zero. -/
theorem isPi1Injective_level (hq : 1 ≤ q) {k : ℤ} (hk : k ≠ 0) (m : ℤ) (v : Circle) :
    IsPi1Injective (levelMap p q k m ⁻¹' {v}) :=
  FlowLevel.isPi1Injective (c := ((q * k : ℤ) : ℝ))
    (by exact_mod_cast mul_ne_zero (by omega : (q : ℤ) ≠ 0) hk) (levelMap_rotation p q k m)

end Canon.CableSurface

end
