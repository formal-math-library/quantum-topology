import Canon.Other.Proofs.Knot.Sphere.WhiteheadDouble
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.TietzeExtension

/-!
# The Whitehead pattern as an octagon

A homeomorphism of the open solid torus with `AddCircle (3/2) × ℝ × ℝ` carries the Whitehead
pattern to an octagon: the diamond `|s| + |Y| = 1` in the first two coordinates, wound round the
circle, with heights linear on eight edges. The diamond crosses itself twice in the annulus and the
heights keep both clasps; away from the crossings the heights are interpolated by Tietze's
extension theorem.

## Main definitions

* `Canon.WhiteheadOctagon.octagon`

## Main results

* `Canon.WhiteheadOctagon.nonempty_homeomorph_openPart_diff_pattern`
-/

noncomputable section

open Set Topology Real

namespace Canon.WhiteheadOctagon

/-- The coordinates: an angle of period `3/2` and two numbers. -/
abbrev Cover : Type := AddCircle (3 / 2 : ℝ) × ℝ × ℝ

/-- The height of the octagon over the upper half of the diamond. -/
def tent (s : ℝ) : ℝ := max (-1 - s) (min s (1 - s))

/-- The height of the octagon over the diamond. -/
def height (s Y : ℝ) : ℝ := if 0 ≤ Y then tent s else -tent s

/-- The octagon. -/
def octagon : Set Cover :=
  (fun q : ℝ × ℝ => ((q.1 : AddCircle (3 / 2 : ℝ)), q.2, height q.1 q.2)) ''
    {q | |q.1| + |q.2| = 1}

/-! ### The open disc as a plane -/

/-- The open unit disc and the plane are homeomorphic by a radial map that is the identity up to
radius one half. -/
theorem exists_discHomeomorph : ∃ e : {w : ℂ // ‖w‖ < 1} ≃ₜ ℂ,
    ∀ w : {w : ℂ // ‖w‖ < 1}, ‖(w : ℂ)‖ ≤ 1 / 2 → e w = w := by
  have key : ∀ r : ℝ, 0 ≤ r → r < 1 →
      min 1 (2 / (1 + 2 * (max 1 (1 / (2 * (1 - r))) * r))) * max 1 (1 / (2 * (1 - r))) = 1 := by
    intro r h0 h1
    rcases le_or_gt r (1 / 2) with h | h
    · rw [max_eq_left (by rw [div_le_one (by linarith)]; linarith), one_mul, mul_one,
        min_eq_left (by rw [le_div_iff₀ (by linarith)]; linarith)]
    · rw [max_eq_right (by rw [le_div_iff₀ (by linarith)]; linarith), min_eq_right ?_]
      · have : 1 - r ≠ 0 := by linarith
        field_simp
        ring
      · have h2 : 1 / 2 < 1 / (2 * (1 - r)) * r := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) (by linarith)]
          linarith
        rw [div_le_one (by linarith)]
        linarith
  have key' : ∀ R : ℝ, 0 ≤ R → min 1 (2 / (1 + 2 * R)) * R < 1 ∧
      max 1 (1 / (2 * (1 - min 1 (2 / (1 + 2 * R)) * R))) * min 1 (2 / (1 + 2 * R)) = 1 := by
    intro R h0
    rcases le_or_gt R (1 / 2) with h | h
    · rw [min_eq_left (by rw [le_div_iff₀ (by linarith)]; linarith), one_mul, mul_one,
        max_eq_left (by rw [div_le_one (by linarith)]; linarith)]
      exact ⟨by linarith, rfl⟩
    · rw [min_eq_right (by rw [div_le_one (by linarith)]; linarith)]
      have : 1 - 2 / (1 + 2 * R) * R = 1 / (1 + 2 * R) := by field_simp; ring
      refine ⟨by linarith [show (0 : ℝ) < 1 / (1 + 2 * R) by positivity], ?_⟩
      rw [this, max_eq_right (by rw [le_div_iff₀ (by positivity)]; field_simp; linarith)]
      field_simp
  have hball : ∀ v : ℂ, ‖(min 1 (2 / (1 + 2 * ‖v‖)) : ℝ) • v‖ =
      min 1 (2 / (1 + 2 * ‖v‖)) * ‖v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
  refine ⟨{
    toFun := fun w => (max 1 (1 / (2 * (1 - ‖(w : ℂ)‖))) : ℝ) • (w : ℂ)
    invFun := fun v => ⟨(min 1 (2 / (1 + 2 * ‖v‖)) : ℝ) • v, by
      rw [hball]; exact (key' _ (norm_nonneg v)).1⟩
    left_inv := fun w => Subtype.ext ?_
    right_inv := fun v => ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun w hw => ?_⟩
  · simp only
    rw [norm_smul, Real.norm_of_nonneg (le_max_of_le_left zero_le_one), smul_smul,
      key _ (norm_nonneg _) w.2, one_smul]
  · simp only
    rw [hball, smul_smul, (key' _ (norm_nonneg v)).2, one_smul]
  · have h2 : Continuous fun w : {w : ℂ // ‖w‖ < 1} => 2 * (1 - ‖(w : ℂ)‖) :=
      continuous_const.mul (continuous_const.sub continuous_subtype_val.norm)
    refine (continuous_const.max (continuous_const.div h2 fun w => ?_)).smul
      continuous_subtype_val
    have := w.2
    linarith
  · have h2 : Continuous fun v : ℂ => 1 + 2 * ‖v‖ :=
      continuous_const.add (continuous_const.mul continuous_norm)
    refine Continuous.subtype_mk ((continuous_const.min
      (continuous_const.div h2 fun v => ?_)).smul continuous_id) _
    have := norm_nonneg v
    linarith
  · show (max 1 (1 / (2 * (1 - ‖(w : ℂ)‖))) : ℝ) • (w : ℂ) = w
    rw [max_eq_left (by rw [div_le_one (by linarith)]; linarith), one_smul]

/-- The open solid torus is homeomorphic to the coordinates, by a map that on the part of radius
at most one half reads off the angle and the two disc coordinates, imaginary part first. -/
theorem exists_coverHomeomorph : ∃ e : SolidTorus.openPart ≃ₜ Cover, ∀ p : SolidTorus.openPart,
    ‖(p.1.2 : ℂ)‖ ≤ 1 / 2 → e p = ((AddCircle.homeomorphCircle (T := 3 / 2) (by norm_num)).symm p.1.1,
      (p.1.2 : ℂ).im, (p.1.2 : ℂ).re) := by
  obtain ⟨d, hd⟩ := exists_discHomeomorph
  let split : SolidTorus.openPart ≃ₜ Circle × {w : ℂ // ‖w‖ < 1} :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, ⟨q.2.1, mem_closedBall_zero_iff.2 q.2.2.le⟩), q.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨split.trans ((AddCircle.homeomorphCircle (by norm_num)).symm.prodCongr
    (d.trans (Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.prodComm ℝ ℝ)))),
    fun p hp => ?_⟩
  have := hd ⟨p.1.2, p.2⟩ hp
  simp [split, Homeomorph.prodCongr, this]

/-! ### The diamond -/

/-- The bend of the non-negative half line. -/
def bendPos (a : ℝ) : ℝ := 1 - √(1 - 4 * min a (1 / 2) ^ 2) + max 0 (a - 1 / 2)

/-- The inverse bend of the non-negative half line. -/
def unbendPos (b : ℝ) : ℝ := √(1 - (1 - min b 1) ^ 2) / 2 + max 0 (b - 1)

/-- Bending and unbending the non-negative half line. -/
theorem bendPos_unbendPos {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ bendPos a ∧ unbendPos (bendPos a) = a ∧ 0 ≤ unbendPos a ∧ bendPos (unbendPos a) = a := by
  refine ⟨?_, ?_, add_nonneg (by positivity) (le_max_left _ _), ?_⟩
  · refine add_nonneg (sub_nonneg.2 (Real.sqrt_le_one.2 ?_)) (le_max_left _ _)
    nlinarith
  · rcases le_or_gt a (1 / 2) with h | h
    · have h1 : bendPos a = 1 - √(1 - 4 * a ^ 2) := by
        rw [bendPos, min_eq_left h, max_eq_left (sub_nonpos.2 h), add_zero]
      rw [h1, unbendPos, min_eq_left (by linarith [Real.sqrt_nonneg (1 - 4 * a ^ 2)]),
        max_eq_left (by linarith [Real.sqrt_nonneg (1 - 4 * a ^ 2)]), sub_sub_cancel,
        Real.sq_sqrt (by nlinarith), show 1 - (1 - 4 * a ^ 2) = (2 * a) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
      ring
    · have h1 : bendPos a = a + 1 / 2 := by
        rw [bendPos, min_eq_right h.le, max_eq_right (sub_nonneg.2 h.le)]
        norm_num
        ring
      rw [h1, unbendPos, min_eq_right (by linarith), max_eq_right (by linarith)]
      norm_num
      ring
  · rcases le_or_gt a 1 with h | h
    · have h1 : unbendPos a = √(1 - (1 - a) ^ 2) / 2 := by
        rw [unbendPos, min_eq_left h, max_eq_left (sub_nonpos.2 h), add_zero]
      have h2 : √(1 - (1 - a) ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
      rw [h1, bendPos, min_eq_left (by linarith), max_eq_left (by linarith), div_pow,
        Real.sq_sqrt (by nlinarith),
        show 1 - 4 * ((1 - (1 - a) ^ 2) / 2 ^ 2) = (1 - a) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
      ring
    · have h1 : unbendPos a = a - 1 / 2 := by
        rw [unbendPos, min_eq_right h.le, max_eq_right (sub_nonneg.2 h.le)]
        norm_num
        ring
      rw [h1, bendPos, min_eq_right (by linarith), max_eq_right (by linarith)]
      norm_num
      ring

/-- The odd extension of a map of the non-negative half line. -/
def oddExtend (f : ℝ → ℝ) (y : ℝ) : ℝ := f (max y 0) - f (max (-y) 0)

/-- The odd extension on non-negative numbers. -/
theorem oddExtend_of_nonneg {f : ℝ → ℝ} (h0 : f 0 = 0) {y : ℝ} (hy : 0 ≤ y) :
    oddExtend f y = f y := by
  rw [oddExtend, max_eq_left hy, max_eq_right (neg_nonpos.2 hy), h0, sub_zero]

/-- The odd extension on non-positive numbers. -/
theorem oddExtend_of_nonpos {f : ℝ → ℝ} (h0 : f 0 = 0) {y : ℝ} (hy : y ≤ 0) :
    oddExtend f y = -f (-y) := by
  rw [oddExtend, max_eq_right hy, max_eq_left (neg_nonneg.2 hy), h0, zero_sub]

/-- The bend fixes zero. -/
theorem bendPos_zero : bendPos 0 = 0 := by norm_num [bendPos]

/-- Unbending fixes zero. -/
theorem unbendPos_zero : unbendPos 0 = 0 := by norm_num [unbendPos]

/-- The bend of the line. -/
def bend : ℝ ≃ₜ ℝ where
  toFun := oddExtend bendPos
  invFun := oddExtend unbendPos
  left_inv y := by
    rcases le_total 0 y with hy | hy
    · obtain ⟨h1, h2, -⟩ := bendPos_unbendPos hy
      rw [oddExtend_of_nonneg bendPos_zero hy, oddExtend_of_nonneg unbendPos_zero h1, h2]
    · obtain ⟨h1, h2, -⟩ := bendPos_unbendPos (neg_nonneg.2 hy)
      rw [oddExtend_of_nonpos bendPos_zero hy,
        oddExtend_of_nonpos unbendPos_zero (neg_nonpos.2 h1), neg_neg, h2, neg_neg]
  right_inv y := by
    rcases le_total 0 y with hy | hy
    · obtain ⟨-, -, h1, h2⟩ := bendPos_unbendPos hy
      rw [oddExtend_of_nonneg unbendPos_zero hy, oddExtend_of_nonneg bendPos_zero h1, h2]
    · obtain ⟨-, -, h1, h2⟩ := bendPos_unbendPos (neg_nonneg.2 hy)
      rw [oddExtend_of_nonpos unbendPos_zero hy,
        oddExtend_of_nonpos bendPos_zero (neg_nonpos.2 h1), neg_neg, h2, neg_neg]
  continuous_toFun := by unfold oddExtend bendPos; fun_prop
  continuous_invFun := by unfold oddExtend unbendPos; fun_prop

/-- The points `(s, c)` of the unit circle. -/
def unitCircle : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 = 1}

/-- The bend straightens the circle to the diamond. -/
theorem bend_half {q : ℝ × ℝ} (hq : q ∈ unitCircle) :
    bend (q.2 / 2) = if 0 ≤ q.2 then 1 - |q.1| else |q.1| - 1 := by
  obtain ⟨s, c⟩ := q
  have hs : s ^ 2 + c ^ 2 = 1 := hq
  have key : ∀ c : ℝ, 0 ≤ c → s ^ 2 + c ^ 2 = 1 → bendPos (c / 2) = 1 - |s| := by
    intro c h0 h
    have hc : c ≤ 1 := by nlinarith [sq_nonneg s]
    rw [bendPos, min_eq_left (by linarith), max_eq_left (by linarith),
      show 1 - 4 * (c / 2) ^ 2 = s ^ 2 by linarith [h, show 4 * (c / 2) ^ 2 = c ^ 2 by ring],
      Real.sqrt_sq_eq_abs, add_zero]
  show oddExtend bendPos (c / 2) = _
  split_ifs with h
  · rw [oddExtend_of_nonneg bendPos_zero (by linarith), key c h hs]
  · rw [oddExtend_of_nonpos bendPos_zero (by linarith), ← neg_div,
      key (-c) (by linarith) (by linarith [neg_sq c])]
    ring

/-! ### Heights -/

/-- The factor on heights that matches the two clasps. -/
def scale : ℝ := 16 / (3 * √7)

/-- The shift that the height of the octagon needs at a point of the circle. -/
def shift (q : ℝ × ℝ) : ℝ := height q.1 q.2 - scale * (q.1 * q.2 / 4)

/-- The point of the annulus under a point of the circle. -/
def shadow (q : ℝ × ℝ) : AddCircle (3 / 2 : ℝ) × ℝ :=
    ((q.1 : AddCircle (3 / 2 : ℝ)), bend (q.2 / 2))

/-- The first coordinate on the circle has size at most one. -/
theorem abs_fst_le {q : ℝ × ℝ} (hq : q ∈ unitCircle) : |q.1| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  linarith [sq_nonneg q.2, show q.1 ^ 2 + q.2 ^ 2 = 1 from hq]

/-- The shift depends on the shadow only. -/
theorem shift_eq {q q' : ℝ × ℝ} (hq : q ∈ unitCircle) (hq' : q' ∈ unitCircle)
    (h : shadow q = shadow q') : shift q = shift q' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hc : q.2 = q'.2 := by linarith [bend.injective h2]
  have hsq : q.1 ^ 2 = q'.1 ^ 2 := by
    linarith [show q.1 ^ 2 + q.2 ^ 2 = 1 from hq, show q'.1 ^ 2 + q'.2 ^ 2 = 1 from hq',
      congrArg (· ^ 2) hc]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with hs | hs
  · rw [Prod.ext hs hc]
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_iff_sub_mem).1 h1)
  rw [zsmul_eq_mul, hs] at hn
  obtain ⟨hb1, hb2⟩ := abs_le.1 (abs_fst_le hq')
  have hn2 : (-1 : ℤ) ≤ n ∧ n ≤ 1 := by
    constructor <;> by_contra hcon <;> rw [not_le] at hcon
    · have : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
      linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · have : q'.1 = 0 := by simp at hn; linarith
    rw [Prod.ext (by linarith : q.1 = q'.1) hc]
  have hcase : q'.1 = 3 / 4 ∨ q'.1 = -(3 / 4) := by
    rcases (by omega : n = -1 ∨ n = 1) with rfl | rfl <;> push_cast at hn
    · left; linarith
    · right; linarith
  have hc2 : q'.2 ^ 2 = 7 / 16 := by
    rcases hcase with e | e <;> nlinarith [show q'.1 ^ 2 + q'.2 ^ 2 = 1 from hq']
  have h7 : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  have htent : tent (3 / 4) = 1 / 4 ∧ tent (-(3 / 4)) = -(1 / 4) := by
    constructor <;> norm_num [tent, max_def, min_def]
  have hzero : shift (3 / 4, q'.2) = 0 ∧ shift (-(3 / 4), q'.2) = 0 := by
    have hpos : 0 < √7 := Real.sqrt_pos.2 (by norm_num)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1
      (show q'.2 ^ 2 = (√7 / 4) ^ 2 by rw [hc2, div_pow, sq √7, h7]; norm_num) with e | e <;>
      rw [e] <;> constructor <;> simp only [shift, height, scale, htent.1, htent.2] <;>
      split_ifs with hsign <;>
      first
        | linarith
        | (field_simp; norm_num)
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨q₁', q₂'⟩ := q'
  dsimp only at hs hc hcase hzero
  subst hs hc
  rcases hcase with e | e <;> subst e <;> simp only [neg_neg, hzero.1, hzero.2]

/-- Some continuous function on the annulus gives the shift at every shadow. -/
theorem exists_shift : ∃ σ : C(AddCircle (3 / 2 : ℝ) × ℝ, ℝ),
    ∀ q ∈ unitCircle, σ (shadow q) = shift q := by
  have : Fact (0 < (3 / 2 : ℝ)) := ⟨by norm_num⟩
  have hK : IsCompact unitCircle := by
    refine (isCompact_Icc (a := ((-1 : ℝ), (-1 : ℝ))) (b := (1, 1))).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) fun q hq => ?_
    have h1 := abs_le.1 (abs_fst_le hq)
    have h2 : |q.2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1
      (by linarith [sq_nonneg q.1, show q.1 ^ 2 + q.2 ^ 2 = 1 from hq])
    exact ⟨⟨h1.1, (abs_le.1 h2).1⟩, ⟨h1.2, (abs_le.1 h2).2⟩⟩
  have := isCompact_iff_compactSpace.1 hK
  have hcont : Continuous fun q : unitCircle => shadow q :=
    ((AddCircle.continuous_mk' _).comp (by fun_prop)).prodMk (bend.continuous.comp (by fun_prop))
  have hshift : Continuous fun q : unitCircle => shift q := by
    have hh : Continuous fun q : unitCircle => height (q : ℝ × ℝ).1 (q : ℝ × ℝ).2 := by
      refine continuous_if_le continuous_const (by fun_prop)
        (by unfold tent; fun_prop) (by unfold tent; fun_prop) fun q hq => ?_
      rcases (abs_eq (zero_le_one' ℝ)).1 (show |(q : ℝ × ℝ).1| = 1 by
        rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs]
        have := q.2
        simp only [unitCircle, mem_ofPred_eq, ← hq] at this
        linarith) with e | e <;> rw [e] <;> norm_num [tent]
    exact hh.sub (by fun_prop)
  let P : Set (AddCircle (3 / 2 : ℝ) × ℝ) := range fun q : unitCircle => shadow q
  have hP : IsClosed P := (isCompact_range hcont).isClosed
  let lift : P → ℝ := fun y => shift y.2.choose
  have hlift : ∀ q : unitCircle, lift ⟨shadow q, q, rfl⟩ = shift q := fun q =>
    shift_eq (Subtype.prop _) q.2
      (⟨shadow q, q, rfl⟩ : P).2.choose_spec
  have hlc : Continuous lift := by
    have hq : IsQuotientMap fun q : unitCircle => (⟨shadow q, q, rfl⟩ : P) :=
      IsQuotientMap.of_surjective_continuous (fun ⟨_, q, rfl⟩ => ⟨q, rfl⟩) (hcont.subtype_mk _)
    exact hq.continuous_iff.2 (hshift.congr fun q => (hlift q).symm)
  obtain ⟨σ, hσ⟩ := ContinuousMap.exists_restrict_eq hP ⟨lift, hlc⟩
  exact ⟨σ, fun q hq => (congrArg (fun f : C(P, ℝ) => f ⟨shadow q, ⟨q, hq⟩, rfl⟩) hσ).trans
    (hlift ⟨q, hq⟩)⟩

/-- A point of the pattern in the coordinates. -/
theorem height_bend {q : ℝ × ℝ} (hq : q ∈ unitCircle) :
    height q.1 (bend (q.2 / 2)) = height q.1 q.2 := by
  rw [bend_half hq]
  by_cases h : 0 ≤ q.2
  · rw [if_pos h, height, height, if_pos (sub_nonneg.2 (abs_fst_le hq)), if_pos h]
  · rw [if_neg h]
    rcases (abs_fst_le hq).eq_or_lt with e | e
    · have : q.2 = 0 := by
        have := hq
        simp only [unitCircle, mem_ofPred_eq] at this
        nlinarith [sq_abs q.1, sq_nonneg q.2]
      exact absurd this.ge h
    · rw [height, height, if_neg (by linarith), if_neg h]

/-- The open solid torus without the Whitehead pattern is homeomorphic to the coordinates without
the octagon. -/
theorem nonempty_homeomorph_openPart_diff_pattern :
    Nonempty ((SolidTorus.openPart \ whiteheadPattern : Set SolidTorus) ≃ₜ
      (octagonᶜ : Set Cover)) := by
  obtain ⟨σ, hσ⟩ := exists_shift
  obtain ⟨d, hd⟩ := exists_coverHomeomorph
  have hk : scale ≠ 0 := (by unfold scale; positivity : (0 : ℝ) < scale).ne'
  let moveY : Cover ≃ₜ Cover := (Homeomorph.refl _).prodCongr (bend.prodCongr (Homeomorph.refl _))
  let moveX : Cover ≃ₜ Cover :=
    { toFun := fun p => (p.1, p.2.1, scale * p.2.2 + σ (p.1, p.2.1))
      invFun := fun p => (p.1, p.2.1, (p.2.2 - σ (p.1, p.2.1)) / scale)
      left_inv := fun p => by simp [hk]
      right_inv := fun p => by simp [mul_div_cancel₀ _ hk]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e := d.trans (moveY.trans moveX)
  have hat : ∀ (t : ℝ) (h : (Circle.exp (4 * π / 3 * sin (2 * π * t)), whiteheadDisc t) ∈
      SolidTorus.openPart), e ⟨_, h⟩ = ((sin (2 * π * t) : AddCircle (3 / 2 : ℝ)),
        bend (cos (2 * π * t) / 2),
        height (sin (2 * π * t)) (bend (cos (2 * π * t) / 2))) := by
    intro t h
    have hq : (sin (2 * π * t), cos (2 * π * t)) ∈ unitCircle := Real.sin_sq_add_cos_sq _
    have hnorm : ‖((whiteheadDisc t : ClosedDisc) : ℂ)‖ ≤ 1 / 2 := by
      rw [show ((whiteheadDisc t : ClosedDisc) : ℂ) =
        ⟨sin (2 * π * t) * cos (2 * π * t) / 4, cos (2 * π * t) / 2⟩ from rfl,
        Complex.norm_def, Real.sqrt_le_left (by norm_num), Complex.normSq_mk]
      nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), sq_nonneg (sin (2 * π * t)),
        sq_nonneg (cos (2 * π * t)), sq_nonneg (sin (2 * π * t) * sin (2 * π * t))]
    have harg : (AddCircle.homeomorphCircle (T := 3 / 2) (by norm_num)).symm
        (Circle.exp (4 * π / 3 * sin (2 * π * t))) = (sin (2 * π * t) : AddCircle (3 / 2 : ℝ)) := by
      rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
      congr 1
      ring
    change moveX (moveY (d ⟨_, h⟩)) = _
    rw [hd _ hnorm, harg]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show scale * (sin (2 * π * t) * cos (2 * π * t) / 4) +
      σ (shadow (sin (2 * π * t), cos (2 * π * t))) = _
    rw [hσ _ hq, shift, height_bend hq]
    ring
  have hsub : whiteheadPattern ⊆ SolidTorus.openPart := by
    rintro _ ⟨t, rfl⟩
    show ‖((whiteheadDisc t : ClosedDisc) : ℂ)‖ < 1
    rw [show ((whiteheadDisc t : ClosedDisc) : ℂ) =
      ⟨sin (2 * π * t) * cos (2 * π * t) / 4, cos (2 * π * t) / 2⟩ from rfl,
      Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_mk]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * t), sq_nonneg (sin (2 * π * t)),
      sq_nonneg (cos (2 * π * t))]
  have hiff : ∀ p : SolidTorus.openPart, (p : SolidTorus) ∈ whiteheadPattern ↔ e p ∈ octagon := by
    intro p
    constructor
    · rintro ⟨t, ht⟩
      have hp : p = ⟨_, ht ▸ p.2⟩ := Subtype.ext ht.symm
      rw [hp, hat]
      have hq : (sin (2 * π * t), cos (2 * π * t)) ∈ unitCircle := Real.sin_sq_add_cos_sq _
      refine ⟨(sin (2 * π * t), bend (cos (2 * π * t) / 2)), ?_, rfl⟩
      have hs := abs_fst_le hq
      rw [mem_ofPred_eq, bend_half hq]
      split_ifs
      · rw [abs_of_nonneg (sub_nonneg.2 hs)]; ring
      · rw [abs_of_nonpos (sub_nonpos.2 hs)]; ring
    · rintro ⟨⟨s, Y⟩, hsY, he⟩
      change |s| + |Y| = 1 at hsY
      set c := 2 * bend.symm Y with hc
      have hY : bend (c / 2) = Y := by simp [hc]
      have hs1 : |s| ≤ 1 := by linarith [abs_nonneg Y]
      have hq : (s, c) ∈ unitCircle := by
        have hb : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → s ^ 2 + (2 * unbendPos a) ^ 2 = 1 ∨ 1 - |s| ≠ a := by
          intro a h0 h1
          by_cases hne : 1 - |s| = a
          · left
            rw [unbendPos, min_eq_left h1, max_eq_left (by linarith), add_zero,
              show 2 * (√(1 - (1 - a) ^ 2) / 2) = √(1 - (1 - a) ^ 2) by ring,
              Real.sq_sqrt (by nlinarith), show 1 - a = |s| by linarith, sq_abs]
            ring
          · exact Or.inr hne
        show s ^ 2 + c ^ 2 = 1
        rw [hc, show bend.symm Y = oddExtend unbendPos Y from rfl]
        rcases le_total 0 Y with h0 | h0
        · rw [oddExtend_of_nonneg unbendPos_zero h0]
          exact (hb Y h0 (by linarith [abs_of_nonneg h0, abs_nonneg s])).resolve_right
            (not_ne_iff.2 (by linarith [abs_of_nonneg h0]))
        · rw [oddExtend_of_nonpos unbendPos_zero h0, mul_neg, neg_sq]
          exact (hb (-Y) (by linarith) (by linarith [abs_of_nonpos h0, abs_nonneg s])).resolve_right
            (not_ne_iff.2 (by linarith [abs_of_nonpos h0]))
      have hsin : -1 ≤ s ∧ s ≤ 1 := abs_le.1 hs1
      obtain ⟨u, hu1, hu2⟩ : ∃ u, sin u = s ∧ cos u = c := by
        have hcos : √(1 - s ^ 2) = |c| := by
          rw [show 1 - s ^ 2 = c ^ 2 by linarith [show s ^ 2 + c ^ 2 = 1 from hq],
            Real.sqrt_sq_eq_abs]
        rcases le_total 0 c with h0 | h0
        · exact ⟨arcsin s, sin_arcsin hsin.1 hsin.2,
            by rw [cos_arcsin, hcos, abs_of_nonneg h0]⟩
        · exact ⟨π - arcsin s, by rw [sin_pi_sub, sin_arcsin hsin.1 hsin.2],
            by rw [cos_pi_sub, cos_arcsin, hcos, abs_of_nonpos h0, neg_neg]⟩
      have hu : 2 * π * (u / (2 * π)) = u := by field_simp
      have hmem : (Circle.exp (4 * π / 3 * sin (2 * π * (u / (2 * π)))),
          whiteheadDisc (u / (2 * π))) ∈ SolidTorus.openPart := hsub ⟨_, rfl⟩
      refine ⟨u / (2 * π), congrArg Subtype.val (e.injective (a₁ := ⟨_, hmem⟩) ?_)⟩
      rw [hat, hu, hu1, hu2, hY]
      exact he
  let f : (SolidTorus.openPart \ whiteheadPattern : Set SolidTorus) ≃ₜ
      {p : SolidTorus.openPart // (p : SolidTorus) ∉ whiteheadPattern} :=
    { toFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨f.trans (e.subtype fun p => not_congr (hiff p))⟩

end Canon.WhiteheadOctagon

end
