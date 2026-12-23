import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PatternTube
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerGluing
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifts of the gap angle over parts of the orbit space

The orbits of the cable space are read by `ζ` in the disc of radius `2 ^ q` less the disc of
radius `1 / 2` about `1`. Bent, `ζ - 1` stays off the negative multiples of itself, so the gap
angle has a real lift off any ray from `1`; the sectors at `1` of the part with `1 / 4 < Re ζ` are
contractible.

## Main results

* `Canon.CableSurface.circleExp_slitLift`
* `Canon.CableSurface.contractibleSpace_sector`
-/

noncomputable section

open Set Topology unitInterval
open scoped ComplexConjugate

namespace Canon.CableSurface

variable (q : ℕ)

/-- The orbit space of the cable space in the coordinate `ζ`. -/
def base : Set ℂ := {ζ | 1 / 2 ≤ ‖ζ - 1‖ ∧ ‖ζ‖ ≤ 2 ^ q}

variable {q}

theorem ne_one_of_mem_base {ζ : ℂ} (h : ζ ∈ base q) : ζ ≠ 1 := fun e => by
  have := h.1
  rw [e, sub_self, norm_zero] at this
  norm_num at this

/-- The phase of a product is the product of the phases. -/
theorem circleExp_arg_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Circle.exp (Complex.arg (z * w)) = Circle.exp z.arg * Circle.exp w.arg := by
  rw [← Real.Angle.toCircle_coe, Complex.arg_mul_coe_angle hz hw, Real.Angle.toCircle_add,
    Real.Angle.toCircle_coe, Real.Angle.toCircle_coe]

/-- The bent coordinate is nowhere a negative multiple of the straight one. -/
theorem gap_div_mem_slitPlane {ζ : ℂ} (h : ζ ≠ 1) : gap ζ / (ζ - 1) ∈ Complex.slitPlane := by
  have h1 : ζ - 1 ≠ 0 := sub_ne_zero.2 h
  by_contra hn
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, ne_eq, not_not] at hn
  set l : ℝ := -(gap ζ / (ζ - 1)).re
  have hl : 0 ≤ l := by linarith [hn.1]
  have hg : gap ζ = -(l : ℂ) * (ζ - 1) := by
    rw [← div_eq_iff h1]
    exact Complex.ext (by simp [l]) (by simp [hn.2])
  set a := rise (1 / 8) (1 / 4) ‖ζ‖
  set b := 1 - rise (7 / 4) 2 ‖ζ‖
  have ha : a ∈ Icc (0 : ℝ) 1 := rise_mem _ _ _
  have hr := rise_mem (7 / 4) 2 ‖ζ‖
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩
  have he : ((a + l : ℝ) : ℂ) * ζ = ((b + l : ℝ) : ℂ) := by
    have : (a : ℂ) * ζ - (b : ℂ) = -(l : ℂ) * (ζ - 1) := hg
    push_cast
    linear_combination this
  have hn' : (a + l) * ‖ζ‖ = b + l := by
    have := congrArg norm he
    rwa [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ha.1]),
      Real.norm_of_nonneg (by linarith [hb.1])] at this
  rcases le_or_gt ‖ζ‖ (7 / 4) with h7 | h7
  · have hb1 : b = 1 := by simp [b, rise_of_le (a := 7 / 4) (b := 2) (by norm_num) h7]
    rcases le_or_gt (1 / 4) ‖ζ‖ with h4 | h4
    · have := hn.1
      rw [gap_of_middle h4 h7, div_self h1, Complex.one_re] at this
      linarith
    · rw [hb1] at hn'
      nlinarith [ha.2, norm_nonneg ζ]
  · have ha1 : a = 1 := rise_of_ge (a := 1 / 8) (by norm_num) (by linarith)
    rw [ha1] at hn'
    nlinarith [hb.2]

/-- The plane off the ray from `1` opposite to `e`. -/
def slitSet (e : Circle) : Set ℂ := {ζ | (ζ - 1) * conj (e : ℂ) ∈ Complex.slitPlane}

theorem isOpen_slitSet (e : Circle) : IsOpen (slitSet e) :=
  Complex.isOpen_slitPlane.preimage (by fun_prop)

theorem ne_one_of_mem_slitSet {e : Circle} {ζ : ℂ} (h : ζ ∈ slitSet e) : ζ ≠ 1 := fun he => by
  simp [slitSet, he] at h

/-- A lift of the gap angle off a ray. -/
def slitLift (e : Circle) (ζ : ℂ) : ℝ :=
  Complex.arg ((ζ - 1) * conj (e : ℂ)) + Complex.arg (e : ℂ) + Complex.arg (gap ζ / (ζ - 1))

/-- The lift covers the gap angle. -/
theorem circleExp_slitLift (e : Circle) {ζ : ℂ} (h : ζ ≠ 1) :
    Circle.exp (slitLift e ζ) = Circle.exp (Complex.arg (gap ζ)) := by
  have h1 : ζ - 1 ≠ 0 := sub_ne_zero.2 h
  have hg := gap_ne_zero h
  have he : (e : ℂ) ≠ 0 := e.coe_ne_zero
  have hc : (ζ - 1) * conj (e : ℂ) * (e : ℂ) = ζ - 1 := by
    rw [mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
      mul_one]
  rw [slitLift, Circle.exp_add, Circle.exp_add,
    ← circleExp_arg_mul (mul_ne_zero h1 (by simp)) he, hc,
    ← circleExp_arg_mul h1 (div_ne_zero hg h1), mul_div_cancel₀ _ h1]

theorem continuousOn_slitLift (e : Circle) : ContinuousOn (slitLift e) (slitSet e) := by
  intro ζ hζ
  have h1 : ζ - 1 ≠ 0 := sub_ne_zero.2 (ne_one_of_mem_slitSet hζ)
  refine (((ContinuousAt.comp (f := fun z : ℂ => (z - 1) * conj (e : ℂ))
    (Complex.continuousAt_arg hζ) (by fun_prop)).add continuousAt_const).add
      (ContinuousAt.comp (f := fun z : ℂ => gap z / (z - 1))
        (Complex.continuousAt_arg (gap_div_mem_slitPlane
            (sub_ne_zero.1 h1))) ?_)).continuousWithinAt
  exact (continuous_gap.continuousAt.div (by fun_prop) h1)

/-- A sector at `1` about the direction `e`, in the part of the plane with `1 / 4 < Re ζ`. -/
def sector (e : Circle) (c : ℝ) : Set ℂ :=
  {ζ | 1 / 4 < ζ.re} ∩ {ζ | (ζ - 1) * conj (e : ℂ) ∈ Complex.slitPlane ∧
    |Complex.arg ((ζ - 1) * conj (e : ℂ))| < c}

theorem sector_subset_slitSet (e : Circle) (c : ℝ) : sector e c ⊆ slitSet e := fun _ h => h.2.1

theorem isOpen_sector (e : Circle) (c : ℝ) : IsOpen (sector e c) := by
  refine (isOpen_lt continuous_const Complex.continuous_re).inter ?_
  exact (ContinuousOn.isOpen_inter_preimage (f := fun ζ => |Complex.arg ((ζ - 1) * conj (e : ℂ))|)
    (fun ζ hζ => ((ContinuousAt.comp (f := fun z : ℂ => (z - 1) * conj (e : ℂ))
      (Complex.continuousAt_arg hζ) (by fun_prop)).abs).continuousWithinAt)
    (isOpen_slitSet e) (isOpen_Iio (a := c)) :)

/-- A sector of the orbit space shrinks radially onto its rim at the hole, an interval. -/
theorem contractibleSpace_sector (hq : 1 ≤ q) (e : Circle) {c : ℝ} (hc : 0 < c)
    (hc' : c ≤ Real.pi) : ContractibleSpace ↥(sector e c ∩ base q) := by
  set U := sector e c ∩ base q
  set A := U ∩ Metric.sphere 1 (1 / 2)
  have hpos : ∀ ζ : U, 0 < ‖(ζ : ℂ) - 1‖ := fun ζ =>
    norm_pos_iff.2 (sub_ne_zero.2 (ne_one_of_mem_base ζ.2.2))
  let g : I × U → ℝ := fun x => (1 - (x.1 : ℝ)) + x.1 * (1 / 2 / ‖(x.2 : ℂ) - 1‖)
  have hg : ∀ x, 0 < g x := fun x => by
    rcases x.1.2.2.lt_or_eq with h | h
    · have : 0 ≤ (x.1 : ℝ) * (1 / 2 / ‖(x.2 : ℂ) - 1‖) :=
        mul_nonneg x.1.2.1 (div_nonneg (by norm_num) (norm_nonneg _))
      simp only [g]; linarith
    · simp only [g, h]
      rw [sub_self, zero_add, one_mul]
      exact div_pos (by norm_num) (hpos _)
  have h2 : (2 : ℝ) ≤ 2 ^ q := le_self_pow₀ one_le_two (by omega)
  have hmem : ∀ x : I × U, (1 : ℂ) + (g x : ℂ) * ((x.2 : ℂ) - 1) ∈ U := by
    rintro ⟨t, ⟨ζ, ⟨hre, hs⟩, hb1, hb2⟩⟩
    have hp : 0 < ‖ζ - 1‖ := by linarith [hb1]
    set r : ℂ := 1 + ((1 / 2 / ‖ζ - 1‖ : ℝ) : ℂ) * (ζ - 1)
    have hr : ‖r - 1‖ = 1 / 2 := by
      simp only [r, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hp.ne']
    have heq : (1 : ℂ) + (g (t, ⟨ζ, ⟨hre, hs⟩, hb1, hb2⟩) : ℂ) * (ζ - 1) =
        ((1 - t : ℝ) : ℂ) * ζ + ((t : ℝ) : ℂ) * r := by
      simp only [g, r]; push_cast; ring
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [mem_ofPred_eq]
      rw [heq, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have h3 := Complex.abs_re_le_norm (r - 1)
      rw [hr, abs_le, Complex.sub_re, Complex.one_re] at h3
      have h4 : 1 / 4 < ζ.re := hre
      nlinarith [mul_nonneg t.2.1 (show (0 : ℝ) ≤ r.re - 1 / 2 by linarith [h3.1]),
        mul_nonneg (sub_nonneg.2 t.2.2) (show (0 : ℝ) ≤ ζ.re - 1 / 4 by linarith), t.2.1, t.2.2]
    · have hgp := hg (t, ⟨ζ, ⟨hre, hs⟩, hb1, hb2⟩)
      refine ⟨?_, ?_⟩ <;> simp only [add_sub_cancel_left, mul_assoc]
      · rw [Complex.mem_slitPlane_iff]
        rcases Complex.mem_slitPlane_iff.1 hs.1 with h | h
        · exact Or.inl (by rw [Complex.re_ofReal_mul]; positivity)
        · exact Or.inr (by rw [Complex.im_ofReal_mul]; exact mul_ne_zero hgp.ne' h)
      · rw [Complex.arg_real_mul _ hgp]
        exact hs.2
    · simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hg _)]
      simp only [g, add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne']
      nlinarith [t.2.1, t.2.2]
    · rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 t.2.2), Real.norm_of_nonneg t.2.1]
      have h3 : ‖r‖ ≤ 2 ^ q := by
        have := norm_le_norm_add_norm_sub' r 1
        rw [norm_one, hr] at this
        linarith
      nlinarith [t.2.1, t.2.2, hb2]
  have hA1 : ∀ x : U, (1 : ℂ) + (g (1, x) : ℂ) * ((x : ℂ) - 1) ∈ A := fun x => by
    refine ⟨hmem (1, x), ?_⟩
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hg _)]
    simp only [g, Icc.coe_one, sub_self, zero_add, one_mul]
    exact div_mul_cancel₀ _ (hpos x).ne'
  have hgc : Continuous g := by
    refine (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.div (by fun_prop) fun x => (hpos x.2).ne'))
  obtain ⟨E⟩ := exists_homotopyEquiv_of_shrink (A := A) (U := U) inter_subset_left
    ⟨fun x => ⟨_, hmem x⟩, (continuous_const.add ((Complex.continuous_ofReal.comp hgc).mul
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const))).subtype_mk _⟩
    (fun x => Subtype.ext (by simp [g])) hA1 (fun x hx => Subtype.ext (by
      have := mem_sphere_iff_norm.1 hx.2
      simp [g, this]))
  -- the rim is an interval
  let P : Ioo (-c) c → ℂ := fun φ => 1 + ((1 / 2 : ℝ) : ℂ) * ((Circle.exp φ * e : Circle) : ℂ)
  have hPsub : ∀ φ : Ioo (-c) c, (P φ - 1) * conj (e : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * (Circle.exp φ : ℂ) := fun φ => by
    simp only [P, add_sub_cancel_left, mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      mul_inv_cancel, mul_one]
  have harg : ∀ φ : Ioo (-c) c, Complex.arg ((P φ - 1) * conj (e : ℂ)) = φ := fun φ => by
    rw [hPsub, Complex.arg_real_mul _ (by norm_num)]
    exact Circle.arg_exp (by linarith [φ.2.1]) (by linarith [φ.2.2])
  have hPmem : ∀ φ, P φ ∈ A := fun φ => by
    have hn : ‖P φ - 1‖ = 1 / 2 := by
      simp only [P, add_sub_cancel_left, norm_mul, Circle.norm_coe, Complex.norm_real]
      norm_num
    have h3 := Complex.abs_re_le_norm (P φ - 1)
    rw [hn, abs_le, Complex.sub_re, Complex.one_re] at h3
    refine ⟨⟨⟨by simp only [mem_ofPred_eq]; linarith [h3.1], Complex.mem_slitPlane_iff_arg.2
        ⟨?_, ?_⟩, ?_⟩,
      hn.ge, ?_⟩, mem_sphere_iff_norm.2 hn⟩
    · rw [harg]; linarith [φ.2.2]
    · rw [hPsub]; exact mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)
    · rw [harg]; exact abs_lt.2 φ.2
    · have := norm_le_norm_add_norm_sub' (P φ) 1
      rw [norm_one, hn] at this
      linarith
  let f : A → Ioo (-c) c := fun x => ⟨Complex.arg (((x : ℂ) - 1) * conj (e : ℂ)),
    abs_lt.1 x.2.1.1.2.2⟩
  have hPf : ∀ x : A, P (f x) = x := fun x => by
    have hn : ‖((x : ℂ) - 1) * conj (e : ℂ)‖ = 1 / 2 := by
      rw [norm_mul, mem_sphere_iff_norm.1 x.2.2, Complex.norm_conj, Circle.norm_coe, mul_one]
    have := Complex.norm_mul_exp_arg_mul_I (((x : ℂ) - 1) * conj (e : ℂ))
    rw [hn, ← Circle.coe_exp] at this
    show (1 : ℂ) + _ = _
    rw [Circle.coe_mul, ← mul_assoc, this, mul_assoc, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, mul_one, add_sub_cancel]
  let h : A ≃ₜ Ioo (-c) c :=
    { toFun := f
      invFun := fun φ => ⟨P φ, hPmem φ⟩
      left_inv := fun x => Subtype.ext (hPf x)
      right_inv := fun φ => Subtype.ext (harg φ)
      continuous_toFun := (continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
        (f := fun y : A => ((y : ℂ) - 1) * conj (e : ℂ))
        (Complex.continuousAt_arg x.2.1.1.2.1) (by fun_prop)).subtype_mk _
      continuous_invFun := by fun_prop }
  have : ContractibleSpace (Ioo (-c) c) :=
    (convex_Ioo (-c) c).contractibleSpace ⟨0, by simp [hc]⟩
  exact (E.symm.trans h.toHomotopyEquiv).contractibleSpace

end Canon.CableSurface

end
