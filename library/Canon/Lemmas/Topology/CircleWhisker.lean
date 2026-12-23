/-
The circle with a whisker.
-/
import Canon.Lemmas.Surface.Disc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

/-!
# The circle with a whisker

The unit circle of the plane together with the segment from `1` to `2` is a path-connected space
in which the circle is an embedded closed curve that is not null-homotopic, while no embedded
circle passes through the tip `2` of the whisker: near the tip the space is a half-open interval.

* `CircleWhisker.carrier`: the space, a subset of `ℂ`.
* `CircleWhisker.circleMap`, `CircleWhisker.isEmbedding_circleMap`,
  `CircleWhisker.not_nullhomotopic_circleMap`: the circle in it.
* `CircleWhisker.whisker`: the path along the whisker from the tip to the circle.
* `CircleWhisker.tip_notMem_range_of_injective`: no injective closed curve passes through the tip.
-/

open Topology

namespace CircleWhisker

/-- The circle with a whisker: the unit circle of the plane with the segment from `1` to `2`
attached. -/
def carrier : Set ℂ := {z : ℂ | ‖z‖ = 1 ∨ z.im = 0 ∧ 1 ≤ z.re ∧ z.re ≤ 2}

/-- The tip `2` of the whisker. -/
def tip : carrier := ⟨2, Or.inr ⟨by simp, by norm_num, by norm_num⟩⟩

theorem coe_tip : (tip : ℂ) = 2 := rfl

/-- The unit circle, as a closed curve in the circle with a whisker. -/
def circleMap : C(Circle, carrier) :=
  ⟨fun z => ⟨(z : ℂ), Or.inl (Circle.norm_coe z)⟩, by fun_prop⟩

theorem coe_circleMap (z : Circle) : (circleMap z : ℂ) = z := rfl

/-- The unit circle is embedded in the circle with a whisker. -/
theorem isEmbedding_circleMap : IsEmbedding circleMap :=
  IsEmbedding.of_comp circleMap.continuous continuous_subtype_val IsEmbedding.subtypeVal

/-- No point of the circle with a whisker is the origin. -/
theorem coe_ne_zero (x : carrier) : (x : ℂ) ≠ 0 := by
  rcases x.2 with h | ⟨-, h1, -⟩
  · intro h0
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  · intro h0
    rw [h0, Complex.zero_re] at h1
    linarith

/-- The radial retraction of the circle with a whisker onto the circle. -/
noncomputable def retraction : C(carrier, Circle) :=
  Surface.Disc.directionFrom 0 ⟨Subtype.val, continuous_subtype_val⟩ coe_ne_zero

theorem retraction_circleMap (z : Circle) : retraction (circleMap z) = z := by
  apply Circle.ext
  show ((circleMap z : ℂ) - 0) / ‖(circleMap z : ℂ) - 0‖ = z
  rw [sub_zero, coe_circleMap, Circle.norm_coe]
  simp

/-- The unit circle is not null-homotopic in the circle with a whisker. -/
theorem not_nullhomotopic_circleMap : ¬ circleMap.Nullhomotopic :=
  Circle.not_nullhomotopic_of_comp_eq_id circleMap retraction retraction_circleMap

/-- The path along the whisker, from the tip to the point `1` of the circle. -/
def whisker : Path tip (circleMap 1) where
  toFun t := ⟨((2 - (t : ℝ) : ℝ) : ℂ), Or.inr ⟨by simp, by
    have := t.2.2
    simp only [Complex.ofReal_re]
    linarith, by
    have := t.2.1
    simp only [Complex.ofReal_re]
    linarith⟩⟩
  continuous_toFun := by fun_prop
  source' := by
    apply Subtype.ext
    simp [tip]
  target' := by
    apply Subtype.ext
    simp [circleMap]
    norm_num

/-- The real part of a point of the circle with a whisker is at most `2`. -/
theorem re_le_two (x : carrier) : (x : ℂ).re ≤ 2 := by
  rcases x.2 with h | ⟨-, -, h2⟩
  · have := Complex.re_le_norm (x : ℂ)
    linarith
  · exact h2

/-- Two points of the circle with a whisker with the same real part larger than `1` are equal:
they lie on the whisker. -/
theorem eq_of_re_eq {x y : carrier} (hx : 1 < (x : ℂ).re) (hxy : (x : ℂ).re = (y : ℂ).re) :
    x = y := by
  have him : ∀ w : carrier, 1 < (w : ℂ).re → (w : ℂ).im = 0 := by
    intro w hw
    rcases w.2 with h | ⟨h0, -, -⟩
    · have := Complex.re_le_norm (w : ℂ)
      linarith
    · exact h0
  apply Subtype.ext
  apply Complex.ext hxy
  rw [him x hx, him y (hxy ▸ hx)]

/-- No injective closed curve in the circle with a whisker starts at the tip of the whisker. -/
theorem not_injective_of_apply_one_eq_tip (ℓ : C(Circle, carrier)) (h : ℓ 1 = tip) :
    ¬ Function.Injective ℓ := by
  intro hinj
  let f : ℝ → ℝ := fun θ => (ℓ (Circle.exp θ) : ℂ).re
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = 2 := by
    show (ℓ (Circle.exp 0) : ℂ).re = 2
    rw [Circle.exp_zero, h]
    rfl
  have hle : ∀ θ, f θ ≤ 2 := fun θ => re_le_two _
  -- near `0` the curve stays on the whisker
  have hopen : IsOpen (f ⁻¹' Set.Ioi 1) := hf.isOpen_preimage _ isOpen_Ioi
  have h0mem : (0 : ℝ) ∈ f ⁻¹' Set.Ioi 1 := by
    show 1 < f 0
    rw [hf0]
    norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  have hnear : ∀ θ : ℝ, |θ| < ε → 1 < f θ := fun θ hθ =>
    hball (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  set δ : ℝ := min ε 1 / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδε : δ < ε := by
    have := min_le_left ε 1
    linarith
  have hδ1 : δ ≤ 1 / 2 := by
    have := min_le_right ε 1
    linarith
  -- values of the parameter with the same image are equal when they are close
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hclose : ∀ s t : ℝ, |s| ≤ δ → |t| ≤ δ → 1 < f s → f s = f t → s = t := by
    intro s t hs ht h1 hst
    have heq : ℓ (Circle.exp s) = ℓ (Circle.exp t) := eq_of_re_eq h1 hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj heq)
    have hs' := abs_le.1 hs
    have ht' := abs_le.1 ht
    have hm0 : m = 0 := by
      by_contra hne
      have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hne
        exact_mod_cast this
      have h2 : |(m : ℝ)| * (2 * Real.pi) = |s - t| := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul]
        congr 1
        linarith
      have h3 : |s - t| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
    rw [hm0] at hm
    simpa using hm
  have hfa : f (-δ) < 2 := by
    refine lt_of_le_of_ne (hle _) fun h2 => ?_
    have hn : 1 < f (-δ) := hnear _ (by rw [abs_neg, abs_of_pos hδpos]; exact hδε)
    have := hclose (-δ) 0 (by rw [abs_neg, abs_of_pos hδpos]) (by simpa using hδpos.le) hn
      (h2.trans hf0.symm)
    linarith
  have hfb : f δ < 2 := by
    refine lt_of_le_of_ne (hle _) fun h2 => ?_
    have hn : 1 < f δ := hnear _ (by rw [abs_of_pos hδpos]; exact hδε)
    have := hclose δ 0 (by rw [abs_of_pos hδpos]) (by simpa using hδpos.le) hn
      (h2.trans hf0.symm)
    linarith
  -- a value just below `2` is taken on both sides of `0`
  set v : ℝ := (max (max (f (-δ)) (f δ)) 1 + 2) / 2 with hv
  have hv1 : max (max (f (-δ)) (f δ)) 1 < 2 := by
    rw [max_lt_iff, max_lt_iff]
    exact ⟨⟨hfa, hfb⟩, by norm_num⟩
  have hva : f (-δ) < v := by
    have := le_max_left (max (f (-δ)) (f δ)) 1
    have := le_max_left (f (-δ)) (f δ)
    linarith
  have hvb : f δ < v := by
    have := le_max_left (max (f (-δ)) (f δ)) 1
    have := le_max_right (f (-δ)) (f δ)
    linarith
  have hv2 : v < 2 := by linarith
  have hv3 : 1 < v := by
    have := le_max_right (max (f (-δ)) (f δ)) 1
    linarith
  obtain ⟨s, hs, hfs⟩ : ∃ s ∈ Set.Icc (-δ) 0, f s = v :=
    intermediate_value_Icc (by linarith) hf.continuousOn ⟨hva.le, by rw [hf0]; exact hv2.le⟩
  obtain ⟨t, ht, hft⟩ : ∃ t ∈ Set.Icc 0 δ, f t = v :=
    intermediate_value_Icc' hδpos.le hf.continuousOn ⟨hvb.le, by rw [hf0]; exact hv2.le⟩
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, hf0] at hfs
    linarith
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, hf0] at hft
    linarith
  have hst : s = t := hclose s t (abs_le.2 ⟨hs.1, by linarith [hs.2]⟩)
    (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) (by rw [hfs]; exact hv3) (hfs.trans hft.symm)
  have : s ≤ 0 := hs.2
  have : 0 ≤ t := ht.1
  exact hs0 (by linarith)

/-- No injective closed curve in the circle with a whisker passes through the tip of the
whisker. -/
theorem tip_notMem_range_of_injective (γ : C(Circle, carrier)) (hγ : Function.Injective γ) :
    tip ∉ Set.range γ := by
  rintro ⟨w, hw⟩
  refine not_injective_of_apply_one_eq_tip
    (γ.comp ⟨fun z : Circle => w * z, continuous_const.mul continuous_id⟩) ?_ ?_
  · show γ (w * 1) = tip
    rw [mul_one, hw]
  · exact hγ.comp (mul_right_injective w)

end CircleWhisker
