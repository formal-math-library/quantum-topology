/-
The unit circle, run through once and twice.
-/
import Canon.Lemmas.MarkedSurface.Limacon
import Canon.Lemmas.MarkedSurface.SimpleLoops

/-!
# The unit circle, run through once and twice

The unit circle is the limaçon `z + c z²` with `c = 0`.  The closed curve that runs through it twice
does not contract in the plane without the origin, and its image has no crossings.

* `exists_chart_circle`: the charts along the unit circle.
* `not_isCrossing_doubleCircle`, `not_nullhomotopic_doubleCircle`, `exists_chart_doubleCircle`: the
  circle run through twice.
-/

open Set Topology FundamentalGroup

namespace MarkedSurface.Limacon

/-- The unit circle at the time `t`. -/
theorem limacon_zero_coe (t : ℝ) : limacon 0 (t : AddCircle (1 : ℝ)) =
    Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
  rw [limacon_coe, Complex.ofReal_zero, zero_mul, add_zero]

/-- The unit circle has no double points. -/
theorem injective_limacon_zero : Function.Injective (limacon 0) := fun s t h =>
  AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective (by simpa [limacon] using h))

/-- The charts along the unit circle. -/
theorem exists_chart_circle (s : AddCircle (1 : ℝ)) : ∃ e : OpenPartialHomeomorph ℂ ℂ,
    (∀ᶠ r : ℝ in 𝓝 0, limacon 0 (s + r) ∈ e.source ∧ e (limacon 0 (s + r)) = r) ∧
      ∀ t ≠ s, limacon 0 t = limacon 0 s →
        ∀ᶠ r : ℝ in 𝓝 0, e (limacon 0 (t + r)) = r * Complex.I := by
  have hE : ContDiff ℝ 1 fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 1 fun t : ℝ =>
      2 * Real.pi * t)).mul contDiff_const).cexp
  exact exists_chart_of_contDiff (by simpa only [limacon_zero_coe] using hE) (hasDerivAt_limacon 0)
    (fun t => by simp [Real.pi_ne_zero]) (fun r s t h _ => Or.inl (injective_limacon_zero h))
    (fun s t hne h => absurd (injective_limacon_zero h) hne) s

/-- The unit circle in the plane without the origin. -/
noncomputable def circleOff : C(AddCircle (1 : ℝ), {z : ℂ // z ≠ 0}) :=
  ⟨fun θ => ⟨limacon 0 θ, by simp [limacon]⟩, by fun_prop⟩

/-- The unit circle run through twice. -/
noncomputable def doubleCircle : C(AddCircle (1 : ℝ), {z : ℂ // z ≠ 0}) :=
  circleOff.comp ⟨fun θ => (2 : ℕ) • θ, by fun_prop⟩

/-- The image of the unit circle run through twice has no crossings. -/
theorem not_isCrossing_doubleCircle (p : {z : ℂ // z ≠ 0}) :
    ¬ IsCrossing ∅ (range doubleCircle) p := by
  have h0 : Function.Surjective fun θ : AddCircle (1 : ℝ) => (2 : ℕ) • θ := fun θ => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    refine ⟨((r / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
    show (2 : ℕ) • ((r / 2 : ℝ) : AddCircle (1 : ℝ)) = r
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ r two_ne_zero]
  have h1 : range doubleCircle = range circleOff := h0.range_comp circleOff
  intro h
  rw [h1] at h
  obtain ⟨s, rfl⟩ := h.1
  exact not_isCrossing_of_planarAt_line (planarAt_line_of_exists_chart (exists_chart_of_val
    (U := {z : ℂ | z ≠ 0}) isOpen_ne exists_chart_circle) fun t ht =>
      injective_limacon_zero (congrArg Subtype.val ht)) h

/-- The unit circle run through twice goes twice round the origin. -/
theorem not_nullhomotopic_doubleCircle : ¬ doubleCircle.Nullhomotopic := fun h => by
  have key := eq_of_nullhomotopic h direction ⟨fun u => 2 * u, by fun_prop⟩ fun u _ => by
    have := direction_eq (w := doubleCircle u) (2 * u) (h := 1) (by
      show limacon 0 ((2 : ℕ) • (u : AddCircle (1 : ℝ))) = _
      rw [← AddCircle.coe_nsmul, limacon_zero_coe]
      simp)
    simpa using this
  norm_num at key

/-- The charts along the unit circle run through twice. -/
theorem exists_chart_doubleCircle (s : AddCircle (1 : ℝ)) :
    ∃ e : OpenPartialHomeomorph {z : ℂ // z ≠ 0} ℂ,
      ∀ᶠ r : ℝ in 𝓝 0, doubleCircle (s + r) ∈ e.source ∧ e (doubleCircle (s + r)) = r := by
  obtain ⟨e, he, -⟩ := exists_chart_of_val (α := circleOff) (U := {z : ℂ | z ≠ 0}) isOpen_ne
    exists_chart_circle ((2 : ℕ) • s)
  refine ⟨e.transHomeomorph (Homeomorph.mulLeft₀ (1 / 2 : ℂ) (by norm_num)), ?_⟩
  filter_upwards [((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero 2)).eventually he]
    with r hr
  have h1 : doubleCircle (s + r) = circleOff ((2 : ℕ) • s + ((2 * r : ℝ) : AddCircle (1 : ℝ))) := by
    show circleOff ((2 : ℕ) • (s + (r : AddCircle (1 : ℝ)))) = _
    rw [smul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h1]
  refine ⟨hr.1, ?_⟩
  show (1 / 2 : ℂ) * e _ = r
  rw [hr.2]
  push_cast
  ring

end MarkedSurface.Limacon
