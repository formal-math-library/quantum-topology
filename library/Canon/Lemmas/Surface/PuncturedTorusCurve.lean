/-
The small circle round the missing point of a torus.
-/
import Canon.Lemmas.Surface.Circle

/-!
# The circle round the missing point of a torus

The torus without a point contains a small circle round this point.  Every map from this surface to
the circle is null-homotopic along the small circle, which bounds the rest of the torus; but the
small circle is a commutator in the fundamental group, and is not null-homotopic.

## Main results

* `Surface.PuncturedTorus.nullhomotopic_comp_loop`: maps to the circle do not detect the loop.
* `Surface.PuncturedTorus.not_nullhomotopic_loop`: the loop is not null-homotopic.
-/

open Topology Real

noncomputable section

namespace Surface.PuncturedTorus

/-- In the square of side `2π` about zero, only zero lies over the missing point. -/
theorem exp_ne_one {w : ℝ × ℝ} (hw : w ≠ 0) (h₁ : |w.1| ≤ π) (h₂ : |w.2| ≤ π) :
    (Circle.exp w.1, Circle.exp w.2) ≠ (1 : Circle × Circle) := by
  have key {x : ℝ} (hx : |x| ≤ π) (h : Circle.exp x = 1) : x = 0 := by
    have hp := pi_pos
    rw [← Circle.exp_zero] at h
    rcases le_total 0 x with h0 | h0
    · exact Circle.exp_injOn_Icc (a := 0) (b := π) (by linarith) ⟨h0, (abs_le.1 hx).2⟩
        ⟨le_rfl, hp.le⟩ h
    · exact Circle.exp_injOn_Icc (a := -π) (b := 0) (by linarith) ⟨(abs_le.1 hx).1, h0⟩
        ⟨by linarith, le_rfl⟩ h
  exact fun h => hw (Prod.ext (key h₁ (congrArg Prod.fst h)) (key h₂ (congrArg Prod.snd h)))

/-- The greater one of the coordinates of a point of the unit circle. -/
def size (z : Circle) : ℝ :=
  max |(z : ℂ).re| |(z : ℂ).im|

/-- The greater coordinate is positive. -/
theorem size_pos (z : Circle) : 0 < size z := by
  by_contra! h
  exact Circle.coe_ne_zero z (Complex.ext
    (abs_eq_zero.1 (((le_max_left _ _).trans h).antisymm (abs_nonneg _)))
    (abs_eq_zero.1 (((le_max_right _ _).trans h).antisymm (abs_nonneg _))))

/-- The greater coordinate is at most one. -/
theorem size_le_one (z : Circle) : size z ≤ 1 :=
  max_le ((Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le)
    ((Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le)

/-- The factor that moves the point `z` of the unit circle towards the boundary of the square. -/
def factor (p : unitInterval × Circle) : ℝ :=
  1 - p.1 + p.1 * (π / size p.2)

/-- The factor depends continuously on the time and on the point. -/
theorem continuous_factor : Continuous factor := by
  have h : Continuous size := by unfold size; fun_prop
  unfold factor
  fun_prop (disch := exact fun p => (size_pos p.2).ne')

/-- The moved points stay in the square, and do not meet its centre. -/
theorem factor_spec (p : unitInterval × Circle) :
    (factor p * (p.2 : ℂ).re, factor p * (p.2 : ℂ).im) ≠ (0 : ℝ × ℝ) ∧
      |factor p * (p.2 : ℂ).re| ≤ π ∧ |factor p * (p.2 : ℂ).im| ≤ π := by
  obtain ⟨⟨t, h0, h1⟩, z⟩ := p
  have hz := size_pos z
  have hf : 0 < factor (⟨t, h0, h1⟩, z) := by
    have : 1 ≤ π / size z := (one_le_div hz).2 ((size_le_one z).trans (by linarith [two_le_pi]))
    simp only [factor]
    nlinarith
  have hs : factor (⟨t, h0, h1⟩, z) * size z ≤ π := by
    simp only [factor]
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hz.ne']
    nlinarith [size_le_one z, two_le_pi]
  refine ⟨fun h => Circle.coe_ne_zero z (Complex.ext ?_ ?_), ?_, ?_⟩
  · exact (mul_eq_zero.1 (congrArg Prod.fst h)).resolve_left hf.ne'
  · exact (mul_eq_zero.1 (congrArg Prod.snd h)).resolve_left hf.ne'
  · rw [abs_mul, abs_of_pos hf]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hf.le).trans hs
  · rw [abs_mul, abs_of_pos hf]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hf.le).trans hs

/-- The homotopy from the small circle to the boundary of the square. -/
def stretch : C(unitInterval × Circle, {p : Circle × Circle // p ≠ 1}) where
  toFun p := ⟨(Circle.exp (factor p * (p.2 : ℂ).re), Circle.exp (factor p * (p.2 : ℂ).im)),
    exp_ne_one (factor_spec p).1 (factor_spec p).2.1 (factor_spec p).2.2⟩
  continuous_toFun := by
    have := continuous_factor
    fun_prop

/-- The small circle round the missing point. -/
def loop : C(Circle, {p : Circle × Circle // p ≠ 1}) :=
  stretch.comp ⟨fun z => (0, z), by fun_prop⟩

/-- The coordinates of the small circle. -/
theorem coe_loop (z : Circle) :
    (loop z : Circle × Circle) = (Circle.exp (z : ℂ).re, Circle.exp (z : ℂ).im) := by
  simp [loop, stretch, factor]

/-- The small circle is embedded. -/
theorem isEmbedding_loop : IsEmbedding loop := by
  refine (loop.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  have h := congrArg Subtype.val h
  rw [coe_loop, coe_loop] at h
  have hm (z : Circle) : (z : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 ∧ (z : ℂ).im ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨abs_le.1 ((le_max_left _ _).trans (size_le_one z)),
      abs_le.1 ((le_max_right _ _).trans (size_le_one z))⟩
  have hp : (1 : ℝ) - -1 < 2 * π := by linarith [two_le_pi]
  exact Circle.ext (Complex.ext (Circle.exp_injOn_Icc hp (hm z).1 (hm w).1 (congrArg Prod.fst h))
    (Circle.exp_injOn_Icc hp (hm z).2 (hm w).2 (congrArg Prod.snd h)))

/-- Every map to the circle is null-homotopic along the small circle: moved to the boundary of the
square, the loop runs twice along each of two closed curves, once in either direction. -/
theorem nullhomotopic_comp_loop (r : C({p : Circle × Circle // p ≠ 1}, Circle)) :
    (r.comp loop).Nullhomotopic := by
  have hπ : Circle.exp π ≠ 1 := fun h =>
    exp_ne_one (w := (π, 0)) (fun h => pi_ne_zero (congrArg Prod.fst h)) (abs_of_pos pi_pos).le
      (by simpa using pi_pos.le) (Prod.ext h Circle.exp_zero)
  let u : C(ℝ, Circle) := r.comp ⟨fun x => ⟨(Circle.exp x, Circle.exp π), fun h =>
    hπ (congrArg Prod.snd h)⟩, by fun_prop⟩
  let v : C(ℝ, Circle) := r.comp ⟨fun x => ⟨(Circle.exp π, Circle.exp x), fun h =>
    hπ (congrArg Prod.fst h)⟩, by fun_prop⟩
  have hexp {x : ℝ} (h : |x| = π) : Circle.exp x = Circle.exp π := by
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl
    · rfl
    · rw [← Circle.periodic_exp (-π)]
      congr 1
      ring
  have key (z : Circle) : r (stretch (1, z)) =
      u (factor (1, z) * (z : ℂ).re) * v (factor (1, z) * (z : ℂ).im) * (u π)⁻¹ := by
    have hf : factor (1, z) = π / size z := by simp [factor]
    have hz {x : ℝ} (h : size z = |x|) : |factor (1, z) * x| = π := by
      rw [hf, abs_mul, abs_of_pos (div_pos pi_pos (size_pos z)), ← h,
        div_mul_cancel₀ _ (size_pos z).ne']
    rcases max_choice |(z : ℂ).re| |(z : ℂ).im| with h | h
    · have h1 : r (stretch (1, z)) = v (factor (1, z) * (z : ℂ).im) :=
        congrArg r (Subtype.ext (Prod.ext (hexp (hz h)) rfl))
      have h2 : u (factor (1, z) * (z : ℂ).re) = u π :=
        congrArg r (Subtype.ext (Prod.ext (hexp (hz h)) rfl))
      rw [h1, h2, mul_comm (u π), mul_inv_cancel_right]
    · have h1 : r (stretch (1, z)) = u (factor (1, z) * (z : ℂ).re) :=
        congrArg r (Subtype.ext (Prod.ext rfl (hexp (hz h))))
      have h2 : v (factor (1, z) * (z : ℂ).im) = u π :=
        congrArg r (Subtype.ext (Prod.ext rfl (hexp (hz h))))
      rw [h1, h2, mul_inv_cancel_right]
  have hc := continuous_factor
  refine ⟨u 0 * v 0 * (u π)⁻¹, .trans (g := (r.comp stretch).comp ⟨fun z => (1, z), by fun_prop⟩)
    ⟨⟨r.comp stretch, fun _ => rfl, fun _ => rfl⟩⟩
    ⟨⟨⟨fun p => u ((1 - p.1) * (factor (1, p.2) * (p.2 : ℂ).re)) *
      v ((1 - p.1) * (factor (1, p.2) * (p.2 : ℂ).im)) * (u π)⁻¹, by fun_prop⟩,
      fun z => by simp [key], fun z => by simp⟩⟩⟩

/-- **The small circle is not null-homotopic**: a null-homotopy would lift to the plane without the
points over the missing one. -/
theorem not_nullhomotopic_loop : ¬ loop.Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  let K₁ : C(unitInterval × Circle, Circle) := ⟨fun p => (H p).1.1, by fun_prop⟩
  let K₂ : C(unitInterval × Circle, Circle) := ⟨fun p => (H p).1.2, by fun_prop⟩
  let re : C(Circle, ℝ) := ⟨fun z => (z : ℂ).re, by fun_prop⟩
  let im : C(Circle, ℝ) := ⟨fun z => (z : ℂ).im, by fun_prop⟩
  have h₁ (z : Circle) : K₁ (0, z) = Circle.exp (re z) := by simp [K₁, re, coe_loop]
  have h₂ (z : Circle) : K₂ (0, z) = Circle.exp (im z) := by simp [K₂, im, coe_loop]
  have hp := Circle.isCoveringMap_exp
  let L₁ := hp.liftHomotopy K₁ re h₁
  let L₂ := hp.liftHomotopy K₂ im h₂
  have e₁ (p) : Circle.exp (L₁ p) = K₁ p := congrFun (hp.liftHomotopy_lifts K₁ re h₁) p
  have e₂ (p) : Circle.exp (L₂ p) = K₂ p := congrFun (hp.liftHomotopy_lifts K₂ im h₂) p
  let W : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨L₁ p + L₂ p * Complex.I, fun h =>
    (H p).2 (Prod.ext ?_ ?_)⟩, by fun_prop⟩
  · have hc (z : Circle) : L₁ (1, z) = L₁ (1, 1) ∧ L₂ (1, z) = L₂ (1, 1) :=
      ⟨hp.const_of_comp (g := fun z => L₁ (1, z)) (by fun_prop)
        (fun z w => by simp only [e₁]; simp [K₁]) z 1,
      hp.const_of_comp (g := fun z => L₂ (1, z)) (by fun_prop)
        (fun z w => by simp only [e₂]; simp [K₂]) z 1⟩
    refine Circle.not_nullhomotopic_of_comp_eq_id Circle.toNonzero Circle.ofNonzero
      Circle.ofNonzero_toNonzero ⟨W (1, 1), ⟨⟨W, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩⟩
    · have h : (L₁ (0, z) + L₂ (0, z) * Complex.I : ℂ) = re z + im z * Complex.I := by
        rw [hp.liftHomotopy_zero K₁ re h₁, hp.liftHomotopy_zero K₂ im h₂]
      exact h.trans (Complex.re_add_im _)
    · exact congrArg₂ (fun x y : ℝ => (x + y * Complex.I : ℂ)) (hc z).1 (hc z).2
  · exact (e₁ p).symm.trans (by rw [show L₁ p = 0 by simpa using congrArg Complex.re h]; simp)
  · exact (e₂ p).symm.trans (by rw [show L₂ p = 0 by simpa using congrArg Complex.im h]; simp)

end Surface.PuncturedTorus
