import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphere

/-!
# The ball of forms of trace two

Hyperbolic space with its sphere at infinity is the compact ball of cone forms of trace two. The
ratio of the exponentials of the distances from two points extends to the whole ball continuously,
and on the sphere it is the inverse square root of the Poisson kernel.

## Main definitions

* `Canon.UpperHalfSpace3.ConeBall`
* `Canon.UpperHalfSpace3.growth`

## Main results

* `Canon.UpperHalfSpace3.exp_dist_eq_mul_growth`
* `Canon.UpperHalfSpace3.growth_ofIdeal`
-/

noncomputable section

open MeasureTheory Set Topology Real

namespace Canon.UpperHalfSpace3

/-- The cone forms of trace two. -/
def ConeBall : Type :=
  {x : Fin 4 → ℝ // IsConeForm x ∧ formTrace x = 2}

namespace ConeBall

instance : TopologicalSpace ConeBall :=
  inferInstanceAs (TopologicalSpace {x : Fin 4 → ℝ // IsConeForm x ∧ formTrace x = 2})

instance : T2Space ConeBall :=
  inferInstanceAs (T2Space {x : Fin 4 → ℝ // IsConeForm x ∧ formTrace x = 2})

instance : TopologicalSpace.MetrizableSpace ConeBall :=
  inferInstanceAs
    (TopologicalSpace.MetrizableSpace {x : Fin 4 → ℝ // IsConeForm x ∧ formTrace x = 2})

instance : SecondCountableTopology ConeBall :=
  inferInstanceAs (SecondCountableTopology {x : Fin 4 → ℝ // IsConeForm x ∧ formTrace x = 2})

instance : MeasurableSpace ConeBall := borel ConeBall

instance : BorelSpace ConeBall := ⟨rfl⟩

/-- The coordinates are continuous. -/
@[fun_prop]
theorem continuous_val : Continuous (fun b : ConeBall => b.1) :=
  continuous_subtype_val

/-- Each coordinate is continuous. -/
@[fun_prop]
theorem continuous_coord (i : Fin 4) : Continuous (fun b : ConeBall => b.1 i) :=
  (continuous_apply i).comp continuous_val

instance : CompactSpace ConeBall :=
  isCompact_iff_compactSpace.1 isCompact_coneForm

/-- The product of a form with itself. -/
def normForm (b : ConeBall) : ℝ := formInner b.1 b.1

/-- The product of a form with itself is non-negative. -/
theorem normForm_nonneg (b : ConeBall) : 0 ≤ normForm b := by
  have h := b.2.1.2.2.1
  simp only [normForm, formInner]
  linarith

/-- The product of a form with itself is continuous. -/
@[fun_prop]
theorem continuous_normForm : Continuous normForm := by
  unfold normForm formInner
  fun_prop

/-- The trace of the image of a form is positive. -/
theorem formTrace_formAction_pos (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (b : ConeBall) :
    0 < formTrace (formAction e b.1) := by
  linarith [half_formTrace_formAction e b.1,
    formInner_pos (lorentzPoint_timelike (e⁻¹ default)) b.2.1]

instance : SMul (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) ConeBall where
  smul e b := ⟨(2 / formTrace (formAction e b.1)) • formAction e b.1, by
    have ht : formTrace ((2 / formTrace (formAction e b.1)) • formAction e b.1) = 2 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (formTrace_formAction_pos e b).ne']
    have hq : 0 ≤ formInner ((2 / formTrace (formAction e b.1)) • formAction e b.1)
        ((2 / formTrace (formAction e b.1)) • formAction e b.1) := by
      rw [formInner_smul_smul, formInner_formAction]
      exact mul_nonneg (mul_self_nonneg _) (normForm_nonneg b)
    generalize (2 / formTrace (formAction e b.1)) • formAction e b.1 = x at ht hq
    have ht' : x 0 + x 1 = 2 := ht
    simp only [formInner] at hq
    have hm : x 2 ^ 2 + x 3 ^ 2 ≤ x 0 * x 1 := by linarith
    refine ⟨⟨?_, ?_, hm, ht ▸ two_pos⟩, ht⟩ <;>
      by_contra hn <;> nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]⟩

/-- The coordinates of the image of a form. -/
theorem coe_smul (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (b : ConeBall) :
    (e • b).1 = (2 / formTrace (formAction e b.1)) • formAction e b.1 :=
  rfl

instance : ContinuousConstSMul (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) ConeBall where
  continuous_const_smul e := continuous_induced_rng.2 <|
    (continuous_const.div (formTrace.continuous_of_finiteDimensional.comp
      ((formAction e).continuous.comp continuous_val))
      fun b => (formTrace_formAction_pos e b).ne').smul
      ((formAction e).continuous.comp continuous_val)

/-- A point of the sphere at infinity as a point of the ball. -/
def ofIdeal (θ : IdealSphere) : ConeBall := ⟨θ.1, θ.isConeForm, θ.2.2⟩

/-- The sphere at infinity is closed in the ball. -/
theorem isClosedEmbedding_ofIdeal : IsClosedEmbedding ofIdeal := by
  refine Continuous.isClosedEmbedding (continuous_induced_rng.2 IdealSphere.continuous_val)
    fun θ η h => Subtype.ext (congrArg Subtype.val h :)

/-- The sphere at infinity is where the product of a form with itself vanishes. -/
theorem range_ofIdeal : range ofIdeal = {b | normForm b = 0} := by
  ext b
  exact ⟨fun ⟨θ, hθ⟩ => hθ ▸ θ.2.1, fun h => ⟨⟨b.1, h, b.2.2⟩, rfl⟩⟩

/-- The inclusion of the sphere at infinity is equivariant. -/
theorem smul_ofIdeal (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (θ : IdealSphere) :
    e • ofIdeal θ = ofIdeal (e • θ) :=
  rfl

end ConeBall

/-- The form of trace two of a point. -/
def coneDirection (p : UpperHalfSpace3) : ConeBall :=
  ⟨(2 / formTrace (lorentzPoint p)) • lorentzPoint p, by
    obtain ⟨h0, h1, h2, ht⟩ := (lorentzPoint_mem p).1
    have hc : (0 : ℝ) < 2 / formTrace (lorentzPoint p) := by positivity
    have htr : formTrace ((2 / formTrace (lorentzPoint p)) • lorentzPoint p) = 2 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ht.ne']
    refine ⟨⟨?_, ?_, ?_, by rw [htr]; exact two_pos⟩, htr⟩ <;>
      simp only [Pi.smul_apply, smul_eq_mul]
    · positivity
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 / formTrace (lorentzPoint p)))]⟩

/-- A point's form of trace two depends continuously on it. -/
@[fun_prop]
theorem continuous_coneDirection : Continuous coneDirection :=
  continuous_induced_rng.2 <| (continuous_const.div
    (formTrace.continuous_of_finiteDimensional.comp continuous_lorentzPoint)
    fun p => (lorentzPoint_mem p).1.2.2.2.ne').smul continuous_lorentzPoint

/-- The product of the form of a point with itself. -/
theorem normForm_coneDirection (p : UpperHalfSpace3) :
    (coneDirection p).normForm = (cosh (dist default p) ^ 2)⁻¹ := by
  show formInner ((2 / formTrace (lorentzPoint p)) • lorentzPoint p) _ = _
  rw [coneDirection, formInner_smul_smul, formInner_lorentzPoint, dist_self, cosh_zero,
    formTrace_lorentzPoint, mul_one]
  have := (cosh_pos (dist default p)).ne'
  field_simp

/-- The action moves the form of a point to that of its image. -/
theorem smul_coneDirection (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p : UpperHalfSpace3) :
    e • coneDirection p = coneDirection (e p) := by
  refine Subtype.ext ?_
  have h1 := (lorentzPoint_mem p).1.2.2.2.ne'
  have h2 := (lorentzPoint_mem (e p)).1.2.2.2.ne'
  rw [ConeBall.coe_smul]
  simp only [coneDirection, map_smul, formAction_lorentzPoint, smul_smul, smul_eq_mul]
  congr 1
  field_simp

/-- The ratio `exp (d (e (0, 1), p)) / exp (d ((0, 1), p))`, extended to the ball. -/
def growth (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (b : ConeBall) : ℝ :=
  (formInner (lorentzPoint (e default)) b.1 +
      √(formInner (lorentzPoint (e default)) b.1 ^ 2 - b.normForm)) / (1 + √(1 - b.normForm))

/-- The ratio is positive. -/
theorem growth_pos (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (b : ConeBall) : 0 < growth e b :=
  div_pos (add_pos_of_pos_of_nonneg (formInner_pos (lorentzPoint_timelike _) b.2.1)
    (sqrt_nonneg _)) (by positivity)

/-- The ratio is continuous. -/
@[fun_prop]
theorem continuous_growth (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) : Continuous (growth e) := by
  unfold growth formInner
  exact Continuous.div (by fun_prop) (by fun_prop) fun b => (by positivity)

/-- The exponential of the distance from the image of `(0, 1)`. -/
theorem exp_dist_eq_mul_growth (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p : UpperHalfSpace3) :
    exp (dist (e default) p) = exp (dist default p) * growth e (coneDirection p) := by
  have hexp : ∀ d : ℝ, 0 ≤ d → exp d = cosh d + √(cosh d ^ 2 - 1) := fun d hd => by
    rw [show cosh d ^ 2 - 1 = sinh d ^ 2 by linarith [cosh_sq_sub_sinh_sq d],
      sqrt_sq (sinh_nonneg_iff.2 hd), cosh_add_sinh]
  set c := cosh (dist default p)
  have hc : 0 < c := cosh_pos _
  have hr : formInner (lorentzPoint (e default)) (coneDirection p).1 =
      cosh (dist (e default) p) / c := by
    rw [coneDirection, ← one_smul ℝ (lorentzPoint (e default)), formInner_smul_smul,
      formInner_lorentzPoint, formTrace_lorentzPoint]
    field_simp
    rfl
  have hs : ∀ x : ℝ, √((x / c) ^ 2 - (c ^ 2)⁻¹) = √(x ^ 2 - 1) / c := fun x => by
    rw [div_pow, ← one_div, ← sub_div, sqrt_div' _ (by positivity), sqrt_sq hc.le]
  rw [growth, hr, normForm_coneDirection, hs, hexp _ dist_nonneg,
    hexp (dist default p) dist_nonneg,
    show (1 : ℝ) - (c ^ 2)⁻¹ = (c / c) ^ 2 - (c ^ 2)⁻¹ by rw [div_self hc.ne', one_pow], hs]
  have hs0 := sqrt_nonneg (c ^ 2 - 1)
  field_simp
  rfl

/-- On the sphere at infinity the ratio is the inverse square root of the Poisson kernel. -/
theorem growth_ofIdeal (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (θ : IdealSphere) :
    growth e (ConeBall.ofIdeal θ) = (√(poisson (e default) θ))⁻¹ := by
  have hpos := θ.formInner_pos (e default)
  have h0 : (ConeBall.ofIdeal θ).normForm = 0 := θ.2.1
  rw [growth, h0, sub_zero, sub_zero, sqrt_one, poisson, sqrt_inv, inv_inv,
    show (ConeBall.ofIdeal θ).1 = θ.1 from rfl, sqrt_sq hpos.le]
  ring

end Canon.UpperHalfSpace3

end
