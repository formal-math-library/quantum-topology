import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HermitianMean
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FormInner
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure

/-!
# The sphere at infinity as null forms

Every isometry of hyperbolic space acts linearly on the coordinates of forms and keeps their
product. The null forms of trace two make up the sphere at infinity, on which the isometries act,
and the inverse square of the product with the form of a point is the Poisson kernel of that point,
with value one at `(0, 1)`.

## Main definitions

* `Canon.UpperHalfSpace3.formAction`: the linear action of the isometries on forms.
* `Canon.UpperHalfSpace3.IdealSphere`: the null forms of trace two.
* `Canon.UpperHalfSpace3.poisson`: the Poisson kernel.
-/

noncomputable section

open Matrix MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

/-- Conjugation negates the last coordinate of a form. -/
theorem lorentzPoint_conjugation (p : UpperHalfSpace3) :
    lorentzPoint (conjugation p) =
      ![lorentzPoint p 0, lorentzPoint p 1, lorentzPoint p 2, -lorentzPoint p 3] := by
  funext k
  fin_cases k <;> simp [lorentzPoint_eq, conjugation, Complex.normSq_conj]

/-- An isometry is linear on the forms of points. -/
theorem exists_formMap (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ∃ A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ, ∀ p, lorentzPoint (e p) = A (lorentzPoint p) := by
  obtain ⟨g, ε, hg⟩ := exists_matrix_smul e
  let C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, cond ε (-1) 1]
  refine ⟨Matrix.toLin' (congrMatrix g * C), fun p => ?_⟩
  rw [hg, lorentzPoint_smul, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
  congr 1
  funext k
  cases ε <;> fin_cases k <;> simp [C, lorentzPoint_conjugation, Matrix.mulVec_diagonal]

/-- Linear maps of forms that agree on the forms of points are equal. -/
theorem formMap_ext {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B : (Fin 4 → ℝ) →ₗ[ℝ] E} (h : ∀ p, A (lorentzPoint p) = B (lorentzPoint p)) : A = B := by
  have key : ∀ (z : ℂ) (t : ℝ), 0 < t →
      (A - B) ![Complex.normSq z + t ^ 2, 1, z.re, z.im] = 0 := fun z t ht => by
    have := h ⟨z, t, ht⟩
    rw [lorentzPoint_eq, map_smul, map_smul] at this
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact (IsUnit.smul_left_cancel (isUnit_iff_ne_zero.2 (inv_ne_zero ht.ne'))).1 this
  have h1 := key 0 1 one_pos
  have h2 := key 0 2 two_pos
  have h3 := key 1 1 one_pos
  have h4 := key Complex.I 1 one_pos
  refine sub_eq_zero.1 ((Pi.basisFun ℝ (Fin 4)).ext fun i => ?_)
  have e0 : (Pi.single 0 1 : Fin 4 → ℝ) = (1 / 3 : ℝ) •
      (![Complex.normSq 0 + (2 : ℝ) ^ 2, 1, (0 : ℂ).re, (0 : ℂ).im] -
        ![Complex.normSq 0 + (1 : ℝ) ^ 2, 1, (0 : ℂ).re, (0 : ℂ).im]) := by
    funext k; fin_cases k <;> simp <;> norm_num
  have e1 : (Pi.single 1 1 : Fin 4 → ℝ) =
      ![Complex.normSq 0 + (1 : ℝ) ^ 2, 1, (0 : ℂ).re, (0 : ℂ).im] - Pi.single 0 1 := by
    funext k; fin_cases k <;> simp
  have e2 : (Pi.single 2 1 : Fin 4 → ℝ) =
      ![Complex.normSq 1 + (1 : ℝ) ^ 2, 1, (1 : ℂ).re, (1 : ℂ).im] -
        ![Complex.normSq 0 + (1 : ℝ) ^ 2, 1, (0 : ℂ).re, (0 : ℂ).im] - Pi.single 0 1 := by
    funext k; fin_cases k <;> simp
  have e3 : (Pi.single 3 1 : Fin 4 → ℝ) =
      ![Complex.normSq Complex.I + (1 : ℝ) ^ 2, 1, Complex.I.re, Complex.I.im] -
        ![Complex.normSq 0 + (1 : ℝ) ^ 2, 1, (0 : ℂ).re, (0 : ℂ).im] - Pi.single 0 1 := by
    funext k; fin_cases k <;> simp
  have d0 : (A - B) (Pi.single 0 1) = 0 := by rw [e0, map_smul, map_sub, h1, h2]; simp
  rw [Pi.basisFun_apply, LinearMap.zero_apply]
  fin_cases i
  · exact d0
  · show (A - B) (Pi.single 1 1) = 0
    rw [e1, map_sub, h1, d0, sub_zero]
  · show (A - B) (Pi.single 2 1) = 0
    rw [e2, map_sub, map_sub, h3, h1, d0]; simp
  · show (A - B) (Pi.single 3 1) = 0
    rw [e3, map_sub, map_sub, h4, h1, d0]; simp

/-- The linear action of the isometries on forms. -/
def formAction : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) →*
    ((Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ) where
  toFun e := (exists_formMap e).choose.toContinuousLinearMap
  map_one' := by
    refine ContinuousLinearMap.coe_injective (formMap_ext fun p => ?_)
    exact ((exists_formMap 1).choose_spec p).symm
  map_mul' e f := by
    refine ContinuousLinearMap.coe_injective (formMap_ext fun p => ?_)
    show (exists_formMap (e * f)).choose (lorentzPoint p) =
      (exists_formMap e).choose ((exists_formMap f).choose (lorentzPoint p))
    rw [← (exists_formMap (e * f)).choose_spec, ← (exists_formMap f).choose_spec,
      ← (exists_formMap e).choose_spec]
    rfl

/-- The action carries the form of a point to that of its image. -/
@[simp]
theorem formAction_lorentzPoint (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p : UpperHalfSpace3) :
    formAction e (lorentzPoint p) = lorentzPoint (e p) :=
  ((exists_formMap e).choose_spec p).symm

/-- The action keeps the product. -/
@[simp]
theorem formInner_formAction (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (x y : Fin 4 → ℝ) :
    formInner (formAction e x) (formAction e y) = formInner x y := by
  let A := (formAction e : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
  suffices h : (formBilin.compl₁₂ A A) = formBilin from
    LinearMap.congr_fun₂ h x y
  refine formMap_ext fun p => formMap_ext fun q => ?_
  simp [A, formInner_lorentzPoint, e.isometry.dist_eq]

/-- The action inverted undoes the action. -/
theorem formAction_inv_apply (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (x : Fin 4 → ℝ) :
    formAction e⁻¹ (formAction e x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    inv_mul_cancel, map_one]
  rfl

/-- Half the trace of the image of a form. -/
theorem half_formTrace_formAction (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (x : Fin 4 → ℝ) :
    formTrace (formAction e x) / 2 = formInner (lorentzPoint (e⁻¹ default)) x := by
  conv_rhs => rw [← formInner_formAction e, formAction_lorentzPoint,
    IsometryEquiv.apply_inv_self, formInner_lorentzPoint_default]

/-- The sphere at infinity: the null forms of trace two. -/
def IdealSphere : Type :=
  {x : Fin 4 → ℝ // formInner x x = 0 ∧ formTrace x = 2}

namespace IdealSphere

instance : TopologicalSpace IdealSphere :=
  inferInstanceAs (TopologicalSpace {x : Fin 4 → ℝ // formInner x x = 0 ∧ formTrace x = 2})

instance : T2Space IdealSphere :=
  inferInstanceAs (T2Space {x : Fin 4 → ℝ // formInner x x = 0 ∧ formTrace x = 2})

instance : TopologicalSpace.MetrizableSpace IdealSphere :=
  inferInstanceAs
    (TopologicalSpace.MetrizableSpace {x : Fin 4 → ℝ // formInner x x = 0 ∧ formTrace x = 2})

instance : SecondCountableTopology IdealSphere :=
  inferInstanceAs
    (SecondCountableTopology {x : Fin 4 → ℝ // formInner x x = 0 ∧ formTrace x = 2})

instance : MeasurableSpace IdealSphere := borel IdealSphere

instance : BorelSpace IdealSphere := ⟨rfl⟩

/-- The coordinates are continuous. -/
@[fun_prop]
theorem continuous_val : Continuous (fun θ : IdealSphere => θ.1) :=
  continuous_subtype_val

/-- A point of the sphere is a cone form. -/
theorem isConeForm (θ : IdealSphere) : IsConeForm θ.1 := by
  obtain ⟨h, ht⟩ := θ.2
  have ht' : θ.1 0 + θ.1 1 = 2 := ht
  simp only [formInner] at h
  have hm : θ.1 2 ^ 2 + θ.1 3 ^ 2 = θ.1 0 * θ.1 1 := by linarith
  have hp : 0 ≤ θ.1 0 * θ.1 1 := by rw [← hm]; positivity
  refine ⟨?_, ?_, hm.le, ?_⟩
  · by_contra hn
    nlinarith
  · by_contra hn
    nlinarith
  · rw [ht]; norm_num

instance : CompactSpace IdealSphere :=
  isCompact_iff_compactSpace.1 (isCompact_coneForm.of_isClosed_subset
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq formTrace.continuous_of_finiteDimensional continuous_const))
    fun x hx => ⟨IdealSphere.isConeForm ⟨x, hx⟩, hx.2⟩)

/-- The product with the form of a point is positive. -/
theorem formInner_pos (p : UpperHalfSpace3) (θ : IdealSphere) :
    0 < formInner (lorentzPoint p) θ.1 :=
  UpperHalfSpace3.formInner_pos (lorentzPoint_timelike p) θ.isConeForm

/-- The product with the form of `(0, 1)` is one. -/
theorem formInner_default (θ : IdealSphere) :
    formInner (lorentzPoint default) θ.1 = 1 := by
  rw [formInner_lorentzPoint_default, θ.2.2]
  norm_num

/-- Twice the product of two points of the sphere. -/
theorem two_mul_formInner (η θ : IdealSphere) :
    2 * formInner η.1 θ.1 =
      (η.1 0 - θ.1 0) ^ 2 + (η.1 2 - θ.1 2) ^ 2 + (η.1 3 - θ.1 3) ^ 2 := by
  obtain ⟨hn, ht⟩ := η.2
  obtain ⟨hn', ht'⟩ := θ.2
  replace ht : η.1 1 = 2 - η.1 0 := by linarith [show η.1 0 + η.1 1 = 2 from ht]
  replace ht' : θ.1 1 = 2 - θ.1 0 := by linarith [show θ.1 0 + θ.1 1 = 2 from ht']
  simp only [formInner, ht, ht'] at hn hn' ⊢
  linear_combination hn + hn'

/-- The product vanishes only on the diagonal of the sphere. -/
theorem eq_of_formInner_eq_zero {η θ : IdealSphere} (h : formInner η.1 θ.1 = 0) : η = θ := by
  have h' := two_mul_formInner η θ
  rw [h, mul_zero] at h'
  have e0 : η.1 0 = θ.1 0 := by nlinarith
  have e2 : η.1 2 = θ.1 2 := by nlinarith
  have e3 : η.1 3 = θ.1 3 := by nlinarith
  have e1 : η.1 1 = θ.1 1 := by
    linarith [show η.1 0 + η.1 1 = 2 from η.2.2, show θ.1 0 + θ.1 1 = 2 from θ.2.2]
  exact Subtype.ext (funext fun k => by fin_cases k <;> assumption)

/-- Distinct ideal points have a positive product. -/
theorem formInner_pos_of_ne {l₁ l₂ : IdealSphere} (hl : l₁ ≠ l₂) : 0 < formInner l₁.1 l₂.1 :=
  (formInner_nonneg l₁.isConeForm l₂.isConeForm).lt_of_ne fun h =>
    hl (eq_of_formInner_eq_zero h.symm)

/-- The trace of the image of a point of the sphere is positive. -/
theorem formTrace_formAction_pos (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (θ : IdealSphere) :
    0 < formTrace (formAction e θ.1) := by
  have := half_formTrace_formAction e θ.1
  linarith [formInner_pos (e⁻¹ default) θ]

instance : SMul (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) IdealSphere where
  smul e θ := ⟨(2 / formTrace (formAction e θ.1)) • formAction e θ.1, by
    rw [formInner_smul_smul, formInner_formAction, θ.2.1, mul_zero], by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (formTrace_formAction_pos e θ).ne']⟩

/-- The coordinates of the image of a point of the sphere. -/
theorem coe_smul (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (θ : IdealSphere) :
    (e • θ).1 = (2 / formTrace (formAction e θ.1)) • formAction e θ.1 :=
  rfl

instance : MulAction (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) IdealSphere where
  one_smul θ := Subtype.ext <| by simp [coe_smul, θ.2.2]
  mul_smul e f θ := Subtype.ext <| by
    have hf := (formTrace_formAction_pos f θ).ne'
    have hef := (formTrace_formAction_pos (e * f) θ).ne'
    have hm : formAction (e * f) θ.1 = formAction e (formAction f θ.1) := by rw [map_mul]; rfl
    rw [hm] at hef
    simp only [coe_smul, hm, map_smul, smul_smul, smul_eq_mul]
    congr 1
    field_simp

instance : ContinuousConstSMul (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) IdealSphere where
  continuous_const_smul e := continuous_induced_rng.2 <|
    (continuous_const.div (formTrace.continuous_of_finiteDimensional.comp
      ((formAction e).continuous.comp continuous_val))
      fun θ => (formTrace_formAction_pos e θ).ne').smul
      ((formAction e).continuous.comp continuous_val)

/-- An isometry that fixes an ideal point multiplies its form by a positive number. -/
theorem exists_formAction_eq_smul {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} {θ : IdealSphere}
    (h : e • θ = θ) : ∃ c : ℝ, 0 < c ∧ formAction e θ.1 = c • θ.1 := by
  have ht := formTrace_formAction_pos e θ
  refine ⟨formTrace (formAction e θ.1) / 2, by positivity, ?_⟩
  have hθ := congrArg Subtype.val h
  rw [coe_smul] at hθ
  refine Eq.trans ?_ (congrArg ((formTrace (formAction e θ.1) / 2) • ·) hθ)
  simp only [smul_smul]
  rw [div_mul_div_cancel₀ two_ne_zero, div_self ht.ne', one_smul]

/-- An isometry moves an ideal point to any ideal point whose form is in proportion to the image
of its form. -/
theorem smul_eq_of_formAction_eq {e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} {θ η : IdealSphere}
    {k : ℝ} (hk : k ≠ 0) (h : formAction e θ.1 = k • η.1) : e • θ = η := by
  refine Subtype.ext ?_
  rw [coe_smul, h, map_smul, η.2.2, smul_smul, smul_eq_mul]
  convert one_smul ℝ η.1 using 2
  field_simp

end IdealSphere

/-- An isometry fixes an ideal point exactly when it multiplies its form by a positive number. -/
theorem smul_eq_iff_exists_formAction_eq (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (θ : IdealSphere) : e • θ = θ ↔ ∃ r : ℝ, 0 < r ∧ formAction e θ.1 = r • θ.1 := by
  constructor
  · exact IdealSphere.exists_formAction_eq_smul
  · rintro ⟨r, hr, h⟩
    exact IdealSphere.smul_eq_of_formAction_eq hr.ne' h

/-- The Poisson kernel of a point, one at `(0, 1)`. -/
def poisson (p : UpperHalfSpace3) (θ : IdealSphere) : ℝ :=
  (formInner (lorentzPoint p) θ.1 ^ 2)⁻¹

/-- The kernel is positive. -/
theorem poisson_pos (p : UpperHalfSpace3) (θ : IdealSphere) : 0 < poisson p θ :=
  inv_pos.2 (pow_pos (θ.formInner_pos p) 2)

/-- The kernel of `(0, 1)` is one. -/
@[simp]
theorem poisson_default (θ : IdealSphere) : poisson default θ = 1 := by
  simp [poisson, θ.formInner_default]

/-- The kernel is continuous in both variables. -/
@[fun_prop]
theorem continuous_poisson :
    Continuous fun z : UpperHalfSpace3 × IdealSphere => poisson z.1 z.2 := by
  have h := continuous_lorentzPoint
  unfold poisson
  refine (Continuous.pow ?_ 2).inv₀ fun z => pow_ne_zero 2 (z.2.formInner_pos z.1).ne'
  have hθ : Continuous fun z : UpperHalfSpace3 × IdealSphere => z.2.1 :=
    IdealSphere.continuous_val.comp continuous_snd
  have hp : Continuous fun z : UpperHalfSpace3 × IdealSphere => lorentzPoint z.1 :=
    h.comp continuous_fst
  have hc : ∀ i, Continuous fun z : UpperHalfSpace3 × IdealSphere => lorentzPoint z.1 i :=
    fun i => (continuous_apply i).comp hp
  have hd : ∀ i, Continuous fun z : UpperHalfSpace3 × IdealSphere => z.2.1 i :=
    fun i => (continuous_apply i).comp hθ
  exact (((((hc 0).mul (hd 1)).add ((hc 1).mul (hd 0))).div_const 2).sub
    ((hc 2).mul (hd 2))).sub ((hc 3).mul (hd 3))

/-- Isometries carry the kernel to the kernel, up to the kernel of the preimage of `(0, 1)`. -/
theorem poisson_smul_smul (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (p : UpperHalfSpace3)
    (θ : IdealSphere) : poisson (e p) (e • θ) = poisson p θ / poisson (e⁻¹ default) θ := by
  have ht := half_formTrace_formAction e θ.1
  have hpos := (IdealSphere.formTrace_formAction_pos e θ).ne'
  have hq := (θ.formInner_pos (e⁻¹ default)).ne'
  have hp := (θ.formInner_pos p).ne'
  rw [poisson, IdealSphere.coe_smul, ← one_smul ℝ (lorentzPoint (e p)), formInner_smul_smul,
    ← formAction_lorentzPoint, formInner_formAction, poisson, poisson, ← ht]
  field_simp

end Canon.UpperHalfSpace3

end
