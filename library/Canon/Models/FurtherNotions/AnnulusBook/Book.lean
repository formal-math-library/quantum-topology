/-
The open book of `S² × S¹` with annuli for pages.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.HeegaardFloer.SphereCircleModel
import Canon.Lemmas.Manifold3.SphereCircleEquator
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The annulus open book of `S² × S¹`

The two poles of the sphere times the circle are the binding of an open book of `S² × S¹`, whose
pages are the half great circles between the poles times the circle.  The rotations of the sphere
about the axis of the poles turn the pages into each other, so the monodromy is the identity.

## Main definitions

* `HeegaardFloer.AnnulusBook.form`: the standard contact form of `S² × S¹`.
* `HeegaardFloer.AnnulusBook.binding`, `HeegaardFloer.AnnulusBook.angle`: the open book.
* `HeegaardFloer.AnnulusBook.turn`: the rotations.

## Main results

* `HeegaardFloer.AnnulusBook.mem_binding_iff`: the points of the binding.
* `HeegaardFloer.AnnulusBook.isPageTurn_turn`: the rotations turn the pages.
-/

open scoped Manifold ContDiff Real
open Set Metric

noncomputable section

namespace HeegaardFloer.AnnulusBook

open SphereCircleModel (Space)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Space times the complex plane, in which the product of the sphere and the circle lies. -/
abbrev Ambient : Type := EuclideanSpace ℝ (Fin 3) × ℂ

/-- The product of the sphere and the circle in it. -/
def embedding (p : Space) : Ambient := (p.1, p.2)

/-- The one-form `y₂ dy₀ - y₀ dy₂ - y₁ (w₀ dw₁ - w₁ dw₀)` of the ambient space. -/
def ambientForm (a : Ambient) : Ambient [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Ambient ℝ (0 : Fin 1)
    (a.1 2 • (EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℂ) -
      a.1 0 • (EuclideanSpace.proj (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ _ ℂ) -
      a.1 1 • (a.2.re • Complex.imCLM - a.2.im • Complex.reCLM).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ))

/-- The standard contact form of `S² × S¹`: in the coordinates `(y, exp (i t))` it is
`y₂ dy₀ - y₀ dy₂ - y₁ dt`. -/
def form : (x : Space) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, Ambient) embedding ambientForm

/-- The function `-y₀ + i y₂`, which vanishes on the binding. -/
def pageFun (p : Space) : ℂ :=
  ⟨-(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 2⟩

/-- The projection of the open book. -/
def angle (p : Space) : ℂ := pageFun p / (‖pageFun p‖ : ℂ)

/-- The sign of a component of the binding. -/
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The sign is a square root of one. -/
theorem sign_mul_self (i : Fin 2) : sign i * sign i = 1 := by
  unfold sign; split_ifs <;> norm_num

/-- The components have different signs. -/
theorem sign_injective : Function.Injective sign := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp [sign] at h ⊢ <;> norm_num at h

/-- The pole over which a component of the binding lies. -/
def pole (i : Fin 2) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, -sign i, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three, sq, sign_mul_self]⟩

/-- A component of the binding: one pole of the sphere times the circle. -/
def bindingFun (i : Fin 2) (t : ℝ) : Space := (pole i, Circle.exp (sign i * t))

/-- The components are smooth. -/
theorem contMDiff_bindingFun (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (bindingFun i) :=
  SphereCircleModel.contMDiff_ofProd.comp (contMDiff_const.prodMk
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff))

/-- The binding of the open book: over one pole the circle is followed forward, over the other
backward. -/
def binding : Knot.Link (𝓡 3) Space 2 where
  toFun := bindingFun
  contMDiff' := contMDiff_bindingFun
  periodic' i t := Prod.ext rfl (Circle.exp_eq_exp.2 ⟨if i = 0 then 1 else -1, by
    unfold sign; split_ifs <;> push_cast <;> ring⟩)
  mfderiv_ne_zero' i t h := by
    have hd := (SphereCircleModel.contMDiff_coe_snd.mdifferentiableAt (by simp)
      (x := bindingFun i t)).hasMFDerivAt.comp t
        ((contMDiff_bindingFun i).mdifferentiableAt (by simp) (x := t)).hasMFDerivAt
    rw [h, ContinuousLinearMap.comp_zero] at hd
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((sign i * t : ℝ) * Complex.I))
        (Complex.exp ((sign i * t : ℝ) * Complex.I) * (sign i * Complex.I)) t := by
      have := (((hasDerivAt_id t).const_mul (sign i)).ofReal_comp.mul_const Complex.I).cexp
      simpa using this
    have h2 := hasMFDerivAt_unique hd (h1.hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => Circle.coe_exp (sign i * t)))
    have h3 : (0 : ℂ) =
        (1 : ℝ) • (Complex.exp ((sign i * t : ℝ) * Complex.I) * (sign i * Complex.I)) :=
      congrArg (fun A => A (1 : ℝ)) h2
    have h4 := sign_mul_self i
    rw [one_smul, eq_comm, mul_eq_zero, mul_eq_zero] at h3
    simp only [Complex.exp_ne_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero, or_false,
      false_or] at h3
    rw [h3] at h4
    norm_num at h4
  injective' i j s t h := by
    have h1 : sign i = sign j := by
      have := congrArg (fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3)) 1) h
      simpa [bindingFun, pole] using this
    obtain rfl := sign_injective h1
    refine ⟨rfl, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
    refine ⟨if i = 0 then m else -m, ?_⟩
    unfold sign at hm
    split_ifs at hm ⊢ <;> push_cast at hm ⊢ <;> linarith

/-- The height of a point, its coordinate along the axis of the poles. -/
abbrev height (p : Space) : ℝ := (p.1 : EuclideanSpace ℝ (Fin 3)) 1

/-- The three coordinates of the point of the sphere. -/
theorem sum_sq (p : Space) : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
    (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 :=
  Manifold3.sphere_fin_three_sq p.1

/-- The binding is the set of zeros of the function. -/
theorem mem_binding_iff (p : Space) : p ∈ ⋃ i, range (binding i) ↔ pageFun p = 0 := by
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, t, rfl⟩
    apply Complex.ext <;> simp [pageFun, binding, bindingFun, pole]
  · intro h
    have h0 : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := neg_eq_zero.1 (congrArg Complex.re h)
    have h2 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := congrArg Complex.im h
    have h1 := sum_sq p
    rw [h0, h2] at h1
    have h3 : height p = -1 ∨ height p = 1 := by
      have : (height p - 1) * (height p + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)
    obtain ⟨i, hi⟩ : ∃ i, height p = -sign i := by
      rcases h3 with h3 | h3
      · exact ⟨0, by simp [sign, h3]⟩
      · exact ⟨1, by simp [sign, h3]⟩
    refine mem_iUnion.2 ⟨i, sign i * Complex.arg p.2, Prod.ext (Subtype.ext ?_) ?_⟩
    · ext k
      fin_cases k <;> simp [binding, bindingFun, pole, h0, h2, hi]
    · show Circle.exp (sign i * (sign i * _)) = _
      rw [← mul_assoc, sign_mul_self, one_mul, Circle.exp_arg]

/-- The rotation of space about the axis of the poles. -/
def rotate (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t * y 0 + Real.sin t * y 2, y 1, Real.cos t * y 2 - Real.sin t * y 0]

/-- Rotations add. -/
theorem rotate_add (s t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    rotate s (rotate t y) = rotate (s + t) y := by
  ext k
  fin_cases k <;> simp [rotate, Real.cos_add, Real.sin_add] <;> ring

/-- The rotation by zero. -/
theorem rotate_zero (y : EuclideanSpace ℝ (Fin 3)) : rotate 0 y = y := by
  ext k
  fin_cases k <;> simp [rotate]

/-- The rotation of the sphere, on the product. -/
def turnFun (t : ℝ) (p : Space) : Space :=
  (⟨rotate t p.1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [rotate, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination sum_sq p + ((p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2) * Real.sin_sq_add_cos_sq t⟩, p.2)

/-- The rotations are continuous in the angle and the point. -/
theorem continuous_turnFun {T : Type*} [TopologicalSpace T] {f : T → ℝ} {g : T → Space}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => turnFun (f x) (g x) := by
  have hc : ∀ k : Fin 3, Continuous fun x => ((g x).1 : EuclideanSpace ℝ (Fin 3)) k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp hg))
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp hg)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((Real.continuous_cos.comp hf).mul (hc 0)).add ((Real.continuous_sin.comp hf).mul (hc 2))
  · exact hc 1
  · exact ((Real.continuous_cos.comp hf).mul (hc 2)).sub ((Real.continuous_sin.comp hf).mul (hc 0))

/-- The rotations of the sphere as homeomorphisms of the product. -/
def turn (t : ℝ) : Space ≃ₜ Space where
  toFun := turnFun t
  invFun := turnFun (-t)
  left_inv p := Prod.ext (Subtype.ext ((rotate_add _ _ _).trans (by
    rw [neg_add_cancel, rotate_zero]))) rfl
  right_inv p := Prod.ext (Subtype.ext ((rotate_add _ _ _).trans (by
    rw [add_neg_cancel, rotate_zero]))) rfl
  continuous_toFun := continuous_turnFun continuous_const continuous_id
  continuous_invFun := continuous_turnFun continuous_const continuous_id

/-- The rotations turn the function. -/
theorem pageFun_turn (t : ℝ) (p : Space) : pageFun (turn t p) = Circle.exp t * pageFun p := by
  apply Complex.ext <;>
    simp [pageFun, turn, turnFun, rotate, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> ring

/-- The rotations turn the projection of the open book. -/
theorem angle_turn (t : ℝ) (p : Space) : angle (turn t p) = Circle.exp t * angle p := by
  rw [angle, pageFun_turn, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
  rfl

/-- **The rotations turn the pages.** -/
theorem isPageTurn_turn : IsContactDiagram.IsPageTurn binding angle turn :=
  ⟨continuous_turnFun continuous_fst continuous_snd,
    fun p => Prod.ext (Subtype.ext (rotate_zero _)) rfl, fun t p hp => by
    have h := (mem_binding_iff p).1 hp
    have h0 : (p.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := neg_eq_zero.1 (congrArg Complex.re h)
    have h2 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := congrArg Complex.im h
    refine Prod.ext (Subtype.ext ?_) rfl
    ext k
    fin_cases k <;> simp [turn, turnFun, rotate, h0, h2],
    fun t p _ => angle_turn t p⟩

end HeegaardFloer.AnnulusBook

end
