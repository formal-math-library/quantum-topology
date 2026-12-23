/-
Framings of the unit circle of the complex plane.
-/
import Canon.Lemmas.Links3.Submanifold.BundleMap
import Canon.Lemmas.Links3.Submanifold.Circle
import Canon.Published3.Submanifold.TangentialStructure

/-!
# Framings of the unit circle

A continuous function `c` on the unit circle without zeros gives a framing, which sends the tangent
vector `t * (I * z)` at `z` to `c z * t`.  Every framing is of this form.
-/

open Metric Bundle HigherBord ComplexConjugate

noncomputable section

namespace Published3.Submanifold

/-- The framings of the unit circle: its structures for the trivial line bundle over a point. -/
abbrev CircleFraming : Type :=
  TangentialStructure ℝ (Bundle.Trivial PUnit.{1} ℝ) circle

namespace CircleFraming

/-- The value of a framing of the unit circle on the unit tangent vector `I * z` at `z`. -/
def speed (σ : CircleFraming) (z : circle.1) : ℝ :=
  σ.triv z ⟨((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ)), mul_I_mul_mem z.2 1⟩

/-- The unit tangent vector `I * z` as a point of the tangent bundle of the circle. -/
def unitVector (z : circle.1) : TangentBundle circle :=
  ⟨(z, ((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ))), mul_I_mul_mem z.2 1⟩

/-- The unit tangent vector depends continuously on the point. -/
theorem continuous_unitVector : Continuous unitVector :=
  Continuous.subtype_mk (continuous_id.prodMk
    (continuous_const.mul (continuous_const.mul continuous_subtype_val))) _

/-- The value of a framing on the unit tangent vector depends continuously on the point. -/
theorem continuous_speed (σ : CircleFraming) : Continuous σ.speed :=
  continuous_snd.comp ((Bundle.Trivial.homeomorphProd PUnit.{1} ℝ).continuous.comp
    ((Pullback.continuous_lift ℝ (Bundle.Trivial PUnit.{1} ℝ) σ.base).comp
      (σ.isHomeomorph_triv.continuous.comp continuous_unitVector)))

/-- The value of a framing on the unit tangent vector is not zero. -/
theorem speed_ne_zero (σ : CircleFraming) (z : circle.1) : σ.speed z ≠ 0 := by
  intro h
  have h1 := congrArg Subtype.val ((σ.triv z).map_eq_zero_iff.1 h)
  have h2 : (z : ℂ) = 0 := by simpa using h1
  have h3 := mem_sphere_zero_iff_norm.1 z.2
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

/-- The framing of the unit circle that sends the tangent vector `t * (I * z)` at `z` to `c z * t`,
for a continuous function `c` without zeros. -/
def ofSpeed (c : C(circle.1, ℝ)) (hc : ∀ z, c z ≠ 0) : CircleFraming where
  base := ContinuousMap.const _ PUnit.unit
  triv z := circleTriv z.2 (hc z)
  isHomeomorph_triv := by
    have h : Continuous fun p : TangentBundle circle =>
        c p.1.1 * ((p.1.1 : ℂ).re * p.1.2.im - (p.1.1 : ℂ).im * p.1.2.re) := by fun_prop
    exact isHomeomorph_of_continuous (M := circle.1) (E := Bundle.Trivial PUnit.{1} ℝ)
      (fun _ hz => ⟨1, circleEquation, isLocalEquation_circle hz⟩) (fun _ => PUnit.unit)
      (fun z => circleTriv z.2 (hc z))
      ((Bundle.Trivial.homeomorphProd PUnit.{1} ℝ).symm.continuous.comp
        (continuous_const.prodMk h))

theorem speed_ofSpeed (c : C(circle.1, ℝ)) (hc : ∀ z, c z ≠ 0) (z : circle.1) :
    (ofSpeed c hc).speed z = c z := by
  have h := re_sq_add_im_sq z.2
  change c z * ((z : ℂ).re * (((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ))).im -
    (z : ℂ).im * (((1 : ℝ) : ℂ) * (Complex.I * (z : ℂ))).re) = c z
  simp
  linear_combination c z * h

/-- A tangent vector of the unit circle at `z` is a real multiple of the unit tangent vector. -/
theorem eq_smul_unitVector {z : circle.1} (v : tangentSpace circle.1 (z : ℂ)) :
    v = ((z : ℂ).re * (v : ℂ).im - (z : ℂ).im * (v : ℂ).re) • ⟨(unitVector z).1.2, (unitVector z).2⟩ := by
  have h1 := (mem_tangentSpace_circle z.2).1 v.2
  have h2 := re_sq_add_im_sq z.2
  refine Subtype.ext (Complex.ext ?_ ?_)
  · simp [unitVector]
    linear_combination (v : ℂ).re * -h2 + (z : ℂ).re * h1
  · simp [unitVector]
    linear_combination (v : ℂ).im * -h2 + (z : ℂ).im * h1

/-- A framing of the unit circle sends `v` to the product of its value on the unit tangent vector
with the coordinate of `v`. -/
theorem triv_apply (σ : CircleFraming) (z : circle.1) (v : tangentSpace circle.1 (z : ℂ)) :
    σ.triv z v = σ.speed z * ((z : ℂ).re * (v : ℂ).im - (z : ℂ).im * (v : ℂ).re) := by
  conv_lhs => rw [eq_smul_unitVector v, map_smul]
  exact mul_comm _ _

/-- A framing of the unit circle is determined by its values on the unit tangent vectors. -/
theorem ext_speed {σ τ : CircleFraming} (h : ∀ z, σ.speed z = τ.speed z) : σ = τ := by
  have ht : ∀ z v, (σ.triv z v : ℝ) = τ.triv z v := fun z v => by
    rw [triv_apply, triv_apply, h]
  obtain ⟨b, t, hb⟩ := σ
  obtain ⟨b', t', hb'⟩ := τ
  obtain rfl : b = b' := ContinuousMap.ext fun _ => rfl
  obtain rfl : t = t' := funext fun z => LinearEquiv.ext (ht z)
  rfl

end CircleFraming

end Published3.Submanifold
