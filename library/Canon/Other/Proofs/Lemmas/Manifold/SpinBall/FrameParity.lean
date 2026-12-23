import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.PairCover
import Canon.Other.Proofs.Lemmas.Topology.CircleParity
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# The spin structure of a four-manifold with trivial tangent bundle

Three independent vectors `u, v, w` of `ℍ` give an orthonormal pair of imaginary quaternions, the
Gram–Schmidt pair of `Im ū v` and `Im ū w`. A full turn of `u` and `v` turns the second member once
around the first, so it lifts to a path of unit quaternions between opposite points. Read through
a trivialisation of the tangent bundle, such as the differential of an immersion in `ℍ`, this
gives a spin structure.
-/

noncomputable section

open Metric Set Function Topology Quaternion Module
open scoped Quaternion Manifold ContDiff Real

namespace Canon.SpinBall

/-- The imaginary part of `ū v`. -/
def conjProd (u v : ℍ[ℝ]) : ℍ[ℝ] := (star u * v).im

/-- `Im ū v` is imaginary. -/
@[simp] theorem re_conjProd (u v : ℍ[ℝ]) : (conjProd u v).re = 0 := by simp [conjProd]

/-- A rotation of `u` and `v` in their plane leaves `Im ū v` unchanged. -/
theorem conjProd_turn {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (u v : ℍ[ℝ]) :
    conjProd (c • u + s • v) (-s • u + c • v) = conjProd u v := by
  ext <;> simp [conjProd] <;> grind

/-- `Im ū w` depends linearly on `u`. -/
theorem conjProd_combination (c s : ℝ) (u v w : ℍ[ℝ]) :
    conjProd (c • u + s • v) w = c • conjProd u w + s • conjProd v w := by
  ext <;> simp [conjProd] <;> ring

/-- For independent `u, v, w` the parts `Im ū v` and `Im ū w` are independent. -/
theorem conjProd_independent {u v w : ℍ[ℝ]} (h : LinearIndependent ℝ ![u, v, w]) {r r' : ℝ}
    (hr : r • conjProd u v + r' • conjProd u w = 0) : r = 0 ∧ r' = 0 := by
  set x := r • v + r' • w with hx
  set t := (star u * x).re
  have hx' : star u * x = (t : ℍ[ℝ]) := by
    have e := congrArg (fun p : ℍ[ℝ] => p.imI) hr
    have e' := congrArg (fun p : ℍ[ℝ] => p.imJ) hr
    have e'' := congrArg (fun p : ℍ[ℝ] => p.imK) hr
    simp [conjProd] at e e' e''
    ext <;> simp [t, hx] <;> linarith
  have key : normSq u • x = t • u := by
    have e : u * (star u * x) = u * (t : ℍ[ℝ]) := by rw [hx']
    rw [← mul_assoc, self_mul_star] at e
    rw [← coe_mul_eq_smul, ← mul_coe_eq_smul, e]
  have hu : u ≠ 0 := h.ne_zero 0
  have hn : normSq u ≠ 0 := by rwa [ne_eq, normSq_eq_zero]
  have h0 := Fintype.linearIndependent_iff.1 h ![-t, normSq u * r, normSq u * r'] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_smul, mul_smul, add_assoc, ← smul_add, ← hx, key]
    module)
  exact ⟨(mul_eq_zero.1 (by simpa using h0 1)).resolve_left hn,
    (mul_eq_zero.1 (by simpa using h0 2)).resolve_left hn⟩

/-- The unit vector along a quaternion. -/
def unit (x : ℍ[ℝ]) : ℍ[ℝ] := ‖x‖⁻¹ • x

/-- The unit vector has norm one. -/
theorem normSq_unit {x : ℍ[ℝ]} (h : x ≠ 0) : normSq (unit x) = 1 := by
  rw [normSq_eq_norm_mul_self, show ‖unit x‖ = 1 from norm_smul_inv_norm h, mul_one]

/-- The part of `x` orthogonal to `a`. -/
def orthPart (a x : ℍ[ℝ]) : ℍ[ℝ] := x - (x * star a).re • a

/-- The Gram–Schmidt pair of `Im ū v` and `Im ū w`. -/
def framePair (u v w : ℍ[ℝ]) : ℍ[ℝ] × ℍ[ℝ] :=
  (unit (conjProd u v), unit (orthPart (unit (conjProd u v)) (conjProd u w)))

/-- For independent vectors `Im ū v` is not zero. -/
theorem conjProd_ne_zero {u v w : ℍ[ℝ]} (h : LinearIndependent ℝ ![u, v, w]) :
    conjProd u v ≠ 0 := fun e =>
  one_ne_zero (conjProd_independent h (r := 1) (r' := 0) (by simp [e])).1

/-- For independent vectors the orthogonal part of `Im ū w` is not zero. -/
theorem orthPart_ne_zero {u v w : ℍ[ℝ]} (h : LinearIndependent ℝ ![u, v, w]) :
    orthPart (unit (conjProd u v)) (conjProd u w) ≠ 0 := fun e => by
  rw [orthPart, unit, sub_eq_zero] at e
  exact one_ne_zero (neg_eq_zero.1
    (conjProd_independent h (r := (conjProd u w * star (‖conjProd u v‖⁻¹ • conjProd u v)).re *
      ‖conjProd u v‖⁻¹) (r' := -1) (by rw [mul_smul, ← e]; module)).2)

/-- The orthogonal part is orthogonal to the given unit. -/
theorem re_mul_star_orthPart {a x : ℍ[ℝ]} (ha : normSq a = 1) :
    (a * star (orthPart a x)).re = 0 := by
  rw [normSq_def'] at ha
  simp [orthPart]
  linear_combination -(x.re * a.re + x.imI * a.imI + x.imJ * a.imJ + x.imK * a.imK) * ha

/-- The Gram–Schmidt pair is orthonormal and imaginary. -/
theorem isPair_framePair {u v w : ℍ[ℝ]} (h : LinearIndependent ℝ ![u, v, w]) :
    IsPair (framePair u v w) := by
  refine ⟨?_, ?_, normSq_unit (conjProd_ne_zero h), normSq_unit (orthPart_ne_zero h), ?_⟩
  · simp [framePair, unit]
  · simp [framePair, unit, orthPart]
  · have := re_mul_star_orthPart (x := conjProd u w) (normSq_unit (conjProd_ne_zero h))
    simp only [framePair]
    rw [show ∀ p q : ℍ[ℝ], (p * star (unit q)).re = ‖q‖⁻¹ * (p * star q).re from fun p q => by
      simp [unit], this, mul_zero]

/-- A square root of a closed curve of the circle that is antipodal to itself half a turn later. -/
theorem exists_sqrt_path (δ : C(Circle, Circle))
    (h : ∀ t : ℝ, δ (Circle.exp (t + π)) = -δ (Circle.exp t)) :
    ∃ r : C(unitInterval, Circle), (∀ t, r t ^ 2 = δ (circlePath t)) ∧ r 1 = -r 0 := by
  let cov := (Circle.isQuotientCoveringMap_npow 2).isCoveringMap
  let ℓ : Path (δ 1) (δ 1) := circlePath.map δ.continuous
  let e := Circle.sqrtPoint (δ 1)
  have he : ℓ 0 = (e : Circle) ^ 2 := ℓ.source.trans e.2.symm
  refine ⟨cov.liftPath ℓ.toContinuousMap e he, congrFun (cov.liftPath_lifts ℓ.toContinuousMap e he),
    ?_⟩
  have hne := Circle.monodromy_ne_of_antipodal ℓ (fun s t hst => by
    show δ (circlePath t) = -δ (circlePath s)
    have hs : circlePath t = Circle.exp (2 * π * s + π) := by
      show Circle.exp (2 * π * t) = _
      rw [hst]; congr 1; ring
    rw [hs, h]
    rfl) e
  have h0 := cov.liftPath_zero ℓ.toContinuousMap e he
  have hsq : (cov.liftPath ℓ.toContinuousMap e he 1) ^ 2 =
      (cov.liftPath ℓ.toContinuousMap e he 0) ^ 2 := by
    have hl := congrFun (cov.liftPath_lifts ℓ.toContinuousMap e he)
    exact (hl 1).trans (ℓ.target.trans (ℓ.source.symm.trans (hl 0).symm))
  refine Circle.ext ?_
  rw [Circle.coe_neg]
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_left fun hc => hne (Subtype.ext ?_)
  · simpa using congrArg (fun z : Circle => (z : ℂ)) hsq
  · exact (Circle.ext hc).trans h0

/-- The quaternion `x + y a` of a complex number `x + y i`. -/
def axial (a : ℍ[ℝ]) (z : ℂ) : ℍ[ℝ] := (z.re : ℍ[ℝ]) + z.im • a

/-- The axial quaternion of the opposite number is the opposite one. -/
theorem axial_neg (a : ℍ[ℝ]) (z : ℂ) : axial a (-z) = -axial a z := by
  simp [axial]; abel

/-- The axial quaternion is homogeneous. -/
theorem axial_smul (a : ℍ[ℝ]) (k : ℝ) (z : ℂ) : axial a (k • z) = k • axial a z := by
  ext <;> simp [axial] <;> ring

/-- The axial quaternion has the norm of the complex number. -/
theorem normSq_axial {a : ℍ[ℝ]} (ha : a.re = 0) (hn : normSq a = 1) (z : ℂ) :
    normSq (axial a z) = Complex.normSq z := by
  rw [normSq_def'] at hn
  simp [axial, normSq_def', Complex.normSq_apply]
  linear_combination z.im ^ 2 * hn + (2 * z.re * z.im) * ha

/-- Squaring commutes with taking axial quaternions. -/
theorem axial_mul_self {a : ℍ[ℝ]} (ha : a * a = -1) (z : ℂ) :
    axial a z * axial a z = axial a (z ^ 2) := by
  have e : ∀ r : ℝ, (r : ℍ[ℝ]) = r • 1 := fun r => by ext <;> simp
  simp only [axial, e, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ha,
    pow_two, Complex.mul_re, Complex.mul_im]
  module

/-- A curve of pairs whose first member is fixed and whose second turns with half a turn giving
the opposite has a lift between opposite points. -/
theorem parity_eq_one_of_turn (δ : C(Circle, Pair)) {a : ℍ[ℝ]} {A B : ℍ[ℝ]}
    (hfst : ∀ t : ℝ, (δ (Circle.exp t)).1.1 = a)
    (hne : ∀ t : ℝ, Real.cos t • A + Real.sin t • B ≠ 0)
    (hA : (a * star A).re = 0) (hB : (a * star B).re = 0) (hA0 : A.re = 0) (hB0 : B.re = 0)
    (hsnd : ∀ t : ℝ, (δ (Circle.exp t)).1.2 = unit (Real.cos t • A + Real.sin t • B)) :
    parity (closedCurveClass δ) = 1 := by
  obtain ⟨har, -, han, -, -⟩ := (δ (Circle.exp 0)).2
  rw [hfst 0] at har han
  have haa := mul_self_of_re_eq_zero har han
  have hA' : A ≠ 0 := by simpa using hne 0
  set b := unit A with hb
  have hbr : b.re = 0 := by simp [hb, unit, hA0]
  have hbb := mul_self_of_re_eq_zero hbr (normSq_unit hA')
  have hab : a * b = -(b * a) := by
    have hd : ∀ p q : ℍ[ℝ], (p * star (unit q)).re = ‖q‖⁻¹ * (p * star q).re := fun p q => by
      simp [unit]
    refine anticommute har hbr ?_
    rw [hb, hd, hA, mul_zero]
  obtain ⟨q₀, hq₀⟩ := surjective_pairMap ⟨(a, b), har, hbr, han, normSq_unit hA', by
    have hd : ∀ p q : ℍ[ℝ], (p * star (unit q)).re = ‖q‖⁻¹ * (p * star q).re := fun p q => by
      simp [unit]
    show (a * star (unit A)).re = 0
    rw [hd, hA, mul_zero]⟩
  have hI : (q₀ : ℍ[ℝ]) * qI * star (q₀ : ℍ[ℝ]) = a := congrArg (fun p : Pair => p.1.1) hq₀
  have hJ : (q₀ : ℍ[ℝ]) * qJ * star (q₀ : ℍ[ℝ]) = b := congrArg (fun p : Pair => p.1.2) hq₀
  let X : Circle → ℍ[ℝ] := fun z => (z : ℂ).re • A + (z : ℂ).im • B
  have hX : ∀ t : ℝ, X (Circle.exp t) = Real.cos t • A + Real.sin t • B := fun t => by
    simp [X, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hXr : ∀ z, (X z).re = 0 := fun z => by simp [X, hA0, hB0]
  have hXa : ∀ z, (a * star (X z)).re = 0 := fun z => by
    simp [X] at hA hB ⊢
    linear_combination (z : ℂ).re * hA + (z : ℂ).im * hB
  let ζ : Circle → ℂ := fun z => ⟨-(X z * b).re, (X z * b * a).re⟩
  have hdec : ∀ z, axial a (ζ z) * b = X z := fun z => by
    have hxa := anticommute har (hXr z) (hXa z)
    have hcomm : a * (X z * b) = X z * b * a := by
      rw [← mul_assoc, hxa, neg_mul, mul_assoc, hab, mul_neg, neg_neg, ← mul_assoc]
    have hy : axial a (ζ z) = -(X z * b) := by
      have e := congrArg (fun p : ℍ[ℝ] => p.imI) hcomm
      have e' := congrArg (fun p : ℍ[ℝ] => p.imJ) hcomm
      have e'' := congrArg (fun p : ℍ[ℝ] => p.imK) hcomm
      rw [normSq_def'] at han
      simp only [ζ, axial]
      generalize X z * b = y at e e' e'' ⊢
      simp at e e' e''
      ext <;> simp [har] <;> grind
    rw [hy, neg_mul, mul_assoc, hbb, mul_neg, mul_one, neg_neg]
  have hnorm : ∀ z, ‖X z‖ = ‖ζ z‖ := fun z => by
    have e := congrArg (fun p => normSq p) (hdec z)
    simp only [map_mul, normSq_axial har han, hb, normSq_unit hA', mul_one,
      normSq_eq_norm_mul_self, Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg (X z), norm_nonneg (ζ z)]
  have hζ0 : ∀ z, ζ z ≠ 0 := fun z h0 => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have := hdec (Circle.exp t)
    rw [h0] at this
    simp [axial] at this
    exact hne t ((hX t).symm.trans this.symm)
  let ψ : C(Circle, Circle) := ⟨fun z => ⟨‖ζ z‖⁻¹ • ζ z,
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hζ0 z))⟩, by
    have hXc : Continuous X := by fun_prop
    have hc : Continuous ζ := Complex.equivRealProdCLM.symm.continuous.comp
      ((Quaternion.continuous_re.comp (hXc.mul continuous_const)).neg.prodMk
        (Quaternion.continuous_re.comp ((hXc.mul continuous_const).mul continuous_const)))
    exact ((hc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hζ0 z)).smul hc).subtype_mk _⟩
  have hanti : ∀ t : ℝ, ψ (Circle.exp (t + π)) = -ψ (Circle.exp t) := fun t => by
    have hx : X (Circle.exp (t + π)) = -X (Circle.exp t) := by
      rw [hX, hX, Real.cos_add_pi, Real.sin_add_pi]; module
    have hz : ζ (Circle.exp (t + π)) = -ζ (Circle.exp t) := by
      apply Complex.ext <;>
        simp only [ζ, hx, neg_mul, re_neg, neg_neg, Complex.neg_re, Complex.neg_im]
    refine Circle.ext ?_
    rw [Circle.coe_neg]
    show ‖ζ _‖⁻¹ • ζ _ = -(‖ζ _‖⁻¹ • ζ _)
    rw [hz, norm_neg, smul_neg]
  obtain ⟨r, hr, hr1⟩ := exists_sqrt_path ψ hanti
  have hun : ∀ t, ‖axial a (r t) * (q₀ : ℍ[ℝ])‖ = 1 := fun t => by
    have e := normSq_axial har han (r t)
    rw [normSq_eq_norm_mul_self, Circle.normSq_coe] at e
    rw [norm_mul, mem_sphere_zero_iff_norm.1 q₀.2, mul_one]
    nlinarith [norm_nonneg (axial a (r t))]
  refine parity_eq_one δ ⟨fun t => ⟨axial a (r t) * q₀, mem_sphere_zero_iff_norm.2 (hun t)⟩,
    Continuous.subtype_mk (((Quaternion.continuous_coe.comp (Complex.continuous_re.comp
      (continuous_subtype_val.comp r.continuous))).add ((Complex.continuous_im.comp
      (continuous_subtype_val.comp r.continuous)).smul continuous_const)).mul continuous_const) _⟩
    (fun t => Subtype.ext (Prod.ext ?_ ?_)) (Subtype.ext ?_)
  · have hn := hun t
    rw [norm_mul, mem_sphere_zero_iff_norm.1 q₀.2, mul_one] at hn
    obtain ⟨s, hs⟩ := Circle.exp_surjective (circlePath t)
    show axial a (r t) * q₀ * qI * star (axial a (r t) * q₀) = (δ (circlePath t)).1.1
    rw [← hs, hfst, star_mul, ← mul_assoc, mul_assoc (axial a (r t)), mul_assoc (axial a (r t)),
      hI]
    rw [show axial a (r t) * a = a * axial a (r t) from by
      simp only [axial, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, coe_commutes],
      mul_assoc, self_mul_star, normSq_eq_norm_mul_self, hn]
    simp
  · obtain ⟨s, hs⟩ := Circle.exp_surjective (circlePath t)
    show axial a (r t) * q₀ * qJ * star (axial a (r t) * q₀) = (δ (circlePath t)).1.2
    rw [← hs, hsnd, ← hX, star_mul, ← mul_assoc, mul_assoc (axial a (r t)),
      mul_assoc (axial a (r t)), hJ]
    have hsw : b * star (axial a (r t)) = axial a (r t) * b := by
      have hst : star (axial a (r t)) = axial a (starRingEnd ℂ (r t : ℂ)) := by
        ext <;> simp [axial, har]
      rw [hst]
      simp only [axial, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Complex.conj_re,
        Complex.conj_im, coe_commutes, hab]
      module
    rw [mul_assoc, hsw, ← mul_assoc, axial_mul_self haa, unit, hnorm, ← hdec, ← smul_mul_assoc]
    have hω : ((r t : ℂ)) ^ 2 = ‖ζ (circlePath t)‖⁻¹ • ζ (circlePath t) :=
      congrArg (fun z : Circle => (z : ℂ)) (hr t)
    rw [hω, hs, axial_smul, smul_mul_assoc]
  · show axial a (r 1) * q₀ = -(axial a (r 0) * q₀)
    rw [hr1, Circle.coe_neg, axial_neg, neg_mul]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : ManifoldOrientation I M} {L : M → E →L[ℝ] ℍ[ℝ]}

/-- The image of the vectors of a frame under a trivialisation of the tangent bundle. -/
def frameImage (L : M → E →L[ℝ] ℍ[ℝ]) (e : PositiveFrames o 4) (i : Fin 4) : ℍ[ℝ] :=
  L (e.1 i).proj (e.1 i).2

/-- The image of a vector of a frame depends continuously on the frame. -/
theorem continuous_frameImage (hL : Continuous fun v : TangentBundle I M => L v.proj v.2)
    (i : Fin 4) : Continuous fun e : PositiveFrames o 4 => frameImage L e i :=
  hL.comp ((continuous_apply i).comp continuous_subtype_val)

/-- The images of the first three vectors of a frame are independent. -/
theorem linearIndependent_frameImage (hd : ∀ x, Bijective (L x))
    (e : PositiveFrames o 4) :
    LinearIndependent ℝ ![frameImage L e 0, frameImage L e 1, frameImage L e 2] := by
  obtain ⟨x, h, hx, g, hg, -, hpos⟩ := e.2
  have hv : LinearIndependent ℝ fun k => ((e.1 (Fin.cast h k)).2 : E) := by
    by_contra hdep
    exact hpos.ne' (g.map_linearDependent _ hdep)
  have hind := (hv.map' (L x).toLinearMap
    (LinearMap.ker_eq_bot.2 (hd x).1)).comp
      (fun j : Fin 3 => Fin.cast h.symm (Fin.castSucc j)) fun a b hab => by
        simpa [Fin.ext_iff] using hab
  have key : ![frameImage L e 0, frameImage L e 1, frameImage L e 2] =
      fun j : Fin 3 => L x (e.1 j.castSucc).2 := by
    funext j
    fin_cases j <;> simp [frameImage, hx]
  rw [key]
  exact hind

/-- The pair of a positive frame. -/
def frameMapPair (hL : Continuous fun v : TangentBundle I M => L v.proj v.2)
    (hd : ∀ x, Bijective (L x)) : C(PositiveFrames o 4, Pair) :=
  ⟨fun e => ⟨framePair (frameImage L e 0) (frameImage L e 1) (frameImage L e 2),
      isPair_framePair (linearIndependent_frameImage hd e)⟩, by
    have h0 := continuous_frameImage (o := o) hL 0
    have h1 := continuous_frameImage (o := o) hL 1
    have h2 := continuous_frameImage (o := o) hL 2
    have hp : ∀ j, Continuous (fun e : PositiveFrames o 4 => frameImage L e j) → Continuous
        fun e : PositiveFrames o 4 => conjProd (frameImage L e 0) (frameImage L e j) := fun j hj =>
      Quaternion.continuous_im.comp (h0.star.mul hj)
    have ha : Continuous fun e : PositiveFrames o 4 =>
        unit (conjProd (frameImage L e 0) (frameImage L e 1)) :=
      ((hp 1 h1).norm.inv₀ fun e => norm_ne_zero_iff.2
        (conjProd_ne_zero (linearIndependent_frameImage hd e))).smul (hp 1 h1)
    have hw : Continuous fun e : PositiveFrames o 4 =>
        orthPart (unit (conjProd (frameImage L e 0) (frameImage L e 1)))
          (conjProd (frameImage L e 0) (frameImage L e 2)) :=
      (hp 2 h2).sub ((Quaternion.continuous_re.comp ((hp 2 h2).mul ha.star)).smul ha)
    exact (ha.prodMk ((hw.norm.inv₀ fun e => norm_ne_zero_iff.2
      (orthPart_ne_zero (linearIndependent_frameImage hd e))).smul hw)).subtype_mk _⟩

/-- A four-manifold whose tangent spaces are identified continuously with `ℍ` has a spin
structure. -/
def spinStructureOfTrivialization (hL : Continuous fun v : TangentBundle I M => L v.proj v.2)
    (hd : ∀ x, Bijective (L x)) (hE : finrank ℝ E = 4) :
    ManifoldSpinStructure o 4 where
  finrank_eq := hE
  monodromy := parity.comp (singularHomologyMap 1 (frameMapPair hL hd))
  monodromy_planeTurn γ hγ := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    obtain ⟨e, he⟩ := hγ
    obtain ⟨x, -, hx, -⟩ := e.2
    set D := L x
    set u := frameImage L e 0 with hu
    set v := frameImage L e 1 with hv
    set w := frameImage L e 2 with hw
    have himg : ∀ (t : ℝ) (i : Fin 4), frameImage L (γ (Circle.exp t)) i =
        if i = 0 then Real.cos t • u + Real.sin t • v
        else if i = 1 then -Real.sin t • u + Real.cos t • v else frameImage L e i := fun t i => by
      obtain ⟨hp, hval⟩ := he t i
      have hD : ∀ j, frameImage L e j = D (e.1 j).2 := fun j => by rw [frameImage, hx]
      have hlin : ∀ (p q : ℝ) (y z : E), D (p • y + q • z) = p • D y + q • D z :=
        fun p q y z => by simp
      rw [frameImage, hp, hx, hval, hu, hv, hD, hD, hD]
      have key : ∀ (A B C : E), D (if i = 0 then A else if i = 1 then B else C) =
          if i = 0 then D A else if i = 1 then D B else D C := fun A B C => by
        split_ifs <;> rfl
      refine (key _ _ _).trans ?_
      exact if_congr Iff.rfl (hlin _ _ _ _) (if_congr Iff.rfl (hlin _ _ _ _) rfl)
    set a := unit (conjProd u v) with ha
    have hw1 : ∀ t : ℝ, conjProd (frameImage L (γ (Circle.exp t)) 0)
        (frameImage L (γ (Circle.exp t)) 1) = conjProd u v := fun t => by
      rw [himg, himg, if_pos rfl, if_neg (by decide), if_pos rfl]
      exact conjProd_turn (Real.cos_sq_add_sin_sq t) u v
    have hw2 : ∀ t : ℝ, orthPart a (conjProd (frameImage L (γ (Circle.exp t)) 0)
        (frameImage L (γ (Circle.exp t)) 2)) =
          Real.cos t • orthPart a (conjProd u w) + Real.sin t • orthPart a (conjProd v w) :=
      fun t => by
        rw [himg, himg, if_pos rfl, if_neg (by decide), if_neg (by decide), conjProd_combination,
          ← hw]
        simp only [orthPart, add_mul, smul_mul_assoc, re_add, re_smul, smul_sub, smul_eq_mul]
        module
    have hind := linearIndependent_frameImage (o := o) hd e
    have han : normSq a = 1 := normSq_unit (conjProd_ne_zero hind)
    have har : a.re = 0 := by simp [ha, unit]
    refine parity_eq_one_of_turn _ (a := a) (A := orthPart a (conjProd u w))
      (B := orthPart a (conjProd v w)) (fun t => ?_) (fun t => ?_) (re_mul_star_orthPart han)
      (re_mul_star_orthPart han) (by simp [orthPart, har]) (by simp [orthPart, har]) fun t => ?_
    · show unit (conjProd _ _) = a
      rw [hw1, ha]
    · rw [← hw2]
      have := orthPart_ne_zero (linearIndependent_frameImage (o := o) hd (γ (Circle.exp t)))
      rwa [hw1, ← ha] at this
    · show unit (orthPart (unit (conjProd _ _)) (conjProd _ _)) = _
      rw [hw1, ← ha, hw2]

/-- A four-manifold immersed in `ℍ` has a spin structure. -/
def spinStructure {f : M → ℍ[ℝ]} (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) 1 f)
    (hd : ∀ x, Bijective (differential I 𝓘(ℝ, ℍ[ℝ]) f x)) (hE : finrank ℝ E = 4) :
    ManifoldSpinStructure o 4 :=
  spinStructureOfTrivialization (L := fun x => differential I 𝓘(ℝ, ℍ[ℝ]) f x)
    ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℍ[ℝ])).continuous).comp
      (hf.continuous_tangentMap le_rfl)) hd hE

end Canon.SpinBall

end
