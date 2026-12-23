/-
The representation of the skein algebra of the punctured plane by winding signs.
-/
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# The winding sign representation of the skein algebra of the punctured plane

At the parameter `A = 1/2 + (√3/2) i`, where `A + A⁻¹ = 1` and `A ^ 2` has order `3`, the skein
algebra of the punctured plane has a representation of dimension one which is not constant on
knots: the class of a framed link acts by `(-1) ^ k`, where `k` is the number of components
that wind an odd number of times around the puncture.  Winding parity is read off the
coordinate `z` through its continuous square roots (`Skein.FramedLink.sqrtSign`).  The file
contains lemmas only.

## Main results

* `Skein.SkeinAlgebra.sqrtSignChar_curveClass_range`: the sign character on the class of a
  simple closed curve.
* `Surface.PuncturedPlane.not_hasSqrtOn_of_isPeripheralLoopAround`: the coordinate `z` has no
  continuous square root along a small loop around the puncture `0` of the Riemann sphere.
* `Surface.PuncturedPlane.offCircle`: the circle of radius `1` around `2`, a simple closed curve
  along which `z` has a square root (`hasSqrtOn_range_offCircle`).
* `Surface.PuncturedPlane.hasSqrtOn_range_iff_even_degree`: along a simple closed curve, `z` has
  a continuous square root exactly when the winding number around the puncture is even.
* `Surface.PuncturedPlane.signRep`: the representation; `isIrreducible_signRep`;
  `signRep_curveClass_of_isPeripheralLoopAround` (small loops around `0` act by `-1`);
  `signRep_curveClass_offCircle` (the circle around `2` acts by `1`);
  `aeval_signRep_curveClass` (the Chebyshev polynomial `T_3` of the operator of a curve is minus
  twice its mod 2 winding number).
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

noncomputable section

namespace Skein.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The sign character on a simple closed curve.**  The class of the vertical band over a
simple closed curve `γ` goes to `1` if the function `u₀` has a continuous square root along `γ`
and to `-1` otherwise. -/
theorem sqrtSignChar_curveClass_range (u₀ : F → ℂ) (hu₀ : Continuous u₀) (hne : ∀ x, u₀ x ≠ 0)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (γ : C(Circle, F)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (hint : ∀ z, I.IsInteriorPoint (γ z)) :
    sqrtSignChar o R A u₀ hu₀ hne hA (curveClass o R A (Set.range γ)) =
      ((pieceSign u₀ (Set.range γ) : ℤ) : R) := by
  rw [curveClass_of_forall_isInteriorPoint o R A (by rintro _ ⟨z, rfl⟩; exact hint z),
    sqrtSignChar_mk]
  have hcoe := coe_ofSet_range_prod_Icc γ hinj hsm hreg hint (by norm_num : (-1 : ℝ) < 1)
  have hconn : IsConnected (Set.range γ ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (isConnected_range γ.continuous).prod (isConnected_Icc (by norm_num))
  have hcl : IsClosed (Set.range γ ×ˢ Set.Icc (-1 : ℝ) 1) :=
    ((isCompact_range γ.continuous).prod isCompact_Icc).isClosed
  rw [FramedLink.sqrtSign_eq_prod _ (C := fun _ : Unit => Set.range γ ×ˢ Set.Icc (-1 : ℝ) 1)
    (fun _ => hconn) (fun _ => hcl) (fun i j h => absurd (Subsingleton.elim i j) h)
    (by rw [hcoe, Set.iUnion_const])]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_unit, pow_one]
  exact congrArg _ (pieceSign_eq_of_iff (hasSqrtOn_prod_Icc_iff (by norm_num : (-1 : ℝ) ≤ 1)))

end Skein.SkeinAlgebra

namespace Skein.SixthRoot

open Polynomial in
/-- The third Chebyshev polynomial `X³ - 3 X` (normalised by `T₀ = 2`) takes the value `2` at
`-1`. -/
theorem eval_C_three_neg_one : (Chebyshev.C ℂ 3).eval (-1) = 2 := by
  have h3 : Chebyshev.C ℂ 3 = X * Chebyshev.C ℂ 2 - Chebyshev.C ℂ 1 := by
    simpa using Chebyshev.C_add_two ℂ 1
  rw [h3, Chebyshev.C_two, Chebyshev.C_one]
  simp

end Skein.SixthRoot

namespace Surface.PuncturedPlane


/-- **A small loop around the puncture `0` has no square root.**  Along a curve of the punctured
plane which is a small loop around the puncture `0` of the Riemann sphere, the coordinate `z` has
no continuous square root. -/
theorem not_hasSqrtOn_of_isPeripheralLoopAround (γ : C(Circle, opens))
    (h : Surface.IsPeripheralLoopAround (Set.range toSphere)ᶜ ((0 : ℂ) : OnePoint ℂ)
      (toSphere '' Set.range γ)) :
    ¬ HasSqrtOn (fun z : opens => (z : ℂ)) (Set.range γ) := by
  obtain ⟨hv, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 h
  have hinfty : ∀ z, f z ≠ OnePoint.infty := by
    intro z hz
    have h1 : (OnePoint.infty : OnePoint ℂ) ∈ Set.range f ∩ (Set.range toSphere)ᶜ :=
      ⟨⟨z, hz⟩, infty_notMem_range_toSphere⟩
    rw [hfV] at h1
    exact OnePoint.infty_ne_coe _ h1
  choose F₀ hF₀ using fun z => OnePoint.ne_infty_iff_exists.1 (hinfty z)
  have hF₀c : Continuous F₀ := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 ?_
    have e : ((↑) : ℂ → OnePoint ℂ) ∘ F₀ = f := funext hF₀
    rw [e]
    exact hf.continuous
  have hF₀i : Function.Injective F₀ := fun z w hzw =>
    hf.injective (by rw [← hF₀, ← hF₀, hzw])
  obtain ⟨a, ha⟩ : ((0 : ℂ) : OnePoint ℂ) ∈ Set.range f :=
    (hfV.symm ▸ Set.mem_singleton _ : ((0 : ℂ) : OnePoint ℂ) ∈ Set.range f ∩ _).1
  have ha0 : F₀ a = 0 := OnePoint.coe_injective (by rw [hF₀, ha])
  have han : ‖(a : ℂ)‖ < 1 := by
    have h1 : ‖(a : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 a.2
    refine lt_of_le_of_ne h1 fun h1' => hv ?_
    rw [← hfC, ← ha]
    exact Set.mem_image_of_mem f h1'
  classical
  let F : ℂ → ℂ := fun z => if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then F₀ ⟨z, hz⟩ else 0
  have hFr : (Metric.closedBall (0 : ℂ) 1).domRestrict F = F₀ := funext fun z => dif_pos z.2
  have hFc : ContinuousOn F (Metric.closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict, hFr]
    exact hF₀c
  have hFi : Set.InjOn F (Metric.closedBall 0 1) := by
    intro z hz w hw hzw
    simp only [F, dif_pos hz, dif_pos hw] at hzw
    exact congrArg Subtype.val (hF₀i hzw)
  have hFa : F a = 0 := by
    simp only [F, dif_pos a.2]
    exact ha0
  have himg : F '' Metric.sphere 0 1 = Subtype.val '' Set.range γ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz
      have h1 : f ⟨z, hzb⟩ ∈ toSphere '' Set.range γ := by
        rw [← hfC]
        exact ⟨⟨z, hzb⟩, by simpa using hz, rfl⟩
      obtain ⟨x, hx, hxe⟩ := h1
      refine ⟨x, hx, ?_⟩
      simp only [F, dif_pos hzb]
      exact OnePoint.coe_injective (by rw [hF₀, ← hxe]; rfl)
    · rintro ⟨x, hx, rfl⟩
      have h1 : toSphere x ∈ f '' {z | ‖(z : ℂ)‖ = 1} := by
        rw [hfC]
        exact Set.mem_image_of_mem _ hx
      obtain ⟨z, hz, hze⟩ := h1
      refine ⟨z, by simpa using hz, ?_⟩
      simp only [F, dif_pos z.2]
      exact OnePoint.coe_injective (by rw [hF₀, hze]; rfl)
  intro hsq
  refine SqrtSection.not_hasSqrtOn_image_sphere hFc hFi han hFa ?_
  rw [himg]
  exact (SqrtSection.hasSqrtOn_image_iff continuous_subtype_val.continuousOn
    Subtype.val_injective.injOn (isCompact_range γ.continuous) fun _ _ => rfl).2 hsq

/-! ### A circle that does not go around the puncture -/

/-- The circle of radius `1` around `2`, as a closed curve of the punctured plane. -/
def offCircle : C(Circle, opens) where
  toFun z := ⟨2 + (z : ℂ), fun h => by
    have h1 : ‖(z : ℂ)‖ = 2 := by
      rw [eq_neg_of_add_eq_zero_right h]
      simp
    rw [Circle.norm_coe] at h1
    norm_num at h1⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The points of the circle around `2` are the complex numbers `2 + z` for `z` of norm `1`. -/
theorem coe_offCircle (z : Circle) : ((offCircle z : opens) : ℂ) = 2 + z := rfl

/-- The circle around `2` is a simple curve. -/
theorem offCircle_injective : Function.Injective offCircle := fun _ _ h =>
  Circle.ext (add_left_cancel (congrArg (fun p : opens => (p : ℂ)) h))

/-- As a curve in the complex numbers, the circle around `2` run by the angle is
`t ↦ 2 + exp (t i)`. -/
theorem coe_offCircle_exp (t : ℝ) :
    ((offCircle (Circle.exp t) : opens) : ℂ) = 2 + Complex.exp (t * Complex.I) := by
  rw [coe_offCircle, Circle.coe_exp]

/-- The circle around `2` is a smooth function of the angle. -/
theorem contMDiff_offCircle :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => offCircle (Circle.exp t)) := by
  refine (ContMDiff.subtypeVal_comp_iff opens _).1 (contMDiff_iff_contDiff.2 ?_)
  have h : (Subtype.val ∘ fun t : ℝ => offCircle (Circle.exp t)) =
      fun t : ℝ => 2 + Complex.exp (t * Complex.I) := funext coe_offCircle_exp
  rw [h]
  exact contDiff_const.add
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const))

/-- The circle around `2` is a regular curve: its differential in the angle does not vanish. -/
theorem mfderiv_offCircle_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => offCircle (Circle.exp t)) t ≠ 0 := by
  intro h0
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => offCircle (Circle.exp t)) t :=
    contMDiff_offCircle.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : opens → ℂ)
      (offCircle (Circle.exp t)) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (Subtype.val ∘ fun t : ℝ => offCircle (Circle.exp t)) t = 0 := by
    rw [mfderiv_comp t hval hγ, h0]
    exact ContinuousLinearMap.comp_zero _
  have h : (Subtype.val ∘ fun t : ℝ => offCircle (Circle.exp t)) =
      fun t : ℝ => 2 + Complex.exp (t * Complex.I) := funext coe_offCircle_exp
  have hd : HasDerivAt (fun s : ℝ => 2 + Complex.exp (s * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    exact h1.cexp.const_add 2
  rw [h, mfderiv_eq_fderiv] at hcomp
  have h2 : deriv (fun s : ℝ => 2 + Complex.exp (s * Complex.I)) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, hcomp]
    rfl
  rw [hd.deriv] at h2
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h2

/-- Along the circle around `2`, which stays in the right half-plane, the coordinate `z` has a
continuous square root. -/
theorem hasSqrtOn_range_offCircle :
    HasSqrtOn (fun z : opens => (z : ℂ)) (Set.range offCircle) := by
  refine ⟨fun x => (x : ℂ) ^ (((2 : ℕ) : ℂ)⁻¹),
    continuous_subtype_val.continuousOn.cpow_const fun x hx => ?_,
    fun x _ => Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨z, rfl⟩ := hx
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h1
  have h2 := neg_abs_le (z : ℂ).re
  rw [coe_offCircle, Complex.add_re]
  simp only [Complex.re_ofNat]
  linarith

/-! ### Square roots along a curve and the parity of its winding number -/

/-- **Square roots and winding numbers.**  Along a simple closed curve of the punctured plane
the coordinate `z` has a continuous square root exactly when the curve winds an even number of
times around the puncture. -/
theorem hasSqrtOn_range_iff_even_degree (γ : C(Circle, opens)) (hγ : Function.Injective γ) :
    HasSqrtOn (fun z : opens => (z : ℂ)) (Set.range γ) ↔
      Even (Circle.degree (direction.comp γ)) := by
  rw [← Set.image_univ, SqrtSection.hasSqrtOn_image_iff
    (u := fun z : Circle => ((γ z : opens) : ℂ)) γ.continuous.continuousOn hγ.injOn
    isCompact_univ fun _ _ => rfl]
  constructor
  · rintro ⟨s, hsc, hs2⟩
    have hsc' : Continuous s := continuousOn_univ.1 hsc
    have hs2' : ∀ z, s z ^ 2 = ((γ z : opens) : ℂ) := fun z => hs2 z (mem_univ z)
    have hs0 : ∀ z, s z ≠ 0 := fun z h0 =>
      coe_ne_zero (γ z) (by rw [← hs2' z, h0]; simp)
    let t : C(Circle, Circle) := Circle.unitVectorMap s hsc' hs0
    have e : direction.comp γ = ⟨fun z => t z ^ (1 : ℤ) * t z ^ (1 : ℤ),
        ((continuous_zpow 1).comp t.continuous).mul ((continuous_zpow 1).comp t.continuous)⟩ := by
      ext z
      have hn : (‖s z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (hs0 z)
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, zpow_one, Circle.coe_mul, t]
      rw [direction, Circle.unitVectorMap_apply, Circle.coe_unitVector,
        Circle.unitVectorMap_apply, Circle.coe_unitVector, ← hs2' z, norm_pow]
      push_cast
      field_simp
    rw [e, Circle.degree_zpow_mul_zpow]
    exact ⟨Circle.degree t, by ring⟩
  · rintro ⟨m, hm⟩
    obtain ⟨Φ, hΦ⟩ := Circle.exists_lift (direction.comp γ)
    let k : ℝ → ℂ := fun t => (Real.sqrt ‖((γ (Circle.exp t) : opens) : ℂ)‖ : ℂ) *
      Complex.exp ((Φ t / 2 : ℝ) * Complex.I)
    have hkc : Continuous k := by
      refine (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_subtype_val.comp (γ.continuous.comp Circle.exp.continuous)).norm)).mul ?_
      exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (Φ.continuous.div_const 2)).mul continuous_const)
    have hk2 : ∀ t, k t ^ 2 = ((γ (Circle.exp t) : opens) : ℂ) := by
      intro t
      have h1 := congrArg (fun w : Circle => (w : ℂ)) (hΦ t)
      simp only [ContinuousMap.comp_apply, Circle.coe_exp] at h1
      rw [direction, Circle.unitVectorMap_apply] at h1
      have h2 := Circle.norm_mul_unitVector ((γ (Circle.exp t) : opens) : ℂ) (coe_ne_zero _)
      have h3 : ((2 : ℕ) : ℂ) * (((Φ t / 2 : ℝ) : ℂ) * Complex.I) = (Φ t : ℂ) * Complex.I := by
        push_cast
        ring
      simp only [k]
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), ← Complex.exp_nat_mul, h3,
        h1]
      exact h2.symm
    have hkper : Function.Periodic k (2 * Real.pi) := by
      intro t
      have h1 := Circle.lift_add_two_pi Φ.continuous hΦ t
      rw [hm] at h1
      have h3 : (((Φ t + ((m + m : ℤ) : ℝ) * (2 * Real.pi)) / 2 : ℝ) : ℂ) * Complex.I =
          ((Φ t / 2 : ℝ) : ℂ) * Complex.I + m * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      simp only [k]
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one, h1, h3, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    let s : Circle → ℂ := fun z => k (Complex.arg (z : ℂ))
    have hs : ∀ t, s (Circle.exp t) = k t := by
      intro t
      have h1 : Circle.exp (Complex.arg (Circle.exp t : ℂ)) = Circle.exp t := Circle.exp_arg _
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
      show k (Complex.arg (Circle.exp t : ℂ)) = k t
      rw [hn]
      exact (hkper.int_mul n) t
    have hsc : Continuous s := by
      refine (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff.2 ?_
      rw [show s ∘ Circle.exp = k from funext hs]
      exact hkc
    refine ⟨s, hsc.continuousOn, fun z _ => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hs, hk2]

/-! ### The representation of the skein algebra by winding signs -/

section Rep

variable (o : Manifold.Orientation 𝓘(ℝ, ℂ) opens)

/-- **The winding sign representation of the skein algebra of the punctured plane.**  At the
parameter `A = 1/2 + (√3/2) i`, where `A + A⁻¹ = 1`, the class of a framed link acts on `ℂ` by
the scalar `(-1) ^ k`, where `k` is the number of components of the link along which the
coordinate `z` has no continuous square root, that is, which wind an odd number of times around
the puncture. -/
def signRep : Skein.SkeinAlgebra o ℂ Skein.SixthRoot.unit →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp
    (Skein.SkeinAlgebra.sqrtSignChar o ℂ Skein.SixthRoot.unit (fun z : opens => (z : ℂ))
      continuous_subtype_val coe_ne_zero Skein.SixthRoot.unit_add_inv)

/-- The winding sign representation is irreducible: it has dimension one. -/
theorem isIrreducible_signRep :
    Representation.IsIrreducible
      (signRep o : Skein.SkeinAlgebra o ℂ Skein.SixthRoot.unit →* Module.End ℂ ℂ) :=
  Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- In the winding sign representation the class of a simple closed curve acts by `1` if the
coordinate `z` has a continuous square root along the curve and by `-1` otherwise. -/
theorem signRep_curveClass_range (γ : C(Circle, opens)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    signRep o (Skein.curveClass o ℂ Skein.SixthRoot.unit (Set.range γ)) =
      ((Skein.pieceSign (fun z : opens => (z : ℂ)) (Set.range γ) : ℤ) : ℂ) •
        (1 : Module.End ℂ ℂ) := by
  unfold signRep
  rw [AlgHom.comp_apply, Skein.SkeinAlgebra.sqrtSignChar_curveClass_range o ℂ _ _ _ _ _ γ hinj
    hsm hreg (fun _ => isInteriorPoint _), Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]

/-- **Small loops around the puncture `0` act by `-1`.** -/
theorem signRep_curveClass_of_isPeripheralLoopAround (γ : C(Circle, opens))
    (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    (h : Surface.IsPeripheralLoopAround (Set.range toSphere)ᶜ ((0 : ℂ) : OnePoint ℂ)
      (toSphere '' Set.range γ)) :
    signRep o (Skein.curveClass o ℂ Skein.SixthRoot.unit (Set.range γ)) =
      (-1 : ℂ) • (1 : Module.End ℂ ℂ) := by
  rw [signRep_curveClass_range o γ hinj hsm hreg,
    Skein.pieceSign_of_not_hasSqrtOn (not_hasSqrtOn_of_isPeripheralLoopAround γ h)]
  norm_num

/-- **The circle around `2` acts by `1`**: it does not go around the puncture. -/
theorem signRep_curveClass_offCircle :
    signRep o (Skein.curveClass o ℂ Skein.SixthRoot.unit (Set.range offCircle)) = 1 := by
  rw [signRep_curveClass_range o offCircle offCircle_injective contMDiff_offCircle
    mfderiv_offCircle_ne_zero, Skein.pieceSign_of_hasSqrtOn hasSqrtOn_range_offCircle,
    Int.cast_one, one_smul]

/-- **The threading relation for the winding sign representation.**  For a simple closed curve
`γ` and an element `g` of the fundamental group that represents it, the Chebyshev polynomial
`T_3` of the operator of `γ` is minus twice the mod 2 winding number of `g` around the
puncture. -/
theorem aeval_signRep_curveClass (γ : C(Circle, opens)) (hinj : Function.Injective γ)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => γ (Circle.exp t)))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0)
    {x₀ : opens} {g : FundamentalGroup opens x₀} (hg : FundamentalGroup.RepresentsLoop g γ) :
    Polynomial.aeval (signRep o (Skein.curveClass o ℂ Skein.SixthRoot.unit (Set.range γ)))
        (Polynomial.Chebyshev.C ℂ (orderOf ((Skein.SixthRoot.unit : ℂ) ^ 2))) =
      -(2 * (((FundamentalGroup.windingSign direction x₀ g : ℤˣ) : ℤ) : ℂ)) •
        (1 : Module.End ℂ ℂ) := by
  rw [signRep_curveClass_range o γ hinj hsm hreg, Skein.SixthRoot.orderOf_sq, Nat.cast_ofNat,
    ← Algebra.algebraMap_eq_smul_one, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
    Algebra.algebraMap_eq_smul_one, FundamentalGroup.windingSign_of_representsLoop direction hg]
  by_cases hsq : HasSqrtOn (fun z : opens => (z : ℂ)) (Set.range γ)
  · rw [Skein.pieceSign_of_hasSqrtOn hsq, Int.cast_one, Skein.SixthRoot.eval_C_three_one,
      ((hasSqrtOn_range_iff_even_degree γ hinj).1 hsq).neg_one_zpow]
    norm_num
  · have hodd : Odd (Circle.degree (direction.comp γ)) :=
      Int.not_even_iff_odd.1 fun hev => hsq ((hasSqrtOn_range_iff_even_degree γ hinj).2 hev)
    rw [Skein.pieceSign_of_not_hasSqrtOn hsq, Int.cast_neg, Int.cast_one,
      Skein.SixthRoot.eval_C_three_neg_one,
      hodd.neg_one_zpow]
    norm_num

end Rep

end Surface.PuncturedPlane
