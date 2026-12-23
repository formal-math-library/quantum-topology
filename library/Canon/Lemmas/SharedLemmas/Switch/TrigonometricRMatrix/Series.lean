/-
The series of the kernel of a family of operators and of its triple expression.
-/
import Canon.Lemmas.SharedLemmas.Switch.TrigonometricRMatrix.Solutions
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Kernel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The series of a kernel

For arguments of negative real part the unitarity of the kernel of a family of operators and the
triple expression of its tensor are series in exponentials. By uniqueness of Fourier coefficients
they vanish exactly when the family satisfies the equations degree by degree.

## Main results

* `SharedLemmas.Trigonometric.eq_zero_of_hasSum_loopExp`: uniqueness of the coefficients.
* `SharedLemmas.Trigonometric.form_map_iff`: unitarity.
* `SharedLemmas.Trigonometric.hasSum_pairTriple`: the triple expression.
-/

noncomputable section

open Module TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld Complex Filter Topology Set

namespace SharedLemmas.Trigonometric

/-- A series in the powers of `exp (u / N)` that vanishes for negative real part has zero
coefficients. -/
theorem eq_zero_of_hasSum_loopExp {N : ℕ} (hN : N ≠ 0) {c : ℤ → ℂ}
    (h : ∀ u : ℂ, u.re < 0 → HasSum (fun n ↦ loopExp N n u * c n) 0) (m : ℤ) : c m = 0 := by
  have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := 1)
    (μ := MeasureTheory.volume) (f := fun _ ↦ (0 : ℂ))
    (F := fun n t ↦ exp ((n - m : ℤ) * (2 * Real.pi * I) * t) * (loopExp N n (-1) * c n))
    (fun n _ ↦ ‖loopExp N n (-1) * c n‖) (fun n ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun n ↦ .of_forall fun t _ ↦ by simp [norm_exp])
    (.of_forall fun _ _ ↦ (h (-1) (by simp)).summable.norm) intervalIntegrable_const
    (.of_forall fun t _ ↦ ?_)
  · have h2 := h1.congr_fun (g := fun n ↦ if n = m then loopExp N m (-1) * c m else 0) fun n ↦ by
      rw [intervalIntegral.integral_mul_const]
      split_ifs with hn
      · simp [hn]
      · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.2 (sub_ne_zero.2 hn))
          two_pi_I_ne_zero), ofReal_one, mul_one, exp_int_mul_two_pi_mul_I]
        simp
    rw [intervalIntegral.integral_zero] at h2
    exact (mul_eq_zero.1 (h2.unique (hasSum_ite_eq m _)).symm).resolve_left (exp_ne_zero _)
  · refine ((mul_zero (exp (-m * (2 * Real.pi * I * t)))) ▸
      (h (N * (2 * Real.pi * I * t) + -1) (by simp)).mul_left _).congr_fun fun n ↦ ?_
    rw [loopExp_add_arg, mul_assoc (loopExp N n _), ← mul_assoc (exp (-m * _)),
      show loopExp N n (N * (2 * Real.pi * I * t)) = exp (n * (2 * Real.pi * I * t)) by
        unfold loopExp; congr 1; field_simp, ← exp_add]
    congr 2
    push_cast
    ring

/-- The same for a series in two variables. -/
theorem eq_zero_of_hasSum_loopExp₂ {N : ℕ} (hN : N ≠ 0) {c : ℤ × ℤ → ℂ}
    (h : ∀ x y : ℂ, x.re < 0 → y.re < 0 →
      HasSum (fun p : ℤ × ℤ ↦ loopExp N p.1 x * loopExp N p.2 (x + y) * c p) 0) (m n : ℤ) :
    c (m, n) = 0 := by
  refine eq_zero_of_hasSum_loopExp hN (c := fun m ↦ c (m, n)) (fun x hx ↦ ?_) m
  have hs := fun y hy ↦ (Equiv.prodComm ℤ ℤ).hasSum_iff.2 (h x y hx hy)
  have h0 : loopExp N n x * ∑' m, loopExp N m x * c (m, n) = 0 := by
    refine eq_zero_of_hasSum_loopExp hN
      (c := fun n ↦ loopExp N n x * ∑' m, loopExp N m x * c (m, n)) (fun y hy ↦ ?_) n
    refine ((hs y hy).prod_fiberwise fun n ↦
      ((hs y hy).summable.prod_factor n).hasSum).congr_fun fun n ↦ ?_
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, loopExp_add_arg]
    ring
  rw [← (mul_eq_zero.1 h0).resolve_left (exp_ne_zero _)]
  refine Summable.hasSum ?_
  have := ((hs (-1) (by simp)).summable.prod_factor n).mul_left (loopExp N n (x + -1))⁻¹
  refine this.congr fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [mul_right_comm (loopExp N m x), mul_comm _ (loopExp N n (x + -1))]
  exact inv_mul_cancel_left₀ (exp_ne_zero _) _

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g} {D : ℕ}

omit [FiniteDimensional ℂ g] in
/-- A homogeneous vector pairs with the component of the opposite degree. -/
theorem form_eq_gradingProj (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate) {n : ℤ} :
    (∀ v ∈ V n, ∀ w, B v w = B v (gradingProj N V (-n) w)) ∧
      ∀ w ∈ V (-n), ∀ v, B v w = B (gradingProj N V n v) w :=
  ⟨fun v hv w ↦ by rw [← hV.form_gradingProj hB, hV.gradingProj_apply_self hB hv],
    fun w hw v ↦ by rw [hV.form_gradingProj hB, hV.gradingProj_apply_self hB hw]⟩

omit [FiniteDimensional ℂ g] in
/-- The three pairings of the components of three vectors in a series of the triple expression. -/
theorem form_lie_add (hs : B.IsSymm) (hinv : B.lieInvariant g) (hV : IsPeriodicGrading B N V)
    (hmem : ∀ {n : ℤ} {x : g}, x ∈ V n → F n x ∈ V n)
    (hform : ∀ {n : ℤ} {x y : g}, x ∈ V n → y ∈ V (-n) → B (F n x) y + B x (F (-n) y) = B x y)
    {m n : ℤ} {θ η ζ : g} (hθ : θ ∈ V (-(m + n))) (hη : η ∈ V m) (hζ : ζ ∈ V n) :
    B ⁅F m η, F n ζ⁆ θ + B ⁅θ - F (-(m + n)) θ, F n ζ⁆ η + B ⁅θ - F (-(m + n)) θ, η - F m η⁆ ζ =
      B (⁅F m η, F n ζ⁆ - F (m + n) (⁅F m η, ζ⁆ + ⁅η, F n ζ⁆ - ⁅η, ζ⁆)) θ := by
  have hassoc : ∀ u v w : g, B ⁅u, v⁆ w = B u ⁅v, w⁆ := fun u v w ↦ by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, neg_neg]
  have hw : ⁅F m η, ζ⁆ + ⁅η, F n ζ⁆ - ⁅η, ζ⁆ ∈ V (m + n) :=
    sub_mem (add_mem (hV.lie_mem (hmem hη) hζ) (hV.lie_mem hη (hmem hζ))) (hV.lie_mem hη hζ)
  have h := hform hθ (by rwa [neg_neg])
  rw [neg_neg] at h
  rw [hassoc _ (F n ζ) η, hassoc _ (η - F m η) ζ, map_sub, LinearMap.sub_apply, hs.eq _ θ,
    hs.eq _ θ, ← lie_skew (F n ζ) η]
  simp only [map_add, map_sub, map_neg, LinearMap.sub_apply, sub_lie] at h ⊢
  linear_combination h

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

section Family

variable (hV : IsPeriodicGrading B N V) (hB : B.Nondegenerate)
  (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))

include hV hB hD in
/-- The two series of the kernel on a vector. -/
theorem hasSum_loopKernel_apply {u : ℂ} (hu : u.re < 0) (η : g) :
    HasSum (fun n ↦ loopExp N n u • F n (gradingProj N V n η)) (-loopKernel N V F u η) ∧
      HasSum (fun n ↦ loopExp N n (-u) • (gradingProj N V n η - F n (gradingProj N V n η)))
        (loopKernel N V F (-u) η) :=
  ⟨(ContinuousLinearMap.apply ℂ g η).hasSum (hasSum_loopKernel_of_re_neg hD hV hB hu),
    (ContinuousLinearMap.apply ℂ g η).hasSum (hasSum_loopKernel_of_re_pos hD hV hB
      (show 0 < (-u).re by simpa using hu))⟩

variable (hmem : ∀ {n : ℤ} {x : g}, x ∈ V n → F n x ∈ V n)

include hV hB hD hmem in
/-- The kernel is unitary exactly when the family satisfies the equation of the form. -/
theorem form_map_iff : (∀ {n : ℤ} {x y : g}, x ∈ V n → y ∈ V (-n) →
      B (F n x) y + B x (F (-n) y) = B x y) ↔ ∀ u : ℂ, u.re < 0 → ∀ η θ,
      B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ) = 0 := by
  have key : ∀ u : ℂ, u.re < 0 → ∀ η θ, HasSum (fun n ↦ loopExp N n u *
      (B (gradingProj N V n η) (gradingProj N V (-n) θ) -
        (B (F n (gradingProj N V n η)) (gradingProj N V (-n) θ) +
        B (gradingProj N V n η) (F (-n) (gradingProj N V (-n) θ)))))
      (B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ)) := fun u hu η θ ↦ by
    have h1 := (LinearMap.toContinuousLinearMap (B.flip θ)).hasSum
      (hasSum_loopKernel_apply hV hB hD hu η).1
    have h2 := (Equiv.neg ℤ).hasSum_iff.2 ((LinearMap.toContinuousLinearMap (B η)).hasSum
      (hasSum_loopKernel_apply hV hB hD hu θ).2)
    have h3 := h2.sub h1
    have e : B (loopKernel N V F u η) θ + B η (loopKernel N V F (-u) θ) =
        LinearMap.toContinuousLinearMap (B η) (loopKernel N V F (-u) θ) -
          LinearMap.toContinuousLinearMap (B.flip θ) (-loopKernel N V F u η) := by
      simp [add_comm]
    rw [e]
    refine h3.congr_fun fun n ↦ ?_
    have hn := gradingProj_mem N V (-n) θ
    simp only [Function.comp_apply, Equiv.neg_apply, LinearMap.coe_toContinuousLinearMap',
      map_smul, smul_eq_mul, LinearMap.BilinForm.flip_apply, loopExp_neg, neg_neg,
      (form_eq_gradingProj hV hB).2 _ hn η, (form_eq_gradingProj hV hB).2 _ (hmem hn) η,
      (form_eq_gradingProj hV hB).1 _ (hmem (gradingProj_mem N V n η)) θ, map_sub]
    ring
  refine ⟨fun h u hu η θ ↦ (key u hu η θ).unique ?_, fun h n x y hx hy ↦ ?_⟩
  · simp only [h (gradingProj_mem _ _ _ _) (gradingProj_mem _ _ _ _), sub_self, mul_zero,
      hasSum_zero]
  · have := eq_zero_of_hasSum_loopExp hV.ne_zero (fun u hu ↦ h u hu x y ▸ key u hu x y) n
    rwa [hV.gradingProj_apply_self hB hx, hV.gradingProj_apply_self hB hy, sub_eq_zero,
      eq_comm] at this

include hV hB hD hmem in
/-- The series of the triple expression of a tensor whose operator is the kernel. -/
theorem hasSum_pairTriple (hs : B.IsSymm) (hinv : B.lieInvariant g)
    (hform : ∀ {n : ℤ} {x y : g}, x ∈ V n → y ∈ V (-n) → B (F n x) y + B x (F (-n) y) = B x y)
    {r : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u)
    {x y : ℂ} (hx : x.re < 0) (hy : y.re < 0) (θ η ζ : g) :
    HasSum (fun p : ℤ × ℤ ↦ loopExp N p.1 x * loopExp N p.2 (x + y) *
        B (⁅F p.1 (gradingProj N V p.1 η), F p.2 (gradingProj N V p.2 ζ)⁆ - F (p.1 + p.2)
          (⁅F p.1 (gradingProj N V p.1 η), gradingProj N V p.2 ζ⁆ +
            ⁅gradingProj N V p.1 η, F p.2 (gradingProj N V p.2 ζ)⁆ -
            ⁅gradingProj N V p.1 η, gradingProj N V p.2 ζ⁆)) (gradingProj N V (-(p.1 + p.2)) θ))
      (pairTriple B θ η ζ (yangBaxterTriple ℂ (r x) (r (x + y)) (r y))) := by
  have hxy : (x + y).re < 0 := by simp only [add_re]; linarith
  have htr : ∀ u : ℂ, u.re < 0 → ∀ ξ, B.tensorOperator (r u) ξ = -loopKernel N V F (-u) ξ :=
    fun u hu ξ ↦ by
      refine sub_eq_zero.1 (hB.2 _ fun w ↦ ?_)
      rw [sub_neg_eq_add, map_add, ← LinearMap.BilinForm.apply_tensorOperator_comm hs, hr]
      exact (form_map_iff hV hB hD hmem).1 hform u hu w ξ
  have hK := fun {u : ℂ} (hu : u.re < 0) ↦ hasSum_loopKernel_apply hV hB hD hu
  let β : g → g →L[ℂ] g →L[ℂ] ℂ := fun ξ ↦
    (ContinuousLinearMap.compL ℂ g g ℂ (LinearMap.toContinuousLinearMap (B.flip ξ))).comp adCLM
  have hβ : ∀ ξ v w, β ξ v w = B ⁅v, w⁆ ξ := fun _ _ _ ↦ rfl
  have hβ' : ∀ ξ a v b w, β ξ (a • v) (b • w) = a * b * B ⁅v, w⁆ ξ := fun ξ a v b w ↦ by
    rw [hβ, smul_lie, lie_smul, smul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  let e₂ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (-(p.1 + p.2), p.2), fun p ↦ (-(p.1 + p.2), p.2),
    fun p ↦ by simp, fun p ↦ by simp⟩
  let e₃ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (-(p.1 + p.2), p.1), fun p ↦ (p.2, -(p.1 + p.2)),
    fun p ↦ by simp, fun p ↦ by simp⟩
  have h1 := hasSum_bilinear (β θ) (hK hx η).1 (hK hxy ζ).1
  have h2 := e₂.hasSum_iff.2 (hasSum_bilinear (β η) (hK hx θ).2 (hK hy ζ).1)
  have h3 := e₃.hasSum_iff.2 (hasSum_bilinear (β ζ) (hK hxy θ).2 (hK hy η).2)
  have e : pairTriple B θ η ζ (yangBaxterTriple ℂ (r x) (r (x + y)) (r y)) =
      β θ (-loopKernel N V F x η) (-loopKernel N V F (x + y) ζ) +
        β η (loopKernel N V F (-x) θ) (-loopKernel N V F y ζ) +
        β ζ (loopKernel N V F (-(x + y)) θ) (loopKernel N V F (-y) η) := by
    rw [yangBaxterTriple, map_add, map_add, pairTriple_legBracketOne hs,
      pairTriple_legBracketTwo hs, pairTriple_legBracketThree, hr, hr, hr, htr x hx, htr _ hxy,
      htr y hy]
    simp only [hβ, neg_lie, lie_neg, neg_neg]
  rw [e]
  refine ((h1.add h2).add h3).congr_fun fun ⟨m, n⟩ ↦ ?_
  have hη := gradingProj_mem N V m η
  have hζ := gradingProj_mem N V n ζ
  have hθ := gradingProj_mem N V (-(m + n)) θ
  have hθ' := sub_mem hθ (hmem hθ)
  have s2 : loopExp N (-(m + n)) (-x) * loopExp N n y = loopExp N m x * loopExp N n (x + y) := by
    rw [loopExp_neg, neg_neg, loopExp_add, loopExp_add_arg, mul_assoc]
  have s3 : loopExp N (-(m + n)) (-(x + y)) * loopExp N m (-y) =
      loopExp N m x * loopExp N n (x + y) := by
    rw [loopExp_neg, neg_neg, loopExp_add, mul_right_comm, ← loopExp_add_arg, add_neg_cancel_right]
  have t1 := (form_eq_gradingProj hV hB).1 _ (hV.lie_mem (hmem hη) (hmem hζ)) θ
  have t2 := (form_eq_gradingProj hV hB).1 _ (hV.lie_mem hθ' (hmem hζ)) η
  have t3 := (form_eq_gradingProj hV hB).1 _ (hV.lie_mem hθ' (sub_mem hη (hmem hη))) ζ
  have key := form_lie_add hs hinv hV hmem hform hθ hη hζ
  rw [show -(-(m + n) + n) = m by ring] at t2
  rw [show -(-(m + n) + m) = n by ring] at t3
  simp only [Function.comp_apply, e₂, e₃, Equiv.coe_fn_mk, hβ', t1, t2, t3, s2, s3, ← key]
  ring

end Family

end SharedLemmas.Trigonometric
