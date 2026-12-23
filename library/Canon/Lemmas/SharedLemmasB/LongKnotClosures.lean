import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.Lemmas.Knot.SingularLinkMap
import Canon.Lemmas.Vassiliev.Curve

/-!
# Vassiliev invariants of long knots from those of knots in the 3-sphere

The two ends of a long knot run to infinity along one line, so the point at infinity closes it to a
knot in the 3-sphere.  Singular long knots, the families that unfold them and their resolutions are
closed in the same way.  Hence a Vassiliev invariant of knots in the 3-sphere, evaluated on the
closures, is a Vassiliev invariant of long knots of the same order.

## Main definitions

* `SharedLemmasB.LongKnotClosures.closure`: the closure of a long knot.
* `SharedLemmasB.LongKnotClosures.singularClosure`: the closure of a singular long knot.

## Main results

* `SharedLemmasB.LongKnotClosures.isVassilievOfOrderLE`: Vassiliev invariants of knots are Vassiliev
  invariants of long knots.
-/

open Metric Knot Real Filter
open scoped Manifold ContDiff Topology

namespace SharedLemmasB.LongKnotClosures

/-! ### Half angles -/

/-- Two angles are equal up to whole turns exactly when the tangents of their halves agree, where
the tangent is infinite if the cosine vanishes. -/
theorem exists_sub_eq_iff (s t : ℝ) : (∃ m : ℤ, s - t = m * (2 * π)) ↔
    (cos (s / 2) = 0 ∧ cos (t / 2) = 0) ∨
      cos (s / 2) ≠ 0 ∧ cos (t / 2) ≠ 0 ∧ tan (s / 2) = tan (t / 2) := by
  have h : (∃ m : ℤ, s - t = m * (2 * π)) ↔ sin (s / 2 - t / 2) = 0 := by
    rw [sin_eq_zero_iff]
    exact exists_congr fun m => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [h, sin_sub]
  have hs := sin_sq_add_cos_sq (s / 2)
  have ht := sin_sq_add_cos_sq (t / 2)
  by_cases h1 : cos (s / 2) = 0 <;> by_cases h2 : cos (t / 2) = 0
  · simp [h1, h2]
  · have h3 : sin (s / 2) ≠ 0 := fun h0 => by simp [h0, h1] at hs
    simp [h1, h2, h3]
  · have h3 : sin (t / 2) ≠ 0 := fun h0 => by simp [h0, h2] at ht
    simp [h1, h2, h3]
  · rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_eq_div_iff h1 h2, sub_eq_zero]
    simp [h1, h2, mul_comm]

/-- The angle whose half has the tangent `a`, up to whole turns. -/
theorem exists_sub_arctan_iff (s a : ℝ) : (∃ m : ℤ, s - 2 * arctan a = m * (2 * π)) ↔
    cos (s / 2) ≠ 0 ∧ tan (s / 2) = a := by
  rw [exists_sub_eq_iff]
  have h : 2 * arctan a / 2 = arctan a := by ring
  simp [h, (cos_arctan_pos a).ne', tan_arctan]

/-! ### The closed curve -/

/-- The closed curve in the 3-sphere that follows the curve `γ` in space from infinity to infinity
while the angle `θ` makes one turn: the half of `θ` has the parameter of `γ` as its tangent. -/
noncomputable def closedCurve (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if cos (θ / 2) = 0 then ⟨EuclideanSpace.single 3 1, by simp⟩ else stereoInv (γ (tan (θ / 2)))

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {R θ : ℝ}

/-- Where the cosine of half the angle is not zero, the closed curve is the image of a point of the
curve `γ`. -/
theorem closedCurve_of_cos_ne_zero (h : cos (θ / 2) ≠ 0) :
    closedCurve γ θ = stereoInv (γ (tan (θ / 2))) :=
  if_neg h

/-- At the angle `2 arctan a` the closed curve is at the image of `γ a`. -/
theorem closedCurve_two_mul_arctan (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a : ℝ) :
    closedCurve γ (2 * arctan a) = stereoInv (γ a) := by
  have h : 2 * arctan a / 2 = arctan a := by ring
  rw [closedCurve, h, if_neg (cos_arctan_pos a).ne', tan_arctan]

/-- Where the curve follows the line, the closed curve runs through a great circle. -/
theorem coe_closedCurve_of_far (hγ : ∀ t, R ≤ |t| → γ t = LongKnot.line t)
    (h : R * |cos (θ / 2)| < |sin (θ / 2)|) :
    (closedCurve γ θ : EuclideanSpace ℝ (Fin 4)) = !₂[sin θ, 0, 0, -cos θ] := by
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
  by_cases h0 : cos (θ / 2) = 0
  · rw [closedCurve, if_pos h0]
    ext i
    fin_cases i <;> simp [hs, hc, h0]
  · have h1 : R ≤ |tan (θ / 2)| := by
      rw [tan_eq_sin_div_cos, abs_div, le_div_iff₀ (abs_pos.2 h0)]
      exact h.le
    have h2 := sin_sq_add_cos_sq (θ / 2)
    have h3 : ‖LongKnot.line (tan (θ / 2))‖ ^ 2 = tan (θ / 2) ^ 2 := by
      rw [norm_sq_eq_sum_three]
      simp [LongKnot.line]
    have h4 : tan (θ / 2) ^ 2 + 1 = (cos (θ / 2) ^ 2)⁻¹ := by
      rw [tan_eq_sin_div_cos]
      field_simp
      exact h2
    rw [closedCurve_of_cos_ne_zero h0, hγ _ h1, stereoInv_apply, h3, h4]
    ext i
    fin_cases i
    · simp [LongKnot.line, hs, tan_eq_sin_div_cos]
      field_simp
    · simp [LongKnot.line]
    · simp [LongKnot.line]
    · simp [hc, tan_eq_sin_div_cos]
      field_simp
      linarith

/-- Near the angle of the point at infinity the parameter is large. -/
theorem eventually_far (R : ℝ) (h : cos (θ / 2) = 0) :
    ∀ᶠ t in 𝓝 θ, R * |cos (t / 2)| < |sin (t / 2)| := by
  have hc : Continuous fun t : ℝ => R * |cos (t / 2)| := by fun_prop
  have hs : Continuous fun t : ℝ => |sin (t / 2)| := by fun_prop
  refine (hc.tendsto θ).eventually_lt (hs.tendsto θ) ?_
  have h1 := sin_sq_add_cos_sq (θ / 2)
  have h2 : sin (θ / 2) ≠ 0 := fun h2 => by simp [h, h2] at h1
  simpa [h] using h2

/-- Where the cosine of half the angle is not zero, it is not zero nearby. -/
theorem eventually_cos_ne_zero (h : cos (θ / 2) ≠ 0) : ∀ᶠ t in 𝓝 θ, cos (t / 2) ≠ 0 := by
  have hc : Continuous fun t : ℝ => cos (t / 2) := by fun_prop
  exact hc.continuousAt.eventually_ne h

/-- The closed curves of a smooth family of curves that follow the line outside one ball form a
smooth family. -/
theorem contDiff_closedCurve {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ fun x : P × ℝ => F x.1 x.2)
    (hR : ∀ u t, R ≤ |t| → F u t = LongKnot.line t) :
    ContDiff ℝ ∞ fun x : P × ℝ => (closedCurve (F x.1) x.2 : EuclideanSpace ℝ (Fin 4)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨u, θ⟩
  by_cases h0 : cos (θ / 2) = 0
  · have h1 : ∀ᶠ x : P × ℝ in 𝓝 (u, θ), R * |cos (x.2 / 2)| < |sin (x.2 / 2)| :=
      (continuous_snd.tendsto (u, θ)).eventually (eventually_far R h0)
    have h2 : ContDiff ℝ ∞ fun x : P × ℝ =>
        (!₂[sin x.2, 0, 0, -cos x.2] : EuclideanSpace ℝ (Fin 4)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact contDiff_sin.comp contDiff_snd
      · exact contDiff_const
      · exact contDiff_const
      · exact (contDiff_cos.comp contDiff_snd).neg
    exact h2.contDiffAt.congr_of_eventuallyEq
      (h1.mono fun x hx => coe_closedCurve_of_far (hR x.1) hx)
  · have h1 : ∀ᶠ x : P × ℝ in 𝓝 (u, θ), cos (x.2 / 2) ≠ 0 :=
      (continuous_snd.tendsto (u, θ)).eventually (eventually_cos_ne_zero h0)
    have h2 : ContDiffAt ℝ ∞ (fun x : P × ℝ => tan (x.2 / 2)) (u, θ) :=
      ContDiffAt.comp (g := tan) (u, θ) (contDiffAt_tan.2 h0)
        (contDiff_snd.div_const 2).contDiffAt
    have h3 : ContDiffAt ℝ ∞ (fun x : P × ℝ => F x.1 (tan (x.2 / 2))) (u, θ) :=
      ContDiffAt.comp (g := fun x : P × ℝ => F x.1 x.2) (u, θ) hF.contDiffAt
        (contDiffAt_fst.prodMk h2)
    have h4 : ContDiffAt ℝ ∞ (fun x : P × ℝ =>
        (stereoInv (F x.1 (tan (x.2 / 2))) : EuclideanSpace ℝ (Fin 4))) (u, θ) :=
      ContDiffAt.comp (g := fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) (u, θ)
        contDiff_coe_stereoInv.contDiffAt h3
    exact h4.congr_of_eventuallyEq
      (h1.mono fun x hx => congrArg Subtype.val (closedCurve_of_cos_ne_zero hx))

/-- A smooth family of curves that follow one line outside a bounded interval has a smooth family of
closed curves. -/
theorem contMDiff_closedCurve_uncurry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiff ℝ ∞ fun x : P × ℝ => F x.1 x.2)
    (hR : ∀ u t, R ≤ |t| → F u t = LongKnot.line t) :
    ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun x : P × ℝ => closedCurve (F x.1) x.2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun x : P × ℝ => (closedCurve (F x.1) x.2 : EuclideanSpace ℝ (Fin 4)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 (contDiff_closedCurve hF hR)
  exact ContMDiff.codRestrict_sphere h fun x => (closedCurve (F x.1) x.2).2

/-- The closed curve is smooth if `γ` is smooth and follows the line outside a bounded interval. -/
theorem contMDiff_closedCurve (hγ : ContDiff ℝ ∞ γ) (hR : ∀ t, R ≤ |t| → γ t = LongKnot.line t) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (closedCurve γ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := contDiff_closedCurve (F := fun _ : ℝ => γ) (hγ.comp contDiff_snd) fun _ => hR
  exact Manifold.contMDiff_sphere_of_contDiff
    (h.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)) fun θ => (closedCurve γ θ).2

/-- The velocity of the closed curve away from infinity. -/
theorem velocity_closedCurve (hγ : ContDiff ℝ ∞ γ) (h : cos (θ / 2) ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : γ (tan (θ / 2)) = x) :
    velocity (𝓡 3) (closedCurve γ) θ = mfderiv (𝓡 3) (𝓡 3) stereoInv x
      ((2 * cos (θ / 2) ^ 2)⁻¹ • deriv γ (tan (θ / 2)) : EuclideanSpace ℝ (Fin 3)) := by
  have h0 : HasDerivAt (fun θ => tan (θ / 2)) (1 / cos (θ / 2) ^ 2 * (1 / 2)) θ :=
    HasDerivAt.comp (h₂ := tan) θ (hasDerivAt_tan h) ((hasDerivAt_id θ).div_const 2)
  have h1 : HasDerivAt (fun θ => γ (tan (θ / 2)))
      ((1 / cos (θ / 2) ^ 2 * (1 / 2)) • deriv γ (tan (θ / 2))) θ :=
    HasDerivAt.scomp θ (hγ.differentiable (by simp) _).hasDerivAt h0
  have h2 : closedCurve γ =ᶠ[𝓝 θ] fun θ => stereoInv (γ (tan (θ / 2))) :=
    (eventually_cos_ne_zero h).mono fun t ht => closedCurve_of_cos_ne_zero ht
  have h3 : velocity (𝓡 3) (closedCurve γ) θ =
      velocity (𝓡 3) (fun θ => stereoInv (γ (tan (θ / 2)))) θ := by
    unfold velocity
    rw [h2.mfderiv_eq]
    rfl
  rw [h3, velocity_comp_left (γ := fun θ => γ (tan (θ / 2))) hx
    (contMDiff_stereoInv.mdifferentiable (by simp) _) h1.differentiableAt.mdifferentiableAt,
    velocity_eq_deriv, h1.deriv]
  congr 2
  field_simp

/-- The closed curve of an immersed curve is immersed. -/
theorem mfderiv_closedCurve_ne_zero (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ t, deriv γ t ≠ 0)
    (hR : ∀ t, R ≤ |t| → γ t = LongKnot.line t) (θ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (closedCurve γ) θ ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  by_cases h : cos (θ / 2) = 0
  · have h1 := (contMDiff_closedCurve hγ hR).mdifferentiable (by simp) θ
    refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero h1 fun h2 => ?_
    have h3 := ((contMDiff_coe_sphere.comp (contMDiff_closedCurve hγ hR)).contDiff.differentiable
      (by simp) θ).hasDerivAt
    rw [Function.comp_def, h2] at h3
    have h4 : HasDerivAt sin 0 θ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt θ
        h3).congr_of_eventuallyEq ((eventually_far R h).mono fun t ht => by
          simp [coe_closedCurve_of_far hR ht])
    have h5 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
      rw [← cos_two_mul, mul_div_cancel₀ _ two_ne_zero]
    have h6 := (hasDerivAt_sin θ).unique h4
    rw [h5, h] at h6
    norm_num at h6
  · rw [Ne, ← velocity_eq_zero_iff, velocity_closedCurve hγ h rfl]
    intro h1
    have h2 := mfderiv_stereoInv_injective _ (h1.trans (map_zero _).symm)
    rcases smul_eq_zero.1 h2 with h3 | h3
    · simp [h] at h3
    · exact h0 _ h3

/-- Two angles have the same image on the closed curve exactly when they agree up to whole turns or
belong to two parameters with the same image. -/
theorem closedCurve_eq_iff (s t : ℝ) : closedCurve γ s = closedCurve γ t ↔
    (cos (s / 2) = 0 ∧ cos (t / 2) = 0) ∨
      cos (s / 2) ≠ 0 ∧ cos (t / 2) ≠ 0 ∧ γ (tan (s / 2)) = γ (tan (t / 2)) := by
  have h (x : EuclideanSpace ℝ (Fin 3)) : stereoInv x ≠ ⟨EuclideanSpace.single 3 1, by simp⟩ :=
    fun h => stereoInv_ne_pole x (congrArg Subtype.val h)
  by_cases h1 : cos (s / 2) = 0 <;> by_cases h2 : cos (t / 2) = 0
  · simp [closedCurve, h1, h2]
  · simp [closedCurve, h1, h2, (h _).symm]
  · simp [closedCurve, h1, h2, h]
  · simp [closedCurve, h1, h2, stereoInv_injective.eq_iff]

/-- The velocity of the closed curve at the angle that belongs to the parameter `a`. -/
theorem velocity_closedCurve_two_mul_arctan (hγ : ContDiff ℝ ∞ γ) (a : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : γ a = x) :
    velocity (𝓡 3) (closedCurve γ) (2 * arctan a) = mfderiv (𝓡 3) (𝓡 3) stereoInv x
      ((2 * cos (arctan a) ^ 2)⁻¹ • deriv γ a : EuclideanSpace ℝ (Fin 3)) := by
  have h : 2 * arctan a / 2 = arctan a := by ring
  have h0 : cos (2 * arctan a / 2) ≠ 0 := by
    rw [h]
    exact (cos_arctan_pos a).ne'
  rw [velocity_closedCurve hγ h0 (x := x) (by rw [h, tan_arctan, hx]), h, tan_arctan]

/-- The derivative of the tangent of half the angle is not zero at `2 arctan a`. -/
theorem inv_two_mul_cos_arctan_sq_ne_zero (a : ℝ) : (2 * cos (arctan a) ^ 2)⁻¹ ≠ 0 := by
  have := cos_arctan_pos a
  positivity

/-! ### Closures of long knots -/

/-- The closure of a long knot, a knot in the 3-sphere: the point at infinity is added to it. -/
noncomputable def closure (K : LongKnot) :
    Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  toFun _ := closedCurve K
  contMDiff' _ := contMDiff_closedCurve K.contDiff' K.eq_line'.choose_spec
  periodic' _ θ := by
    rw [closedCurve_eq_iff, K.injective'.eq_iff, ← exists_sub_eq_iff]
    exact ⟨1, by simp⟩
  mfderiv_ne_zero' _ :=
    mfderiv_closedCurve_ne_zero K.contDiff' K.deriv_ne_zero' K.eq_line'.choose_spec
  injective' i j s t h := by
    rw [closedCurve_eq_iff, K.injective'.eq_iff, ← exists_sub_eq_iff] at h
    exact ⟨Subsingleton.elim _ _, h⟩

/-- Away from infinity the closure is the long knot, seen in the sphere. -/
theorem closure_apply_two_mul_arctan (K : LongKnot) (a : ℝ) :
    closure K 0 (2 * arctan a) = stereoInv (K a) :=
  closedCurve_two_mul_arctan K a

/-- The closures of isotopic long knots are isotopic. -/
theorem isotopicB_closure {K K' : LongKnot} (h : K.Isotopic K') :
    (closure K).IsotopicB (closure K') := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := h
  exact ⟨fun u => closure (F u), fun _ => contMDiff_closedCurve_uncurry (F := fun u => F u) hF hR,
    rfl, rfl⟩

/-! ### Closures of singular long knots -/

variable {k : ℕ}

/-- The closed curve has the double points of the curve. -/
theorem closedCurve_eq_iff_sameParam {P : Fin k → Prop} {br : Fin k → Bool → ℝ}
    (h : ∀ s t, γ s = γ t ↔ s = t ∨ ∃ j b, P j ∧ s = br j b ∧ t = br j !b) (p q : Fin 1 × ℝ) :
    closedCurve γ p.2 = closedCurve γ q.2 ↔ SameParam p q ∨
      ∃ j b, P j ∧ SameParam p (0, 2 * arctan (br j b)) ∧
        SameParam q (0, 2 * arctan (br j !b)) := by
  simp only [SameParam, Subsingleton.elim _ (0 : Fin 1), true_and, exists_sub_arctan_iff]
  rw [exists_sub_eq_iff, closedCurve_eq_iff, h]
  by_cases h1 : cos (p.2 / 2) = 0 <;> by_cases h2 : cos (q.2 / 2) = 0 <;> simp [h1, h2]

/-- The closure of a singular long knot, a singular knot in the 3-sphere: the point at infinity is
added to it. -/
noncomputable def singularClosure (K : SingularLongKnot k) :
    MarkedSingularLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 k :=
  MarkedSingularLink.mk
    (toFun := fun _ => closedCurve K.toFun)
    (branch := fun j b => (0, 2 * arctan (K.branch j b)))
    (contMDiff := fun _ => contMDiff_closedCurve K.contDiff' K.eq_line'.choose_spec)
    (mfderiv_ne_zero := fun _ =>
      mfderiv_closedCurve_ne_zero K.contDiff' K.deriv_ne_zero' K.eq_line'.choose_spec)
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := fun p q => by
      simpa using closedCurve_eq_iff_sameParam (P := fun _ => True) (by simpa using K.eq_iff') p q)
    (branch_injective := fun j b j' b' h => K.branch_injective' j b j' b' (by
      have h1 := (exists_sub_arctan_iff _ _).1 h.2
      rw [mul_div_cancel_left₀ _ two_ne_zero, tan_arctan] at h1
      exact h1.2))
    (transversal := fun j => by
      have hx : K.toFun (K.branch j true) = K.toFun (K.branch j false) :=
        (K.eq_iff' _ _).2 (.inr ⟨j, true, rfl, rfl⟩)
      refine linearIndependent_map_mfderiv
        (mfderiv_stereoInv_injective (K.toFun (K.branch j false)))
        ((K.transversal' j).units_smul fun b => Units.mk0 _
          (inv_two_mul_cos_arctan_sq_ne_zero (![K.branch j true, K.branch j false] b))) fun l => ?_
      fin_cases l
      · exact velocity_closedCurve_two_mul_arctan K.contDiff' _ hx
      · exact velocity_closedCurve_two_mul_arctan K.contDiff' _ rfl)

/-- The closures of the curves of an unfolding unfold the closure. -/
theorem isUnfolding_singularClosure {K : SingularLongKnot k}
    {F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)} (hF : K.IsUnfolding F) :
    (singularClosure K).IsUnfolding fun u _ => closedCurve (F u) := by
  obtain ⟨h1, h2, h3, ⟨R, hR⟩, h5, h6⟩ := hF
  have hs (u : Fin k → ℝ) : ContDiff ℝ ∞ (F u) := h1.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun _ => contMDiff_closedCurve_uncurry h1 hR,
    fun _ t => congrArg (fun γ => closedCurve γ t) (funext h2),
    fun u _ => mfderiv_closedCurve_ne_zero (hs u) (h3 u) (hR u),
    fun u => closedCurve_eq_iff_sameParam (h5 u), fun u j hu => ?_⟩
  have hx : F u (K.branch j true) = F u (K.branch j false) :=
    (h5 u _ _).2 (.inr ⟨j, true, hu, rfl, rfl⟩)
  have hv {a : ℝ} (ha : F u a = F u (K.branch j false)) :
      velocity (𝓡 3) (fun s => closedCurve (F (Function.update u j s)) (2 * arctan a)) 0 =
        mfderiv (𝓡 3) (𝓡 3) stereoInv (F u (K.branch j false))
          (deriv (fun s => F (Function.update u j s) a) 0 : EuclideanSpace ℝ (Fin 3)) := by
    have hd : ContDiff ℝ ∞ fun s => F (Function.update u j s) a :=
      h1.comp ((Vassiliev.contDiff_update u j).prodMk contDiff_const)
    have h0 : Function.update u j 0 = u := by rw [← hu, Function.update_eq_self]
    simp only [closedCurve_two_mul_arctan]
    rw [← velocity_eq_deriv]
    exact velocity_comp_left (γ := fun s => F (Function.update u j s) a) (by rw [h0, ha])
      (contMDiff_stereoInv.mdifferentiable (by simp) _)
      (hd.differentiable (by simp) 0).mdifferentiableAt
  refine linearIndependent_map_mfderiv
    (mfderiv_stereoInv_injective (F u (K.branch j false)))
    ((Vassiliev.linearIndependent_of_tripleProduct_ne_zero (h6 u j hu).ne').units_smul
      ![Units.mk0 _ (inv_two_mul_cos_arctan_sq_ne_zero (K.branch j true)),
        Units.mk0 _ (inv_two_mul_cos_arctan_sq_ne_zero (K.branch j false)), 1]) fun l => ?_
  fin_cases l
  · exact velocity_closedCurve_two_mul_arctan (hs u) _ hx
  · exact velocity_closedCurve_two_mul_arctan (hs u) _ rfl
  · show velocity (𝓡 3) (fun s => closedCurve (F (Function.update u j s))
          (2 * arctan (K.branch j true))) 0 -
        velocity (𝓡 3) (fun s => closedCurve (F (Function.update u j s))
          (2 * arctan (K.branch j false))) 0 = _
    rw [hv hx, hv rfl]
    refine (map_sub (mfderiv (𝓡 3) (𝓡 3) stereoInv (F u (K.branch j false))) _ _).symm.trans ?_
    simp
    rfl

/-- The closures of a complete resolution of a singular long knot resolve its closure. -/
theorem isUnsignedResolution_singularClosure {K : SingularLongKnot k}
    {T : (Fin k → Bool) → LongKnot} (hT : K.IsResolution T) :
    (singularClosure K).IsUnsignedResolution fun ε => closure (T ε) := by
  obtain ⟨F, hF, h⟩ := hT
  exact ⟨_, isUnfolding_singularClosure hF, fun ε _ t =>
    congrArg (fun γ => closedCurve γ t) (funext (h ε))⟩

/-- **Vassiliev invariants of long knots from those of knots.**  If `v` is a Vassiliev invariant of
order at most `d` of knots in the 3-sphere, then its value on the closure is a Vassiliev invariant
of order at most `d` of long knots. -/
theorem isVassilievOfOrderLE {A : Type*} [AddCommGroup A] {d : ℕ}
    {v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A}
    (hv : Link.IsVassilievOfOrderLE d v) :
    LongKnot.IsVassilievOfOrderLE d fun K => v (closure K) :=
  ⟨fun _ _ h => hv.1 _ _ (isotopicB_closure h), fun k K _ hk hT =>
    hv.2 k (singularClosure K) _ hk (isUnsignedResolution_singularClosure hT)⟩

end SharedLemmasB.LongKnotClosures
