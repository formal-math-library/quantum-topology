/-
Velocities of the shadows of the example links, and links with non-generic shadows.
-/
import Canon.Lemmas.Virtual.ExampleLinks
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Shadows of the example links

The velocities of the shadows of the example links in the thickened torus, in the coordinates of
the product `Circle × Circle`, and two links in the thickened torus whose shadows are not generic:
one with a triple point and one with a stationary point.  Then come a simple closed
curve on the torus which bounds a disc, `Virtual.Witnesses.torusSmallCircle`, and the knot
`Virtual.Witnesses.smallCircleLink` over it, and the virtual Hopf link over a torus of dimension
three, `Virtual.Witnesses.hopfLink3`, whose two transversal branches do not span the tangent
space.  The last section gives two knots in the thickened torus whose shadows meet themselves:
`Virtual.Witnesses.eightLink`, over a figure eight with a transversal double point, and
`Virtual.Witnesses.kissLink`, over a curve which touches itself.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Virtual.Witnesses

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The value on the unit vector of a continuous linear map from the line precomposed with the
multiplication by `v`. -/
theorem clm_comp_toSpanSingleton_apply_one {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] (L : ℝ →L[ℝ] F) (v : ℝ) :
    (L.comp (ContinuousLinearMap.toSpanSingleton ℝ v)) 1 = v • L 1 := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ← map_smul, smul_eq_mul, mul_one]

/-- The velocity of a reparametrised curve `t ↦ f (θ t)` is the velocity of `f` scaled by the
derivative of `θ`. -/
theorem mfderiv_comp_apply_one {f : ℝ → M} {θ : ℝ → ℝ} {t v : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (θ t)) (hθ : HasDerivAt θ v t) :
    mfderiv 𝓘(ℝ, ℝ) I (f ∘ θ) t (1 : ℝ) = v • mfderiv 𝓘(ℝ, ℝ) I f (θ t) (1 : ℝ) := by
  rw [mfderiv_comp t hf hθ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
    hθ.hasFDerivAt.fderiv]
  exact clm_comp_toSpanSingleton_apply_one (F := E) _ v

/-- The velocity of the meridian of the torus. -/
theorem mfderiv_torusMeridian_apply_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusMeridian t (1 : ℝ) =
      (Manifold.circleExpVelocity t, 0) := by
  have h := mfderiv_prodMk_apply_one (I := 𝓡 1) (I' := 𝓡 1) (f := Circle.exp)
    (g := fun _ => (1 : Circle)) (Manifold.mdifferentiableAt_circleExp t) mdifferentiableAt_const
  rw [mfderiv_const] at h
  exact h

/-- The velocity of the longitude of the torus. -/
theorem mfderiv_torusLongitude_apply_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusLongitude t (1 : ℝ) =
      (0, Manifold.circleExpVelocity t) := by
  have h := mfderiv_prodMk_apply_one (I := 𝓡 1) (I' := 𝓡 1) (f := fun _ => (1 : Circle))
    (g := Circle.exp) mdifferentiableAt_const (Manifold.mdifferentiableAt_circleExp t)
  rw [mfderiv_const] at h
  exact h

/-- The diagonal `t ↦ (e^{it}, e^{it})` of the torus `Circle × Circle`. -/
def torusDiagonal (t : ℝ) : Circle × Circle := (Circle.exp t, Circle.exp t)

theorem contMDiff_torusDiagonal :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusDiagonal :=
  contMDiff_circleExp.prodMk contMDiff_circleExp

theorem periodic_torusDiagonal : Function.Periodic torusDiagonal (2 * Real.pi) := by
  intro t
  simp [torusDiagonal]

/-- The velocity of the diagonal of the torus. -/
theorem mfderiv_torusDiagonal_apply_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusDiagonal t (1 : ℝ)
      = (Manifold.circleExpVelocity t, Manifold.circleExpVelocity t) :=
  mfderiv_prodMk_apply_one (I := 𝓡 1) (I' := 𝓡 1) (Manifold.mdifferentiableAt_circleExp t)
    (Manifold.mdifferentiableAt_circleExp t)

theorem mfderiv_torusDiagonal_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusDiagonal t ≠ 0 := by
  intro h
  have h1 := mfderiv_torusDiagonal_apply_one t
  rw [h] at h1
  exact Manifold.circleExpVelocity_ne_zero t (congrArg Prod.fst h1).symm

theorem torusDiagonal_inj {s t : ℝ} (h : torusDiagonal s = torusDiagonal t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  circleExp_inj (congrArg Prod.fst h)

/-- The three shadow curves of the link with a triple point: the meridian, the longitude and the
diagonal of the torus, which all pass through the point `(1, 1)`. -/
def tripleShadow (i : Fin 3) : ℝ → Circle × Circle :=
  ![torusMeridian, torusLongitude, torusDiagonal] i

/-- The three levels of the link with a triple point. -/
def tripleLevel (i : Fin 3) : unitInterval := ![twoThirds, third, half] i

theorem tripleLevel_injective : Function.Injective tripleLevel := by
  intro i j h
  have h' := congrArg (fun x : unitInterval => (x : ℝ)) h
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; norm_num [tripleLevel, third, half, twoThirds] at h')

/-- The link in the thickened torus formed by the meridian at level two thirds, the longitude at
level one third and the diagonal at level one half: its shadow has a triple point. -/
def tripleTorus :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 3 :=
  shadowLink tripleShadow (fun i _ => tripleLevel i)
    (fun i => by
      fin_cases i
      exacts [contMDiff_torusMeridian, contMDiff_torusLongitude, contMDiff_torusDiagonal])
    (fun _ => contMDiff_const)
    (fun i => by
      fin_cases i
      exacts [periodic_torusMeridian, periodic_torusLongitude, periodic_torusDiagonal])
    (fun _ _ => rfl)
    (fun i t => by
      fin_cases i
      exacts [Or.inl (mfderiv_torusMeridian_ne_zero t), Or.inl (mfderiv_torusLongitude_ne_zero t),
        Or.inl (mfderiv_torusDiagonal_ne_zero t)])
    (fun i j s t h hh => by
      have hij : i = j := tripleLevel_injective hh
      subst hij
      refine ⟨rfl, ?_⟩
      fin_cases i
      exacts [torusMeridian_inj h, torusLongitude_inj h, torusDiagonal_inj h])

/-- The reparametrisation `t ↦ t - sin t` of the line: a smooth bijection commuting with the
translation by `2π`, stationary at the multiples of `2π`. -/
def slowAngle (t : ℝ) : ℝ := t - Real.sin t

theorem contDiff_slowAngle : ContDiff ℝ ∞ slowAngle :=
  contDiff_id.sub Real.contDiff_sin

theorem hasDerivAt_slowAngle (t : ℝ) : HasDerivAt slowAngle (1 - Real.cos t) t :=
  (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)

theorem slowAngle_add_int_mul (t : ℝ) (k : ℤ) :
    slowAngle (t + k * (2 * Real.pi)) = slowAngle t + k * (2 * Real.pi) := by
  unfold slowAngle
  rw [Real.sin_add_int_mul_two_pi]
  ring

/-- The sine of a nonzero real number is smaller than the number in absolute value. -/
theorem abs_sin_lt_abs {x : ℝ} (hx : x ≠ 0) : |Real.sin x| < |x| := by
  wlog hpos : 0 < x generalizing x
  · have hneg : 0 < -x := by
      rcases lt_or_gt_of_ne hx with h | h
      · linarith
      · exact absurd h hpos
    have h := this (neg_ne_zero.2 hx) hneg
    rwa [Real.sin_neg, abs_neg, abs_neg] at h
  rw [abs_of_pos hpos, abs_lt]
  refine ⟨?_, Real.sin_lt hpos⟩
  rcases lt_or_ge 1 x with h1 | h1
  · linarith [Real.neg_one_le_sin x]
  · have h2 : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.two_le_pi])
    linarith

theorem slowAngle_injective : Function.Injective slowAngle := by
  intro s t h
  unfold slowAngle at h
  by_contra hne
  have h1 : s - t = Real.sin s - Real.sin t := by linarith
  rw [Real.sin_sub_sin] at h1
  have hx : (s - t) / 2 ≠ 0 := fun h0 => hne (by linarith)
  have h2 := abs_sin_lt_abs hx
  have h3 : |s - t| = 2 * |Real.sin ((s - t) / 2)| * |Real.cos ((s + t) / 2)| := by
    conv_lhs => rw [h1]
    rw [abs_mul, abs_mul, abs_two]
  have h4 : |Real.cos ((s + t) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h5 : |s - t| = 2 * |(s - t) / 2| := by
    rw [abs_div, abs_two]
    ring
  have h6 : 0 ≤ |Real.sin ((s - t) / 2)| := abs_nonneg _
  nlinarith

/-- Two parameters whose slowed angles differ by a multiple of `2π` differ by the same
multiple. -/
theorem slowAngle_sub {s t : ℝ} {k : ℤ} (h : slowAngle s - slowAngle t = k * (2 * Real.pi)) :
    s - t = k * (2 * Real.pi) := by
  have h1 : slowAngle s = slowAngle (t + k * (2 * Real.pi)) := by
    rw [slowAngle_add_int_mul]
    linarith
  have h2 := slowAngle_injective h1
  linarith

/-- The meridian of the torus run at variable speed: `t ↦ (e^{i(t - sin t)}, 1)`.  It stops at
the point `(1, 1)`. -/
def slowMeridian (t : ℝ) : Circle × Circle := torusMeridian (slowAngle t)

theorem contMDiff_slowMeridian : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ slowMeridian :=
  contMDiff_torusMeridian.comp contDiff_slowAngle.contMDiff

theorem periodic_slowMeridian : Function.Periodic slowMeridian (2 * Real.pi) := by
  intro t
  have h := slowAngle_add_int_mul t 1
  simp only [Int.cast_one, one_mul] at h
  unfold slowMeridian
  rw [h]
  exact periodic_torusMeridian _

/-- The velocity of the slow meridian. -/
theorem mfderiv_slowMeridian_apply_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) slowMeridian t (1 : ℝ)
      = (1 - Real.cos t) • ((Manifold.circleExpVelocity (slowAngle t), 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  have h := mfderiv_comp_apply_one (I := (𝓡 1).prod (𝓡 1)) (f := torusMeridian)
    ((contMDiff_torusMeridian.mdifferentiable (by simp)) (slowAngle t)) (hasDerivAt_slowAngle t)
  rw [mfderiv_torusMeridian_apply_one] at h
  exact h

/-- The slow meridian is stationary at the parameter `0`. -/
theorem mfderiv_slowMeridian_zero :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) slowMeridian 0 (1 : ℝ) = 0 := by
  rw [mfderiv_slowMeridian_apply_one, Real.cos_zero, sub_self, zero_smul]
  rfl

/-- The height `1/2 + sin t / 4` of the link over the slow meridian. -/
def slowLevel (t : ℝ) : unitInterval :=
  ⟨1 / 2 + Real.sin t / 4, by
    constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]⟩

theorem contMDiff_slowLevel : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ slowLevel :=
  contMDiff_unitInterval_mk (f := fun t => 1 / 2 + Real.sin t / 4)
    (contDiff_const.add (Real.contDiff_sin.div_const 4)) _

theorem periodic_slowLevel : Function.Periodic slowLevel (2 * Real.pi) := by
  intro t
  simp [slowLevel]

/-- The height of the link over the slow meridian is not stationary where the cosine does not
vanish. -/
theorem mfderiv_slowLevel_ne_zero {t : ℝ} (ht : Real.cos t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) slowLevel t ≠ 0 := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  refine mfderiv_ne_zero_of_comp (g := fun z : unitInterval => (z : ℝ)) (I' := 𝓘(ℝ, ℝ))
    ((contMDiff_subtypeVal_Icc.mdifferentiable hn) _) ((contMDiff_slowLevel.mdifferentiable hn) t)
    ?_
  have h1 : HasDerivAt (fun s : ℝ => 1 / 2 + Real.sin s / 4) (Real.cos t / 4) t :=
    ((Real.hasDerivAt_sin t).div_const 4).const_add _
  exact mfderiv_ne_zero_of_hasDerivAt h1 (div_ne_zero ht (by norm_num))

/-- The knot in the thickened torus over the slow meridian: its shadow is an embedded circle with
a stationary point. -/
def slowMeridianLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 :=
  shadowLink (fun _ => slowMeridian) (fun _ => slowLevel)
    (fun _ => contMDiff_slowMeridian) (fun _ => contMDiff_slowLevel)
    (fun _ => periodic_slowMeridian) (fun _ => periodic_slowLevel)
    (fun _ t => by
      by_cases ht : Real.cos t = 1
      · exact Or.inr (mfderiv_slowLevel_ne_zero (by rw [ht]; exact one_ne_zero))
      · refine Or.inl fun h0 => ?_
        have h1 := mfderiv_slowMeridian_apply_one t
        rw [h0] at h1
        have h2 : (1 - Real.cos t) • Manifold.circleExpVelocity (slowAngle t) = 0 :=
          (congrArg Prod.fst h1).symm
        rcases smul_eq_zero.1 h2 with h3 | h3
        · exact ht (by linarith)
        · exact Manifold.circleExpVelocity_ne_zero _ h3)
    (fun i j s t h _ => by
      obtain ⟨k, hk⟩ := torusMeridian_inj h
      exact ⟨Subsingleton.elim i j, k, slowAngle_sub hk⟩)

theorem tripleTorus_mem_interior (i : Fin 3) (t : ℝ) :
    0 < ((tripleTorus i t).2 : ℝ) ∧ ((tripleTorus i t).2 : ℝ) < 1 := by
  fin_cases i
  exacts [twoThirds_mem_Ioo, third_mem_Ioo, half_mem_Ioo]

theorem slowMeridianLink_mem_interior (i : Fin 1) (t : ℝ) :
    0 < ((slowMeridianLink i t).2 : ℝ) ∧ ((slowMeridianLink i t).2 : ℝ) < 1 := by
  change 0 < 1 / 2 + Real.sin t / 4 ∧ 1 / 2 + Real.sin t / 4 < 1
  constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]

/-! ### The shadow of the virtual Hopf link -/

theorem hopfShadow_velocity_ne_zero (i : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (hopfShadow i) t (1 : ℝ) ≠ 0 := by
  fin_cases i
  · exact mfderiv_apply_one_ne_zero (mfderiv_torusMeridian_ne_zero t)
  · exact mfderiv_apply_one_ne_zero (mfderiv_torusLongitude_ne_zero t)

theorem hopfLevel_pigeonhole (i j k : Fin 2) :
    hopfLevel i = hopfLevel j ∨ hopfLevel j = hopfLevel k ∨ hopfLevel i = hopfLevel k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- The meridian and the longitude of the torus are transversal wherever they meet. -/
theorem hopfShadow_transversal (i j : Fin 2) (s t : ℝ) (hne : hopfLevel i ≠ hopfLevel j) :
    LinearIndependent ℝ ![mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (hopfShadow i) s (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (hopfShadow j) t (1 : ℝ)] := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusMeridian_apply_one s) (mfderiv_torusLongitude_apply_one t)
      (linearIndependent_pair_fst (Manifold.circleExpVelocity_ne_zero s)
        (Manifold.circleExpVelocity_ne_zero t))
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusLongitude_apply_one s) (mfderiv_torusMeridian_apply_one t)
      (linearIndependent_pair_snd (Manifold.circleExpVelocity_ne_zero s)
        (Manifold.circleExpVelocity_ne_zero t))
  · exact absurd rfl hne

/-! ### The shadow with a triple point -/

theorem tripleShadow_velocity_ne_zero (i : Fin 3) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (tripleShadow i) t (1 : ℝ) ≠ 0 := by
  fin_cases i
  · exact mfderiv_apply_one_ne_zero (mfderiv_torusMeridian_ne_zero t)
  · exact mfderiv_apply_one_ne_zero (mfderiv_torusLongitude_ne_zero t)
  · exact mfderiv_apply_one_ne_zero (mfderiv_torusDiagonal_ne_zero t)

/-- The meridian, the longitude and the diagonal of the torus are pairwise transversal wherever
they meet. -/
theorem tripleShadow_transversal (i j : Fin 3) (s t : ℝ) (hne : tripleLevel i ≠ tripleLevel j) :
    LinearIndependent ℝ ![mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (tripleShadow i) s (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (tripleShadow j) t (1 : ℝ)] := by
  have hs := Manifold.circleExpVelocity_ne_zero s
  have ht := Manifold.circleExpVelocity_ne_zero t
  fin_cases i <;> fin_cases j
  · exact absurd rfl hne
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusMeridian_apply_one s) (mfderiv_torusLongitude_apply_one t)
      (linearIndependent_pair_fst hs ht)
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusMeridian_apply_one s) (mfderiv_torusDiagonal_apply_one t)
      (linearIndependent_pair_fst hs ht)
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusLongitude_apply_one s) (mfderiv_torusMeridian_apply_one t)
      (linearIndependent_pair_snd hs ht)
  · exact absurd rfl hne
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusLongitude_apply_one s) (mfderiv_torusDiagonal_apply_one t)
      (linearIndependent_pair_snd hs ht)
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusDiagonal_apply_one s) (mfderiv_torusMeridian_apply_one t)
      ((LinearIndependent.pair_symm_iff).1 (linearIndependent_pair_fst ht hs))
  · exact linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (mfderiv_torusDiagonal_apply_one s) (mfderiv_torusLongitude_apply_one t)
      ((LinearIndependent.pair_symm_iff).1 (linearIndependent_pair_snd ht hs))
  · exact absurd rfl hne

/-- The three branches of the shadow pass through the point `(1, 1)` at the parameter `0`. -/
theorem tripleShadow_zero (i : Fin 3) : tripleShadow i 0 = (1, 1) := by
  fin_cases i <;> simp [tripleShadow, torusMeridian, torusLongitude, torusDiagonal]

/-! ### The shadow with a stationary point -/

/-- Two parameters with the same point on the slow meridian have the same height. -/
theorem slowLevel_eq_of_slowMeridian_eq {s t : ℝ} (h : slowMeridian s = slowMeridian t) :
    slowLevel s = slowLevel t := by
  obtain ⟨k, hk⟩ := torusMeridian_inj h
  have h1 : s = t + k * (2 * Real.pi) := by linarith [slowAngle_sub hk]
  rw [h1]
  exact (periodic_slowLevel.int_mul k) t

/-! ### A simple closed curve on the torus which bounds a disc -/

/-- The small circle `t ↦ (e^{i cos t}, e^{i sin t})` of the torus `Circle × Circle`: the image of
the unit circle of the plane under the covering map `(x, y) ↦ (e^{ix}, e^{iy})`.  It is a simple
closed curve which bounds a disc. -/
def torusSmallCircle (t : ℝ) : Circle × Circle :=
  (Circle.exp (Real.cos t), Circle.exp (Real.sin t))

theorem contMDiff_torusSmallCircle :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusSmallCircle :=
  (contMDiff_circleExp.comp Real.contDiff_cos.contMDiff).prodMk
    (contMDiff_circleExp.comp Real.contDiff_sin.contMDiff)

theorem periodic_torusSmallCircle : Function.Periodic torusSmallCircle (2 * Real.pi) := by
  intro t
  simp [torusSmallCircle]

/-- The velocity of the small circle of the torus. -/
theorem mfderiv_torusSmallCircle_apply_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusSmallCircle t (1 : ℝ)
      = ((-Real.sin t) • Manifold.circleExpVelocity (Real.cos t),
        Real.cos t • Manifold.circleExpVelocity (Real.sin t)) := by
  have h1 := mfderiv_comp_apply_one (I := 𝓡 1) (f := Circle.exp)
    (Manifold.mdifferentiableAt_circleExp (Real.cos t)) (Real.hasDerivAt_cos t)
  have h2 := mfderiv_comp_apply_one (I := 𝓡 1) (f := Circle.exp)
    (Manifold.mdifferentiableAt_circleExp (Real.sin t)) (Real.hasDerivAt_sin t)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h := mfderiv_prodMk_apply_one (I := 𝓡 1) (I' := 𝓡 1)
    (f := Circle.exp ∘ Real.cos) (g := Circle.exp ∘ Real.sin) (t := t)
    (((contMDiff_circleExp.comp Real.contDiff_cos.contMDiff).mdifferentiable hn) t)
    (((contMDiff_circleExp.comp Real.contDiff_sin.contMDiff).mdifferentiable hn) t)
  rw [h1, h2] at h
  exact h

/-- The differential of the small circle of the torus vanishes nowhere. -/
theorem mfderiv_torusSmallCircle_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusSmallCircle t ≠ 0 := by
  intro h
  have h1 := mfderiv_torusSmallCircle_apply_one t
  rw [h] at h1
  have h2 : (-Real.sin t) • Manifold.circleExpVelocity (Real.cos t) = 0 :=
    (congrArg Prod.fst h1).symm
  have h3 : Real.cos t • Manifold.circleExpVelocity (Real.sin t) = 0 :=
    (congrArg Prod.snd h1).symm
  have hs : Real.sin t = 0 := by
    rcases smul_eq_zero.1 h2 with h4 | h4
    · exact neg_eq_zero.1 h4
    · exact absurd h4 (Manifold.circleExpVelocity_ne_zero _)
  have hc : Real.cos t = 0 := by
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exact absurd h4 (Manifold.circleExpVelocity_ne_zero _)
  have := Real.sin_sq_add_cos_sq t
  rw [hs, hc] at this
  norm_num at this

/-- Two real numbers in `[-1, 1]` with the same image under `t ↦ e^{it}` are equal. -/
theorem eq_of_circleExp_eq_of_abs_le_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨k, hk⟩ := circleExp_inj h
  have h1 : |x - y| ≤ 2 := (abs_sub x y).trans (by linarith)
  have hpi := Real.two_le_pi
  have hk0 : k = 0 := by
    by_contra hne
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      exact_mod_cast this
    have h3 : |x - y| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  rw [hk0] at hk
  simp at hk
  linarith

/-- The small circle of the torus is a simple closed curve. -/
theorem torusSmallCircle_inj {s t : ℝ} (h : torusSmallCircle s = torusSmallCircle t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  exists_int_of_cos_eq_of_sin_eq
    (eq_of_circleExp_eq_of_abs_le_one (Real.abs_cos_le_one s) (Real.abs_cos_le_one t)
      (congrArg Prod.fst h))
    (eq_of_circleExp_eq_of_abs_le_one (Real.abs_sin_le_one s) (Real.abs_sin_le_one t)
      (congrArg Prod.snd h))

/-- The small circle of the torus at level one half of the thickened torus. -/
def smallCircleLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 :=
  shadowLink (fun _ => torusSmallCircle) (fun _ _ => half)
    (fun _ => contMDiff_torusSmallCircle) (fun _ => contMDiff_const)
    (fun _ => periodic_torusSmallCircle) (fun _ _ => rfl)
    (fun _ t => Or.inl (mfderiv_torusSmallCircle_ne_zero t))
    (fun i j _ _ h _ => ⟨Subsingleton.elim i j, torusSmallCircle_inj h⟩)

theorem smallCircleLink_mem_interior (i : Fin 1) (t : ℝ) :
    0 < ((smallCircleLink i t).2 : ℝ) ∧ ((smallCircleLink i t).2 : ℝ) < 1 :=
  half_mem_Ioo

/-! ### The virtual Hopf link over a torus of dimension three -/

/-- The shadows of the virtual Hopf link in the torus of dimension three
`(Circle × Circle) × Circle`: the meridian and the longitude of the first two factors, with the
third coordinate constant. -/
def hopfShadow3 (i : Fin 2) (t : ℝ) : (Circle × Circle) × Circle := (hopfShadow i t, 1)

theorem contMDiff_hopfShadow (i : Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (hopfShadow i) := by
  fin_cases i
  exacts [contMDiff_torusMeridian, contMDiff_torusLongitude]

theorem periodic_hopfShadow (i : Fin 2) : Function.Periodic (hopfShadow i) (2 * Real.pi) := by
  fin_cases i
  exacts [periodic_torusMeridian, periodic_torusLongitude]

/-- The velocity of a shadow in the torus of dimension three has no third component. -/
theorem mfderiv_hopfShadow3_apply_one (i : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (hopfShadow3 i) t (1 : ℝ)
      = (mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (hopfShadow i) t (1 : ℝ), 0) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h := mfderiv_prodMk_apply_one (I := (𝓡 1).prod (𝓡 1)) (I' := 𝓡 1) (f := hopfShadow i)
    (g := fun _ => (1 : Circle)) (t := t) (((contMDiff_hopfShadow i).mdifferentiable hn) t)
    mdifferentiableAt_const
  rw [mfderiv_const] at h
  exact h

theorem hopfShadow3_velocity_ne_zero (i : Fin 2) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (hopfShadow3 i) t (1 : ℝ) ≠ 0 := by
  rw [mfderiv_hopfShadow3_apply_one]
  intro h
  exact hopfShadow_velocity_ne_zero i t (congrArg Prod.fst h)

/-- Two vectors of a product whose first components are linearly independent are linearly
independent. -/
theorem linearIndependent_pair_of_fst {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {u v : E × F} (h : LinearIndependent ℝ ![u.1, v.1]) :
    LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro a b hab
  exact h a b (by simpa using congrArg Prod.fst hab)

/-- Two vectors of a product without second component do not span the product, if the second
factor is not zero. -/
theorem span_pair_ne_top_of_snd_eq_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {u v : E × F} (hu : u.2 = 0) (hv : v.2 = 0) {c : F}
    (hc : c ≠ 0) : Submodule.span ℝ (Set.range ![u, v]) ≠ ⊤ := by
  intro h
  have hle : Submodule.span ℝ (Set.range ![u, v]) ≤ LinearMap.ker (LinearMap.snd ℝ E F) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact hu
    · exact hv
  rw [h] at hle
  have h1 : ((0, c) : E × F) ∈ LinearMap.ker (LinearMap.snd ℝ E F) := hle Submodule.mem_top
  exact hc h1

/-- The two shadows in the torus of dimension three are transversal wherever they meet: their
velocities are linearly independent. -/
theorem hopfShadow3_transversal (i j : Fin 2) (s t : ℝ) (hne : hopfLevel i ≠ hopfLevel j) :
    LinearIndependent ℝ
      ![mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (hopfShadow3 i) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (hopfShadow3 j) t (1 : ℝ)] := by
  refine linearIndependent_pair_of_fst (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (F := EuclideanSpace ℝ (Fin 1)) ?_
  exact linearIndependent_pair_congr (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (congrArg Prod.fst (mfderiv_hopfShadow3_apply_one i s))
    (congrArg Prod.fst (mfderiv_hopfShadow3_apply_one j t)) (hopfShadow_transversal i j s t hne)

/-- The velocities of two shadows in the torus of dimension three do not span the tangent space:
they have no third component. -/
theorem hopfShadow3_span_ne_top (i j : Fin 2) (s t : ℝ) :
    Submodule.span ℝ (Set.range
      ![mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (hopfShadow3 i) s (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (hopfShadow3 j) t (1 : ℝ)]) ≠ ⊤ :=
  span_pair_ne_top_of_snd_eq_zero (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (F := EuclideanSpace ℝ (Fin 1))
    (congrArg Prod.snd (mfderiv_hopfShadow3_apply_one i s))
    (congrArg Prod.snd (mfderiv_hopfShadow3_apply_one j t)) (Manifold.circleExpVelocity_ne_zero 0)

/-- The virtual Hopf link over the torus of dimension three: the two shadows at the levels two
thirds and one third. -/
def hopfLink3 :
    Knot.Link ((((𝓡 1).prod (𝓡 1)).prod (𝓡 1)).prod (𝓡∂ 1))
      (((Circle × Circle) × Circle) × unitInterval) 2 :=
  shadowLink hopfShadow3 (fun i _ => hopfLevel i)
    (fun i => (contMDiff_hopfShadow i).prodMk contMDiff_const) (fun _ => contMDiff_const)
    (fun i t => congrArg (fun x => (x, (1 : Circle))) (periodic_hopfShadow i t)) (fun _ _ => rfl)
    (fun i t => Or.inl fun h => hopfShadow3_velocity_ne_zero i t (by rw [h]; rfl))
    (fun i j s t h hh => virtualHopf.injective (i := i) (j := j) (s := s) (t := t)
      (Prod.ext (show hopfShadow i s = hopfShadow j t from congrArg Prod.fst h) hh))

theorem hopfLink3_mem_interior (i : Fin 2) (t : ℝ) :
    0 < ((hopfLink3 i t).2 : ℝ) ∧ ((hopfLink3 i t).2 : ℝ) < 1 :=
  virtualHopf_mem_interior i t

/-! ### Curves on the torus which meet themselves -/

/-- The velocity of a curve `t ↦ (e^{i x(t)}, e^{i y(t)})` on the torus. -/
theorem mfderiv_torusAngles_apply_one {x y : ℝ → ℝ} {t a b : ℝ} (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) (hxa : HasDerivAt x a t) (hyb : HasDerivAt y b t) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun t => (Circle.exp (x t), Circle.exp (y t))) t (1 : ℝ)
      = (a • Manifold.circleExpVelocity (x t), b • Manifold.circleExpVelocity (y t)) := by
  have h1 := mfderiv_comp_apply_one (I := 𝓡 1) (f := Circle.exp)
    (Manifold.mdifferentiableAt_circleExp (x t)) hxa
  have h2 := mfderiv_comp_apply_one (I := 𝓡 1) (f := Circle.exp)
    (Manifold.mdifferentiableAt_circleExp (y t)) hyb
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h := mfderiv_prodMk_apply_one (I := 𝓡 1) (I' := 𝓡 1)
    (f := Circle.exp ∘ x) (g := Circle.exp ∘ y) (t := t)
    (((contMDiff_circleExp.comp hx.contMDiff).mdifferentiable hn) t)
    (((contMDiff_circleExp.comp hy.contMDiff).mdifferentiable hn) t)
  rw [h1, h2] at h
  exact h

/-- Of three real numbers of square one, two are equal. -/
theorem eq_or_eq_or_eq_of_sq_eq_one {a b c : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hc : c ^ 2 = 1) : a = b ∨ b = c ∨ a = c := by
  rcases sq_eq_one_iff.1 ha with h | h <;>
  rcases sq_eq_one_iff.1 hb with h' | h' <;>
  rcases sq_eq_one_iff.1 hc with h'' | h'' <;>
  simp [h, h', h'']

/-- The figure eight `t ↦ (e^{i cos t}, e^{i sin t cos t})` of the torus `Circle × Circle`: the
image of a figure eight of the plane under the covering map `(x, y) ↦ (e^{ix}, e^{iy})`.  It
passes twice through the point `(1, 1)`, at the parameters `π / 2` and `3π / 2`. -/
def torusEight (t : ℝ) : Circle × Circle :=
  (Circle.exp (Real.cos t), Circle.exp (Real.sin t * Real.cos t))

theorem contMDiff_torusEight : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusEight :=
  (contMDiff_circleExp.comp Real.contDiff_cos.contMDiff).prodMk
    (contMDiff_circleExp.comp (Real.contDiff_sin.mul Real.contDiff_cos).contMDiff)

theorem periodic_torusEight : Function.Periodic torusEight (2 * Real.pi) := by
  intro t
  simp [torusEight]

/-- The velocity of the figure eight of the torus. -/
theorem mfderiv_torusEight_apply_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusEight t (1 : ℝ)
      = ((-Real.sin t) • Manifold.circleExpVelocity (Real.cos t),
        (Real.cos t * Real.cos t + Real.sin t * -Real.sin t) •
          Manifold.circleExpVelocity (Real.sin t * Real.cos t)) :=
  mfderiv_torusAngles_apply_one Real.contDiff_cos (Real.contDiff_sin.mul Real.contDiff_cos)
    (Real.hasDerivAt_cos t) ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))

/-- The velocity of the figure eight of the torus vanishes nowhere. -/
theorem mfderiv_torusEight_apply_one_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusEight t (1 : ℝ) ≠ 0 := by
  intro h
  rw [mfderiv_torusEight_apply_one] at h
  have h2 : (-Real.sin t) • Manifold.circleExpVelocity (Real.cos t) = 0 := congrArg Prod.fst h
  have h3 : (Real.cos t * Real.cos t + Real.sin t * -Real.sin t) •
      Manifold.circleExpVelocity (Real.sin t * Real.cos t) = 0 := congrArg Prod.snd h
  have hs : Real.sin t = 0 :=
    neg_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (Manifold.circleExpVelocity_ne_zero _))
  have hc := (smul_eq_zero.1 h3).resolve_right (Manifold.circleExpVelocity_ne_zero _)
  have := Real.sin_sq_add_cos_sq t
  rw [hs] at hc this
  nlinarith

/-- Two parameters with the same point on the figure eight of the torus are equal up to a
period, or both are zeros of the cosine: the figure eight meets itself at one point only. -/
theorem torusEight_eq {s t : ℝ} (h : torusEight s = torusEight t) :
    (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨ (Real.cos s = 0 ∧ Real.cos t = 0) := by
  have hb : ∀ u : ℝ, |Real.sin u * Real.cos u| ≤ 1 := fun u => by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_sin_le_one u) (abs_nonneg _) (Real.abs_cos_le_one u)
  have h1 : Real.cos s = Real.cos t :=
    eq_of_circleExp_eq_of_abs_le_one (Real.abs_cos_le_one s) (Real.abs_cos_le_one t)
      (congrArg Prod.fst h)
  have h2 : Real.sin s * Real.cos s = Real.sin t * Real.cos t :=
    eq_of_circleExp_eq_of_abs_le_one (hb s) (hb t) (congrArg Prod.snd h)
  by_cases hc : Real.cos s = 0
  · exact Or.inr ⟨hc, h1 ▸ hc⟩
  · refine Or.inl (exists_int_of_cos_eq_of_sin_eq h1 ?_)
    rw [← h1] at h2
    exact mul_right_cancel₀ hc h2

/-- The height `1/2 + sin t / 4` takes the same value at two parameters with the same sine. -/
theorem slowLevel_eq_of_sin_eq {s t : ℝ} (h : Real.sin s = Real.sin t) :
    slowLevel s = slowLevel t := by
  simp only [slowLevel, h]

/-- The knot in the thickened torus over the figure eight, at the height `1/2 + sin t / 4`: the
two branches through the double point of the figure eight are at the heights `3/4` and `1/4`. -/
def eightLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 :=
  shadowLink (fun _ => torusEight) (fun _ => slowLevel)
    (fun _ => contMDiff_torusEight) (fun _ => contMDiff_slowLevel)
    (fun _ => periodic_torusEight) (fun _ => periodic_slowLevel)
    (fun _ t => Or.inl fun h => mfderiv_torusEight_apply_one_ne_zero t (by rw [h]; rfl))
    (fun i j s t h h' => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      rcases torusEight_eq h with hk | ⟨hs, ht⟩
      · exact hk
      · refine exists_int_of_cos_eq_of_sin_eq (hs.trans ht.symm) ?_
        have h1 : (1 : ℝ) / 2 + Real.sin s / 4 = 1 / 2 + Real.sin t / 4 :=
          congrArg (fun z : unitInterval => (z : ℝ)) h'
        linarith)

theorem eightLink_mem_interior (i : Fin 1) (t : ℝ) :
    0 < ((eightLink i t).2 : ℝ) ∧ ((eightLink i t).2 : ℝ) < 1 := by
  change 0 < 1 / 2 + Real.sin t / 4 ∧ 1 / 2 + Real.sin t / 4 < 1
  constructor <;> linarith [Real.neg_one_le_sin t, Real.sin_le_one t]

/-- Of three parameters with the same point on the figure eight, two have the same height. -/
theorem slowLevel_pigeonhole_of_torusEight_eq {s t u : ℝ} (h₁ : torusEight s = torusEight t)
    (h₂ : torusEight t = torusEight u) :
    slowLevel s = slowLevel t ∨ slowLevel t = slowLevel u ∨ slowLevel s = slowLevel u := by
  have hsq : ∀ {v : ℝ}, Real.cos v = 0 → Real.sin v ^ 2 = 1 := fun {v} hv => by
    have := Real.sin_sq_add_cos_sq v
    rw [hv] at this
    linarith
  have hper : ∀ {a b : ℝ}, (∃ k : ℤ, a - b = k * (2 * Real.pi)) → slowLevel a = slowLevel b :=
    fun {a b} ⟨k, hk⟩ => by
      have h1 : a = b + k * (2 * Real.pi) := by linarith
      rw [h1]
      exact (periodic_slowLevel.int_mul k) b
  rcases torusEight_eq h₁ with hk | ⟨hs, ht⟩
  · exact Or.inl (hper hk)
  · rcases torusEight_eq h₂ with hk | ⟨_, hu⟩
    · exact Or.inr (Or.inl (hper hk))
    · rcases eq_or_eq_or_eq_of_sq_eq_one (hsq hs) (hsq ht) (hsq hu) with h | h | h
      · exact Or.inl (slowLevel_eq_of_sin_eq h)
      · exact Or.inr (Or.inl (slowLevel_eq_of_sin_eq h))
      · exact Or.inr (Or.inr (slowLevel_eq_of_sin_eq h))

/-- The two branches of the figure eight of the torus are transversal where they cross: two
parameters with the same point and different heights have linearly independent velocities. -/
theorem torusEight_transversal {s t : ℝ} (h : torusEight s = torusEight t)
    (hne : slowLevel s ≠ slowLevel t) :
    LinearIndependent ℝ ![mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusEight s (1 : ℝ),
      mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusEight t (1 : ℝ)] := by
  have hv := Manifold.circleExpVelocity_ne_zero 0
  rcases torusEight_eq h with ⟨k, hk⟩ | ⟨hs, ht⟩
  · exfalso
    apply hne
    have h1 : s = t + k * (2 * Real.pi) := by linarith
    rw [h1]
    exact (periodic_slowLevel.int_mul k) t
  · have hss : Real.sin s ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq s
      rw [hs] at this
      linarith
    have hst : Real.sin t ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq t
      rw [ht] at this
      linarith
    have hsin : Real.sin s ≠ Real.sin t := fun e => hne (slowLevel_eq_of_sin_eq e)
    refine linearIndependent_pair_congr
      (E := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (u' := ((-Real.sin s) • Manifold.circleExpVelocity 0,
        (-1 : ℝ) • Manifold.circleExpVelocity 0))
      (v' := ((-Real.sin t) • Manifold.circleExpVelocity 0,
        (-1 : ℝ) • Manifold.circleExpVelocity 0))
      ?_ ?_ ?_
    · rw [mfderiv_torusEight_apply_one, hs]
      simp only [mul_zero, zero_add]
      congr 2
      linarith
    · rw [mfderiv_torusEight_apply_one, ht]
      simp only [mul_zero, zero_add]
      congr 2
      linarith
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      have h1 : (a * -Real.sin s + b * -Real.sin t) • Manifold.circleExpVelocity 0 = 0 := by
        have := congrArg Prod.fst hab
        simpa [add_smul, mul_smul] using this
      have h2 : (a * -1 + b * -1) • Manifold.circleExpVelocity 0 = 0 := by
        have := congrArg Prod.snd hab
        simpa [add_smul, mul_smul] using this
      have e1 := (smul_eq_zero.1 h1).resolve_right hv
      have e2 := (smul_eq_zero.1 h2).resolve_right hv
      have hb : b = -a := by linarith
      subst hb
      have h3 : a * (Real.sin t - Real.sin s) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ⟨h4, by rw [h4, neg_zero]⟩
      · exact absurd (by linarith) hsin

/-- The curve `t ↦ (e^{i sin t}, e^{i sin² t cos t})` of the torus `Circle × Circle`: the image
under the covering map `(x, y) ↦ (e^{ix}, e^{iy})` of a closed curve of the plane which touches
itself at the origin, where its two branches are the parabolas `y = x²` and `y = -x²`.  It passes
twice through the point `(1, 1)`, at the parameters `0` and `π`, with opposite velocities. -/
def torusKiss (t : ℝ) : Circle × Circle :=
  (Circle.exp (Real.sin t), Circle.exp (Real.sin t ^ 2 * Real.cos t))

theorem contMDiff_torusKiss : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusKiss :=
  (contMDiff_circleExp.comp Real.contDiff_sin.contMDiff).prodMk
    (contMDiff_circleExp.comp ((Real.contDiff_sin.pow 2).mul Real.contDiff_cos).contMDiff)

theorem periodic_torusKiss : Function.Periodic torusKiss (2 * Real.pi) := by
  intro t
  simp [torusKiss]

/-- The velocity of the curve `torusKiss`. -/
theorem mfderiv_torusKiss_apply_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusKiss t (1 : ℝ)
      = (Real.cos t • Manifold.circleExpVelocity (Real.sin t),
        (2 * Real.sin t * Real.cos t ^ 2 - Real.sin t ^ 3) •
          Manifold.circleExpVelocity (Real.sin t ^ 2 * Real.cos t)) := by
  have h0 : HasDerivAt (fun u : ℝ => Real.sin u ^ 2 * Real.cos u)
      (((2 : ℕ) : ℝ) * Real.sin t ^ (2 - 1) * Real.cos t * Real.cos t +
        Real.sin t ^ 2 * -Real.sin t) t :=
    ((Real.hasDerivAt_sin t).pow 2).mul (Real.hasDerivAt_cos t)
  have h : HasDerivAt (fun u : ℝ => Real.sin u ^ 2 * Real.cos u)
      (2 * Real.sin t * Real.cos t ^ 2 - Real.sin t ^ 3) t :=
    h0.congr_deriv (by norm_num; ring)
  exact mfderiv_torusAngles_apply_one Real.contDiff_sin
    ((Real.contDiff_sin.pow 2).mul Real.contDiff_cos) (Real.hasDerivAt_sin t) h

/-- The velocity of the curve `torusKiss` vanishes nowhere. -/
theorem mfderiv_torusKiss_apply_one_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusKiss t (1 : ℝ) ≠ 0 := by
  intro h
  rw [mfderiv_torusKiss_apply_one] at h
  have h2 : Real.cos t • Manifold.circleExpVelocity (Real.sin t) = 0 := congrArg Prod.fst h
  have h3 : (2 * Real.sin t * Real.cos t ^ 2 - Real.sin t ^ 3) •
      Manifold.circleExpVelocity (Real.sin t ^ 2 * Real.cos t) = 0 := congrArg Prod.snd h
  have hc : Real.cos t = 0 :=
    (smul_eq_zero.1 h2).resolve_right (Manifold.circleExpVelocity_ne_zero _)
  have hs := (smul_eq_zero.1 h3).resolve_right (Manifold.circleExpVelocity_ne_zero _)
  have := Real.sin_sq_add_cos_sq t
  rw [hc] at hs this
  have h4 : Real.sin t ^ 3 = 0 := by linarith
  have h5 : Real.sin t = 0 := pow_eq_zero_iff (by norm_num) |>.1 h4
  rw [h5] at this
  norm_num at this

/-- The velocities of the curve `torusKiss` at the parameters `0` and `π`, where it passes
through the point `(1, 1)`, are opposite. -/
theorem mfderiv_torusKiss_zero :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusKiss 0 (1 : ℝ)
      = (Manifold.circleExpVelocity 0, 0) := by
  rw [mfderiv_torusKiss_apply_one]
  simp
  rfl

theorem mfderiv_torusKiss_pi :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusKiss Real.pi (1 : ℝ)
      = -((Manifold.circleExpVelocity 0, 0) :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  rw [mfderiv_torusKiss_apply_one]
  simp
  rfl

/-- Two parameters with the same point on the curve `torusKiss` are equal up to a period, or
both are zeros of the sine: the curve meets itself at one point only. -/
theorem torusKiss_eq {s t : ℝ} (h : torusKiss s = torusKiss t) :
    (∃ k : ℤ, s - t = k * (2 * Real.pi)) ∨ (Real.sin s = 0 ∧ Real.sin t = 0) := by
  have hb : ∀ u : ℝ, |Real.sin u ^ 2 * Real.cos u| ≤ 1 := fun u => by
    rw [abs_mul, abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one u)) (abs_nonneg _)
      (Real.abs_cos_le_one u)
  have h1 : Real.sin s = Real.sin t :=
    eq_of_circleExp_eq_of_abs_le_one (Real.abs_sin_le_one s) (Real.abs_sin_le_one t)
      (congrArg Prod.fst h)
  have h2 : Real.sin s ^ 2 * Real.cos s = Real.sin t ^ 2 * Real.cos t :=
    eq_of_circleExp_eq_of_abs_le_one (hb s) (hb t) (congrArg Prod.snd h)
  by_cases hs : Real.sin s = 0
  · exact Or.inr ⟨hs, h1 ▸ hs⟩
  · refine Or.inl (exists_int_of_cos_eq_of_sin_eq ?_ h1)
    rw [← h1] at h2
    exact mul_left_cancel₀ (pow_ne_zero 2 hs) h2

/-- The height `1/2 + cos t / 4` of the link over the curve `torusKiss`. -/
def kissLevel (t : ℝ) : unitInterval :=
  ⟨1 / 2 + Real.cos t / 4, by
    constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]⟩

theorem contMDiff_kissLevel : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ kissLevel :=
  contMDiff_unitInterval_mk (f := fun t => 1 / 2 + Real.cos t / 4)
    (contDiff_const.add (Real.contDiff_cos.div_const 4)) _

theorem periodic_kissLevel : Function.Periodic kissLevel (2 * Real.pi) := by
  intro t
  simp [kissLevel]

/-- The height `1/2 + cos t / 4` takes the same value at two parameters with the same cosine. -/
theorem kissLevel_eq_of_cos_eq {s t : ℝ} (h : Real.cos s = Real.cos t) :
    kissLevel s = kissLevel t := by
  simp only [kissLevel, h]

/-- The knot in the thickened torus over the curve `torusKiss`, at the height `1/2 + cos t / 4`:
the two branches through the point where the curve touches itself are at the heights `3/4` and
`1/4`. -/
def kissLink :
    Knot.Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval) 1 :=
  shadowLink (fun _ => torusKiss) (fun _ => kissLevel)
    (fun _ => contMDiff_torusKiss) (fun _ => contMDiff_kissLevel)
    (fun _ => periodic_torusKiss) (fun _ => periodic_kissLevel)
    (fun _ t => Or.inl fun h => mfderiv_torusKiss_apply_one_ne_zero t (by rw [h]; rfl))
    (fun i j s t h h' => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      rcases torusKiss_eq h with hk | ⟨hs, ht⟩
      · exact hk
      · refine exists_int_of_cos_eq_of_sin_eq ?_ (hs.trans ht.symm)
        have h1 : (1 : ℝ) / 2 + Real.cos s / 4 = 1 / 2 + Real.cos t / 4 :=
          congrArg (fun z : unitInterval => (z : ℝ)) h'
        linarith)

theorem kissLink_mem_interior (i : Fin 1) (t : ℝ) :
    0 < ((kissLink i t).2 : ℝ) ∧ ((kissLink i t).2 : ℝ) < 1 := by
  change 0 < 1 / 2 + Real.cos t / 4 ∧ 1 / 2 + Real.cos t / 4 < 1
  constructor <;> linarith [Real.neg_one_le_cos t, Real.cos_le_one t]

/-- Of three parameters with the same point on the curve `torusKiss`, two have the same
height. -/
theorem kissLevel_pigeonhole_of_torusKiss_eq {s t u : ℝ} (h₁ : torusKiss s = torusKiss t)
    (h₂ : torusKiss t = torusKiss u) :
    kissLevel s = kissLevel t ∨ kissLevel t = kissLevel u ∨ kissLevel s = kissLevel u := by
  have hsq : ∀ {v : ℝ}, Real.sin v = 0 → Real.cos v ^ 2 = 1 := fun {v} hv => by
    have := Real.sin_sq_add_cos_sq v
    rw [hv] at this
    linarith
  have hper : ∀ {a b : ℝ}, (∃ k : ℤ, a - b = k * (2 * Real.pi)) → kissLevel a = kissLevel b :=
    fun {a b} ⟨k, hk⟩ => by
      have h1 : a = b + k * (2 * Real.pi) := by linarith
      rw [h1]
      exact (periodic_kissLevel.int_mul k) b
  rcases torusKiss_eq h₁ with hk | ⟨hs, ht⟩
  · exact Or.inl (hper hk)
  · rcases torusKiss_eq h₂ with hk | ⟨_, hu⟩
    · exact Or.inr (Or.inl (hper hk))
    · rcases eq_or_eq_or_eq_of_sq_eq_one (hsq hs) (hsq ht) (hsq hu) with h | h | h
      · exact Or.inl (kissLevel_eq_of_cos_eq h)
      · exact Or.inr (Or.inl (kissLevel_eq_of_cos_eq h))
      · exact Or.inr (Or.inr (kissLevel_eq_of_cos_eq h))

end Virtual.Witnesses
