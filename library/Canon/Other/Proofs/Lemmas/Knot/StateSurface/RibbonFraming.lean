import Canon.Other.Proofs.Lemmas.Knot.BlackboardWrithe
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurvedShift
import Canon.Other.Proofs.Lemmas.Knot.Framing.Turns
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.RadialTwist
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Ribbon
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# The framing of the ribbon along a knot in standard position

A push-off of the knot in the coordinates of the ribbon that turns `k` times about it links it as
often as the writhe of the diagram and `k` together. So such a push-off that is null-homologous in
the complement of the knot turns back by the writhe.

## Main results

* `Canon.StateSurface.Crossings.eventually_gaussLinkingIntegral_ribbonPushOff`
* `Canon.StateSurface.Crossings.eventually_turns_eq_of_isNullHomologousCurve`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon.StateSurface.Crossings

variable {D : LinkDiagram} {K : Knot} (X : Crossings D K.1)

/-- The push-off at distance `ε` that turns `k` times about the knot in the coordinates of the
ribbon. -/
def ribbonPushOff (k : ℤ) (ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (X.ribbon (t, ε * cos (k * (2 * π) * t)),
    K.curve t 2 + ε * sin (k * (2 * π) * t))

/-- The push-off as a loop in the coordinates of the ribbon. -/
lemma ribbonPushOff_eq (k : ℤ) (ε t : ℝ) : X.ribbonPushOff k ε t =
    X.ribbonMap (Circle.exp (2 * π * t),
      (ε : ℂ) * ((Circle.exp (2 * π * t) ^ k : Circle) : ℂ)) := by
  rw [ribbonMap_exp, ← Circle.exp_zsmul, zsmul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, ribbonPushOff]
  simp only [mul_assoc]

/-- The push-offs depend smoothly on the distance and the parameter. -/
lemma contDiff_ribbonPushOff (k : ℤ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => X.ribbonPushOff k p.1 p.2 := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => (k : ℝ) * (2 * π) * p.2 :=
    contDiff_const.mul contDiff_snd
  have hR := X.contDiff_ribbon.comp (contDiff_snd.prodMk
    (contDiff_fst.mul (contDiff_cos.comp ha)) :)
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [ribbonPushOff, planeHeightHomeomorph]
  · exact hR.fst
  · exact hR.snd
  · exact ((contDiff_euclidean.1 K.contDiff_curve 2).comp contDiff_snd).add
      (contDiff_fst.mul (contDiff_sin.comp ha))

/-- The push-offs are closed curves. -/
lemma ribbonPushOff_add_one (k : ℤ) (ε t : ℝ) :
    X.ribbonPushOff k ε (t + 1) = X.ribbonPushOff k ε t := by
  rw [ribbonPushOff, ribbonPushOff, mul_add, mul_one, cos_add_int_mul_two_pi,
    sin_add_int_mul_two_pi, X.ribbon_add_one, K.periodic_curve t]

/-- The push-off at distance zero is the knot. -/
lemma ribbonPushOff_zero (k : ℤ) (t : ℝ) : X.ribbonPushOff k 0 t = K.curve t := by
  rw [ribbonPushOff, zero_mul, zero_mul, ribbon_zero, add_zero]
  exact planeHeightHomeomorph.apply_symm_apply _

/-- The velocity of the push-offs away from the knot. -/
def pushOffVelocity (k : ℤ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (k * (2 * π) * t) * (X.transverse t).1, cos (k * (2 * π) * t) * (X.transverse t).2,
    sin (k * (2 * π) * t)]

/-- The derivative of the push-offs in the distance. -/
lemma fderiv_ribbonPushOff (k : ℤ) (t : ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => X.ribbonPushOff k p.1 p.2) (0, t) (1, 0) =
      X.pushOffVelocity k t := by
  have h1 := ((X.contDiff_ribbonPushOff k).differentiable (by simp) (0, t)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 t))
  refine h2.unique ?_
  have hR : HasDerivAt (fun ε => X.ribbon (t, ε * cos (k * (2 * π) * t)))
      (cos (k * (2 * π) * t) • X.transverse t) 0 :=
    (X.hasDerivAt_ribbon t).scomp_of_eq (x := (0 : ℝ))
      (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (cos (k * (2 * π) * t))) (by simp)
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => EuclideanSpace.single j 1
  have h := ((((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) hR).smul_const (e 0)).fun_add
    (((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) hR).smul_const (e 1))).fun_add
      ((((hasDerivAt_id (0 : ℝ)).mul_const (sin (k * (2 * π) * t))).const_add
        (K.curve t 2)).smul_const (e 2))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun ε => ?_)).congr_deriv ?_
  · ext i
    fin_cases i <;> simp [e, ribbonPushOff, planeHeightHomeomorph]
  · ext i
    fin_cases i <;> simp [e, pushOffVelocity]

/-- The horizontal velocity of the knot is not zero. -/
lemma cross_deriv_transverse_pos (t : ℝ) :
    0 < deriv K.curve t 0 * (X.transverse t).2 - deriv K.curve t 1 * (X.transverse t).1 := by
  have hd : deriv K.shadow t = (deriv K.curve t 0, deriv K.curve t 1) := by
    have := K.1.deriv_shadow ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩ t
    rwa [Knot.shadow_apply, Knot.curve_apply] at this
  simpa [Link.planeCross, hd] using X.cross_transverse_pos t

/-- The velocity away from the knot is a framing. -/
lemma isFraming_pushOffVelocity (k : ℤ) : IsFraming K.curve (X.pushOffVelocity k) where
  smooth := by
    rw [← funext (X.fderiv_ribbonPushOff k)]
    exact (((X.contDiff_ribbonPushOff k).fderiv_right (by norm_num)).comp
      (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  periodic t := by
    rw [← X.fderiv_ribbonPushOff, ← X.fderiv_ribbonPushOff,
      ← show ((0 : ℝ), t) + (0, 1) = (0, t + 1) by simp, ← fderiv_comp_add_right]
    congr 2
    exact funext fun p => by simpa using X.ribbonPushOff_add_one k p.1 p.2
  ne_smul_deriv t c e := by
    have h0 := congrArg (· 0) e
    have h1 := congrArg (· 1) e
    have h2 := congrArg (· 2) e
    simp [pushOffVelocity] at h0 h1 h2
    have hP := X.cross_deriv_transverse_pos t
    have hcos : cos (k * (2 * π) * t) = 0 := by
      refine (mul_eq_zero.1 (show cos (k * (2 * π) * t) * _ = 0 from ?_)).resolve_right hP.ne'
      linear_combination deriv K.curve t 0 * h1 - deriv K.curve t 1 * h0
    rw [hcos, zero_mul, eq_comm, mul_eq_zero] at h0 h1
    rcases h0 with rfl | h0
    · rw [zero_mul] at h2
      nlinarith [sin_sq_add_cos_sq ((k : ℝ) * (2 * π) * t)]
    rcases h1 with rfl | h1
    · rw [zero_mul] at h2
      nlinarith [sin_sq_add_cos_sq ((k : ℝ) * (2 * π) * t)]
    · simp [h0, h1] at hP

include X in
/-- A knot in standard position over its crossings has immersed shadow. -/
lemma isShadowImmersed_curve : IsShadowImmersed K.curve := by
  have i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  simpa [Knot.curve_apply] using Link.isShadowImmersed X.generic.immersed i

/-- A loop in the plane made from a turn of `k` times by stretching and shearing it with periodic
factors winds `k` times. -/
lemma hasLogShift_sheared {P q B : ℝ → ℝ} (hP : Continuous P) (hq : Continuous q)
    (hB : Continuous B) (hPp : Function.Periodic P 1) (hqp : Function.Periodic q 1)
    (hBp : Function.Periodic B 1) (hP0 : ∀ t, 0 < P t) (hq0 : ∀ t, 0 < q t) (k : ℤ) :
    HasLogShift (fun t => ⟨cos (k * (2 * π) * t) * P t,
      sin (k * (2 * π) * t) * q t - cos (k * (2 * π) * t) * B t⟩) k := by
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  let F : ℝ → ℝ → ℂ := fun s t => Complex.equivRealProdCLM.symm
    (cos (k * (2 * π) * t) * ((1 - σ s) * P t + σ s),
      sin (k * (2 * π) * t) * ((1 - σ s) * q t + σ s) -
        (1 - σ s) * (cos (k * (2 * π) * t) * B t))
  have hcont : Continuous (Function.uncurry F) := by
    simp only [F, σ, Function.uncurry_def]
    fun_prop
  have hper : ∀ s, Function.Periodic (F s) 1 := fun s t => by
    simp only [F, hPp t, hqp t, hBp t, mul_add, mul_one, cos_add_int_mul_two_pi,
      sin_add_int_mul_two_pi]
  have hne : ∀ s t, F s t ≠ 0 := fun s t e => by
    have hr := congrArg Complex.re e
    have hi := congrArg Complex.im e
    simp [F] at hr hi
    have hσ0 : 0 ≤ σ s := le_max_left _ _
    have hσ1 : σ s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hpos : ∀ x : ℝ, 0 < x → 0 < (1 - σ s) * x + σ s := fun x hx => by
      rcases hσ0.lt_or_eq with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 hσ1) hx.le]
      · rw [← h]; linarith
    have hc : cos (k * (2 * π) * t) = 0 := hr.resolve_right (hpos _ (hP0 t)).ne'
    rw [hc] at hi
    simp [(hpos _ (hq0 t)).ne'] at hi
    nlinarith [sin_sq_add_cos_sq ((k : ℝ) * (2 * π) * t)]
  have h1 : HasLogShift (F 1) k := by
    have e : F 1 = fun t : ℝ => Complex.exp ((0 : ℂ) + t * (k * (2 * π * Complex.I))) := by
      funext t
      rw [zero_add, show (t : ℂ) * (k * (2 * π * Complex.I)) =
        ((k * (2 * π) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      refine Complex.ext ?_ ?_
      · rw [Complex.exp_ofReal_mul_I_re]; simp [F, σ]
      · rw [Complex.exp_ofReal_mul_I_im]; simp [F, σ]
    exact e ▸ hasLogShift_exp 0 k
  have h0 := hasLogShift_of_homotopy hcont hper hne h1 0
  convert h0 using 2 with t
  refine Complex.ext ?_ ?_ <;> simp [F, σ]

/-- The velocity away from the knot turns `k` times against the blackboard framing. -/
lemma hasLogShift_pushOffVelocity (k : ℤ) : HasLogShift
    (fun t => shadowNormalCoord (deriv K.curve t) (X.pushOffVelocity k t)) k := by
  have hγ := X.isShadowImmersed_curve
  have htr : Continuous X.transverse := by
    have : X.transverse = fun t => fderiv ℝ X.ribbon (t, 0) (0, 1) := funext fun t =>
      (X.hasDerivAt_ribbon t).unique
        (((X.contDiff_ribbon.differentiable (by simp) (t, 0)).hasFDerivAt).comp_hasDerivAt
          (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))))
    rw [this]
    exact ((X.contDiff_ribbon.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
      continuous_const
  have htrp : ∀ t, X.transverse (t + 1) = X.transverse t := fun t => by
    refine (X.hasDerivAt_ribbon (t + 1)).unique ?_
    simpa [X.ribbon_add_one] using X.hasDerivAt_ribbon t
  have hd := fun j => (contDiff_euclidean.1 hγ.contDiff_deriv j).continuous
  convert hasLogShift_sheared
    (P := fun t => deriv K.curve t 0 * (X.transverse t).2 - deriv K.curve t 1 * (X.transverse t).1)
    (q := fun t => deriv K.curve t 0 ^ 2 + deriv K.curve t 1 ^ 2)
    (B := fun t => (deriv K.curve t 0 * (X.transverse t).1 +
      deriv K.curve t 1 * (X.transverse t).2) * deriv K.curve t 2)
    (((hd 0).mul htr.snd).sub ((hd 1).mul htr.fst)) (((hd 0).pow 2).add ((hd 1).pow 2))
    ((((hd 0).mul htr.fst).add ((hd 1).mul htr.snd)).mul (hd 2))
    (fun t => by simp only [htrp, hγ.periodic_deriv t])
    (fun t => by simp only [hγ.periodic_deriv t])
    (fun t => by simp only [htrp, hγ.periodic_deriv t])
    X.cross_deriv_transverse_pos hγ.sq_pos k using 2 with t
  refine Complex.ext ?_ ?_
  · rw [shadowNormalCoord_re]
    simp [pushOffVelocity]
    ring
  · rw [shadowNormalCoord_im]
    simp [pushOffVelocity]
    ring

include X in
/-- The blackboard framing number of a knot in standard position is the writhe. -/
lemma hasPushOffLinking_blackboardField :
    HasPushOffLinking K.curve (blackboardField K.curve) D.writhe := by
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  have h := (K.1.blackboard X.generic.immersed).hasPushOffLinking_framingNumber i
  rw [X.toVisits.framingNumber_blackboard i] at h
  simpa [LinkDiagram.writhe, Subsingleton.elim _ i, Link.blackboard, Knot.curve_apply] using h

/-- A push-off that turns `k` times links the knot as often as the writhe and `k` together. -/
theorem eventually_gaussLinkingIntegral_ribbonPushOff (k : ℤ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    gaussLinkingIntegral K.curve (X.ribbonPushOff k ε) = ((D.writhe + k : ℤ) : ℝ) := by
  have hγ := X.isShadowImmersed_curve
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  have hinj : ∀ s t, K.curve s = K.curve t → ∃ k : ℤ, t = s + k := fun s t e =>
    (K.1.eq_imp i i s t (by rw [Knot.curve_apply]; exact e)).2
  obtain ⟨t₀, ht₀⟩ := X.generic.exists_simple_parameter i
  obtain ⟨W, hW, hturn⟩ := hγ.exists_hasPushOffLinking_winding hinj (t₀ := t₀)
    fun s e0 e1 => ht₀ s (by
      rw [Knot.shadow_apply]
      exact Prod.ext e0 e1)
  obtain rfl : W = D.writhe := by
    obtain ⟨ε, h1, h2⟩ := (hW.and X.hasPushOffLinking_blackboardField).exists
    exact_mod_cast h1.symm.trans h2
  filter_upwards [eventually_gaussLinkingIntegral_eq_of_family
    (Φ := fun p => X.ribbonPushOff k p.1 p.2) (X.contDiff_ribbonPushOff k)
    (fun ε t => X.ribbonPushOff_add_one k ε t) (X.ribbonPushOff_zero k)
    (X.fderiv_ribbonPushOff k) (X.isFraming_pushOffVelocity k) hinj
    (fun t h => by simpa [h] using hγ.sq_pos t),
    hturn _ (X.isFraming_pushOffVelocity k) k (X.hasLogShift_pushOffVelocity k)] with ε h1 h2
  exact h1.trans h2

/-- A push-off at a small distance that is null-homologous in the complement turns back by the
writhe. -/
theorem eventually_turns_eq_of_isNullHomologousCurve (k : ℤ) : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
    ∀ γ : C(Circle, ↥(K.1.sphereImage)ᶜ),
      (∀ z, (γ z).1 = toSphereThree (X.ribbonMap (z, (ε : ℂ) * ((z ^ k : Circle) : ℂ)))) →
      IsNullHomologousCurve γ → k = -D.writhe := by
  filter_upwards [X.eventually_gaussLinkingIntegral_ribbonPushOff k] with ε hε γ hγ hnull
  have hmem : ∀ z, X.ribbonMap (z, (ε : ℂ) * ((z ^ k : Circle) : ℂ)) ∈ K.1.complement :=
    fun z h => (γ z).2 (hγ z ▸ mem_image_of_mem _ h)
  let q : C(Circle, ↥K.1.complement) :=
    ⟨fun z => ⟨_, hmem z⟩, (X.continuous_ribbonMap.comp (continuous_id.prodMk (continuous_const.mul
      (continuous_subtype_val.comp (continuous_zpow k))))).subtype_mk _⟩
  obtain rfl : γ = K.1.complementMap.comp q := ContinuousMap.ext fun z => Subtype.ext (hγ z)
  have hloop : ∀ i, AreDisjointLoops (X.ribbonPushOff k ε) (K.1.curve i) := fun i =>
    { contDiff_left := ((X.contDiff_ribbonPushOff k).comp
        (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      contDiff_right := (K.1.smooth i).of_le (by simp)
      periodic_left := X.ribbonPushOff_add_one k ε
      periodic_right := K.1.periodic i
      apply_ne := fun s t e => hmem (Circle.exp (2 * π * s))
        (by rw [← X.ribbonPushOff_eq, e]; exact mem_iUnion.2 ⟨i, t, rfl⟩) }
  let p : Path (q 1) (q 1) := circlePath.map q.continuous
  have hp : ∀ t : unitInterval, (p t : EuclideanSpace ℝ (Fin 3)) = X.ribbonPushOff k ε t :=
    fun t => (X.ribbonPushOff_eq k ε t).symm
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have hφ := K.1.isLinkingHom_angleHom (q 1) _ hloop p hp i
  set φ := K.1.angleHom (K.1.complementMap (q 1))
  have h1 : φ (curveClass (K.1.complementMap.comp q)) = 1 := by
    have h' : Abelianization.lift φ
        (Abelianization.of (curveClass (K.1.complementMap.comp q))) = 1 := by
      rw [show Abelianization.of (curveClass (K.1.complementMap.comp q)) = 1 from hnull, map_one]
    rwa [Abelianization.lift_apply_of] at h'
  have h2 : Canon.linkingNumber (hloop i) = 0 := by
    rw [← hφ]
    exact congrFun (congrArg Multiplicative.toAdd h1) i
  have h3 : ((D.writhe + k : ℤ) : ℝ) = 0 := by
    have := linkingNumber_cast (hloop i).symm
    rw [← linkingNumber_comm, h2, Knot.curve_apply, hε] at this
    exact_mod_cast this.symm
  have : D.writhe + k = 0 := by exact_mod_cast h3
  linarith

end Canon.StateSurface.Crossings
