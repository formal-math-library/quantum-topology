import Canon.Other.Proofs.Lemmas.Knot.Tube.Torus
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The sign of the map between two oriented tubes

If two tubes about one core preserve orientation, the degree with which the transition follows
the core equals the degree with which it turns about it.
-/

noncomputable section

open Topology Metric Set Filter

namespace Canon

open SphereThree Manifold.CollaredDisc

/-- The coordinates `(exp (i t), x + i y)` on `S¹ × ℂ`. -/
def circlePlane : C(EuclideanSpace ℝ (Fin 3), Circle × ℂ) :=
  ⟨fun u => (Circle.exp (u 0), ⟨u 1, u 2⟩),
    (Circle.exp.continuous.comp (by fun_prop)).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp
        (f := fun v : EuclideanSpace ℝ (Fin 3) => (v 1, v 2)) (by fun_prop))⟩

private abbrev Ball3 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private def planePart (u : Ball3) : ℂ := (circlePlane (u : EuclideanSpace ℝ (Fin 3))).2

private theorem continuous_planePart : Continuous planePart :=
  (circlePlane.continuous.comp continuous_subtype_val).snd

private theorem axis_ne_zero {u : Ball3} (h : planePart u = 0) :
    (u : EuclideanSpace ℝ (Fin 3)) 0 ≠ 0 := fun h0 => by
  have h1 : (u : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrArg Complex.re h
  have h2 : (u : EuclideanSpace ℝ (Fin 3)) 2 = 0 := congrArg Complex.im h
  refine ne_of_mem_sphere u.2 one_ne_zero ?_
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- A map of the sphere that sends the axis coordinate to `x` and the plane part to a direction,
scaled by its length. -/
private def axisTwist {Y : Type*} [TopologicalSpace Y] (x : Y → ℝ) (w : Y → ℂ)
    (q : Y → Circle) (y : Y) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x y, (‖w y‖ • (q y : ℂ)).re, (‖w y‖ • (q y : ℂ)).im]

private theorem continuous_axisTwist {Y : Type*} [TopologicalSpace Y] {x : Y → ℝ} {w : Y → ℂ}
    {q : Y → Circle} (hx : Continuous x) (hw : Continuous w)
    (hq : ContinuousOn q {y | w y ≠ 0}) : Continuous (axisTwist x w q) := by
  have hz : Continuous fun y => ‖w y‖ • (q y : ℂ) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases h : w y = 0
    · have : Tendsto (fun y => ‖w y‖ • (q y : ℂ)) (𝓝 y) (𝓝 0) :=
        squeeze_zero_norm (fun z => by rw [norm_smul, norm_norm, Circle.norm_coe, mul_one])
          (by simpa [h] using hw.norm.tendsto y)
      simpa [ContinuousAt, h] using this
    · exact hw.norm.continuousAt.smul (continuous_subtype_val.continuousAt.comp
        (hq.continuousAt ((isOpen_ne_fun hw continuous_const).mem_nhds h)))
  unfold axisTwist
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hx
  · exact Complex.continuous_re.comp hz
  · exact Complex.continuous_im.comp hz

private theorem axisTwist_ne_zero {Y : Type*} [TopologicalSpace Y] {x : Y → ℝ} {w : Y → ℂ}
    {q : Y → Circle} (y : Y) (h : w y = 0 → x y ≠ 0) : axisTwist x w q y ≠ 0 := fun e => by
  by_cases hw : w y = 0
  · exact h hw (by simpa [axisTwist] using congrArg (· 0) e)
  · have hr : (‖w y‖ • (q y : ℂ)).re = 0 := by simpa [axisTwist] using congrArg (· 1) e
    have hi : (‖w y‖ • (q y : ℂ)).im = 0 := by simpa [axisTwist] using congrArg (· 2) e
    exact smul_ne_zero (norm_ne_zero_iff.2 hw) (Circle.coe_ne_zero _) (Complex.ext hr hi)

/-- The coordinates are injective on balls of radius `π`. -/
theorem injOn_circlePlane (p : EuclideanSpace ℝ (Fin 3)) :
    InjOn circlePlane (ball p Real.pi) := fun u hu v hv e => by
  simp only [circlePlane, ContinuousMap.coe_mk, Prod.mk.injEq, Circle.exp_eq_exp,
    Complex.mk.injEq] at e
  obtain ⟨⟨m, hm⟩, h1, h2⟩ := e
  have hd : ∀ w ∈ ball p Real.pi, |w 0 - p 0| < Real.pi := fun w hw =>
    lt_of_le_of_lt (by simpa using PiLp.norm_apply_le (w - p) 0) (by simpa [dist_eq_norm] using hw)
  have hm0 : m = 0 := by
    have hu0 := abs_lt.1 (hd u hu)
    have hv0 := abs_lt.1 (hd v hv)
    have h3 : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, one_mul, abs_of_pos Real.two_pi_pos, abs_lt]
      constructor <;> linarith [hm]
    have h4 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
    simpa using h4
  ext i
  fin_cases i <;> simp [hm, hm0, h1, h2]

/-- If `φ ∘ g` agrees near `p` with `φ'` and both `φ` and `φ'` preserve orientation, then so
does `g`. -/
theorem homotopic_sphereToPunctured_of_comp {n : ℕ}
    {φ φ' g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n)}
    {F : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, {v : EuclideanSpace ℝ (Fin n) // v ≠ 0})}
    (hφ : IsOrientationPreservingAt φ (g p)) (hφ' : IsOrientationPreservingAt φ' p)
    (hF : HasLocalClass g p F) (hg : ContinuousAt g p)
    (hφc : ∀ᶠ y in 𝓝 (g p), ContinuousAt φ y) (hφne : ∀ᶠ y in 𝓝[≠] (g p), φ y ≠ φ (g p))
    (he : φ ∘ g =ᶠ[𝓝 p] φ') : F.Homotopic (sphereToPunctured n) := by
  rw [isOrientationPreservingAt_iff] at hφ hφ'
  refine ContinuousMap.Homotopic.trans (g := sphereClassComp (sphereToPunctured n) F) ?_
    (((hφ.comp hF hg hφc hφne).congr he).homotopic hφ')
  refine homotopic_of_family
    (fun t u => ((1 - t) + t * ‖(F u).1‖⁻¹) • (F u).1) ?_ (fun t u => ?_)
    (fun u => by simp) (fun u => by
      simp [sphereClassComp, sphereToPunctured, coe_unitSphereRetraction])
  · have h1 : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (F x.2).1 := by fun_prop
    exact ((continuous_const.sub (by fun_prop)).add ((show Continuous fun x : unitInterval ×
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => (x.1 : ℝ) by fun_prop).mul (h1.norm.inv₀
        fun x => norm_ne_zero_iff.2 (F x.2).2))).smul h1
  · refine smul_ne_zero (ne_of_gt ?_) (F u).2
    have := inv_pos.2 (norm_pos_iff.2 (F u).2)
    rcases t.2.2.lt_or_eq with h | h
    · nlinarith [t.2.1]
    · rw [h]; linarith

/-- An injective continuous lift of period shift `a` moves in the direction of `a`. -/
theorem mul_sub_pos_of_injective {L : ℝ → ℝ} (hc : Continuous L) (hinj : Function.Injective L)
    {a x P : ℝ} (hP : 0 < P) (hper : L (x + P) = L x + a * P) {s : ℝ} (hs : s ≠ 0) :
    0 < a * s * (L (x + s) - L x) := by
  rcases hc.strictMono_of_inj hinj with hm | hm
  · have h1 : 0 < a := by nlinarith [hm (show x < x + P by linarith)]
    rcases lt_or_gt_of_ne hs with h | h
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 h)
        (sub_neg.2 (hm (show x + s < x by linarith)))
    · exact mul_pos (mul_pos h1 h) (sub_pos.2 (hm (show x < x + s by linarith)))
  · have h1 : a < 0 := by nlinarith [hm (show x < x + P by linarith)]
    rcases lt_or_gt_of_ne hs with h | h
    · exact mul_pos (mul_pos_of_neg_of_neg h1 h)
        (sub_pos.2 (hm (show x + s < x by linarith)))
    · exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos h1 h)
        (sub_neg.2 (hm (show x < x + s by linarith)))

private theorem continuous_axisCoord (a : ℝ) :
    Continuous fun u : Ball3 => a * (u : EuclideanSpace ℝ (Fin 3)) 0 :=
  continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

/-- The map `(s, w) ↦ (a s, ‖w‖ q)` of the sphere. -/
private def axisSphereMap {a : ℝ} (ha : a ≠ 0) (q : Ball3 → Circle)
    (hq : ContinuousOn q {u | planePart u ≠ 0}) :
    C(Ball3, {w : EuclideanSpace ℝ (Fin 3) // w ≠ 0}) :=
  ⟨fun u => ⟨axisTwist (fun u : Ball3 => a * (u : EuclideanSpace ℝ (Fin 3)) 0) planePart q u,
      axisTwist_ne_zero u fun hw => mul_ne_zero ha (axis_ne_zero hw)⟩,
    (continuous_axisTwist (continuous_axisCoord a) continuous_planePart hq).subtype_mk _⟩

/-- A homotopy of directions off the axis gives one of the sphere maps. -/
private theorem axisSphereMap_homotopic {a : ℝ} (ha : a ≠ 0) {q₀ q₁ : Ball3 → Circle}
    (h₀ : ContinuousOn q₀ {u | planePart u ≠ 0}) (h₁ : ContinuousOn q₁ {u | planePart u ≠ 0})
    (Q : ℝ → Ball3 → Circle)
    (hQ : ContinuousOn (fun x : unitInterval × Ball3 => Q x.1 x.2) {x | planePart x.2 ≠ 0})
    (e₀ : ∀ u, planePart u ≠ 0 → Q 0 u = q₀ u) (e₁ : ∀ u, planePart u ≠ 0 → Q 1 u = q₁ u) :
    (axisSphereMap ha q₀ h₀).Homotopic (axisSphereMap ha q₁ h₁) := by
  have heq : ∀ (x : Ball3 → ℝ) (q q' : Ball3 → Circle) u, (planePart u ≠ 0 → q u = q' u) →
      axisTwist x planePart q u = axisTwist x planePart q' u := fun x q q' u h => by
    by_cases hw : planePart u = 0
    · simp [axisTwist, hw]
    · simp [axisTwist, h hw]
  exact homotopic_of_family
    (fun t u => axisTwist (fun u : Ball3 => a * (u : EuclideanSpace ℝ (Fin 3)) 0) planePart (Q t) u)
    (continuous_axisTwist (x := fun x : unitInterval × Ball3 =>
        a * (x.2 : EuclideanSpace ℝ (Fin 3)) 0) (w := fun x => planePart x.2)
      ((continuous_axisCoord a).comp continuous_snd)
      (continuous_planePart.comp continuous_snd) hQ)
    (fun t u => axisTwist_ne_zero u fun hw => mul_ne_zero ha (axis_ne_zero hw))
    (fun u => heq _ _ _ u (e₀ u)) (fun u => heq _ _ _ u (e₁ u))

private theorem continuousOn_direction_planePart :
    ContinuousOn (fun u => direction (planePart u)) {u | planePart u ≠ 0} :=
  contMDiffOn_direction.continuousOn.comp continuous_planePart.continuousOn fun _ hu => hu

/-- A map of the sphere that respects the axis is homotopic to the normalised one. -/
private theorem homotopic_axisSphereMap {a : ℝ} (ha : a ≠ 0) {x : Ball3 → ℝ} (hx : Continuous x)
    {K : Ball3 → ℂ} (hK : Continuous K) (hK0 : ∀ u, K u = 0 ↔ planePart u = 0)
    (hsign : ∀ u, planePart u = 0 → 0 < a * (u : EuclideanSpace ℝ (Fin 3)) 0 * x u)
    {F : C(Ball3, {w : EuclideanSpace ℝ (Fin 3) // w ≠ 0})}
    (hF : ∀ u, (F u).1 = !₂[x u, (K u).re, (K u).im])
    (hq : ContinuousOn (fun u => direction (K u)) {u | planePart u ≠ 0}) :
    F.Homotopic (axisSphereMap ha (fun u => direction (K u)) hq) := by
  let ax : Ball3 → ℝ := fun u => a * (u : EuclideanSpace ℝ (Fin 3)) 0
  let M : ℝ → Ball3 → ℂ := fun t u =>
    (1 - t) • K u + t • (‖planePart u‖ • (direction (K u) : ℂ))
  refine homotopic_of_family (fun t u => !₂[(1 - t) * x u + t * ax u, (M t u).re, (M t u).im]) ?_
    (fun t u e => ?_) (fun u => ?_) (fun u => ?_)
  · have hM : Continuous fun p : unitInterval × Ball3 => M p.1 p.2 := by
      have hz := continuous_axisTwist (continuous_const (y := (0 : ℝ))) continuous_planePart hq
      have hz' : Continuous fun u => ‖planePart u‖ • (direction (K u) : ℂ) := by
        have := Complex.equivRealProdCLM.symm.continuous.comp
          (((PiLp.continuous_apply 2 _ 1).comp hz).prodMk ((PiLp.continuous_apply 2 _ 2).comp hz))
        convert this using 1
        funext u
        exact Complex.ext (by simp [axisTwist]) (by simp [axisTwist])
      have ht : Continuous fun p : unitInterval × Ball3 => (p.1 : ℝ) := by fun_prop
      exact ((continuous_const.sub ht).smul (hK.comp continuous_snd)).add
        (ht.smul (hz'.comp continuous_snd))
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((continuous_const.sub (by fun_prop)).mul (hx.comp continuous_snd)).add
        ((show Continuous fun p : unitInterval × Ball3 => (p.1 : ℝ) by fun_prop).mul
          ((continuous_axisCoord a).comp continuous_snd))
    · exact Complex.continuous_re.comp hM
    · exact Complex.continuous_im.comp hM
  · have e0 : (1 - (t : ℝ)) * x u + t * ax u = 0 := by simpa using congrArg (· 0) e
    have eM : M t u = 0 := Complex.ext (by simpa using congrArg (· 1) e)
      (by simpa using congrArg (· 2) e)
    by_cases hw : planePart u = 0
    · have hs := hsign u hw
      have h1 : 0 < ax u ^ 2 := pow_two_pos_of_ne_zero (mul_ne_zero ha (axis_ne_zero hw))
      have e1 : (1 - (t : ℝ)) * (ax u * x u) + t * ax u ^ 2 = 0 := by
        linear_combination ax u * e0
      rcases t.2.1.lt_or_eq with ht | ht
      · nlinarith [mul_pos ht h1, mul_nonneg (sub_nonneg.2 t.2.2) hs.le]
      · rw [← ht] at e1
        linarith
    · have hne : K u ≠ 0 := fun h => hw ((hK0 u).1 h)
      have hpos : 0 < (1 - (t : ℝ)) * ‖K u‖ + t * ‖planePart u‖ := by
        rcases t.2.1.lt_or_eq with ht | ht
        · nlinarith [mul_pos ht (norm_pos_iff.2 hw),
            mul_nonneg (sub_nonneg.2 t.2.2) (norm_nonneg (K u))]
        · rw [← ht]; simpa using norm_pos_iff.2 hne
      have hKd : ‖K u‖ • (direction (K u) : ℂ) = K u := by
        rw [coe_direction hne, smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]
      have e2 : ((1 - (t : ℝ)) * ‖K u‖ + t * ‖planePart u‖) • (direction (K u) : ℂ) = 0 := by
        rw [← eM, add_smul, mul_smul, mul_smul, hKd]
      exact smul_ne_zero hpos.ne' (Circle.coe_ne_zero _) e2
  · rw [hF]
    ext i
    fin_cases i <;> simp [M]
  · ext i
    fin_cases i <;> simp [axisSphereMap, axisTwist, M, ax]

/-- The linear model preserves orientation only if the two degrees agree. -/
private theorem eq_of_axisSphereMap_homotopic {a d : ℤ} (ha : a = 1 ∨ a = -1)
    (hd : d = 1 ∨ d = -1) (ha0 : (a : ℝ) ≠ 0)
    (hq : ContinuousOn (fun u => direction (planePart u) ^ d) {u | planePart u ≠ 0})
    (h : (axisSphereMap ha0 _ hq).Homotopic (sphereToPunctured 3)) : a = d := by
  let s : Fin 3 → ℝˣ := ![if a = 1 then 1 else -1, 1, if d = 1 then 1 else -1]
  let S : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ _).trans ((ContinuousLinearEquiv.piCongrRight fun i =>
      ContinuousLinearEquiv.smulLeft (s i)).trans (PiLp.continuousLinearEquiv 2 ℝ _).symm)
  have hSu : ∀ (u : EuclideanSpace ℝ (Fin 3)) i, S u i = (s i : ℝ) * u i := fun u i => rfl
  have hlin : axisSphereMap ha0 _ hq = linearSphereClass S := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    have hq' : ‖planePart u‖ • ((direction (planePart u) ^ d : Circle) : ℂ) =
        ⟨(u : EuclideanSpace ℝ (Fin 3)) 1, (d : ℝ) * (u : EuclideanSpace ℝ (Fin 3)) 2⟩ := by
      by_cases hw : planePart u = 0
      · have h1 : (u : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrArg Complex.re hw
        have h2 : (u : EuclideanSpace ℝ (Fin 3)) 2 = 0 := congrArg Complex.im hw
        rw [hw, norm_zero, zero_smul, h1, h2, mul_zero]
        rfl
      · rcases hd with rfl | rfl
        · simp only [zpow_one, coe_direction hw]
          rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]
          exact Complex.ext (by simp [planePart, circlePlane]) (by simp [planePart, circlePlane])
        · simp only [zpow_neg_one, Circle.coe_inv_eq_conj, coe_direction hw]
          rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), Complex.ofReal_one,
            one_mul]
          exact Complex.ext (by simp [planePart, circlePlane]) (by simp [planePart, circlePlane])
    change axisTwist (fun u : Ball3 => (a : ℝ) * (u : EuclideanSpace ℝ (Fin 3)) 0) planePart
      (fun u => direction (planePart u) ^ d) u = S u
    ext i
    rw [hSu]
    fin_cases i
    · rcases ha with rfl | rfl <;> simp [axisTwist, s]
    · simpa [axisTwist, s] using congrArg Complex.re hq'
    · rcases hd with rfl | rfl <;> simpa [axisTwist, s] using congrArg Complex.im hq'
  have hdet := (linearSphereClass_homotopic_iff S).1 (hlin ▸ h)
  have hS : (S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det =
      ∏ i, (s i : ℝ) := by
    show LinearMap.det _ = _
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      ← Matrix.det_diagonal]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    change S (EuclideanSpace.single j (1 : ℝ)) i = _
    rw [hSu]
    by_cases h : i = j <;> simp [h]
  rw [hS, Fin.prod_univ_three] at hdet
  rcases ha with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first | rfl | norm_num [s, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] at hdet

/-- The direction of the transition on a small sphere turns as the character does. -/
private theorem homotopic_direction_transition {a : ℝ} (ha : a ≠ 0)
    {G : C(Circle × ℂ, Circle × ℂ)} {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R)
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) {c d : ℤ}
    (hΦ : (ContinuousMap.snd.comp (transitionTorusMap G hε.ne' hG)).Homotopic
      (torusCharacter c d)) (y : C(Ball3, ℝ))
    (h₁ : ContinuousOn (fun u => direction (G (Circle.exp (y u), R • planePart u)).2)
      {u | planePart u ≠ 0})
    (h₄ : ContinuousOn (fun u => direction (planePart u) ^ d) {u | planePart u ≠ 0}) :
    (axisSphereMap ha _ h₁).Homotopic (axisSphereMap ha _ h₄) := by
  obtain ⟨H⟩ := hΦ
  have hy := y.continuous
  have hv : Continuous fun u => R • planePart u := continuous_planePart.const_smul R
  have hdir : ContinuousOn direction {z : ℂ | z ≠ 0} := contMDiffOn_direction.continuousOn
  have hdv := continuousOn_direction_planePart
  have hpair : ContinuousOn (fun x : unitInterval × Ball3 =>
      ((Circle.exp (y x.2), direction (planePart x.2)) : Torus)) {x | planePart x.2 ≠ 0} :=
    (Circle.exp.continuous.comp (hy.comp continuous_snd)).continuousOn.prodMk
      (hdv.comp continuous_snd.continuousOn fun x hx => hx)
  let q₂ : Ball3 → Circle :=
    fun u => (transitionTorusMap G hε.ne' hG (Circle.exp (y u), direction (planePart u))).2
  have h₂ : ContinuousOn q₂ {u | planePart u ≠ 0} :=
    (transitionTorusMap G hε.ne' hG).continuous.snd.comp_continuousOn
      ((Circle.exp.continuous.comp hy).continuousOn.prodMk hdv)
  let q₃ : Ball3 → Circle :=
    fun u => torusCharacter c d (Circle.exp (y u), direction (planePart u))
  have h₃ : ContinuousOn q₃ {u | planePart u ≠ 0} :=
    (torusCharacter c d).continuous.comp_continuousOn
      ((Circle.exp.continuous.comp hy).continuousOn.prodMk hdv)
  refine ((axisSphereMap_homotopic ha h₁ h₂ (fun t u => direction (G (Circle.exp (y u),
    ((1 - t) * ‖R • planePart u‖ + t * ε) • (direction (planePart u) : ℂ))).2) ?_
    (fun u hu => ?_) (fun u hu => by simp [q₂, transitionTorusMap])).trans
    (axisSphereMap_homotopic ha h₂ h₃ (fun t u => H (Set.projIcc 0 1 zero_le_one t,
      (Circle.exp (y u), direction (planePart u)))) ?_ (fun u _ => by simp [q₂, Set.projIcc_left])
      (fun u _ => by simp [q₃, Set.projIcc_right]))).trans
    (axisSphereMap_homotopic ha h₃ h₄ (fun t u => torusCharacter c d
      (Circle.exp ((1 - t) * y u), direction (planePart u))) ?_ (fun u _ => by simp [q₃])
      (fun u _ => by simp [torusCharacter]))
  · refine hdir.comp (G.continuous.snd.comp_continuousOn
      ((Circle.exp.continuous.comp (hy.comp continuous_snd)).continuousOn.prodMk
        (ContinuousOn.smul (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (hv.comp continuous_snd).norm).add ((continuous_subtype_val.comp continuous_fst).mul
            continuous_const)).continuousOn (continuous_subtype_val.comp_continuousOn
              (hdv.comp continuous_snd.continuousOn fun x hx => hx))))) fun x hx => ?_
    have h1 : 0 < ‖R • planePart x.2‖ := norm_pos_iff.2 (smul_ne_zero hR.ne' hx)
    have h2 : 0 < (1 - (x.1 : ℝ)) * ‖R • planePart x.2‖ + x.1 * ε := by
      rcases x.1.2.1.lt_or_eq with ht | ht
      · nlinarith [mul_pos ht hε, mul_nonneg (sub_nonneg.2 x.1.2.2) h1.le]
      · rw [← ht]; linarith
    exact fun h => smul_ne_zero h2.ne' (Circle.coe_ne_zero _) ((hG _ _).1 h)
  · congr 3
    rw [coe_direction hu]
    simp [abs_of_pos hR, hu, mul_assoc]
  · exact H.continuous.comp_continuousOn ((by fun_prop : Continuous fun x : unitInterval × Ball3 =>
      Set.projIcc (0 : ℝ) 1 zero_le_one x.1).continuousOn.prodMk hpair)
  · exact (torusCharacter c d).continuous.comp_continuousOn ((by fun_prop : Continuous
      fun x : unitInterval × Ball3 => Circle.exp ((1 - (x.1 : ℝ)) * y x.2)).continuousOn.prodMk
        (hdv.comp continuous_snd.continuousOn fun x hx => hx))

private theorem exists_exp_ne_northPole {f : Circle × ℂ → SphereThree}
    (hf : Function.Injective f) : ∃ x, f (Circle.exp x, 0) ≠ northPole := by
  by_contra! hcon
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (congrArg Prod.fst (hf ((hcon Real.pi).trans (hcon 0).symm)))
  have h2 : ((2 * m - 1 : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linarith
  rcases mul_eq_zero.1 h2 with h | h
  · have : 2 * m - 1 = 0 := by exact_mod_cast h
    omega
  · exact Real.pi_ne_zero h

/-- The transition between two orientation-preserving tubes has equal degrees along and about the
core. -/
theorem eq_of_orientation {f f' : Circle × ℂ → SphereThree} (hf : IsOpenEmbedding f)
    (hf' : IsOpenEmbedding f')
    (ho : ∀ v, f (circlePlane v) ≠ northPole →
      IsOrientationPreservingAt (fun u => ofSphereThree (f (circlePlane u))) v)
    (ho' : ∀ v, f' (circlePlane v) ≠ northPole →
      IsOrientationPreservingAt (fun u => ofSphereThree (f' (circlePlane u))) v)
    {G : C(Circle × ℂ, Circle × ℂ)} {ε : ℝ} (hε : 0 < ε)
    (hfG : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w))
    (hG : ∀ z w, (G (z, w)).2 = 0 ↔ w = 0) {θ : C(Circle, ℝ)} {a : ℤ}
    (hk : ∀ z, (G (z, 0)).1 = Circle.exp (θ z) * z ^ a) (ha : a = 1 ∨ a = -1) {c d : ℤ}
    (hd : d = 1 ∨ d = -1)
    (hΦ : (ContinuousMap.snd.comp (transitionTorusMap G hε.ne' hG)).Homotopic
      (torusCharacter c d)) : a = d := by
  obtain ⟨x₀, hx₀⟩ := exists_exp_ne_northPole hf'.injective
  have ha0 : (a : ℝ) ≠ 0 := by rcases ha with rfl | rfl <;> simp
  let p : EuclideanSpace ℝ (Fin 3) := !₂[x₀, 0, 0]
  have hcp : circlePlane p = (Circle.exp x₀, 0) := Prod.ext (by simp [circlePlane, p])
    (Complex.ext (by simp [circlePlane, p]) (by simp [circlePlane, p]))
  -- the lift of the transition along the core
  let L₀ : ℝ → ℝ := fun x => θ (Circle.exp x) + a * x
  have hL₀ : ∀ x, Circle.exp (L₀ x) = (G (Circle.exp x, 0)).1 := fun x => by
    rw [hk, Circle.exp_add, ← zsmul_eq_mul, Circle.exp_zsmul]
  obtain ⟨L, ⟨hLp, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun q : ℝ × ℂ => (G (Circle.exp q.1, q.2)).1, by fun_prop⟩ : C(ℝ × ℂ, Circle))
    (x₀, 0) (L₀ x₀) (hL₀ x₀)
  have hL' : ∀ q : ℝ × ℂ, Circle.exp (L q) = (G (Circle.exp q.1, q.2)).1 := congr_fun hL
  have hcore : ∀ x, L (x, 0) = L₀ x := congr_fun <|
    Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun x => L (x, 0)) (g₂ := L₀) (by fun_prop)
      (by fun_prop) (funext fun x => by simp [hL', hL₀]) x₀ hLp
  have hinj : Function.Injective L₀ := fun x y e => by
    have e' : (G (Circle.exp x, 0)) = G (Circle.exp y, 0) := Prod.ext
      (by rw [← hL₀, ← hL₀, e]) (by rw [(hG _ _).2 rfl, (hG _ _).2 rfl])
    have hexp : Circle.exp x = Circle.exp y := congrArg Prod.fst (hf'.injective
      ((hfG _ _ (by simp [hε.le])).symm.trans ((congrArg f e').trans
        (hfG _ _ (by simp [hε.le])))))
    simp only [L₀, hexp, add_right_inj] at e
    exact mul_left_cancel₀ ha0 e
  -- the transition in coordinates
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
    !₂[L (u 0, (circlePlane u).2), (G (circlePlane u)).2.re, (G (circlePlane u)).2.im]
  have hgc : Continuous g := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact L.continuous.comp ((PiLp.continuous_apply 2 _ 0).prodMk circlePlane.continuous.snd)
    · exact Complex.continuous_re.comp (by fun_prop)
    · exact Complex.continuous_im.comp (by fun_prop)
  have hplane : ∀ u, circlePlane (g u) = G (circlePlane u) := fun u =>
    Prod.ext (by simpa [circlePlane, g] using hL' (u 0, (circlePlane u).2))
      (Complex.ext (by simp [circlePlane, g]) (by simp [circlePlane, g]))
  set R := min ε 1
  have hRpos : 0 < R := lt_min hε one_pos
  have hsub : closedBall p R ⊆ ball p Real.pi :=
    closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]))
  have hfg : ∀ u ∈ closedBall p R, f (circlePlane (g u)) = f' (circlePlane u) := fun u hu => by
    rw [hplane]
    refine hfG _ _ (le_trans ?_ ((mem_closedBall_iff_norm.1 hu).trans (min_le_left _ _)))
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_three]
    simp [p]
    nlinarith [sq_nonneg (u 0 - x₀)]
  have hgi : InjOn g (closedBall p R) := fun u hu v hv e =>
    injOn_circlePlane p (hsub hu) (hsub hv) (hf'.injective ((hfg u hu).symm.trans
      ((congrArg (fun x => f (circlePlane x)) e).trans (hfg v hv))))
  obtain ⟨F, hF⟩ := exists_sphereMap hgc.continuousOn hgi ⟨hRpos, le_rfl⟩
  -- both charts preserve orientation, so the transition does
  have hp' : f' (circlePlane p) ≠ northPole := by rwa [hcp]
  have hpf : f (circlePlane (g p)) ≠ northPole := hfg p (mem_closedBall_self hRpos.le) ▸ hp'
  have hopen : IsOpen {y | f (circlePlane y) ≠ northPole} :=
    isOpen_compl_singleton.preimage (hf.continuous.comp circlePlane.continuous)
  have hFincl : F.Homotopic (sphereToPunctured 3) := by
    refine homotopic_sphereToPunctured_of_comp (ho _ hpf) (ho' p hp')
      (hasLocalClass_of_injOn hRpos hgc.continuousOn hgi hF) hgc.continuousAt ?_ ?_ ?_
    · filter_upwards [hopen.mem_nhds hpf] with y hy
      exact ContinuousAt.comp (g := ofSphereThree)
        (continuousOn_ofSphereThree.continuousAt (isOpen_compl_singleton.mem_nhds hy))
        (hf.continuous.comp circlePlane.continuous).continuousAt
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hpf),
        nhdsWithin_le_nhds (ball_mem_nhds (g p) Real.pi_pos), self_mem_nhdsWithin]
        with y hy hy' hne e
      exact hne (injOn_circlePlane _ hy' (mem_ball_self Real.pi_pos)
        (hf.injective ((toSphereThree_ofSphereThree hy).symm.trans
          ((congrArg toSphereThree e).trans (toSphereThree_ofSphereThree hpf)))))
    · filter_upwards [closedBall_mem_nhds p hRpos] with u hu
      simp only [Function.comp_apply, hfg u hu]
  -- the degrees on the small sphere
  let y : C(Ball3, ℝ) := ⟨fun u => x₀ + R * (u : EuclideanSpace ℝ (Fin 3)) 0,
    continuous_const.add (continuous_axisCoord R)⟩
  let K : Ball3 → ℂ := fun u => (G (Circle.exp (y u), R • planePart u)).2
  have hv : Continuous fun u => R • planePart u := continuous_planePart.const_smul R
  have hK : Continuous K := by fun_prop
  have hK0 : ∀ u, K u = 0 ↔ planePart u = 0 := fun u => by simp [K, hG, hRpos.ne']
  have hq : ContinuousOn (fun u => direction (K u)) {u | planePart u ≠ 0} :=
    contMDiffOn_direction.continuousOn.comp hK.continuousOn fun u hu h => hu ((hK0 u).1 h)
  have hq' : ContinuousOn (fun u => direction (planePart u) ^ d) {u | planePart u ≠ 0} :=
    (continuous_zpow d).comp_continuousOn continuousOn_direction_planePart
  have hA : F.Homotopic (axisSphereMap ha0 _ hq) := by
    refine homotopic_axisSphereMap ha0 (x := fun u => L (y u, R • planePart u) - L₀ x₀)
      (by fun_prop) hK hK0 (fun u hw => ?_) (fun u => ?_) hq
    · have hs := mul_sub_pos_of_injective (a := (a : ℝ)) (x := x₀) (show Continuous L₀ by fun_prop)
        hinj Real.two_pi_pos (by simp [L₀, Circle.exp_add]; ring)
        (mul_ne_zero hRpos.ne' (axis_ne_zero hw))
      rw [hw, smul_zero, hcore]
      refine pos_of_mul_pos_right (a := R) ?_ hRpos.le
      simp only [y, ContinuousMap.coe_mk]
      linarith
    · have hp : circlePlane (p + R • (u : EuclideanSpace ℝ (Fin 3))) =
          (Circle.exp (y u), R • planePart u) := by
        refine Prod.ext (by simp [circlePlane, p, y]) (Complex.ext ?_ ?_) <;>
          simp [circlePlane, p, planePart]
      have hp0 : (p + R • (u : EuclideanSpace ℝ (Fin 3))) 0 = y u := by simp [p, y]
      rw [hF]
      ext i
      fin_cases i <;> simp [g, hp, hcp, hp0, K, y, (hG _ _).2, hcore, p]
  exact eq_of_axisSphereMap_homotopic ha hd ha0 hq'
    (((hA.trans (homotopic_direction_transition ha0 hε hRpos hG hΦ y hq hq')).symm).trans hFincl)

end Canon
