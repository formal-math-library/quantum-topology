import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Swing

/-!
# Bent swings of a far arc

The turn of a far arc is bent: the offset from the axis is scaled in the plane of projection by a
factor that may depend on the place on the axis. As long as the factor is the cosine of the angle
wherever the arc is near the plane of projection, this gives isotopies off the pole that are
isotopic to the swing. Negated angles give the same projections, so the swings over and under are
bent into moving links with equal projections.

## Main definitions

* `Link.FarArc.bentCurve`, `Link.FarArc.bentLink`;
* `Link.FarArc.IsBend`, `Link.FarArc.IsBend.isotopy`.

## Main results

* `Link.FarArc.IsBend.isIsotopicOff`;
* `Link.FarArc.IsBend.neg`, `Link.FarArc.bentCurve_neg_apply_zero`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (sin cos smoothTransition)

namespace Canon

open SphereTurn

namespace Link

/-- Scale the offset from the first axis of a point of the plane `z = 0`: by the factor `a` in the
plane and by `m` out of it. -/
def bendPoint (a : ℝ → ℝ) (m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, a (x 0) * x 1, m * x 1]

namespace FarArc

variable {L : Link} (F : L.FarArc)

/-- The bent turn may be used: where the factor is not the cosine of the angle, the top of the
turned arc is farther than the ball from the plane of projection. -/
def Fits (θ : ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ x, d x = 0 ∨ F.radius < F.height * |sin θ|

open Classical in
/-- The link with its far arc turned by `θ` and bent by `d`. -/
def bentCurve (θ : ℝ) (d : ℝ → ℝ) (i : Fin L.numComponents) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if F.OnArc i t then bendPoint (fun x => cos θ + d x) (sin θ) (L.curve i t) else L.curve i t

theorem apply_two_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) :
    L.curve i t 2 = 0 := by
  obtain ⟨rfl, k, hk⟩ := h
  simpa [L.curve_add_int] using F.apply_two _ hk

theorem periodic_bentCurve (θ : ℝ) (d : ℝ → ℝ) (i : Fin L.numComponents) :
    Periodic (F.bentCurve θ d i) 1 := fun t => by
  classical
  simp only [bentCurve, F.onArc_add_one, L.periodic i t]

/-- Without bending the arc is turned. -/
theorem bentCurve_zero (θ : ℝ) (i : Fin L.numComponents) :
    F.bentCurve θ 0 i = F.swungCurve i θ := by
  classical
  funext t
  unfold bentCurve swungCurve
  split_ifs with h
  · ext j
    fin_cases j <;> simp [bendPoint, roll, F.apply_two_of_onArc h]
  · rfl

/-- Bending keeps the places on the axis. -/
theorem bentCurve_apply_zero (θ : ℝ) (d : ℝ → ℝ) (i : Fin L.numComponents) (t : ℝ) :
    F.bentCurve θ d i t 0 = L.curve i t 0 := by
  classical
  unfold bentCurve
  split_ifs <;> simp [bendPoint]

/-- Opposite angles have the same projections. -/
theorem bentCurve_neg_apply_zero (θ : ℝ) (d : ℝ → ℝ) (i : Fin L.numComponents) (t : ℝ) :
    F.bentCurve (-θ) d i t 0 = F.bentCurve θ d i t 0 ∧
      F.bentCurve (-θ) d i t 1 = F.bentCurve θ d i t 1 := by
  classical
  unfold bentCurve
  split_ifs <;> simp [bendPoint]

/-- Near every parameter of a family the bent curve is the curve or the bent curve throughout. -/
theorem eventually_bentCurve_eq (i : Fin L.numComponents) (t : ℝ) :
    (∀ᶠ t' in 𝓝 t, ∀ θ d, F.bentCurve θ d i t' = L.curve i t') ∨ ∀ᶠ t' in 𝓝 t, F.OnArc i t' := by
  classical
  rcases F.eventually_ite_onArc (K := fun x (_ : ℝ × (ℝ → ℝ)) => x)
    (K' := fun x z => bendPoint (fun v => cos z.1 + z.2 v) (sin z.1) x) (i := i) t
    (fun x h₁ h₂ _ => funext fun z => by ext j; fin_cases j <;> simp [bendPoint, h₁, h₂]) with h | h
  · refine .inl (h.mono fun t' ht' θ d => ?_)
    rw [bentCurve]
    exact (ite_apply _ _ _ (θ, d)).symm.trans (congrFun ht' (θ, d))
  · exact .inr h

theorem contDiff_bentCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : E → ℝ}
    {d : E → ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hd : ContDiff ℝ ∞ (uncurry d))
    (i : Fin L.numComponents) :
    ContDiff ℝ ∞ fun z : E × ℝ => F.bentCurve (θ z.1) (d z.1) i z.2 := by
  classical
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases F.eventually_bentCurve_eq i z.2 with h | h
  · refine ((L.smooth i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with w hw
    exact hw _ _
  · have hx : ∀ j, ContDiff ℝ ∞ fun z : E × ℝ => L.curve i z.2 j := fun j =>
      (contDiff_euclidean.1 (L.smooth i) j).comp contDiff_snd
    have hK : ContDiff ℝ ∞ fun z : E × ℝ =>
        bendPoint (fun x => cos (θ z.1) + d z.1 x) (sin (θ z.1)) (L.curve i z.2) := by
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j
      · simpa [bendPoint] using hx 0
      · simpa [bendPoint] using (((Real.contDiff_cos.comp (hθ.comp contDiff_fst)).add
          (hd.comp (contDiff_fst.prodMk (hx 0)))).mul (hx 1))
      · simpa [bendPoint] using (Real.contDiff_sin.comp (hθ.comp contDiff_fst)).mul (hx 1)
    refine hK.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually h] with w hw
    exact if_pos hw

variable {θ : ℝ} {d : ℝ → ℝ}

variable {F} in
/-- The factors do not both vanish where the arc can be. -/
theorem Fits.ne_zero (hf : F.Fits θ d) (x : ℝ) : cos θ + d x ≠ 0 ∨ sin θ ≠ 0 := by
  refine or_iff_not_imp_right.2 fun hs => ?_
  have hs0 : sin θ = 0 := not_not.1 hs
  rcases hf x with h | h
  · rw [h, add_zero]
    intro hc
    simpa [hs0, hc] using Real.sin_sq_add_cos_sq θ
  · exact absurd (F.radius_pos.trans h) (by simp [hs0])

theorem deriv_bentCurve_ne_zero (hd : Differentiable ℝ d) (hf : F.Fits θ d)
    (i : Fin L.numComponents) (t : ℝ) : deriv (F.bentCurve θ d i) t ≠ 0 := by
  classical
  rcases F.eventually_bentCurve_eq i t with h | h
  · rw [EventuallyEq.deriv_eq (show F.bentCurve θ d i =ᶠ[𝓝 t] L.curve i from
      h.mono fun t' ht' => ht' θ d)]
    exact L.deriv_ne_zero i t
  rw [EventuallyEq.deriv_eq (show F.bentCurve θ d i =ᶠ[𝓝 t] fun t' =>
    bendPoint (fun x => cos θ + d x) (sin θ) (L.curve i t') from h.mono fun t' ht' => if_pos ht')]
  intro h0
  have hc : ∀ j, HasDerivAt (fun t' => L.curve i t' j) (deriv (L.curve i) t j) t := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
      ((L.smooth i).differentiable (by simp) t).hasDerivAt
  have hK : DifferentiableAt ℝ
      (fun t' => bendPoint (fun x => cos θ + d x) (sin θ) (L.curve i t')) t := by
    refine differentiableAt_euclidean.2 fun j => ?_
    fin_cases j
    · simpa [bendPoint] using (hc 0).differentiableAt
    · simpa [bendPoint, Pi.mul_def, Pi.add_def] using (((differentiableAt_const _).add
        ((hd _).comp t (hc 0).differentiableAt)).mul (hc 1).differentiableAt)
    · simpa [bendPoint, Pi.mul_def] using
        (differentiableAt_const _).mul (hc 1).differentiableAt
  have hd0 : ∀ j, deriv (fun t' => bendPoint (fun x => cos θ + d x) (sin θ) (L.curve i t') j) t =
      0 := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hK.hasDerivAt).deriv.trans
      (by rw [h0, map_zero])
  have e0 : deriv (L.curve i) t 0 = 0 := by
    simpa [bendPoint, (hc 0).deriv] using hd0 0
  have e2 : deriv (L.curve i) t 2 = 0 :=
    (hc 2).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (h.mono fun t' ht' => F.apply_two_of_onArc ht'))
  have e1 : deriv (L.curve i) t 1 = 0 := by
    have hm : sin θ * deriv (L.curve i) t 1 = 0 := by
      simpa [bendPoint, (hc 1).deriv] using hd0 2
    have ha : (cos θ + d (L.curve i t 0)) * deriv (L.curve i) t 1 = 0 := by
      have hg : HasDerivAt (fun t' => cos θ + d (L.curve i t' 0))
          (deriv d (L.curve i t 0) * deriv (L.curve i) t 0) t :=
        ((hd _).hasDerivAt.comp t (hc 0)).const_add _
      have := hd0 1
      simp only [bendPoint, Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rw [((hg.mul (hc 1)).deriv : deriv (fun t' => _ * _) t = _)] at this
      simpa [e0] using this
    rcases hf.ne_zero (L.curve i t 0) with hne | hne
    exacts [(mul_eq_zero.1 ha).resolve_left hne, (mul_eq_zero.1 hm).resolve_left hne]
  exact L.deriv_ne_zero i t (by ext j; fin_cases j <;> assumption)

theorem norm_lt_norm_bentCurve (hf : F.Fits θ d) {i : Fin L.numComponents} {t : ℝ}
    (h : F.OnArc i t) : F.radius < ‖F.bentCurve θ d i t‖ := by
  classical
  obtain ⟨rfl, k, hk⟩ := id h
  have hL : L.curve F.component t = L.curve F.component (t + k) := (L.curve_add_int _ _ _).symm
  rw [bentCurve, if_pos h]
  set x := L.curve F.component t with hx
  rcases hf (x 0) with h0 | h0
  · have : bendPoint (fun v => cos θ + d v) (sin θ) x = roll θ x := by
      ext j
      fin_cases j <;> simp [bendPoint, roll, hx ▸ h0, hx, F.apply_two_of_onArc h]
    rw [this, norm_roll]
    exact F.lt_norm_of_onArc h
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [bendPoint, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  by_cases hr : |x 0| ≤ F.radius
  · have hy := (F.straight _ hk (hL ▸ hr)).1
    rw [← hL] at hy
    have hsq : F.radius ^ 2 < (sin θ * x 1) ^ 2 := by
      rw [hy, ← sq_abs (sin θ * _), abs_mul,
        abs_of_pos (F.radius_pos.trans F.radius_lt_height), mul_comm]
      exact pow_lt_pow_left₀ h0 F.radius_pos.le two_ne_zero
    nlinarith [sq_nonneg (x 0), sq_nonneg ((cos θ + d (x 0)) * x 1)]
  · have hsq : F.radius ^ 2 < x 0 ^ 2 := by
      rw [← sq_abs (x 0)]
      exact pow_lt_pow_left₀ (not_le.1 hr) F.radius_pos.le two_ne_zero
    nlinarith [sq_nonneg (sin θ * x 1), sq_nonneg ((cos θ + d (x 0)) * x 1)]

theorem bentCurve_eq_imp (hf : F.Fits θ d) (i j : Fin L.numComponents) (s t : ℝ)
    (h : F.bentCurve θ d i s = F.bentCurve θ d j t) : i = j ∧ ∃ k : ℤ, t = s + k := by
  classical
  refine L.eq_imp i j s t ?_
  have hn := congrArg norm h
  by_cases h₁ : F.OnArc i s <;> by_cases h₂ : F.OnArc j t
  · rw [bentCurve, bentCurve, if_pos h₁, if_pos h₂] at h
    have e0 : L.curve i s 0 = L.curve j t 0 := by simpa [bendPoint] using congrArg (· 0) h
    have e1 : (cos θ + d (L.curve i s 0)) * L.curve i s 1 =
        (cos θ + d (L.curve i s 0)) * L.curve j t 1 := by
      simpa [bendPoint, ← e0] using congrArg (· 1) h
    have e2 : sin θ * L.curve i s 1 = sin θ * L.curve j t 1 := by
      simpa [bendPoint] using congrArg (· 2) h
    have e : L.curve i s 1 = L.curve j t 1 := by
      rcases hf.ne_zero (L.curve i s 0) with hne | hne
      exacts [mul_left_cancel₀ hne e1, mul_left_cancel₀ hne e2]
    ext l
    fin_cases l
    exacts [e0, e, (F.apply_two_of_onArc h₁).trans (F.apply_two_of_onArc h₂).symm]
  · have := F.norm_lt_norm_bentCurve hf h₁
    rw [hn, bentCurve, if_neg h₂] at this
    linarith [F.norm_le_of_not_onArc h₂]
  · have := F.norm_lt_norm_bentCurve hf h₂
    rw [← hn, bentCurve, if_neg h₁] at this
    linarith [F.norm_le_of_not_onArc h₁]
  · rwa [bentCurve, bentCurve, if_neg h₁, if_neg h₂] at h

/-- The link with the far arc turned and bent. -/
def bentLink (θ : ℝ) (d : ℝ → ℝ) (hd : ContDiff ℝ ∞ d) (hf : F.Fits θ d) : Link where
  numComponents := L.numComponents
  curve := F.bentCurve θ d
  smooth i := (F.contDiff_bentCurve (E := ℝ) (θ := fun _ => θ) (d := fun _ => d) contDiff_const
    (hd.comp contDiff_snd) i).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  periodic := F.periodic_bentCurve θ d
  deriv_ne_zero := F.deriv_bentCurve_ne_zero (hd.differentiable (by simp)) hf
  eq_imp := F.bentCurve_eq_imp hf

/-- A moving angle and bend that go from rest to the turn by `β`. -/
structure IsBend (β : ℝ) (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) : Prop where
  contDiff_angle : ContDiff ℝ ∞ θ
  contDiff_bend : ContDiff ℝ ∞ (uncurry d)
  fits : ∀ s, F.Fits (θ s) (d s)
  angle_of_nonpos : ∀ s, s ≤ 0 → θ s = 0
  bend_of_nonpos : ∀ s, s ≤ 0 → d s = 0
  angle_of_one_le : ∀ s, 1 ≤ s → θ s = β
  bend_of_one_le : ∀ s, 1 ≤ s → d s = 0

namespace IsBend

variable {F} {β α : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} (h : F.IsBend β θ d)

include h

theorem contDiff_apply (s : ℝ) : ContDiff ℝ ∞ (d s) :=
  h.contDiff_bend.comp (contDiff_const.prodMk contDiff_id)

/-- The negated angle with the same bend. -/
theorem neg : F.IsBend (-β) (-θ) d where
  contDiff_angle := h.contDiff_angle.neg
  contDiff_bend := h.contDiff_bend
  fits s x := (h.fits s x).imp_right fun h' => by simpa using h'
  angle_of_nonpos s hs := by simp [h.angle_of_nonpos s hs]
  bend_of_nonpos := h.bend_of_nonpos
  angle_of_one_le s hs := by simp [h.angle_of_one_le s hs]
  bend_of_one_le := h.bend_of_one_le

/-- The bend scaled. -/
theorem smul (u : ℝ) : F.IsBend β θ (u • d) where
  contDiff_angle := h.contDiff_angle
  contDiff_bend := (contDiff_const (c := u)).mul h.contDiff_bend
  fits s x := (h.fits s x).imp_left fun h' => by simp [h']
  angle_of_nonpos := h.angle_of_nonpos
  bend_of_nonpos s hs := by simp [h.bend_of_nonpos s hs]
  angle_of_one_le := h.angle_of_one_le
  bend_of_one_le s hs := by simp [h.bend_of_one_le s hs]

/-- The isotopy of a bent turn to the place at the angle `α`. -/
def isotopy (hc : cos β = cos α) (hs : sin β = sin α) :
    SphereIsotopy L.toSphereLink (F.swung α).toSphereLink where
  curve i s t := (toSphereThree (F.bentCurve (θ s) (d s) i t)).1
  norm_curve i s t := mem_sphere_zero_iff_norm.1 (toSphereThree _).2
  smooth i := contDiff_coe_toSphereThree.comp
    (F.contDiff_bentCurve h.contDiff_angle h.contDiff_bend i)
  periodic i s t := congrArg (fun x => (toSphereThree x).1) (F.periodic_bentCurve _ _ i t)
  deriv_ne_zero i s t := deriv_coe_toSphereThree_comp_ne_zero
    (((F.bentLink (θ s) (d s) (h.contDiff_apply s) (h.fits s)).smooth i).differentiable (by simp) t)
    (F.deriv_bentCurve_ne_zero ((h.contDiff_apply s).differentiable (by simp)) (h.fits s) i t)
  eq_imp i j s t t' he :=
    F.bentCurve_eq_imp (h.fits s) i j t t' (toSphereThree_injective (Subtype.ext he))
  start_eq i s hs' := by
    funext t
    show _ = (toSphereThree (L.curve i t)).1
    rw [h.angle_of_nonpos s hs', h.bend_of_nonpos s hs']
    exact congrArg (fun x => (toSphereThree x).1)
      (congrFun ((F.bentCurve_zero 0 i).trans (F.swungCurve_zero i)) t)
  component := Equiv.refl _
  reparam _ := .id
  final_eq i s t hs' := by
    rw [h.angle_of_one_le s hs', h.bend_of_one_le s hs']
    exact congrArg (fun x => (toSphereThree x).1)
      (congrFun ((F.bentCurve_zero β i).trans (F.swungCurve_congr hc hs i)) t)

variable (hc : cos β = cos α) (hs : sin β = sin α)

theorem isotopy_component : (h.isotopy hc hs).component = Equiv.refl _ :=
  rfl

omit h in
/-- A smooth family of bent turns gives isotopies that are isotopic off the pole. -/
theorem isIsotopicOff_family {Θ : ℝ → ℝ → ℝ} {D : ℝ → ℝ → ℝ → ℝ}
    (hb : ∀ u, F.IsBend β (Θ u) (D u)) (hΘ : ContDiff ℝ ∞ (uncurry Θ))
    (hD : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => D z.1.1 z.1.2 z.2) :
    ((hb 0).isotopy hc hs).IsIsotopicOff ((hb 1).isotopy hc hs) := by
  refine ⟨fun u => (hb u).isotopy hc hs, rfl, rfl,
    fun u => ((hb u).isotopy_component hc hs).trans ((hb 0).isotopy_component hc hs).symm,
    fun i => ?_,
    fun u _ _ _ => toSphereThree_ne_pole _⟩
  have hB := F.contDiff_bentCurve (E := ℝ × ℝ) (θ := fun p => Θ p.1 p.2) (d := fun p => D p.1 p.2)
    hΘ hD i
  have hC : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
      F.bentCurve (Θ z.1 z.2.1) (D z.1 z.2.1) i z.2.2 :=
    hB.comp (f := fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1), z.2.2))
      ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))
  exact contDiff_coe_toSphereThree.comp hC

theorem avoidsPole : (h.isotopy hc hs).AvoidsPole :=
  fun _ _ _ => toSphereThree_ne_pole _

/-- A bent turn is isotopic off the pole to the swing. -/
theorem isIsotopicOff : (h.isotopy hc hs).IsIsotopicOff (F.swing β α hc hs) := by
  -- first the bend is let go, then the time is changed
  let θ' : ℝ → ℝ → ℝ := fun u s => (1 - u) * θ s + u * (β * smoothTransition s)
  have hb : ∀ u, F.IsBend β (θ' u) 0 := fun u =>
    { contDiff_angle := (contDiff_const.mul h.contDiff_angle).add
        (contDiff_const.mul (contDiff_const.mul smoothTransition.contDiff))
      contDiff_bend := contDiff_const
      fits := fun _ _ => .inl rfl
      angle_of_nonpos := fun s hs' => by
        simp [θ', h.angle_of_nonpos s hs', smoothTransition.zero_of_nonpos hs']
      bend_of_nonpos := fun _ _ => rfl
      angle_of_one_le := fun s hs' => by
        simp [θ', h.angle_of_one_le s hs', smoothTransition.one_of_one_le hs']
        ring
      bend_of_one_le := fun _ _ => rfl }
  have hθ' : ContDiff ℝ ∞ (uncurry θ') :=
    ((contDiff_const.sub contDiff_fst).mul (h.contDiff_angle.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.mul (smoothTransition.contDiff.comp contDiff_snd)))
  have hd : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => ((1 - z.1.1) • d) z.1.2 z.2 :=
    (contDiff_const.sub (contDiff_fst.comp contDiff_fst)).mul
      (h.contDiff_bend.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have h₁ := isIsotopicOff_family (Θ := fun _ => θ) (D := fun u => (1 - u) • d) hc hs
    (fun u => h.smul (1 - u)) (h.contDiff_angle.comp contDiff_snd) hd
  have h₂ := isIsotopicOff_family (Θ := θ') (D := fun _ => 0) hc hs hb hθ' contDiff_const
  have e₀ : h.isotopy hc hs = (h.smul (1 - 0)).isotopy hc hs := by simp [isotopy]
  have e₁ : (hb 0).isotopy hc hs = (h.smul (1 - 1)).isotopy hc hs := by simp [isotopy, θ']
  have e₂ : ((hb 1).isotopy hc hs).IsIsotopicOff (F.swing β α hc hs) :=
    SphereIsotopy.IsIsotopicOff.of_curve_eq (funext fun i => funext fun s => funext fun t => by
      show (toSphereThree (F.bentCurve (θ' 1 s) 0 i t)).1 =
        (toSphereThree (F.swungCurve i (β * smoothTransition s) t)).1
      rw [show θ' 1 s = β * smoothTransition s by simp [θ']]
      exact congrArg (fun x => (toSphereThree x).1) (congrFun (F.bentCurve_zero _ i) t))
      fun _ _ _ => toSphereThree_ne_pole _
  rw [e₀]
  exact SphereIsotopy.IsIsotopicIn.trans (e₁ ▸ h₁) (SphereIsotopy.IsIsotopicIn.trans h₂ e₂)

end IsBend

end FarArc

end Link

end Canon

end
