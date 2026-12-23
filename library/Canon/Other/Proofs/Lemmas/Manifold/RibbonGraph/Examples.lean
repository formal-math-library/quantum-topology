import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Ribbon graphs in space: a circle and a bracket

The circle is the one drawn by a minimum followed by a maximum, framed parallel to the plane of
the drawing. The bracket is one coupon with two places on its top side, joined by an arc.
-/

noncomputable section

open Set Real Canon.SlicedTangle
open scoped Manifold ContDiff

namespace Canon.RibbonGraphExamples

lemma linearIndependent_planeFraming {v : EuclideanSpace ℝ (Fin 3)} (h1 : v 1 = 0) (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, planeFraming v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) hst
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hst
  simp [planeFraming] at e0 e2
  have hn : v 0 ^ 2 + v 2 ^ 2 ≠ 0 := fun h => hv (by
    ext i; fin_cases i <;> simp [h1] <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)])
  exact ⟨(mul_eq_zero.1 (show s * (v 0 ^ 2 + v 2 ^ 2) = 0 by
      linear_combination v 0 * e0 + v 2 * e2)).resolve_right hn,
    (mul_eq_zero.1 (show t * (v 0 ^ 2 + v 2 ^ 2) = 0 by
      linear_combination v 0 * e2 - v 2 * e0)).resolve_right hn⟩

lemma contMDiff_band {c v : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (hv : ContDiff ℝ ∞ v) :
    ContMDiff 𝓘(ℝ) (𝓡 3).tangent ∞
      fun t => (⟨c t, v t⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (n := ∞)).comp
    (contMDiff_iff_contDiff.2 (hc.prodMk hv) :
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ _)

lemma mfderivWithin_eq_deriv {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : Differentiable ℝ c)
    {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) :
    (mfderivWithin 𝓘(ℝ) (𝓡 3) c s t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = deriv c t := by
  rw [mfderivWithin_eq_fderivWithin, (hc t).fderivWithin hs, ← fderiv_apply_one_eq_deriv]
  rfl

lemma curveVelocity_eq_deriv (c : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (curveVelocity (𝓡 3) c t : EuclideanSpace ℝ (Fin 3)) = deriv c t := by
  rw [curveVelocity, mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := c) (x := t)

lemma differential_eq_fderiv {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (p : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) f p = fderiv ℝ f p := by
  rw [differential, mfderiv_eq_fderiv]

/-- A smooth curve with values in space, given by three smooth coordinates, is smooth. -/
lemma contDiff_vec {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3)) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simpa

lemma deriv_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    deriv (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) t = !₂[f', g', h'] := by
  refine HasDerivAt.deriv ?_
  have : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    this

/-! ### The circle -/

lemma contDiff_swell : ContDiff ℝ ∞ swell :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_const.mul contDiff_id).cos)).div_const _)

/-- The circle drawn by a minimum and a maximum. -/
def circleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + swell (2 * t), 0, 1 + sin (2 * π * t) / 4]

lemma contDiff_circleCurve : ContDiff ℝ ∞ circleCurve :=
  contDiff_vec (contDiff_const.add (contDiff_swell.comp (contDiff_const.mul contDiff_id)))
    contDiff_const (contDiff_const.add (((contDiff_const.mul contDiff_id).sin).div_const _))

lemma periodic_circleCurve : Function.Periodic circleCurve 1 := fun t => by
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  simp [circleCurve, swell, show π * (2 * (t + 1)) = π * (2 * t) + 2 * π by ring, h]

lemma circleCurve_injective {s t : ℝ} (h : circleCurve s = circleCurve t) :
    ∃ k : ℤ, t = s + k := by
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [circleCurve, swell] at e0 e2
  have hm : ∀ x : ℝ, (1 - cos x) / 2 ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨by linarith [cos_le_one x], by linarith [neg_one_le_cos x]⟩
  have hc := smoothTransition_strictMonoOn.injOn (hm _) (hm _) e0
  have hcos : cos (2 * π * s) = cos (2 * π * t) := by
    rw [show π * (2 * s) = 2 * π * s by ring, show π * (2 * t) = 2 * π * t by ring] at hc
    linarith
  have := Real.Angle.cos_sin_inj hcos e2
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
  obtain ⟨k, hk⟩ := this
  refine ⟨-k, ?_⟩
  push_cast
  nlinarith [Real.pi_pos]

lemma deriv_circleCurve_one (t : ℝ) : deriv circleCurve t 1 = 0 := by
  have hs : HasDerivAt (fun u => swell (2 * u)) _ t :=
    ((contDiff_swell.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul 2))
  rw [show circleCurve = fun t =>
      (!₂[1 + swell (2 * t), 0, 1 + sin (2 * π * t) / 4] : EuclideanSpace ℝ (Fin 3)) from rfl,
    deriv_vec (hs.const_add 1) (hasDerivAt_const t 0)
      (((((hasDerivAt_id' t).const_mul (2 * π)).sin).div_const 4).const_add 1)]
  simp

lemma deriv_circleCurve_ne_zero (t : ℝ) : deriv circleCurve t ≠ 0 := by
  have hs : HasDerivAt (fun u => swell (2 * u)) _ t :=
    ((contDiff_swell.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul 2))
  rw [show circleCurve = fun t =>
      (!₂[1 + swell (2 * t), 0, 1 + sin (2 * π * t) / 4] : EuclideanSpace ℝ (Fin 3)) from rfl,
    deriv_vec (hs.const_add 1) (hasDerivAt_const t 0)
      (((((hasDerivAt_id' t).const_mul (2 * π)).sin).div_const 4).const_add 1)]
  intro h
  have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simp [Real.pi_ne_zero] at e0 e2
  have hsin : sin (π * (2 * t)) ^ 2 = 1 := by
    rw [show π * (2 * t) = 2 * π * t by ring, sin_sq, e2]; simp
  have hin : HasDerivAt (fun u : ℝ => (1 - cos (π * u)) / 2) (sin (π * (2 * t)) * π / 2)
      (2 * t) := by
    simpa using ((((hasDerivAt_id (2 * t)).const_mul π).cos).const_sub 1).div_const 2
  have hout : HasDerivAt smoothTransition 2 ((1 - cos (π * (2 * t))) / 2) := by
    rw [show π * (2 * t) = 2 * π * t by ring, e2]
    simpa using smoothTransition_hasDerivAt_half
  have : HasDerivAt swell (2 * (sin (π * (2 * t)) * π / 2)) (2 * t) := hout.comp (2 * t) hin
  rw [this.deriv] at e0
  have : sin (π * (2 * t)) = 0 := by
    simpa [Real.pi_ne_zero] using e0
  rw [this] at hsin
  norm_num at hsin

/-- The framing of the circle parallel to the plane of the drawing. -/
def circleBand (t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨circleCurve t, planeFraming (deriv circleCurve t)⟩

lemma contDiff_circleFraming : ContDiff ℝ ∞ fun t => planeFraming (deriv circleCurve t) := by
  have hd : ContDiff ℝ ∞ (deriv circleCurve) := (contDiff_infty_iff_deriv.mp contDiff_circleCurve).2
  exact contDiff_vec (contDiff_euclidean.1 hd 2).neg contDiff_const (contDiff_euclidean.1 hd 0)

lemma isFramedLinkBand_circle : IsFramedLinkBand fun _ : Fin 1 => circleBand where
  smooth _ := contMDiff_band contDiff_circleCurve contDiff_circleFraming
  periodic _ t := by
    have : deriv circleCurve (t + 1) = deriv circleCurve t := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext periodic_circleCurve)
    simp only [circleBand, this]
    exact congrArg (fun a =>
        (⟨a, planeFraming (deriv circleCurve t)⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
      (periodic_circleCurve t)
  injective i j s t h := ⟨Subsingleton.elim i j, circleCurve_injective h⟩
  independent _ t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3)) ![curveVelocity (𝓡 3) circleCurve t, _]
    rw [curveVelocity_eq_deriv]
    exact linearIndependent_planeFraming (deriv_circleCurve_one t) (deriv_circleCurve_ne_zero t)

/-- No coupons. -/
abbrev NoBox : List (TangleEnd Unit) → List (TangleEnd Unit) → Type := fun _ _ => Empty

/-- The ribbon graph of one closed strand. -/
def oneLoop (b : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hb : IsFramedLinkBand fun _ : Fin 1 => b) :
    EmbeddedRibbonGraph Unit NoBox (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numLoops := 1
  numEdges := 0
  numCoupons := 0
  numEnds := 0
  loop _ := b
  edge i := i.elim0
  coupon c := c.elim0
  loopColour _ := ()
  edgeColour i := i.elim0
  label c := c.elim0
  endpoint :=
    { toFun := fun p => p.1.elim0
      invFun := Sum.elim (fun p => p.1.elim0) (fun e => e.elim0)
      left_inv := fun p => p.1.elim0
      right_inv := fun x => x.elim (fun p => p.1.elim0) (fun e => e.elim0) }
  isFramedLinkBand := hb
  smooth_edge i := i.elim0
  independent_edge i := i.elim0
  smooth_coupon c := c.elim0
  immersed_coupon c := c.elim0
  injOn_edge p := p.1.elim0
  injOn_coupon p := p.1.elim0
  loop_ne_edge _ j := j.elim0
  loop_notMem_coupon _ _ c := c.elim0
  edge_notMem_coupon i := i.elim0
  end_notMem_coupon i := i.elim0
  attached i := i.elim0

/-- The circle as a ribbon graph without coupons. -/
def circle : EmbeddedRibbonGraph Unit NoBox (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  oneLoop circleBand isFramedLinkBand_circle

/-- The framing of the circle with one full twist. -/
def twistedFraming (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  cos (2 * π * t) • planeFraming (deriv circleCurve t) + sin (2 * π * t) • !₂[0, 1, 0]

/-- The circle with its twisted framing. -/
def twistedBand (t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨circleCurve t, twistedFraming t⟩

lemma isFramedLinkBand_twisted : IsFramedLinkBand fun _ : Fin 1 => twistedBand where
  smooth _ := contMDiff_band contDiff_circleCurve
    (((contDiff_const.mul contDiff_id).cos.smul contDiff_circleFraming).add
      ((contDiff_const.mul contDiff_id).sin.smul contDiff_const))
  periodic _ t := by
    have hd : deriv circleCurve (t + 1) = deriv circleCurve t := by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f t) (funext periodic_circleCurve)
    have hf : twistedFraming (t + 1) = twistedFraming t := by
      simp [twistedFraming, hd, mul_add]
    simp only [twistedBand, hf]
    exact congrArg (fun a =>
        (⟨a, twistedFraming t⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
      (periodic_circleCurve t)
  injective i j s t h := ⟨Subsingleton.elim i j, circleCurve_injective h⟩
  independent _ t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) circleCurve t, twistedFraming t]
    rw [curveVelocity_eq_deriv, LinearIndependent.pair_iff]
    intro a b h
    have h1 := deriv_circleCurve_one t
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have e1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [twistedFraming, planeFraming, h1] at e0 e1 e2
    have hli := LinearIndependent.pair_iff.1 (linearIndependent_planeFraming h1
      (deriv_circleCurve_ne_zero t)) a (b * cos (2 * π * t)) (by
        ext i; fin_cases i <;> simp [planeFraming, h1] <;> linarith)
    refine ⟨hli.1, ?_⟩
    rcases e1 with hb | hs
    · exact hb
    · rcases mul_eq_zero.1 hli.2 with hb | hc
      · exact hb
      · have := sin_sq_add_cos_sq (2 * π * t)
        simp [hs, hc] at this

/-- The circle with one full twist in its framing. -/
def twistedCircle : EmbeddedRibbonGraph Unit NoBox (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  oneLoop twistedBand isFramedLinkBand_twisted

/-- The circle run backwards, framed parallel to the plane. -/
def reversedBand (t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨circleCurve (-t), planeFraming (-deriv circleCurve (-t))⟩

lemma isFramedLinkBand_reversed : IsFramedLinkBand fun _ : Fin 1 => reversedBand where
  smooth _ := by
    refine contMDiff_band (contDiff_circleCurve.comp contDiff_neg) ?_
    have hd : ContDiff ℝ ∞ fun t => -deriv circleCurve (-t) :=
      ((contDiff_infty_iff_deriv.mp contDiff_circleCurve).2.comp contDiff_neg).neg
    exact contDiff_vec (contDiff_euclidean.1 hd 2).neg contDiff_const (contDiff_euclidean.1 hd 0)
  periodic _ t := by
    have h : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3), Function.Periodic f 1 →
        f (-(t + 1)) = f (-t) := fun f hf => by
      rw [← hf (-(t + 1))]; ring_nf
    have hd : Function.Periodic (deriv circleCurve) 1 := fun u => by
      rw [← deriv_comp_add_const]
      exact congrArg (fun f => deriv f u) (funext periodic_circleCurve)
    simp only [reversedBand, h _ hd]
    exact congrArg (fun a => (⟨a, planeFraming (-deriv circleCurve (-t))⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (h _ periodic_circleCurve)
  injective i j s t h := by
    obtain ⟨k, hk⟩ := circleCurve_injective h
    exact ⟨Subsingleton.elim _ _, -k, by push_cast; linarith⟩
  independent _ t := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) (fun u => circleCurve (-u)) t, _]
    rw [curveVelocity_eq_deriv, deriv_comp_neg]
    exact linearIndependent_planeFraming (by simp [deriv_circleCurve_one])
      (neg_ne_zero.2 (deriv_circleCurve_ne_zero _))

/-- The circle run backwards. -/
def reversedCircle : EmbeddedRibbonGraph Unit NoBox (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  oneLoop reversedBand isFramedLinkBand_reversed

/-! ### The bracket -/

/-- The arc of the bracket, from the left place to the right one. -/
def bracketCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2 - cos (π * t) / 6, 0, 1 + sin (π * t)]

/-- The arc of the bracket framed parallel to the plane. -/
def bracketBand (t : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨bracketCurve t, planeFraming (deriv bracketCurve t)⟩

lemma deriv_bracketCurve (t : ℝ) :
    deriv bracketCurve t = !₂[π * sin (π * t) / 6, 0, π * cos (π * t)] := by
  rw [show bracketCurve = fun t =>
      (!₂[1 / 2 - cos (π * t) / 6, 0, 1 + sin (π * t)] : EuclideanSpace ℝ (Fin 3)) from rfl,
    deriv_vec ((((((hasDerivAt_id' t).const_mul π)).cos).div_const 6).const_sub (1 / 2))
      (hasDerivAt_const t 0) ((((hasDerivAt_id' t).const_mul π).sin).const_add 1)]
  simp only [mul_one]
  congr 1
  ext i
  fin_cases i <;> simp <;> ring

lemma contDiff_bracketCurve : ContDiff ℝ ∞ bracketCurve :=
  contDiff_vec (contDiff_const.sub (((contDiff_const.mul contDiff_id).cos).div_const _))
    contDiff_const (contDiff_const.add (contDiff_const.mul contDiff_id).sin)

/-- The square of the bracket, in the plane of the drawing. -/
def bracketBox (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1, 0, p.2]

lemma hasFDerivAt_bracketBox (p q : ℝ × ℝ) :
    fderiv ℝ bracketBox p q = !₂[q.1, 0, q.2] := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := bracketBox
      map_add' := fun a b => by ext i; fin_cases i <;> simp [bracketBox]
      map_smul' := fun a b => by ext i; fin_cases i <;> simp [bracketBox] }
  rw [show bracketBox = L from rfl, L.fderiv]
  rfl

/-- The coupon of the bracket: two ends on its top side, the left one upward. -/
def bracketLabel : CouponLabel Unit fun _ _ => Unit := ⟨[], [((), true), ((), false)], ()⟩

/-- The bracket: one coupon whose two upper places are joined by an arc. -/
def bracket : EmbeddedRibbonGraph Unit (fun _ _ => Unit) (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  numLoops := 0
  numEdges := 1
  numCoupons := 1
  numEnds := 0
  loop i := i.elim0
  edge _ := bracketBand
  coupon _ := bracketBox
  loopColour i := i.elim0
  edgeColour _ := ()
  label _ := bracketLabel
  endpoint :=
    { toFun := fun p => Sum.inl ⟨0, Sum.inr p.2⟩
      invFun := Sum.elim (fun p => (0, Sum.elim (fun j => j.elim0) id p.2)) (fun e => e.elim0)
      left_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := by
        rintro (⟨c, j | j⟩ | e)
        · exact j.elim0
        · obtain rfl : c = 0 := Subsingleton.elim _ _
          rfl
        · exact e.elim0 }
  isFramedLinkBand := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  smooth_edge _ := by
    have hd : ContDiff ℝ ∞ (deriv bracketCurve) :=
      (contDiff_infty_iff_deriv.mp contDiff_bracketCurve).2
    exact (contMDiff_band contDiff_bracketCurve
      (contDiff_vec (contDiff_euclidean.1 hd 2).neg contDiff_const
        (contDiff_euclidean.1 hd 0))).contMDiffOn
  independent_edge _ t ht := by
    show LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![mfderivWithin 𝓘(ℝ) (𝓡 3) bracketCurve (Icc 0 1) t (1 : ℝ), _]
    rw [mfderivWithin_eq_deriv (contDiff_bracketCurve.differentiable (by simp))
      (uniqueDiffOn_Icc one_pos t ht)]
    refine linearIndependent_planeFraming (by simp [deriv_bracketCurve]) fun h => ?_
    rw [deriv_bracketCurve] at h
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [Real.pi_ne_zero] at e0 e2
    have := sin_sq_add_cos_sq (π * t)
    simp [e0, e2] at this
  smooth_coupon _ := by
    refine contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun i => ?_)
    fin_cases i <;> simp [bracketBox] <;> fun_prop
  immersed_coupon _ p _ a b h := by
    change differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) bracketBox p a = _ at h
    rw [differential_eq_fderiv, hasFDerivAt_bracketBox, hasFDerivAt_bracketBox] at h
    exact Prod.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
        (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h)
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    simp [bracketBand, bracketCurve] at e0
    have : π * s = π * t := injOn_cos ⟨by nlinarith [hs.1, pi_pos], by nlinarith [hs.2, pi_pos]⟩
      ⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩ (by linarith)
    exact Prod.ext (Subsingleton.elim _ _) (mul_left_cancel₀ pi_ne_zero this)
  injOn_coupon := by
    rintro ⟨i, a⟩ _ ⟨j, b⟩ _ h
    exact Prod.ext (Subsingleton.elim _ _)
      (Prod.ext (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h)
        (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h))
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon _ t ht _ := by
    rintro ⟨p, hp, h⟩
    have e2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    simp [bracketBox, bracketBand, bracketCurve] at e2
    have := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
      (by nlinarith [ht.2, pi_pos])
    have h1 : p.2 ≤ (1 : ℝ) := hp.2.2
    linarith
  end_notMem_coupon _ _ e := e.elim0
  attached i b c p h := by
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ p = Sum.inr b := by
      simp only [Equiv.coe_fn_mk, Sum.inl.injEq, Sigma.mk.injEq] at h
      exact ⟨Subsingleton.elim _ _, by
        obtain rfl : c = 0 := Subsingleton.elim _ _
        exact (eq_of_heq h.2).symm⟩
    refine ⟨Subsingleton.elim _ _, ?_, ?_, ?_⟩
    · fin_cases b <;> rfl
    · show bracketCurve _ = bracketBox _
      ext i
      fin_cases b <;> fin_cases i <;>
        simp [bracketCurve, bracketBox, bracketLabel, CouponLabel.portPoint] <;> norm_num
    · refine ⟨![π, -π] b, ![-π, π] b, ?_, ?_, ?_, ?_⟩
      · fin_cases b <;> simp [bracketLabel, CouponLabel.portEnd, pi_pos]
      · fin_cases b <;> simp [pi_pos]
      · show @Eq (EuclideanSpace ℝ (Fin 3))
          (mfderivWithin 𝓘(ℝ) (𝓡 3) bracketCurve (Icc 0 1) ((b : ℕ) : ℝ) (1 : ℝ))
          (_ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) bracketBox _ (0, 1))
        rw [mfderivWithin_eq_deriv (contDiff_bracketCurve.differentiable (by simp))
          (uniqueDiffOn_Icc one_pos _ (by fin_cases b <;> simp)), differential_eq_fderiv,
          hasFDerivAt_bracketBox, deriv_bracketCurve]
        ext i
        fin_cases b <;> fin_cases i <;> simp
      · show @Eq (EuclideanSpace ℝ (Fin 3)) (planeFraming (deriv bracketCurve _))
          (_ • differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) bracketBox _ (1, 0))
        rw [differential_eq_fderiv, hasFDerivAt_bracketBox, deriv_bracketCurve]
        ext i
        fin_cases b <;> fin_cases i <;> simp [planeFraming]

end Canon.RibbonGraphExamples

end
