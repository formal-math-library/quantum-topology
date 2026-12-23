import Canon.Other.Proofs.Knot.Sphere.Cable
import Canon.Other.Proofs.Lemmas.Knot.Tube.Radial
import Canon.Other.Proofs.Lemmas.Knot.Seifert.Twist

/-!
# Every knot has cables

A knot has a smooth Seifert-framed orientation-preserving tube with a lift to space, and such a
tube carries the `(p, q)` curve, for coprime `p` and `q`, onto a knot.

## Main results

* `Canon.Knot.exists_seifertTubeLift`
* `Canon.IsTubeLift.exists_knot_cablePattern`
-/

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Every knot has a tube with a lift to space. -/
theorem Knot.exists_tubeLift (K : Knot) :
    ∃ ψ : E → E, IsTubeLift ψ ∧
      tubeCore (fun p : SolidTorus => tubeMap ψ (p.1, p.2)) = K.1.sphereImage := by
  obtain ⟨f, g, hf, hg, hfg, hbij, hK, ho⟩ := K.exists_orientedTubeMap
  let ψ : E → E := fun u => f (circlePlane u)
  let a : E → ℝ × ℂ := fun u => (u 0 / (2 * π), ((u 1 : ℝ) : ℂ) + ((u 2 : ℝ) : ℂ) * Complex.I)
  have e : ψ = g ∘ a := funext fun u => by
    show f (circlePlane u) = g (a u)
    rw [← hfg (a u)]
    refine congrArg f (Prod.ext ?_ ?_)
    · simp [a, circlePlane_apply, mul_div_cancel₀ _ two_pi_pos.ne']
    · exact Complex.ext (by simp [a, circlePlane_apply]) (by simp [a, circlePlane_apply])
  have hs : ContDiff ℝ ∞ ψ := by
    rw [e]
    refine hg.comp (((contDiff_piLp_apply (p := 2)).div_const _).prodMk ?_)
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_piLp_apply (p := 2))).mul contDiff_const)
  have hinj : ∀ u, Function.Injective (fderiv ℝ ψ u) := fun u => by
    have ha : DifferentiableAt ℝ a u := by
      show DifferentiableAt ℝ (fun u : E => (u 0 / (2 * π), _)) u
      fun_prop
    rw [e, fderiv_comp u (hg.differentiable (by simp) _) ha]
    refine (hbij (a u)).1.comp ?_
    let b : E →L[ℝ] ℝ × ℂ := ((2 * π)⁻¹ • (EuclideanSpace.proj 0 : E →L[ℝ] ℝ)).prod
      (Complex.ofRealCLM.comp (EuclideanSpace.proj 1 : E →L[ℝ] ℝ) +
        Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 2 : E →L[ℝ] ℝ))
    have hab : a = b := funext fun v => by
      refine Prod.ext (by simp [a, b, div_eq_inv_mul]) ?_
      simp [a, b, mul_comm]
    rw [hab, b.fderiv]
    refine (injective_iff_map_eq_zero b).2 fun v hv => ?_
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hv
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp [b] at h0 hre him
    ext i
    fin_cases i <;> simp [hre, him]
    simpa [pi_ne_zero] using h0
  have hdet : ∀ u, 0 < (fderiv ℝ ψ u).det := fun u => by
    have h := ho u
    have hne : (fderiv ℝ ψ u).det ≠ 0 := fun h0 => by
      obtain ⟨v, hv0, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
      exact hv (hinj u ((LinearMap.mem_ker.1 hv0).trans (map_zero _).symm))
    have hd : HasFDerivAt ψ
        (((fderiv ℝ ψ u).toContinuousLinearEquivOfDetNeZero hne : E →L[ℝ] E)) u :=
      ((hs.differentiable (by simp)) u).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    exact (isOrientationPreservingAt_iff_det_pos hd
      (Eventually.of_forall fun _ => hs.continuous.continuousAt)).1 h
  have hψ : IsTubeLift ψ := ⟨hs, fun u u' => ⟨fun h => hf.injective h, congrArg f⟩, hdet⟩
  refine ⟨ψ, hψ, ?_⟩
  rw [hψ.tubeCore_eq, ← hK, ← range_comp]
  ext q
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp t, congrArg (fun x => toSphereThree (f x))
      (Prod.ext (by simp [circlePlane_apply]) (by simp [circlePlane_apply]; rfl))⟩
  · rintro ⟨z, rfl⟩
    refine ⟨Complex.arg (z : ℂ), congrArg (fun x => toSphereThree (f x)) ?_⟩
    exact Prod.ext (by simp [circlePlane_apply]) (by simp [circlePlane_apply]; rfl)

/-- Every knot has a Seifert-framed tube with a lift to space. -/
theorem Knot.exists_seifertTubeLift (K : Knot) :
    ∃ ψ : E → E, IsTubeLift ψ ∧
      IsSeifertFramed (fun p : SolidTorus => tubeMap ψ (p.1, p.2)) ∧
      tubeCore (fun p : SolidTorus => tubeMap ψ (p.1, p.2)) = K.1.sphereImage := by
  obtain ⟨ψ, hψ, hK⟩ := K.exists_tubeLift
  obtain ⟨k, h', hS⟩ := hψ.exists_seifertTwist
  refine ⟨_, h', hS, ?_⟩
  rw [h'.tubeCore_eq, ← hK, hψ.tubeCore_eq]
  simp only [Function.comp_apply, axisTurn_axis]

/-- A tube with a lift carries the `(p, q)` curve, for coprime `p` and `q`, onto a knot. -/
theorem IsTubeLift.exists_knot_cablePattern {ψ : E → E} (h : IsTubeLift ψ) {p q : ℤ}
    (hpq : IsCoprime p q) :
    ∃ L : Knot, L.1.sphereImage =
      (fun x : SolidTorus => tubeMap ψ (x.1, x.2)) '' cablePattern p q := by
  let c : ℝ → E := fun t =>
    !₂[2 * π * q * t, cos (2 * π * p * t) / 2, sin (2 * π * p * t) / 2]
  have hpl : ∀ t, circlePlane (c t) = (Circle.exp (2 * π * t) ^ q,
      (((1 / 2 : ℝ) : ℂ) * ↑(Circle.exp (2 * π * t) ^ p))) := fun t => by
    simp only [← Circle.exp_intCast_mul, circlePlane_apply]
    refine Prod.ext (congrArg Circle.exp (by simp [c]; ring)) (Complex.ext ?_ ?_) <;>
      simp [c, -Circle.exp_intCast_mul, Circle.coe_exp, Complex.exp_re, Complex.exp_im] <;> ring_nf
  have hc : ContDiff ℝ ∞ c := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [c] <;> fun_prop
  have hd : ∀ t, HasDerivAt c
      (!₂[2 * π * q, -sin (2 * π * p * t) * (π * p), cos (2 * π * p * t) * (π * p)]) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => 2 * π * p * t) (2 * π * p) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π * p)
    refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.2 fun i => ?_) (f := fun t i => c t i)
    fin_cases i <;> simp [c]
    · simpa using (hasDerivAt_id t).const_mul (2 * π * q)
    · exact (((hasDerivAt_cos _).comp t hl).div_const 2).congr_deriv (by ring)
    · exact (((hasDerivAt_sin _).comp t hl).div_const 2).congr_deriv (by ring)
  refine ⟨⟨{
    numComponents := 1
    curve := fun _ t => ψ (c t)
    smooth := fun _ => h.contDiff.comp hc
    periodic := fun _ t => (h.eq_iff _ _).2 (by
      rw [hpl, hpl, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one])
    deriv_ne_zero := fun _ t e => by
      obtain ⟨L, hL⟩ := h.exists_hasFDerivAt (c t)
      have hv : L !₂[2 * π * q, -sin (2 * π * p * t) * (π * p), cos (2 * π * p * t) * (π * p)]
          = 0 := (hL.hasFDerivAt.comp_hasDerivAt t (hd t)).deriv.symm.trans e
      have hz := L.map_eq_zero_iff.1 hv
      have h0 := congrArg (· 0) hz
      have h1 := congrArg (· 1) hz
      have h2 := congrArg (· 2) hz
      simp [pi_ne_zero] at h0 h1 h2
      subst h0
      have hp0 : p ≠ 0 := fun hp => by simp [hp, isCoprime_zero_left] at hpq
      simp [hp0] at h1 h2
      have := sin_sq_add_cos_sq (2 * π * p * t)
      simp [h1, h2] at this
    eq_imp := fun i j s t e => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have e' := (h.eq_iff _ _).1 e
      rw [hpl, hpl] at e'
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
      have e3 : torusCurve p q (Circle.exp (2 * π * s)) =
          torusCurve p q (Circle.exp (2 * π * t)) :=
        Prod.ext e1 (Circle.coe_injective (mul_left_cancel₀ (by norm_num) e2))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (torusCurve_injective hpq e3)
      exact ⟨-m, mul_left_cancel₀ two_pi_pos.ne' (by push_cast; linarith)⟩ }, rfl⟩, ?_⟩
  have key : ∀ t, toSphereThree (ψ (c t)) = tubeMap ψ
      ((halfwayMap (torusCurve p q (Circle.exp (2 * π * t)))).1,
        ((halfwayMap (torusCurve p q (Circle.exp (2 * π * t)))).2 : ℂ)) := fun t => by
    rw [← h.tubeMap_circlePlane, hpl]
    simp [halfwayMap, torusCurve, midpoint_eq_smul_add]
  show toSphereThree '' (⋃ _ : Fin 1, range fun t => ψ (c t)) = _
  rw [iUnion_const, cablePattern, ← range_comp, ← range_comp, ← range_comp]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * π * t), (key t).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨Complex.arg (z : ℂ) / (2 * π), (key _).trans ?_⟩
    rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]
    rfl

end Canon

end
