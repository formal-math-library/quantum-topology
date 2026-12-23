/-
A field on the three-sphere along two cores, with a sign on one of them.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.CapField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Matching
import Canon.Lemmas.SeibergWitten.TorsionSide.UnknotGeometry.Tubes
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The field of two cores on the sphere

On the sphere of `(z, w)` the field `(‖w‖² z, -‖z‖² w)` runs to the circle `w = 0`; near that
circle it is minus the radial field of the standard tube, and it is zero on both circles.  A
multiple of the field turning the first circle, cut off about it, and the turn of `w`, cut off
away from it, remove the zeros.  Only the sign of the multiple changes when `z` is conjugated.

## Main definitions

* `SeibergWitten.TorsionSide.SphereCore.tube`: the standard tube on the circle times the plane.
* `SeibergWitten.TorsionSide.SphereCore.field`: the field.

## Main results

* `SeibergWitten.TorsionSide.SphereCore.field_tube`: it in the tube.
* `SeibergWitten.TorsionSide.SphereCore.field_ne_zero`: it has no zeros.
* `SeibergWitten.TorsionSide.SphereCore.pushField_field`: conjugation of `z` changes the sign.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Manifold Bundle Metric Knot Knot.SphereTube Module

noncomputable section

namespace SeibergWitten.TorsionSide.SphereCore

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere as a closed piece. -/
abbrev piece : TorusManifold :=
  closedPiece (Manifold.sphereOrientation 3)

/-- The standard tube of the great circle, on the circle times the plane. -/
def tube (q : Circle × ℂ) : Unknot.S3 :=
  SphereTube.tube 0 0 (Complex.arg (q.1 : ℂ), q.2)

theorem isLocalDiffeomorph_tube : IsLocalDiffeomorph tubeModel (𝓡 3) ∞ tube :=
  isLocalDiffeomorph_apply_arg (SphereTube.tube 0) 0

theorem injective_tube : Injective tube :=
  ((TorusTubes.ofTube (SphereTube.tube 0) (Manifold.sphereOrientation 3)).isOpenEmbedding_tube
    0).injective

/-- The point of four-space with two complex coordinates. -/
private def ofPair : ℂ × ℂ →L[ℝ] E₄ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2.re, p.2.im]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }

private theorem zCoord_ofPair (p : ℂ × ℂ) : zCoord (ofPair p) = p.1 :=
  Complex.ext rfl rfl

private theorem wCoord_ofPair (p : ℂ × ℂ) : wCoord (ofPair p) = p.2 :=
  Complex.ext rfl rfl

private theorem ext_pair {y y' : E₄} (hz : zCoord y = zCoord y') (hw : wCoord y = wCoord y') :
    y = y' :=
  euclidean_four_ext_iff.2 ⟨congrArg Complex.re hz, congrArg Complex.im hz,
    congrArg Complex.re hw, congrArg Complex.im hw⟩

private theorem inner_ofPair (x : E₄) (p : ℂ × ℂ) :
    inner ℝ x (ofPair p) = (conj (zCoord x) * p.1 + conj (wCoord x) * p.2).re := by
  simp [ofPair, PiLp.inner_apply, Fin.sum_univ_four, zCoord, wCoord]
  ring

/-- The tube in complex coordinates. -/
private theorem coe_tube (q : Circle × ℂ) :
    (tube q : E₄) = ofPair ((√(1 + ‖q.2‖ ^ 2))⁻¹ • (q.1 : ℂ), (√(1 + ‖q.2‖ ^ 2))⁻¹ • q.2) := by
  refine ext_pair ?_ ?_
  · rw [zCoord_ofPair]
    refine (Unknot.zCoord_tubeMap _ _).trans ?_
    rw [Complex.real_smul, ← Circle.coe_exp, Circle.exp_arg]
  · rw [wCoord_ofPair]
    exact (Unknot.wCoord_tubeMap _ _).trans (Complex.real_smul).symm

/-- The tube fills the sphere less the second circle. -/
private theorem exists_tube_eq {x : Unknot.S3} (hz : zCoord (x : E₄) ≠ 0) : ∃ q, tube q = x := by
  obtain ⟨t, v, h⟩ := Unknot.exists_tubeMap_eq hz
  exact ⟨(Circle.exp t, v), ((SphereTube.tube 0).apply_arg_exp 0 t v).trans h⟩

/-- The derivative in four-space of a curve on the sphere. -/
private theorem coe_velocity_eq {c : ℝ → Unknot.S3} (hc : MDifferentiableAt 𝓘(ℝ) (𝓡 3) c 0)
    {d : E₄} (h : HasDerivAt (fun t => (c t : E₄)) d 0) :
    mvfderiv (𝓡 3) (Subtype.val : Unknot.S3 → E₄) (c 0) (mfderiv 𝓘(ℝ) (𝓡 3) c 0 (1 : ℝ)) = d := by
  have h1 := (mdifferentiableAt_coe_sphere (n := 3) (c 0)).hasMFDerivAt.comp (0 : ℝ) hc.hasMFDerivAt
  exact (DFunLike.congr_fun (hasMFDerivAt_unique h1
    (hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt)) (1 : ℝ)).trans (one_smul ℝ d)

/-- If a vector is the velocity of a curve, its image under `f`, seen through a map `F` to a
normed space, is the derivative of `F ∘ f` along the curve. -/
private theorem mvfderiv_mfderiv_eq {E H P E' H' N V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace P]
    [ChartedSpace H P] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → N} {F : N → V} {c : ℝ → P} {q : P}
    {L : ℝ →L[ℝ] E} {w : E} {d : V} (hq : c 0 = q) (hc : HasMFDerivAt 𝓘(ℝ) I c 0 L)
    (hw : L 1 = w) (hf : MDifferentiableAt I I' f q) (hF : MDifferentiableAt I' 𝓘(ℝ, V) F (f q))
    (h : HasDerivAt (fun t => F (f (c t))) d 0) :
    mvfderiv I' F (f q) (mfderiv I I' f q w) = d := by
  subst hq hw
  exact (DFunLike.congr_fun (hasMFDerivAt_unique
    (hF.hasMFDerivAt.comp (0 : ℝ) (hf.hasMFDerivAt.comp (0 : ℝ) hc))
    (hasMFDerivAt_iff_hasFDerivAt.2 h.hasFDerivAt)) (1 : ℝ)).trans (one_smul ℝ d)

section Field

variable (g : ℂ → ℝ) (R : ℝ)

/-- The multiple of the turn of the first circle. -/
private def weight : Unknot.S3 → ℝ :=
  extend tube (fun q => g q.2) 0

/-- The field in four-space, with the multiple `s`. -/
private def ambient (s : ℝ) (x : Unknot.S3) : E₄ :=
  ofPair (‖wCoord (x : E₄)‖ ^ 2 • zCoord (x : E₄) +
      (s * weight g x) • (Complex.I * zCoord (x : E₄)),
    -(‖zCoord (x : E₄)‖ ^ 2 • wCoord (x : E₄)) +
      Real.smoothTransition (1 - (1 + R ^ 2) * ‖zCoord (x : E₄)‖ ^ 2) •
        (Complex.I * wCoord (x : E₄)))

private theorem inner_ambient (s : ℝ) (x : Unknot.S3) :
    inner ℝ (x : E₄) (ambient g R s x) = 0 := by
  rw [ambient, inner_ofPair]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The line of the field through a point, pushed to the sphere. -/
private def line (s : ℝ) (p : Unknot.S3 × ℝ) : Unknot.S3 :=
  ⟨‖(p.1 : E₄) + p.2 • ambient g R s p.1‖⁻¹ • ((p.1 : E₄) + p.2 • ambient g R s p.1), by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    intro h
    have := congrArg (inner ℝ (p.1 : E₄)) (norm_eq_zero.1 h)
    rw [inner_add_right, inner_smul_right, inner_ambient, inner_zero_right,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.1.2] at this
    simp at this⟩

/-- **The field of the two cores**, with the multiple `s` along the first. -/
def field (s : ℝ) : piece.Field := fun x =>
  mfderiv 𝓘(ℝ) (𝓡 3) (fun t => line g R s (x, t)) 0 (1 : ℝ)

private theorem line_zero (s : ℝ) (x : Unknot.S3) : line g R s (x, 0) = x :=
  Subtype.ext (by simp [line, mem_sphere_zero_iff_norm.1 x.2])

variable {g R} {r : ℝ} (hg : ContDiff ℝ ∞ g) (hs : ∀ w, r < ‖w‖ → g w = 0)

include hg hs in
private theorem contMDiff_weight : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (weight g) :=
  contMDiff_extend_zero isLocalDiffeomorph_tube injective_tube
    (hg.contMDiff.comp contMDiff_snd) (K := (univ : Set Circle) ×ˢ closedBall (0 : ℂ) r)
    (isCompact_univ.prod (isCompact_closedBall _ _)) fun q hq => hs q.2 (by simpa using hq)

include hg hs in
private theorem contMDiff_ambient (s : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, E₄) ∞ (ambient g R s) := by
  have hγ := contMDiff_weight hg hs
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, E₄) ∞ (Subtype.val : Unknot.S3 → E₄) := contMDiff_coe_sphere
  have hi : ∀ i : Fin 4, ContDiff ℝ ∞ fun p : E₄ × ℝ => p.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hz : ContDiff ℝ ∞ fun p : E₄ × ℝ => zCoord p.1 :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((hi 0).prodMk (hi 1))
  have hw : ContDiff ℝ ∞ fun p : E₄ × ℝ => wCoord p.1 :=
    Complex.equivRealProdCLM.symm.contDiff.comp ((hi 2).prodMk (hi 3))
  have hψ : ContDiff ℝ ∞ fun p : E₄ × ℝ =>
      Real.smoothTransition (1 - (1 + R ^ 2) * ‖zCoord p.1‖ ^ 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (hz.norm_sq ℝ)))
  have h₁ : ContDiff ℝ ∞ fun p : E₄ × ℝ =>
      ‖wCoord p.1‖ ^ 2 • zCoord p.1 + p.2 • (Complex.I * zCoord p.1) :=
    ((hw.norm_sq ℝ).smul hz).add (contDiff_snd.smul (contDiff_const.mul hz))
  have h₂ : ContDiff ℝ ∞ fun p : E₄ × ℝ => -(‖zCoord p.1‖ ^ 2 • wCoord p.1) +
      Real.smoothTransition (1 - (1 + R ^ 2) * ‖zCoord p.1‖ ^ 2) • (Complex.I * wCoord p.1) :=
    ((hz.norm_sq ℝ).smul hw).neg.add (hψ.smul (contDiff_const.mul hw))
  have hF : ContDiff ℝ ∞ fun p : E₄ × ℝ =>
      ofPair (‖wCoord p.1‖ ^ 2 • zCoord p.1 + p.2 • (Complex.I * zCoord p.1),
        -(‖zCoord p.1‖ ^ 2 • wCoord p.1) +
          Real.smoothTransition (1 - (1 + R ^ 2) * ‖zCoord p.1‖ ^ 2) •
            (Complex.I * wCoord p.1)) :=
    ofPair.contDiff.comp (h₁.prodMk h₂)
  have h := hF.contMDiff.comp (hc.prodMk_space ((contMDiff_const (c := s)).mul hγ))
  unfold ambient
  exact h

include hg hs in
private theorem contMDiff_line (s : ℝ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞ (line g R s) := by
  have hv : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E₄) ∞
      fun p : Unknot.S3 × ℝ => (p.1 : E₄) + p.2 • ambient g R s p.1 :=
    (contMDiff_coe_sphere.comp contMDiff_fst).add
      (contMDiff_snd.smul ((contMDiff_ambient hg hs s).comp contMDiff_fst))
  have h0 : ∀ p : Unknot.S3 × ℝ, (p.1 : E₄) + p.2 • ambient g R s p.1 ≠ 0 := fun p h => by
    have := congrArg (inner ℝ (p.1 : E₄)) h
    rw [inner_add_right, inner_smul_right, inner_ambient, inner_zero_right,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 p.1.2] at this
    simp at this
  have hN : ∀ y : E₄, y ≠ 0 → ContDiffAt ℝ ∞ (fun y : E₄ => ‖y‖⁻¹ • y) y := fun y hy =>
    ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
  have h : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, E₄) ∞ fun p : Unknot.S3 × ℝ =>
      ‖(p.1 : E₄) + p.2 • ambient g R s p.1‖⁻¹ • ((p.1 : E₄) + p.2 • ambient g R s p.1) :=
    fun p => ContMDiffAt.comp (g := fun y : E₄ => ‖y‖⁻¹ • y)
      (f := fun p : Unknot.S3 × ℝ => (p.1 : E₄) + p.2 • ambient g R s p.1) p
      (hN _ (h0 p)).contMDiffAt (hv p)
  exact h.codRestrict_sphere fun p => (line g R s p).2

include hg hs in
/-- **The field is smooth.** -/
theorem contMDiff_field (s : ℝ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, field g R s x⟩ : TangentBundle (𝓡 3) piece.carrier) := by
  have hsec : ContMDiff (𝓡 3) ((𝓡 3).tangent.prod (𝓘(ℝ)).tangent) ∞
      fun x : Unknot.S3 => ((⟨x, 0⟩ : TangentBundle (𝓡 3) Unknot.S3),
        (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))).prodMk contMDiff_const
  refine (((contMDiff_line (R := R) hg hs s).contMDiff_tangentMap (m := ∞) le_rfl).comp
    (contMDiff_equivTangentBundleProd_symm.comp hsec)).congr fun x => ?_
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡 3).prod 𝓘(ℝ)) (fun t => (x, t)) (0 : ℝ)
      ((0 : TangentSpace 𝓘(ℝ) (0 : ℝ) →L[ℝ] TangentSpace (𝓡 3) x).prod
        (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const x (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have h := (((contMDiff_line (R := R) hg hs s).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp (0 : ℝ) hγ).mfderiv
  refine TotalSpace.ext (line_zero g R s x).symm (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ) (𝓡 3) (line g R s ∘ fun t => (x, t)) 0 (1 : ℝ) = _
  rw [h]
  rfl

include hg hs in
/-- The field seen in four-space. -/
private theorem coe_field (s : ℝ) (x : Unknot.S3) :
    mvfderiv (𝓡 3) (Subtype.val : Unknot.S3 → E₄) x (field g R s x) = ambient g R s x := by
  set F := ambient g R s x
  have hv : HasDerivAt (fun t : ℝ => (x : E₄) + t • F) F 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const F).const_add (x : E₄)
  have hn : HasDerivAt (fun t : ℝ => ‖(x : E₄) + t • F‖) 0 0 := by
    have h := hv.norm_sq.sqrt (by simp [mem_sphere_zero_iff_norm.1 x.2])
    simpa [Real.sqrt_sq (norm_nonneg _), F, inner_ambient] using h
  have h : HasDerivAt (fun t : ℝ => (line g R s (x, t) : E₄)) F 0 := by
    simpa [line, mem_sphere_zero_iff_norm.1 x.2, F] using
      (hn.fun_inv (by simp [mem_sphere_zero_iff_norm.1 x.2])).fun_smul hv
  have hc : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (fun t => line g R s (x, t)) 0 :=
    ((contMDiff_line (R := R) hg hs s).comp
      (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have := coe_velocity_eq hc h
  rw [line_zero] at this
  exact this

include hg hs in
/-- **The field in the tube**: turning times the multiple, and minus the radial field. -/
theorem field_tube (s : ℝ) {q : Circle × ℂ} (hq : ‖q.2‖ ≤ R) :
    field g R s (tube q) = mfderiv tubeModel (𝓡 3) tube q
      ((s * g q.2) • circleDirection q.1, -q.2) := by
  refine injective_mvfderiv_subtypeVal_sphere (n := 3) (tube q) ((coe_field hg hs s _).trans ?_)
  obtain ⟨a, v⟩ := q
  set k := s * g v
  let c : ℝ → Circle × ℂ := fun t => (a * Circle.exp (k * t), v - t • v)
  have ha : HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun t => a * Circle.exp (k * t)) 0
      ((mfderiv 𝓘(ℝ) (𝓡 1) (fun t => a * Circle.exp t) (k * 0)).comp
        (k • ContinuousLinearMap.id ℝ ℝ)) :=
    HasMFDerivAt.comp (g := fun t => a * Circle.exp t) (f := fun t : ℝ => k * t) (0 : ℝ)
      (((contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt)
      (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_mul k))
  have hv : HasDerivAt (fun t : ℝ => v - t • v) (-v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub v
  have hc0 : c 0 = (a, v) := by simp [c]
  set ρ := √(1 + ‖v‖ ^ 2)
  have hρ : 0 < ρ := by positivity
  have hρ' : HasDerivAt (fun t : ℝ => (√(1 + ‖v - t • v‖ ^ 2))⁻¹) (‖v‖ ^ 2 / ρ ^ 3) 0 := by
    have h := ((hv.norm_sq.const_add 1).sqrt (by simp; positivity)).fun_inv (by simp [ρ] at hρ ⊢; positivity)
    refine h.congr_deriv ?_
    simp only [zero_smul, sub_zero, inner_neg_right, real_inner_self_eq_norm_sq, ρ]
    field_simp
  have he : HasDerivAt (fun t : ℝ => ((a * Circle.exp (k * t) : Circle) : ℂ))
      (k • (Complex.I * (a : ℂ))) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp.mul_const Complex.I).cexp.const_mul
      (a : ℂ)
    simpa [Circle.coe_exp, Complex.real_smul, mul_comm, mul_left_comm, mul_assoc] using h
  have h := ofPair.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hρ'.fun_smul he).prodMk (hρ'.fun_smul hv))
  have hco : HasDerivAt (fun t => ((tube ∘ c) t : E₄))
      (ofPair (ρ⁻¹ • (k • (Complex.I * (a : ℂ))) + (‖v‖ ^ 2 / ρ ^ 3) • (a : ℂ),
        ρ⁻¹ • -v + (‖v‖ ^ 2 / ρ ^ 3) • v)) 0 := by
    simpa [Function.comp_def, coe_tube, c, ρ] using h
  have ha1 : mfderiv 𝓘(ℝ) (𝓡 1) (fun t => a * Circle.exp t) (k * 0) (k * 1 : ℝ) =
      k • circleDirection a := by
    rw [mul_zero, show (k * 1 : ℝ) = k • (1 : ℝ) from rfl]
    exact map_smul _ k (1 : ℝ)
  refine Eq.trans ?_ (mvfderiv_mfderiv_eq (E := EuclideanSpace ℝ (Fin 1) × ℂ)
    (w := (k • circleDirection a, -v)) hc0 (ha.prodMk
    (hasMFDerivAt_iff_hasFDerivAt.2 hv.hasFDerivAt)) (Prod.ext ha1 (one_smul ℝ (-v)))
    (isLocalDiffeomorph_tube.contMDiff.mdifferentiableAt (by simp))
    (mdifferentiableAt_coe_sphere _) hco).symm
  rw [ambient]
  congr 1
  have hw : ‖wCoord (tube (a, v) : E₄)‖ = ρ⁻¹ * ‖v‖ := by
    rw [coe_tube, wCoord_ofPair, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
  have hz : ‖zCoord (tube (a, v) : E₄)‖ = ρ⁻¹ := by
    rw [coe_tube, zCoord_ofPair, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, Circle.norm_coe,
      mul_one]
  have hψ : Real.smoothTransition (1 - (1 + R ^ 2) * (ρ⁻¹) ^ 2) = 0 := by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [inv_pow, Real.sq_sqrt (by positivity), sub_nonpos, ← div_eq_mul_inv, one_le_div
      (by positivity)]
    exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg v) hq 2)
  have hsq : ρ ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hwt : weight g (tube (a, v)) = g v := injective_tube.extend_apply _ _ _
  rw [hw, hz, hψ, hwt, coe_tube, zCoord_ofPair, wCoord_ofPair]
  rw [show √(1 + ‖v‖ ^ 2) = ρ from rfl, zero_smul, add_zero]
  refine Prod.ext ?_ ?_
  · rw [show s * g v = k from rfl, mul_smul_comm]
    match_scalars <;> field_simp
  · match_scalars
    field_simp
    linarith [hsq]

/-- Off the tube of radius `r` the fields of all multiples agree. -/
theorem field_eq_of_notMem (hg : ContDiff ℝ ∞ g) (hs : ∀ w, r < ‖w‖ → g w = 0) (s s' : ℝ)
    {x : Unknot.S3} (hx : x ∉ tube '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) r)) :
    field g R s x = field g R s' x := by
  refine injective_mvfderiv_subtypeVal_sphere (n := 3) x ?_
  rw [coe_field hg hs, coe_field hg hs]
  have h0 : weight g x = 0 := by
    by_cases h : x ∈ range tube
    · obtain ⟨q, rfl⟩ := h
      rw [weight, injective_tube.extend_apply]
      exact hs q.2 (not_le.1 fun hle => hx ⟨q, ⟨trivial, by simpa using hle⟩, rfl⟩)
    · exact extend_apply' _ _ _ h
  simp [ambient, h0]

private theorem ambient_ne_zero (hg0 : g 0 ≠ 0) {s : ℝ} (hs0 : s ≠ 0) (x : Unknot.S3) :
    ambient g R s x ≠ 0 := by
  intro hF
  have hzc := congrArg zCoord hF
  have hwc := congrArg wCoord hF
  rw [ambient, zCoord_ofPair] at hzc
  rw [ambient, wCoord_ofPair] at hwc
  by_cases hz : zCoord (x : E₄) = 0
  · have hw : wCoord (x : E₄) ≠ 0 := fun hw => by
      simpa [hz, hw] using Unknot.norm_sq_add_norm_sq x
    rw [hz, show wCoord (0 : E₄) = 0 from Complex.ext rfl rfl] at hwc
    simp [Real.smoothTransition.one, hw] at hwc
  · obtain ⟨⟨a, v⟩, rfl⟩ := exists_tube_eq hz
    rw [weight, injective_tube.extend_apply] at hzc
    have h2 : ((‖wCoord (tube (a, v) : E₄)‖ ^ 2 : ℝ) : ℂ) + (s * g v : ℝ) * Complex.I = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right hz
      rw [add_mul, mul_assoc, ← Complex.real_smul, ← Complex.real_smul]
      exact hzc.trans (Complex.ext rfl rfl)
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero,
      mul_one, zero_add, add_zero, sub_zero, sq_eq_zero_iff, norm_eq_zero] at hre him
    have hv : v = 0 := by
      simpa [coe_tube, wCoord_ofPair,
        (show √(1 + ‖v‖ ^ 2) ≠ 0 by positivity)] using hre
    subst hv
    exact (mul_eq_zero.1 him).elim hs0 hg0

include hg hs in
/-- **The field has no zeros.** -/
theorem field_ne_zero (hg0 : g 0 ≠ 0) {s : ℝ} (hs0 : s ≠ 0) (x : piece.carrier) :
    field g R s x ≠ 0 := fun h => by
  have h' : (field g R s x : EuclideanSpace ℝ (Fin 3)) = 0 := h
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E₄ := mvfderiv (𝓡 3) (Subtype.val : Unknot.S3 → E₄) x
  exact ambient_ne_zero hg0 hs0 x ((coe_field hg hs s x).symm.trans
    ((congrArg L h').trans (map_zero L)))

include hg hs in
/-- **Conjugation of the first coordinate changes the sign of the multiple**, when it keeps the
cut-off. -/
theorem pushField_field (s : ℝ) (Φ : Unknot.S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Unknot.S3)
    (hΦ : ∀ (x : Unknot.S3) (i : Fin 4),
      (Φ x : E₄) i = if i = 1 then -(x : E₄) i else (x : E₄) i) :
    TorusManifold.pushField (E := piece) (M := piece) Φ (field g R s) = field g R (-s) := by
  funext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  refine (TorusManifold.pushField_apply (E := piece) (M := piece) Φ _ x).trans ?_
  refine injective_mvfderiv_subtypeVal_sphere (n := 3) (Φ x) (Eq.trans ?_
    (coe_field hg hs (-s) (Φ x)).symm)
  let L : E₄ →L[ℝ] E₄ := ofPair ∘L LinearMap.toContinuousLinearMap
    { toFun := fun y => (conj (zCoord y), wCoord y)
      map_add' := fun y y' => by simp [zCoord, wCoord, Complex.ext_iff]; ring
      map_smul' := fun r y => by simp [zCoord, wCoord, Complex.ext_iff] }
  have hL : (fun x : Unknot.S3 => (Φ x : E₄)) = fun x : Unknot.S3 => L (x : E₄) := by
    funext x
    ext i
    rw [hΦ]
    fin_cases i <;> simp [L, ofPair, zCoord, wCoord]
  have hzx : zCoord (Φ x : E₄) = conj (zCoord (x : E₄)) := by
    rw [congrFun hL x]
    exact zCoord_ofPair _
  have hwx : wCoord (Φ x : E₄) = wCoord (x : E₄) := by
    rw [congrFun hL x]
    exact wCoord_ofPair _
  have hwt : weight g (Φ x) = weight g x := by
    by_cases hz : zCoord (x : E₄) = 0
    · have hn : ∀ y : Unknot.S3, zCoord (y : E₄) = 0 → weight g y = 0 := fun y hy =>
        extend_apply' _ _ _ fun ⟨q, hq⟩ => by
          rw [← hq, coe_tube, zCoord_ofPair] at hy
          simp [(show √(1 + ‖q.2‖ ^ 2) ≠ 0 by positivity)] at hy
      rw [hn _ hz, hn _ (by rw [hzx, hz, map_zero])]
    · obtain ⟨⟨a, v⟩, rfl⟩ := exists_tube_eq hz
      have hq : Φ (tube (a, v)) = tube (a⁻¹, v) := by
        refine Unknot.ext_coord ?_ ?_
        · rw [hzx, coe_tube, coe_tube, zCoord_ofPair, zCoord_ofPair]
          simp [Complex.real_smul, ← Circle.coe_inv_eq_conj]
        · rw [hwx, coe_tube, coe_tube, wCoord_ofPair, wCoord_ofPair]
      rw [hq, weight, injective_tube.extend_apply, injective_tube.extend_apply]
  have hcomp : mvfderiv (𝓡 3) (Subtype.val : Unknot.S3 → E₄) (Φ x)
      (mfderiv (𝓡 3) (𝓡 3) Φ x (field g R s x)) =
      L (mvfderiv (𝓡 3) (Subtype.val : Unknot.S3 → E₄) x (field g R s x)) := by
    have h1 := Manifold.mvfderiv_comp_mfderiv (mdifferentiableAt_coe_sphere (n := 3) (Φ x))
      (Φ.mdifferentiable (by simp) x)
    refine (DFunLike.congr_fun h1 _).symm.trans ?_
    rw [show (Subtype.val : Unknot.S3 → E₄) ∘ Φ = fun x : Unknot.S3 => L (x : E₄) from hL]
    have h2 := mfderiv_comp_coe_sphere (n := 3) L x L.differentiableAt
    rw [L.fderiv] at h2
    exact DFunLike.congr_fun h2 _
  refine (hcomp.trans (congrArg L (coe_field hg hs s x))).trans ?_
  refine ext_pair ?_ ?_
  · show zCoord (ofPair (conj (zCoord (ambient g R s x)), _)) = _
    rw [zCoord_ofPair, ambient, ambient, zCoord_ofPair, zCoord_ofPair, hzx, hwx, hwt]
    simp [Complex.real_smul]
  · show wCoord (ofPair (_, wCoord (ambient g R s x))) = _
    rw [wCoord_ofPair, ambient, ambient, wCoord_ofPair, wCoord_ofPair, hzx, hwx, Complex.norm_conj]

end Field

end SeibergWitten.TorsionSide.SphereCore

end
