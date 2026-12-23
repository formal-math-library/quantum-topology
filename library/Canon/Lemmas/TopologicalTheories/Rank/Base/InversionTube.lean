/-
The boundary knot of a resolved intersection point in the tube of a twice twisted knot.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.GraphTorus
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Knot.TubeAmbientFamily
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The boundary of a resolved intersection point

In a tube of a knot `K` the translates of a resolved point end on the curves
`t ↦ L ((e^{it} - u)⁻¹)`, `‖u‖ < 1/2`, for the identity or the conjugation `L`.  They form a tube
of the curve `u = 0`.  Two of its curves differ in the disc by a loop that turns twice, so that
their linking number is that of `K` with its parallel, changed by `2` or `-2` as `L` is chosen: if
`K` and its parallel link twice, one of the two makes them unlinked.

## Main results

* `FarTopology.Rank.Base.exists_tube_reparam`: a tube changed disc by disc.
* `FarTopology.Rank.Base.exists_inversion_tube`: the tube with unlinked parallels.
-/

open Set Metric Function
open Knot (Link Tube linkingIntegral curveLinkingNumber)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarTopology.Rank.Base

/-- A map of `ℝ × ℂ` over `ℝ` with a differentiable left inverse along it carries a tube to a tube
of the image of the zero section. -/
theorem exists_tube_reparam {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Link (𝓡 3) M 1} (T : Tube K) (φ ψ : ℝ × ℂ → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hper : ∀ t v, φ (t + 2 * Real.pi, v) = φ (t, v))
    (hψ : ∀ p, DifferentiableAt ℝ ψ (p.1, φ p)) (hψφ : ∀ p, ψ (p.1, φ p) = p.2) :
    ∃ (K' : Link (𝓡 3) M 1) (T' : Tube K'), ∀ t v, T' 0 (t, v) = T 0 (t, φ (t, v)) := by
  let Φ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, φ p)
  let Ψ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, ψ p)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ Φ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.prodMk hφ).contMDiff
  have hinjd : ∀ p, Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Φ p) := fun p => by
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Ψ (Φ p) := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (differentiableAt_fst.prodMk (hψ p)).mdifferentiableAt
    have h := mfderiv_comp p h2 ((hΦ.mdifferentiable (by simp)) p)
    rw [show Ψ ∘ Φ = id from funext fun q => Prod.ext rfl (hψφ q), mfderiv_id] at h
    intro v₁ v₂ hv
    exact (congrArg (fun A => A v₁) h).trans
      ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Ψ (Φ p)) hv).trans
        (congrArg (fun A => A v₂) h).symm)
  have hd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0 ∘ Φ) p) := fun p => by
    rw [mfderiv_comp p (((T.contMDiff 0).mdifferentiable (by simp)) _)
      ((hΦ.mdifferentiable (by simp)) p)]
    exact (T.mfderiv_injective 0 (Φ p)).comp (hinjd p)
  have hinj : ∀ s t w w', T 0 (s, φ (s, w)) = T 0 (t, φ (t, w')) →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t w w' h
    obtain ⟨-, he, k, hk⟩ := T.injective h
    refine ⟨?_, k, hk⟩
    have hs : φ (s, w) = φ (t, w) := by
      rw [show s = t + k * (2 * Real.pi) by linarith]
      exact (show Periodic (fun x => φ (x, w)) (2 * Real.pi) from fun x => hper x w).int_mul k t
    rw [hs] at he
    exact (hψφ (t, w)).symm.trans ((congrArg (fun y => ψ (t, y)) he).trans (hψφ (t, w')))
  let K' : Link (𝓡 3) M 1 :=
    { isManifold := K.isManifold
      t2Space := K.t2Space
      toFun := fun _ t => T 0 (t, φ (t, 0))
      contMDiff' := fun _ => Tube.contMDiff_comp_curve (T.contMDiff 0) contDiff_id
        (hφ.comp (contDiff_id.prodMk contDiff_const))
      periodic' := fun _ t => by
        show T 0 (t + 2 * Real.pi, φ (t + 2 * Real.pi, 0)) = T 0 (t, φ (t, 0))
        rw [hper, T.periodic]
      mfderiv_ne_zero' := fun _ t => Tube.mfderiv_comp_ne_zero (T.contMDiff 0) (hasDerivAt_id t)
        (((hφ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t).hasDerivAt
        (Or.inl one_ne_zero) (T.mfderiv_injective 0 _)
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, (hinj s t 0 0 h).2⟩ }
  exact ⟨K',
    { toFun := fun _ => T 0 ∘ Φ
      contMDiff' := fun _ => (T.contMDiff 0).comp hΦ
      periodic' := fun _ t w => by
        show T 0 (t + 2 * Real.pi, φ (t + 2 * Real.pi, w)) = T 0 (t, φ (t, w))
        rw [hper, T.periodic]
      mfderiv_injective' := fun _ => hd
      injective' := fun i j s t w w' h => ⟨Subsingleton.elim i j, hinj s t w w' h⟩
      core' := fun _ _ => rfl }, fun _ _ => rfl⟩

/-- A point of the circle is not a point of norm less than one half. -/
theorem circleExp_ne_of_norm_lt {t : ℝ} {u : ℂ} (hu : ‖u‖ < 1 / 2) :
    (Circle.exp t : ℂ) - u ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, Circle.norm_coe] at hu
  norm_num at hu

/-- The circle parametrised by angle is smooth as a map to the plane. -/
theorem contDiff_circleExp : ContDiff ℝ ∞ fun t : ℝ => (Circle.exp t : ℂ) := by
  simpa [Circle.coe_exp] using Tube.contDiff_cexp_mul_I

/-- The parameter of the framing curve is a positive real number. -/
theorem exists_halfBall_one : ∃ r : ℝ, 0 < r ∧ r < 1 / 2 ∧ halfBall 1 = (r : ℂ) := by
  have e : halfBall 1 = (((2 : ℝ)⁻¹ * (√(1 + 1 ^ 2))⁻¹ : ℝ) : ℂ) := by
    rw [halfBall, show (Homeomorph.unitBall (1 : ℂ) : ℂ) = (√(1 + ‖(1 : ℂ)‖ ^ 2))⁻¹ • (1 : ℂ)
      from rfl, smul_smul, norm_one, Complex.real_smul, mul_one]
  refine ⟨_, by positivity, ?_, e⟩
  have h := norm_halfBall_lt 1
  rwa [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h

/-- The circle parametrised by angle has period `2π` as a map to the plane. -/
theorem periodic_circleExp_coe :
    Periodic (fun t : ℝ => (Circle.exp t : ℂ)) (2 * Real.pi) :=
  fun t => congrArg Subtype.val (Circle.periodic_exp t)

/-- Moving the first curve onto the core takes the parameter of the second to the difference. -/
theorem linkingIntegral_sub {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K) {a b : ℝ → ℂ}
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) (hap : Periodic a (2 * Real.pi))
    (hbp : Periodic b (2 * Real.pi)) (hab : ∀ t, a t ≠ b t) :
    linkingIntegral (fun t => T 0 (t, a t)) (fun t => T 0 (t, b t)) =
      linkingIntegral (fun t => T 0 (t, 0)) (fun t => T 0 (t, b t - a t)) := by
  have hT : ContDiff ℝ 2 (T 0) := (T.contDiff_apply 0).of_le ENat.LEInfty.out
  have hsm : ContDiff ℝ 2 fun p : ℝ × ℝ => p.1 • a p.2 :=
    contDiff_fst.smul (ha.comp contDiff_snd)
  have h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.2, a p.2 - p.1 • a p.2) :=
    contDiff_snd.prodMk ((ha.comp contDiff_snd).sub hsm)
  have h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.2, b p.2 - p.1 • a p.2) :=
    contDiff_snd.prodMk ((hb.comp contDiff_snd).sub hsm)
  have key := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u t => T 0 (t, a t - u • a t)) (g₂ := fun u t => T 0 (t, b t - u • a t))
    (hT.comp h₁) (hT.comp h₂) (fun u t => by simp only [hap t, T.periodic])
    (fun u t => by simp only [hap t, hbp t, T.periodic])
    (fun u s t h => by
      obtain ⟨-, he, k, hk⟩ := T.injective h
      rw [show s = t + k * (2 * Real.pi) by linarith, hap.int_mul k t] at he
      exact hab t (sub_left_inj.1 he)) 0 1
  simpa only [zero_smul, one_smul, sub_zero, sub_self] using key

/-- The parameters of the curves of the second family. -/
def turnParam (r u t : ℝ) : ℂ :=
  (((1 - Real.sin u ^ 2) * r + Real.sin u ^ 2 : ℝ) : ℂ) *
    ((Circle.exp t : ℂ) *
      ((Circle.exp t : ℂ) - (((1 - Real.sin u ^ 2) * r : ℝ) : ℂ)))⁻¹

/-- The centres of the second family have norm less than one half. -/
theorem norm_turnCentre_lt {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (u : ℝ) :
    ‖(((1 - Real.sin u ^ 2) * r : ℝ) : ℂ)‖ < 1 / 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg
    (mul_nonneg (by linarith [Real.sin_sq_le_one u]) hr.le)]
  nlinarith [sq_nonneg (Real.sin u)]

/-- The curves of the second family miss the core. -/
theorem turnParam_ne_zero {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (u t : ℝ) :
    turnParam r u t ≠ 0 := by
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (inv_ne_zero (mul_ne_zero
    (Circle.coe_ne_zero _) (circleExp_ne_of_norm_lt (norm_turnCentre_lt hr hr' u))))
  nlinarith [sq_nonneg (Real.sin u), Real.sin_sq_le_one u]

/-- The curves of the second family depend smoothly on both parameters. -/
theorem contDiff_turnParam {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    ContDiff ℝ 2 fun p : ℝ × ℝ => turnParam r p.1 p.2 := by
  have hz : ContDiff ℝ 2 fun p : ℝ × ℝ => (Circle.exp p.2 : ℂ) :=
    (contDiff_circleExp.of_le ENat.LEInfty.out).comp contDiff_snd
  have h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - Real.sin p.1 ^ 2) * r + Real.sin p.1 ^ 2 := by
    fun_prop
  have h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - Real.sin p.1 ^ 2) * r := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).mul
    ((hz.mul (hz.sub (Complex.ofRealCLM.contDiff.comp h₂))).inv fun p =>
      mul_ne_zero (Circle.coe_ne_zero _) (circleExp_ne_of_norm_lt (norm_turnCentre_lt hr hr' p.1)))

/-- **The linking of two curves of the resolved point.** In a tube of `K` the curves
`L (z⁻¹)` and `L ((z - r)⁻¹)` link as the core and the curve `L (z⁻²)`. -/
theorem linkingIntegral_inversion {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) :
    linkingIntegral (fun t => T 0 (t, L ((Circle.exp t : ℂ)⁻¹)))
        (fun t => T 0 (t, L ((Circle.exp t : ℂ) - r)⁻¹)) =
      linkingIntegral (fun t => T 0 (t, 0))
        (fun t => T 0 (t, L ((Circle.exp t : ℂ) * Circle.exp t)⁻¹)) := by
  have hz0 : ∀ t, (Circle.exp t : ℂ) ≠ 0 := fun t => Circle.coe_ne_zero _
  have hzc : ContDiff ℝ 2 fun t : ℝ => (Circle.exp t : ℂ) :=
    contDiff_circleExp.of_le ENat.LEInfty.out
  have hzr : ∀ t, (Circle.exp t : ℂ) - r ≠ 0 := fun t =>
    circleExp_ne_of_norm_lt (by rwa [Complex.norm_real, Real.norm_of_nonneg hr.le])
  have step₁ := linkingIntegral_sub T (a := fun t => L (Circle.exp t : ℂ)⁻¹)
    (b := fun t => L ((Circle.exp t : ℂ) - r)⁻¹) (L.contDiff.comp (hzc.inv hz0))
    (L.contDiff.comp ((hzc.sub contDiff_const).inv hzr))
    (periodic_circleExp_coe.comp fun x : ℂ => L x⁻¹)
    (periodic_circleExp_coe.comp fun x : ℂ => L (x - r)⁻¹)
    fun t h => Complex.ofReal_ne_zero.2 hr.ne' (sub_eq_self.1 (inv_inj.1 (L.injective h)).symm)
  have hT : ContDiff ℝ 2 (T 0) := (T.contDiff_apply 0).of_le ENat.LEInfty.out
  have h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.2, L (turnParam r p.1 p.2)) :=
    contDiff_snd.prodMk (L.contDiff.comp (contDiff_turnParam hr hr'))
  have step₂ := Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun _ t => T 0 (t, 0))
    (g₂ := fun u t => T 0 (t, L (turnParam r u t)))
    (hT.comp (contDiff_snd.prodMk contDiff_const)) (hT.comp h₂) (fun u t => T.periodic 0 t 0)
    (fun u t => by simp only [turnParam, periodic_circleExp_coe t, T.periodic])
    (fun u s t h => turnParam_ne_zero hr hr' u t
      ((map_eq_zero_iff _ L.injective).1 (T.injective h).2.1.symm)) 0 (Real.pi / 2)
  have e₀ : ∀ t, turnParam r 0 t = ((Circle.exp t : ℂ) - r)⁻¹ - (Circle.exp t : ℂ)⁻¹ := fun t => by
    rw [turnParam, inv_sub_inv (hzr t) (hz0 t), div_eq_mul_inv]
    simp only [Real.sin_zero, zero_pow two_ne_zero, sub_zero, one_mul, add_zero, sub_sub_cancel]
    rw [mul_comm ((Circle.exp t : ℂ) - r)]
  have e₁ : ∀ t, turnParam r (Real.pi / 2) t = ((Circle.exp t : ℂ) * Circle.exp t)⁻¹ := fun t => by
    simp [turnParam]
  simp only [e₀, e₁, map_sub] at step₂
  exact step₁.trans step₂

/-- The parameter map of the translates has a left inverse that is differentiable on its image. -/
theorem exists_leftInverse_halfBall :
    ∃ g : ℂ → ℂ, (∀ v, DifferentiableAt ℝ g (halfBall v)) ∧ ∀ v, g (halfBall v) = v := by
  refine ⟨fun y => OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ) • y), fun v => ?_, fun v => ?_⟩
  · have hin : (2 : ℝ) • halfBall v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_two]
      linarith [norm_halfBall_lt v]
    have h := ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds hin)).differentiableAt one_ne_zero
    exact h.comp (f := fun y : ℂ => (2 : ℝ) • y) _ (differentiableAt_id.const_smul (2 : ℝ))
  · show OpenPartialHomeomorph.univUnitBall.symm ((2 : ℝ) • halfBall v) = v
    rw [halfBall, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _)

/-- The curves of the resolved point form a tube, for either `L`. -/
theorem exists_reparam_inversion {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Link (𝓡 3) M 1} (T : Tube K) (L : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ (K' : Link (𝓡 3) M 1) (T' : Tube K'),
      ∀ t v, T' 0 (t, v) = T 0 (t, L ((Circle.exp t : ℂ) - halfBall v)⁻¹) := by
  obtain ⟨g, hg, hgv⟩ := exists_leftInverse_halfBall
  have hzero : ∀ p : ℝ × ℂ, (Circle.exp p.1 : ℂ) - halfBall p.2 ≠ 0 := fun p =>
    circleExp_ne_of_norm_lt (norm_halfBall_lt p.2)
  have hhalf : ContDiff ℝ ∞ halfBall :=
    (Homeomorph.contDiff_unitBall (E := ℂ)).const_smul (2 : ℝ)⁻¹
  have hbase : ContDiff ℝ ∞ fun p : ℝ × ℂ => (Circle.exp p.1 : ℂ) - halfBall p.2 :=
    (contDiff_circleExp.comp contDiff_fst).sub (hhalf.comp contDiff_snd)
  refine exists_tube_reparam T (fun p => L ((Circle.exp p.1 : ℂ) - halfBall p.2)⁻¹)
    (fun p => g ((Circle.exp p.1 : ℂ) - (L.symm p.2)⁻¹)) (L.contDiff.comp (hbase.inv hzero))
    (fun t v => by simp) (fun p => ?_) (fun p => ?_)
  · have he : DifferentiableAt ℝ (fun q : ℝ × ℂ => (Circle.exp q.1 : ℂ))
        (p.1, L ((Circle.exp p.1 : ℂ) - halfBall p.2)⁻¹) :=
      ((contDiff_circleExp.differentiable (by simp)) _).comp
        (f := fun q : ℝ × ℂ => q.1) _ differentiableAt_fst
    have hl : DifferentiableAt ℝ (fun q : ℝ × ℂ => L.symm q.2)
        (p.1, L ((Circle.exp p.1 : ℂ) - halfBall p.2)⁻¹) :=
      L.symm.toContinuousLinearEquiv.differentiableAt.comp
        (f := fun q : ℝ × ℂ => q.2) _ differentiableAt_snd
    have hy : L.symm (p.1, L ((Circle.exp p.1 : ℂ) - halfBall p.2)⁻¹).2 ≠ 0 := by
      rw [L.symm_apply_apply]
      exact inv_ne_zero (hzero p)
    refine DifferentiableAt.comp (g := g)
      (f := fun q : ℝ × ℂ => (Circle.exp q.1 : ℂ) - (L.symm q.2)⁻¹) _ ?_ (he.sub (hl.inv hy))
    simpa only [L.symm_apply_apply, inv_inv, sub_sub_cancel] using hg p.2
  · simp only [L.symm_apply_apply, inv_inv, sub_sub_cancel, hgv]

/-- If a knot and its parallel link twice, one of the twists by `2` and `-2` unlinks them. -/
theorem exists_twist_unlinked {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K)
    (hlk : (curveLinkingNumber (K 0) fun t => T 0 (t, 1)).natAbs = 2) :
    ∃ k : ℤ, (k = 2 ∨ k = -2) ∧
      linkingIntegral (fun t => T 0 (t, 0))
        (fun t => T 0 (t, Complex.exp (k * (t : ℂ) * Complex.I))) = 0 := by
  obtain ⟨e, he, -, hm, -⟩ := T.toSphere.exists_sign_frameDet_sphereLinkingNumber 0
  -- the linking numbers of the twists
  have hn : (T.corePair 0).linkingNumber 0 1 =
      curveLinkingNumber (K 0) fun t => T 0 (t, 1) := by
    rw [Link.linkingNumber, if_neg (by decide)]
    congr 1 <;> funext t <;> simp [Tube.corePair, ← T.core]
  have htwist : ∀ k : Fin 1 → ℤ, ((T.twist k).corePair 0).linkingNumber 0 1 =
      (curveLinkingNumber (K 0) fun t => T 0 (t, 1)) + e * k 0 := fun k => by
    have hs := T.toSphere.sphereLinkingNumber_corePair_twist k 0
    rw [← show ((T.twist k).corePair 0).toSphere = (T.toSphere.twist k).corePair 0 from
        Link.ext fun _ _ => rfl,
      ← show (T.corePair 0).toSphere = T.toSphere.corePair 0 from Link.ext fun _ _ => rfl,
      Link.sphereLinkingNumber_toSphere, Link.sphereLinkingNumber_toSphere, hm, hn] at hs
    exact hs
  obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, (k = 2 ∨ k = -2) ∧
      (curveLinkingNumber (K 0) fun t => T 0 (t, 1)) + e * k = 0 := by
    rcases Int.natAbs_eq (curveLinkingNumber (K 0) fun t => T 0 (t, 1)) with h | h <;>
      rw [hlk] at h <;> rcases he with rfl | rfl
    exacts [⟨-2, by omega⟩, ⟨2, by omega⟩, ⟨2, by omega⟩, ⟨-2, by omega⟩]
  refine ⟨k, hk, ?_⟩
  have h0 : linkingIntegral (((T.twist fun _ => k).corePair 0) 0)
      (((T.twist fun _ => k).corePair 0) 1) = 0 := by
    rw [Link.linkingIntegral_eq_four_pi_mul_linkingNumber _ (by decide), htwist, hk0]
    simp
  rw [← h0]
  congr 1 <;> funext t <;> exact congrArg (T 0) (Prod.ext rfl (by simp [Tube.twistMap]))

/-- **The tube of the boundary of a resolved point.** If the knot and its parallel link twice,
then for the identity or the conjugation `L` the curves `L ((e^{it} - u)⁻¹)` in the tube form a
tube with unlinked parallels. -/
theorem exists_inversion_tube {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K)
    (hlk : (curveLinkingNumber (K 0) fun t => T 0 (t, 1)).natAbs = 2) :
    ∃ (L : ℂ ≃ₗᵢ[ℝ] ℂ) (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T' : Tube K'),
      (∀ t v, T' 0 (t, v) = T 0 (t, L ((Circle.exp t : ℂ) - halfBall v)⁻¹)) ∧
        linkingIntegral (K' 0) (fun t => T' 0 (t, 1)) = 0 := by
  obtain ⟨k, hk, hk0⟩ := exists_twist_unlinked T hlk
  obtain ⟨L, hL⟩ : ∃ L : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ t : ℝ,
      L ((Circle.exp t : ℂ) * Circle.exp t)⁻¹ = Complex.exp (k * t * Complex.I) := by
    have e2 : ∀ t : ℝ, ((Circle.exp t : ℂ) * Circle.exp t)⁻¹ =
        Complex.exp ((-2 : ℤ) * (t : ℂ) * Complex.I) := fun t => by
      rw [Circle.coe_exp, ← Complex.exp_add, ← Complex.exp_neg]
      push_cast
      ring_nf
    rcases hk with rfl | rfl
    · refine ⟨Complex.conjLIE, fun t => ?_⟩
      rw [e2, Complex.conjLIE_apply, ← Complex.exp_conj]
      simp [map_ofNat]
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, e2⟩
  obtain ⟨K', T', hT'⟩ := exists_reparam_inversion T L
  refine ⟨L, K', T', hT', ?_⟩
  obtain ⟨r, hr, hr', hr1⟩ := exists_halfBall_one
  rw [← hk0]
  refine Eq.trans ?_ ((linkingIntegral_inversion T L hr hr').trans ?_)
  · congr 1 <;> funext t
    · rw [← T'.core, hT', halfBall_zero, sub_zero]
    · rw [hT', hr1]
  · simp only [hL]

end FarTopology.Rank.Base

end
