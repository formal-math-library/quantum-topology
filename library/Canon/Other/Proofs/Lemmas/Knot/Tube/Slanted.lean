import Canon.Other.Proofs.Lemmas.Knot.SmoothTube
import Canon.Other.Proofs.Manifold.SmoothTube
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tubes with slanted slices

Let a field of normals along a closed curve in space make an acute angle with the velocity, and let
the planes normal to it at the points of the curve be disjoint within distance `R` of these points.
If the planes also advance there, their round discs of radius `R` are the discs of a smooth tube.

## Main results

* `Canon.exists_slantedTube`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The squeeze of the plane onto a disc has injective differential. -/
theorem injective_fderiv_univBall {R : ℝ} (hR : 0 < R) (w : ℂ) :
    Function.Injective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) R) w) := by
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) R with hb
  have hm : b w ∈ Metric.ball (0 : ℂ) R :=
    OpenPartialHomeomorph.univBall_target (0 : ℂ) hR ▸ b.map_source (by simp [hb])
  have hs : DifferentiableAt ℝ b.symm (b w) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hm)).differentiableAt one_ne_zero
  have h := fderiv_comp w hs
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable one_ne_zero w)
  rw [show (b.symm : ℂ → ℂ) ∘ b = id from funext fun x => b.left_inv (by simp [hb]),
    fderiv_id] at h
  intro x y hxy
  exact (congrArg (fun T => T x) h).trans ((congrArg _ hxy).trans (congrArg (fun T => T y) h).symm)

/-- The cross product is normal to its factors. -/
private theorem inner_normalVector (a b : E) :
    ⟪normalVector a b, a⟫ = 0 ∧ ⟪normalVector a b, b⟫ = 0 := by
  constructor <;>
    (simp [normalVector, cross_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring)

/-- The cross product of independent vectors does not vanish. -/
private theorem normalVector_ne_zero {a b : E} (ha : a ≠ 0) (hb : ∀ c : ℝ, b ≠ c • a) :
    normalVector a b ≠ 0 := fun h =>
  one_ne_zero (frame_independent ha hb (a := 0) (b := 0) (c := 1) (by simp [h])).2.2

/-- A unit normal of `m` and `v`. -/
private def side (v m : E) : E := ‖normalVector m v‖⁻¹ • normalVector m v

/-- A unit normal of `m` and the first one. -/
private def up (v m : E) : E := ‖normalVector m (side v m)‖⁻¹ • normalVector m (side v m)

/-- Two unit normals of `m`, normal to each other. -/
private theorem frame_facts {v m : E} (hm : m ≠ 0) (hv : ∀ c : ℝ, v ≠ c • m) :
    normalVector m (side v m) ≠ 0 ∧ ‖side v m‖ = 1 ∧ ‖up v m‖ = 1 ∧ ⟪side v m, m⟫ = 0 ∧
      ⟪up v m, m⟫ = 0 ∧ ⟪side v m, up v m⟫ = 0 := by
  have h0 := normalVector_ne_zero hm hv
  have hs : ‖side v m‖ = 1 := norm_smul_inv_norm h0
  have hsm : ⟪side v m, m⟫ = 0 := by
    rw [side, real_inner_smul_left, (inner_normalVector m v).1, mul_zero]
  have h1 : normalVector m (side v m) ≠ 0 := normalVector_ne_zero hm fun c e => by
    have : c * ⟪m, m⟫ = 0 := by rw [← real_inner_smul_left, ← e, hsm]
    rw [(mul_eq_zero.1 this).resolve_right (inner_self_ne_zero.2 hm), zero_smul] at e
    simp [e] at hs
  refine ⟨h1, hs, norm_smul_inv_norm h1, hsm, ?_, ?_⟩
  · rw [up, real_inner_smul_left, (inner_normalVector m _).1, mul_zero]
  · rw [real_inner_comm, up, real_inner_smul_left, (inner_normalVector m _).2, mul_zero]

/-- The vector of a complex number in the frame. -/
private def slant (v m : E) (z : ℂ) : E := z.re • side v m + z.im • up v m

private theorem inner_slant {v m : E} (hm : m ≠ 0) (hv : ∀ c : ℝ, v ≠ c • m) (z : ℂ) :
    ⟪slant v m z, m⟫ = 0 := by
  obtain ⟨-, -, -, h1, h2, -⟩ := frame_facts hm hv
  simp [slant, inner_add_left, real_inner_smul_left, h1, h2]

private theorem norm_slant {v m : E} (hm : m ≠ 0) (hv : ∀ c : ℝ, v ≠ c • m) (z : ℂ) :
    ‖slant v m z‖ = ‖z‖ := by
  obtain ⟨-, hs, hu, -, -, hsu⟩ := frame_facts hm hv
  have h : ⟪slant v m z, slant v m z⟫ = z.re * z.re + z.im * z.im := by
    simp only [slant, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hsu, real_inner_comm (side v m) (up v m)]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hs, hu]
    ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, h,
    Complex.sq_norm, Complex.normSq_apply]

private theorem exists_slant_eq {v m : E} (hm : m ≠ 0) (hv : ∀ c : ℝ, v ≠ c • m) {y : E}
    (hy : ⟪y, m⟫ = 0) : ∃ z, slant v m z = y := by
  let L : ℝ × ℂ →ₗ[ℝ] E :=
    { toFun := fun p => p.1 • m + slant v m p.2
      map_add' := fun p q => by
        simp only [slant, Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
        module
      map_smul' := fun r p => by
        simp [slant]
        module }
  have hi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
    change p.1 • m + slant v m p.2 = 0 at hp
    have h1 : p.1 = 0 := by
      have e := congrArg (fun x => ⟪x, m⟫) hp
      simp only [inner_add_left, real_inner_smul_left, inner_slant hm hv, add_zero,
        inner_zero_left] at e
      exact (mul_eq_zero.1 e).resolve_right (inner_self_ne_zero.2 hm)
    rw [h1, zero_smul, zero_add] at hp
    refine Prod.ext h1 (norm_eq_zero.1 ?_)
    rw [← norm_slant hm hv, hp, norm_zero]
  obtain ⟨⟨r, z⟩, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by simp [Complex.finrank_real_complex])).1 hi y
  change r • m + slant v m z = y at hz
  refine ⟨z, ?_⟩
  have e := congrArg (fun x => ⟪x, m⟫) hz
  simp only [inner_add_left, real_inner_smul_left, inner_slant hm hv, add_zero, hy] at e
  rwa [(mul_eq_zero.1 e).resolve_right (inner_self_ne_zero.2 hm), zero_smul, zero_add] at hz

variable {T R : ℝ} {C M : ℝ → E} {v : E}

/-- The squeeze of the plane onto a disc keeps the rays, and thinner points go nearer. -/
private theorem univBall_ray (hR : 0 < R) (w : ℂ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∃ l ∈ Ico (0 : ℝ) 1, OpenPartialHomeomorph.univBall (0 : ℂ) R (r • w) =
      l • OpenPartialHomeomorph.univBall (0 : ℂ) R w := by
  have hb : ∀ z, OpenPartialHomeomorph.univBall (0 : ℂ) R z = (R * (√(1 + ‖z‖ ^ 2))⁻¹) • z :=
    fun z => by
      rw [OpenPartialHomeomorph.univBall, dif_pos hR]
      simp [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall, mul_smul]
  set a := √(1 + ‖w‖ ^ 2)
  set a' := √(1 + ‖r • w‖ ^ 2)
  have ha : 0 < a := by positivity
  have ha' : 0 < a' := by positivity
  have key : r * a < a' := by
    refine lt_sqrt_of_sq_lt ?_
    rw [mul_pow, sq_sqrt (by positivity), norm_smul, Real.norm_of_nonneg hr.1]
    nlinarith [hr.1, hr.2]
  refine ⟨r * a / a', ⟨div_nonneg (mul_nonneg hr.1 ha.le) ha'.le, (div_lt_one ha').2 key⟩, ?_⟩
  rw [hb, hb, smul_smul, smul_smul]
  congr 1
  change R * a'⁻¹ * r = r * a / a' * (R * a⁻¹)
  field_simp

/-- The discs of radius `R` normal to a field of normals along a closed curve are the discs of a
smooth tube, if they are disjoint and advance. -/
theorem exists_slantedTube (hT : 0 < T) (hR : 0 < R) (hC : ContDiff ℝ ∞ C) (hM : ContDiff ℝ ∞ M)
    (hCp : Function.Periodic C T) (hMp : Function.Periodic M T)
    (hv : ∀ s, ∀ c : ℝ, v ≠ c • M s)
    (hgrow : ∀ y s, ‖y - C s‖ < R → ⟪y - C s, deriv M s⟫ < ⟪deriv C s, M s⟫)
    (huniq : ∀ y s t, ‖y - C s‖ < R → ‖y - C t‖ < R → ⟪y - C s, M s⟫ = 0 →
      ⟪y - C t, M t⟫ = 0 → ∃ n : ℤ, t = s + n * T) :
    ∃ f : Circle × ℂ → E, IsOpenEmbedding f ∧
      IsSmoothTube (fun p : SolidTorus => toSphereThree (f (p.1, p.2))) ∧
      (∀ t, f (Circle.exp (2 * π * t), 0) = C (T * t)) ∧
      (∀ y s, ‖y - C s‖ < R → ⟪y - C s, M s⟫ = 0 → y ∈ range f) ∧
      ∀ t w, ‖f (Circle.exp (2 * π * t), w) - C (T * t)‖ < R ∧
        ⟪f (Circle.exp (2 * π * t), w) - C (T * t), M (T * t)⟫ = 0 ∧
        ∀ r ∈ Ico (0 : ℝ) 1, ∃ l ∈ Ico (0 : ℝ) 1, f (Circle.exp (2 * π * t), r • w) =
          C (T * t) + l • (f (Circle.exp (2 * π * t), w) - C (T * t)) := by
  have hM0 : ∀ s, M s ≠ 0 := fun s h0 => by
    simpa [h0] using hgrow (C s) s (by simpa using hR)
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) R with hb
  let g : ℝ × ℂ → E := fun a => C (T * a.1) + slant v (M (T * a.1)) (b a.2)
  have hbR : ∀ w, ‖b w‖ < R := fun w => by
    have h := b.map_source (x := w) (by simp [hb])
    rw [hb, OpenPartialHomeomorph.univBall_target (0 : ℂ) hR] at h
    simpa [hb] using h
  have hgC : ∀ a, g a - C (T * a.1) = slant v (M (T * a.1)) (b a.2) := fun a => add_sub_cancel_left _ _
  have hgn : ∀ a, ‖g a - C (T * a.1)‖ < R := fun a => by
    rw [hgC, norm_slant (hM0 _) (hv _)]; exact hbR _
  have hgi : ∀ a, ⟪g a - C (T * a.1), M (T * a.1)⟫ = 0 := fun a => by
    rw [hgC]; exact inner_slant (hM0 _) (hv _) _
  have hgs : ContDiff ℝ ∞ g := by
    have hs : ContDiff ℝ ∞ fun a : ℝ × ℂ => T * a.1 := contDiff_const.mul contDiff_fst
    have hMs : ContDiff ℝ ∞ fun a : ℝ × ℂ => M (T * a.1) := hM.comp hs
    have hcross : ∀ x y : ℝ × ℂ → E, ContDiff ℝ ∞ x → ContDiff ℝ ∞ y →
        ContDiff ℝ ∞ fun a => normalVector (x a) (y a) := fun x y hx hy => by
      refine contDiff_euclidean.2 fun i => ?_
      have hx' := contDiff_euclidean.1 hx
      have hy' := contDiff_euclidean.1 hy
      fin_cases i <;> simp [normalVector, cross_apply]
      · exact ((hx' 1).mul (hy' 2)).sub ((hx' 2).mul (hy' 1))
      · exact ((hx' 2).mul (hy' 0)).sub ((hx' 0).mul (hy' 2))
      · exact ((hx' 0).mul (hy' 1)).sub ((hx' 1).mul (hy' 0))
    have hunit : ∀ x : ℝ × ℂ → E, ContDiff ℝ ∞ x → (∀ a, x a ≠ 0) →
        ContDiff ℝ ∞ fun a => ‖x a‖⁻¹ • x a := fun x hx h0 =>
      ((hx.norm ℝ h0).inv fun a => norm_ne_zero_iff.2 (h0 a)).smul hx
    have hside : ContDiff ℝ ∞ fun a : ℝ × ℂ => side v (M (T * a.1)) :=
      hunit _ (hcross _ _ hMs contDiff_const) fun a => normalVector_ne_zero (hM0 _) (hv _)
    have hup : ContDiff ℝ ∞ fun a : ℝ × ℂ => up v (M (T * a.1)) :=
      hunit _ (hcross _ _ hMs hside) fun a => (frame_facts (hM0 _) (hv _)).1
    have hbs : ContDiff ℝ ∞ fun a : ℝ × ℂ => b a.2 :=
      OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd
    exact (hC.comp hs).add (((Complex.reCLM.contDiff.comp hbs).smul hside).add
      ((Complex.imCLM.contDiff.comp hbs).smul hup))
  have hgper : ∀ t w (n : ℤ), g (t + n, w) = g (t, w) := fun t w n => by
    simp only [g]
    rw [mul_add, mul_comm T n, hCp.int_mul n, hMp.int_mul n]
  have hgeq : ∀ a a', g a = g a' → a.2 = a'.2 ∧ ∃ n : ℤ, a'.1 = a.1 + n := fun a a' e => by
    obtain ⟨n, hn⟩ := huniq (g a) (T * a.1) (T * a'.1) (hgn a) (e ▸ hgn a') (hgi a) (e ▸ hgi a')
    have hn' : a'.1 = a.1 + n := mul_left_cancel₀ hT.ne' (by rw [hn]; ring)
    refine ⟨?_, n, hn'⟩
    rw [show a' = (a.1 + n, a'.2) from Prod.ext hn' rfl, hgper] at e
    have h := add_left_cancel e
    have : slant v (M (T * a.1)) (b a.2 - b a'.2) = 0 := by
      rw [← sub_eq_zero] at h
      rw [← h]
      simp only [slant, Complex.sub_re, Complex.sub_im]
      module
    have h0 := norm_slant (hM0 (T * a.1)) (hv (T * a.1)) (b a.2 - b a'.2)
    rw [this, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h0
    exact b.injOn (by simp [hb]) (by simp [hb]) h0
  have hgd : ∀ a, Function.Injective (fderiv ℝ g a) := fun a => by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have hd := ((hgs.differentiable (by simp)) a).hasFDerivAt
    have hs : HasFDerivAt (fun p : ℝ × ℂ => T * p.1) (T • ContinuousLinearMap.fst ℝ ℝ ℂ) a :=
      hasFDerivAt_fst.const_mul T
    have hC' := ((hC.differentiable (by simp) (T * a.1)).hasDerivAt.hasFDerivAt).comp a hs
    have hM' := ((hM.differentiable (by simp) (T * a.1)).hasDerivAt.hasFDerivAt).comp a hs
    have hφ : HasFDerivAt (fun p : ℝ × ℂ => ⟪g p - C (T * p.1), M (T * p.1)⟫)
        (0 : ℝ × ℂ →L[ℝ] ℝ) a :=
      (hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq (.of_eq (funext hgi))
    have e := congrArg (fun L => L x) (((hd.fun_sub hC').inner ℝ hM').unique hφ)
    simp [hx, inner_smul_left, inner_smul_right, ContinuousLinearMap.toSpanSingleton_apply] at e
    have hx1 : x.1 = 0 := by
      have hlt := hgrow (g a) _ (hgn a)
      have e' : T * x.1 *
          (⟪g a - C (T * a.1), deriv M (T * a.1)⟫ - ⟪deriv C (T * a.1), M (T * a.1)⟫) = 0 := by
        linear_combination e
      rcases mul_eq_zero.1 e' with h | h
      · exact (mul_eq_zero.1 h).resolve_left hT.ne'
      · linarith
    refine Prod.ext hx1 ?_
    have hw : HasFDerivAt (fun w : ℂ => g (a.1, w))
        ((fderiv ℝ g a).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) a.2 :=
      HasFDerivAt.comp (f := fun w : ℂ => (a.1, w)) a.2 hd (hasFDerivAt_prodMk_right a.1 a.2)
    let L : ℂ →L[ℝ] E := Complex.reCLM.smulRight (side v (M (T * a.1))) +
      Complex.imCLM.smulRight (up v (M (T * a.1)))
    have hw' : HasFDerivAt (fun w : ℂ => g (a.1, w)) (L.comp (fderiv ℝ b a.2)) a.2 :=
      ((L.hasFDerivAt.comp a.2 ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable
        one_ne_zero a.2).hasFDerivAt).const_add (C (T * a.1))).congr_of_eventuallyEq
        (.of_eq (funext fun w => by simp [g, L, slant]; rfl))
    have e2 := congrArg (fun L => L x.2) (hw.unique hw')
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at e2
    rw [show ((0 : ℝ), x.2) = x from Prod.ext hx1.symm rfl, hx] at e2
    refine injective_fderiv_univBall hR a.2 ?_
    rw [Prod.snd_zero, map_zero, ← norm_eq_zero, ← norm_slant (hM0 (T * a.1)) (hv _)]
    exact norm_eq_zero.2 (e2.symm.trans rfl)
  let q : ℝ × ℂ → Circle × ℂ := fun a => (Circle.exp (2 * π * a.1), a.2)
  have hqo : IsOpenMap q := (isLocalHomeomorph_circleExp.isOpenMap.comp
    (Homeomorph.mulLeft₀ (2 * π) (by positivity)).isOpenMap).prodMap IsOpenMap.id
  have hqc : Continuous q := by fun_prop
  have hqs : Function.Surjective q := fun p =>
    ⟨((p.1 : ℂ).arg / (2 * π), p.2),
      Prod.ext (by simp [q, mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]) rfl⟩
  let f : Circle × ℂ → E := fun p => g (Function.surjInv hqs p)
  have hfq : ∀ a, f (q a) = g a := fun a => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Function.surjInv_eq hqs (q a))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    show g (Function.surjInv hqs (q a)) = g a
    rw [show Function.surjInv hqs (q a) = (a.1 + n, a.2) from Prod.ext
      (mul_left_cancel₀ two_pi_pos.ne' (by rw [hn]; ring)) h2, hgper]
  have hgo : IsOpenMap g := isOpenMap_iff_nhds_le.2 fun a => by
    let e : (ℝ × ℂ) ≃L[ℝ] E := (LinearMap.linearEquivOfInjective (fderiv ℝ g a).toLinearMap (hgd a)
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
    exact (((hgs.contDiffAt (x := a)).hasStrictFDerivAt (by simp)).congr_fderiv
      (show fderiv ℝ g a = (e : ℝ × ℂ →L[ℝ] E) by ext <;> rfl)).map_nhds_eq_of_equiv.ge
  have hfe : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ((hqo.isQuotientMap hqc hqs).continuous_iff.2
      (hgs.continuous.congr fun a => (hfq a).symm)) (fun p p' e => ?_) fun s hs => ?_
    · obtain ⟨a, rfl⟩ := hqs p
      obtain ⟨a', rfl⟩ := hqs p'
      rw [hfq, hfq] at e
      obtain ⟨h2, n, h1⟩ := hgeq a a' e
      refine Prod.ext (Circle.exp_eq_exp.2 ⟨-n, ?_⟩) h2
      rw [h1]; push_cast; ring
    · rw [← image_preimage_eq s hqs, ← image_comp, show f ∘ q = g from funext hfq]
      exact hgo _ (hs.preimage hqc)
  obtain ⟨hfs, hfd⟩ := contMDiff_toSphereThree_comp_of_lift hgs hfq hgd
  refine ⟨f, hfe, ⟨_, isOpenEmbedding_toSphereThree.comp hfe, hfs, hfd, fun _ => rfl⟩,
    fun t => ?_, fun y s hy hi => ?_, fun t w => ?_⟩
  · refine (hfq (t, 0)).trans ?_
    simp [g, b, slant]
  · obtain ⟨z, hz⟩ := exists_slant_eq (hM0 s) (hv s) hi
    obtain ⟨w, -, hw⟩ : z ∈ b '' b.source := by
      rw [b.image_source_eq_target, hb, OpenPartialHomeomorph.univBall_target (0 : ℂ) hR]
      simpa [← norm_slant (hM0 s) (hv s), hz] using hy
    refine ⟨q (s / T, w), (hfq _).trans ?_⟩
    simp only [g, mul_div_cancel₀ _ hT.ne', hw, hz, add_sub_cancel]
  · rw [show f (Circle.exp (2 * π * t), w) = g (t, w) from hfq (t, w)]
    refine ⟨hgn (t, w), hgi (t, w), fun r hr => ?_⟩
    obtain ⟨l, hl, e⟩ := univBall_ray hR w hr
    refine ⟨l, hl, ?_⟩
    rw [show f (Circle.exp (2 * π * t), r • w) = g (t, r • w) from hfq (t, r • w), hgC (t, w)]
    simp only [g, slant, hb]
    rw [e]
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    module

end Canon

end
