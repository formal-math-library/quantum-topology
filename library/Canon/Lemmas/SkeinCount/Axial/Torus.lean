/-
The product of a torus with a line in ℂ³ as a brane.
-/
import Canon.Lemmas.SkeinCount.Axial.Brane
import Canon.Lemmas.SkeinCount.CylinderModel

/-!
# The torus brane

The threefold `{|z₁| = |z₂| = 1, y₃ = 0}` in `ℂ³` is Lagrangian. It is parametrised by the points
`x` of three-space for which the numbers `p = x₁ + i x₂` and `q = -log |p| + i x₃` are not zero, by
`x ↦ (p / |p|, q / |q|, log |q|)`.

## Main definitions

* `SkeinsOnBranes.Torus.brane`: this threefold as a brane.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Torus

open Flat (form form_apply)
open Cylinder (planar planar_apply)

/-- The second complex number of a point. -/
def second (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨-Real.log ‖planar x‖, x 2⟩

/-- The torus times the plane. -/
def chain : Set (Fin 3 → ℂ) :=
  {z | ‖z 0‖ = 1 ∧ ‖z 1‖ = 1}

/-- The parametrisation. -/
def toFun (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![(‖planar x‖⁻¹ : ℝ) • planar x, (‖second x‖⁻¹ : ℝ) • second x, ((Real.log ‖second x‖ : ℝ) : ℂ)]

/-- The second complex number of the point with the given image. -/
def secondInv (z : Fin 3 → ℂ) : ℂ :=
  Real.exp (z 2).re • z 1

/-- The first complex number of the point with the given image. -/
def firstInv (z : Fin 3 → ℂ) : ℂ :=
  Real.exp (-(secondInv z).re) • z 0

/-- The inverse of the parametrisation. -/
def invFun (z : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(firstInv z).re, (firstInv z).im, (secondInv z).im]

theorem continuousOn_second : ContinuousOn second {x | planar x ≠ 0} := by
  have h : second = fun x => ((-Real.log ‖planar x‖ : ℝ) : ℂ) + ((x 2 : ℝ) : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp [second]) (by simp [second])
  rw [h]
  refine ContinuousOn.add (Complex.continuous_ofReal.comp_continuousOn
    (ContinuousOn.log planar.continuous.norm.continuousOn fun x hx => norm_ne_zero_iff.2 hx).neg) ?_
  exact ((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mul
    continuous_const).continuousOn

/-- The domain of the parametrisation. -/
def space : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | planar x ≠ 0 ∧ second x ≠ 0}, continuousOn_second.isOpen_inter_preimage
    (isOpen_ne_fun planar.continuous continuous_const) isOpen_ne⟩

theorem contDiffAt_second {x : EuclideanSpace ℝ (Fin 3)} (hx : planar x ≠ 0) :
    ContDiffAt ℝ ∞ second x := by
  have h : second = fun x => ((-Real.log ‖planar x‖ : ℝ) : ℂ) + ((x 2 : ℝ) : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp [second]) (by simp [second])
  rw [h]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((planar.contDiff.contDiffAt.norm ℝ hx).log (norm_ne_zero_iff.2 hx)).neg).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt).mul contDiffAt_const)

theorem contDiffAt_toFun {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) :
    ContDiffAt ℝ ∞ toFun x := by
  obtain ⟨h1, h2⟩ := hx
  have hp : ContDiffAt ℝ ∞ planar x := planar.contDiff.contDiffAt
  have hq := contDiffAt_second h1
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact ((hp.norm ℝ h1).inv (norm_ne_zero_iff.2 h1)).smul hp
  · exact ((hq.norm ℝ h2).inv (norm_ne_zero_iff.2 h2)).smul hq
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hq.norm ℝ h2).log (norm_ne_zero_iff.2 h2))

theorem contDiff_secondInv : ContDiff ℝ ∞ secondInv :=
  (Real.contDiff_exp.comp (Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ (2 : Fin 3)))).smul
    (contDiff_apply ℝ ℂ (1 : Fin 3))

theorem contDiff_firstInv : ContDiff ℝ ∞ firstInv :=
  (Real.contDiff_exp.comp (Complex.reCLM.contDiff.comp contDiff_secondInv).neg).smul
    (contDiff_apply ℝ ℂ (0 : Fin 3))

theorem contDiff_invFun : ContDiff ℝ ∞ invFun := by
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · exact Complex.reCLM.contDiff.comp contDiff_firstInv
  · exact Complex.imCLM.contDiff.comp contDiff_firstInv
  · exact Complex.imCLM.contDiff.comp contDiff_secondInv

theorem planar_invFun (z : Fin 3 → ℂ) : planar (invFun z) = firstInv z := by
  rw [planar_apply]
  rfl

theorem second_invFun {z : Fin 3 → ℂ} (hz : z ∈ chain) : second (invFun z) = secondInv z := by
  refine Complex.ext ?_ rfl
  show -Real.log ‖planar (invFun z)‖ = _
  rw [planar_invFun, firstInv, norm_smul, hz.1, mul_one, Real.norm_eq_abs, Real.abs_exp,
    Real.log_exp, neg_neg]

theorem norm_firstInv {z : Fin 3 → ℂ} (hz : z ∈ chain) :
    ‖firstInv z‖ = Real.exp (-(secondInv z).re) := by
  rw [firstInv, norm_smul, hz.1, mul_one, Real.norm_eq_abs, Real.abs_exp]

theorem norm_secondInv {z : Fin 3 → ℂ} (hz : z ∈ chain) : ‖secondInv z‖ = Real.exp (z 2).re := by
  rw [secondInv, norm_smul, hz.2, mul_one, Real.norm_eq_abs, Real.abs_exp]

theorem invFun_mem {z : Fin 3 → ℂ} (hz : z ∈ chain) : invFun z ∈ space := by
  refine ⟨?_, ?_⟩
  · rw [planar_invFun, ← norm_ne_zero_iff, norm_firstInv hz]
    exact (Real.exp_pos _).ne'
  · rw [second_invFun hz, ← norm_ne_zero_iff, norm_secondInv hz]
    exact (Real.exp_pos _).ne'

theorem toFun_invFun {z : Fin 3 → ℂ} (hz : z ∈ chain) (h2 : (z 2).im = 0) :
    toFun (invFun z) = z := by
  funext k
  fin_cases k
  · show (‖planar (invFun z)‖⁻¹ : ℝ) • planar (invFun z) = z 0
    rw [planar_invFun, norm_firstInv hz, firstInv, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne',
      one_smul]
  · show (‖second (invFun z)‖⁻¹ : ℝ) • second (invFun z) = z 1
    rw [second_invFun hz, norm_secondInv hz, secondInv, smul_smul,
      inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
  · show ((Real.log ‖second (invFun z)‖ : ℝ) : ℂ) = z 2
    rw [second_invFun hz, norm_secondInv hz, Real.log_exp]
    exact Complex.ext rfl h2.symm

theorem toFun_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) : toFun x ∈ chain := by
  have h (z : ℂ) (hz : z ≠ 0) : ‖(‖z‖⁻¹ : ℝ) • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  exact ⟨h _ hx.1, h _ hx.2⟩

theorem invFun_toFun {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) : invFun (toFun x) = x := by
  have h1 : secondInv (toFun x) = second x := by
    show Real.exp (((Real.log ‖second x‖ : ℝ) : ℂ)).re • (‖second x‖⁻¹ : ℝ) • second x = second x
    rw [Complex.ofReal_re, Real.exp_log (norm_pos_iff.2 hx.2), smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hx.2), one_smul]
  have h2 : firstInv (toFun x) = planar x := by
    show Real.exp (-(secondInv (toFun x)).re) • (‖planar x‖⁻¹ : ℝ) • planar x = planar x
    rw [h1, show (second x).re = -Real.log ‖planar x‖ from rfl, neg_neg,
      Real.exp_log (norm_pos_iff.2 hx.1), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx.1),
      one_smul]
  rw [planar_apply] at h2
  ext k
  fin_cases k
  · exact congrArg Complex.re h2
  · exact congrArg Complex.im h2
  · exact congrArg Complex.im h1

/-- A curve of numbers of norm one is orthogonal to its derivative. -/
theorem inner_fderiv_eq_zero {F : EuclideanSpace ℝ (Fin 3) → ℂ} {x : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F x) (h1 : ∀ᶠ y in 𝓝 x, ‖F y‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    (F x).re * (fderiv ℝ F x v).re + (F x).im * (fderiv ℝ F x v).im = 0 := by
  have h2 := hF.hasFDerivAt.norm_sq
  have h3 : (fun y => ‖F y‖ ^ 2) =ᶠ[𝓝 x] fun _ => 1 := h1.mono fun y hy => by simp [hy]
  have h4 := DFunLike.congr_fun ((h3.hasFDerivAt_iff.1 h2).unique (hasFDerivAt_const _ _)) v
  simp [Complex.inner, mul_comm] at h4
  linarith

/-- Two vectors orthogonal to a number of norm one are parallel. -/
theorem area_eq_zero {c p q : ℂ} (hc : ‖c‖ = 1) (hp : c.re * p.re + c.im * p.im = 0)
    (hq : c.re * q.re + c.im * q.im = 0) : p.re * q.im - q.re * p.im = 0 := by
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hc, one_pow]
  linear_combination (p.re * q.im - q.re * p.im) * (-h1) + (c.re * q.im - c.im * q.re) * hp -
    (c.re * p.im - c.im * p.re) * hq

/-- The torus times the line is an axial Lagrangian. -/
theorem isAxial : Axial.IsAxial space chain toFun invFun where
  isClosed := (isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)
  add_mem z hz c := by simpa [chain] using hz
  contDiffAt _ hx := contDiffAt_toFun hx
  contDiff_inverse := contDiff_invFun
  inverse_add z t := by simp [invFun, firstInv, secondInv]
  apply_mem _ hx := toFun_mem hx
  im_apply x _ := Complex.ofReal_im _
  inverse_mem _ hz := invFun_mem hz
  inverse_apply _ hx := invFun_toFun hx
  apply_inverse _ hz h := toFun_invFun hz h
  form_eq_zero x hx v w := by
    have hd := (contDiffAt_toFun hx).differentiableAt (by simp)
    have hk (k : Fin 3) (v) : fderiv ℝ toFun x v k = fderiv ℝ (fun y => toFun y k) x v := by
      rw [fderiv_apply hd]
      rfl
    have hev : ∀ᶠ y in 𝓝 x, toFun y ∈ chain :=
      Filter.mem_of_superset (space.2.mem_nhds hx) fun y hy => toFun_mem hy
    have h01 (k : Fin 3) (h1 : ∀ᶠ y in 𝓝 x, ‖toFun y k‖ = 1) :
        (fderiv ℝ toFun x v k).re * (fderiv ℝ toFun x w k).im -
          (fderiv ℝ toFun x w k).re * (fderiv ℝ toFun x v k).im = 0 := by
      rw [hk, hk]
      exact area_eq_zero h1.self_of_nhds
        (inner_fderiv_eq_zero (differentiableAt_pi.1 hd k) h1 v)
        (inner_fderiv_eq_zero (differentiableAt_pi.1 hd k) h1 w)
    have h2 (v) : (fderiv ℝ toFun x v 2).im = 0 := by
      rw [hk]
      have h3 := Complex.imCLM.hasFDerivAt.comp x (differentiableAt_pi.1 hd 2).hasFDerivAt
      have h4 : Complex.imCLM ∘ (fun y => toFun y 2) = fun _ => (0 : ℝ) :=
        funext fun y => Complex.ofReal_im (Real.log ‖second y‖)
      rw [h4] at h3
      exact DFunLike.congr_fun (h3.unique (hasFDerivAt_const _ _)) v
    rw [form_apply, Fin.sum_univ_three, h01 0 (hev.mono fun y hy => hy.1),
      h01 1 (hev.mono fun y hy => hy.2), h2, h2]
    ring

/-- The point of the torus with the given angles and height. -/
def angles (x : Fin 3 → ℝ) : Fin 3 → ℂ :=
  ![Complex.exp (x 0 * Complex.I), Complex.exp (x 1 * Complex.I), (x 2 : ℂ)]

theorem angles_mem (x : Fin 3 → ℝ) : angles x ∈ chain :=
  ⟨Complex.norm_exp_ofReal_mul_I _, Complex.norm_exp_ofReal_mul_I _⟩

instance : ConnectedSpace space := by
  have hc : Continuous angles := continuous_pi fun k => by
    fin_cases k <;> simp [angles] <;> fun_prop
  refine Function.Surjective.connectedSpace (f := fun x : Fin 3 → ℝ =>
    (⟨invFun (angles x), invFun_mem (angles_mem x)⟩ : space)) (fun y => ?_)
      ((contDiff_invFun.continuous.comp hc).subtype_mk _)
  have h := toFun_mem y.2
  have hk {c : ℂ} (hc : ‖c‖ = 1) : Complex.exp ((c.arg : ℂ) * Complex.I) = c := by
    simpa [hc] using Complex.norm_mul_exp_arg_mul_I c
  refine ⟨![(toFun y 0).arg, (toFun y 1).arg, (toFun y 2).re], Subtype.ext ?_⟩
  refine Eq.trans (congrArg invFun (funext fun k => ?_)) (invFun_toFun y.2)
  fin_cases k
  · exact hk h.1
  · exact hk h.2
  · exact Complex.ext rfl (Complex.ofReal_im _).symm

/-- The brane. -/
def brane : RadialBraneFamily (fun _ : ℝ => Flat.symplectic) (𝓡 3) space :=
  isAxial.brane

end SkeinsOnBranes.Torus
