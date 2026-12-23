/-
The thickened torus as the complement of the core of the open solid torus.
-/
import Canon.Lemmas.Skein.AnnulusPowerBasis
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.Torus.Covering

/-!
# The shell of the open solid torus

The open solid torus is the thickened annulus `(Circle × ℝ) × ℝ`, a circle times a plane; its
core is the circle `Circle × 0`.  The map `Skein.Lens.shell` sends the point `((l, m), t)` of the
thickened torus to the point `(l, e^t · conj m)` of the solid torus, the plane being the complex
line: the thickened torus is the complement of the core.  The curve `l = 1` of the torus, of
slope `(0, 1)`, is a meridian of the solid torus, the curve `m = 1`, of slope `(1, 0)`, is a
longitude, and the levels `t → -∞` shrink to the core.

The shell is smooth, injective and orientation-preserving, and its range is the complement of
the core.  Orientation is read in the coverings `Skein.Lens.torusCover` and
`Skein.Lens.solidCover` of the thickened torus and of the solid torus by `ℝ³`, in which the
shell is the map `(x, y, z) ↦ (x, e^z cos y, -e^z sin y)`.

## Main definitions and results

* `Skein.Lens.shell`, `Skein.Lens.contMDiff_shell`, `Skein.Lens.injective_shell`,
  `Skein.Lens.preserves_shell`, `Skein.Lens.range_shell`.
* `Skein.Lens.torusCover`, `Skein.Lens.solidCover c`: the coverings
  `p ↦ ((e^{i p 0}, e^{i p 1}), p 2)` and `p ↦ ((e^{i c p 0}, p 1), p 2)`, which preserve
  orientation (for `c > 0`) and have smooth local sections.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

/-! ### The coverings by `ℝ³` -/

/-- The covering `p ↦ ((e^{i p 0}, e^{i p 1}), p 2)` of the thickened torus by `ℝ³`. -/
def torusCover (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  (Prod.map Circle.exp Circle.exp (1 * p 0 + 0 * p 1, 0 * p 0 + 1 * p 1), p 2)

/-- The covering of the thickened torus in plain terms. -/
theorem torusCover_apply (p : EuclideanSpace ℝ (Fin 3)) :
    torusCover p = ((Circle.exp (p 0), Circle.exp (p 1)), p 2) := by
  simp [torusCover]

/-- The covering of the thickened torus by `ℝ³` is smooth. -/
theorem contMDiff_torusCover :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ torusCover := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => 1 * p 0 + 0 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => 0 * p 0 + 1 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 2) :=
    ContDiff.contMDiff (by fun_prop)
  exact ((contMDiff_circleExp.comp h0).prodMk (contMDiff_circleExp.comp h1)).prodMk h2

/-- The covering of the thickened torus by `ℝ³` preserves orientation. -/
theorem preserves_torusCover :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation Surface.torusOrientation)
      torusCover :=
  Skein.preserves_planeChart_linear (o := Surface.torusOrientation)
    (ψ := Prod.map Circle.exp Circle.exp) (fun q => Manifold.mdifferentiableAt_torusCover q)
    Surface.preserves_torusCover (a := 1) (b := 0) (c := 0) (d := 1) (by norm_num)

/-- The covering of the thickened torus by `ℝ³` is onto. -/
theorem surjective_torusCover : Surjective torusCover := by
  rintro ⟨⟨l, m⟩, t⟩
  obtain ⟨x, rfl⟩ := Circle.exp_surjective l
  obtain ⟨y, rfl⟩ := Circle.exp_surjective m
  exact ⟨!₂[x, y, t], by simp [torusCover_apply]⟩

/-- The covering `p ↦ ((e^{i c p 0}, p 1), p 2)` of the open solid torus by `ℝ³`. -/
def solidCover (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : (Circle × ℝ) × ℝ :=
  (Prod.map Circle.exp (id : ℝ → ℝ) (c * p 0 + 0 * p 1, 0 * p 0 + 1 * p 1), p 2)

/-- The covering of the solid torus in plain terms. -/
theorem solidCover_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    solidCover c p = ((Circle.exp (c * p 0), p 1), p 2) := by
  simp [solidCover]

/-- The covering of the solid torus by `ℝ³` is smooth. -/
theorem contMDiff_solidCover (c : ℝ) :
    ContMDiff (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (solidCover c) := by
  have h0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => c * p 0 + 0 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) => 0 * p 0 + 1 * p 1) :=
    ContDiff.contMDiff (by fun_prop)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p : EuclideanSpace ℝ (Fin 3) => p 2) :=
    ContDiff.contMDiff (by fun_prop)
  exact ((contMDiff_circleExp.comp h0).prodMk h1).prodMk h2

/-- The map `(s, t) ↦ (e^{i s}, t)` of the plane onto the annulus is differentiable. -/
theorem mdifferentiable_annulusCover :
    MDifferentiable (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (Prod.map Circle.exp (id : ℝ → ℝ)) := fun q =>
  (Manifold.mdifferentiableAt_circleExp q.1).prodMap mdifferentiableAt_id

/-- The map `(s, t) ↦ (e^{i s}, t)` of the plane onto the annulus preserves orientation. -/
theorem preserves_annulusCover :
    (Manifold3.realLine.prod Manifold3.realLine).Preserves annulusOrientation
      (Prod.map Circle.exp (id : ℝ → ℝ)) :=
  Manifold.Orientation.Preserves.prodMap Surface.preserves_circleExp
    (fun t => Manifold.Orientation.preservesAt_id Manifold3.realLine t)
    (fun s => Manifold.mdifferentiableAt_circleExp s) mdifferentiable_id

/-- The covering of the solid torus by `ℝ³` preserves orientation, for `c > 0`. -/
theorem preserves_solidCover {c : ℝ} (hc : 0 < c) :
    (Manifold.Orientation.euclidean 3).Preserves (thickenedOrientation annulusOrientation)
      (solidCover c) :=
  Skein.preserves_planeChart_linear (o := annulusOrientation)
    (ψ := Prod.map Circle.exp (id : ℝ → ℝ)) mdifferentiable_annulusCover
    preserves_annulusCover (a := c) (b := 0) (c := 0) (d := 1) (by linarith)

/-- The covering of the solid torus by `ℝ³` has a section through every point that is smooth
at that point, for `c ≠ 0`. -/
theorem hasSmoothSections_solidCover {c : ℝ} (hc : c ≠ 0) :
    SmoothCover.HasSmoothSections (𝓡 3) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (solidCover c) := by
  rintro ⟨⟨l₀, v₀⟩, u₀⟩
  refine ⟨fun x => !₂[Manifold.circleSection l₀ x.1.1 / c, x.1.2, x.2], ?_, ?_⟩
  · rintro ⟨⟨l, v⟩, u⟩
    rw [solidCover_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_div_cancel₀ _ hc, Manifold.circleExp_circleSection]
  · have hl : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun x : (Circle × ℝ) × ℝ => Manifold.circleSection l₀ x.1.1) ((l₀, v₀), u₀) :=
      ContMDiffAt.comp (x := ((l₀, v₀), u₀)) (Manifold.contMDiffAt_circleSection l₀)
        (contMDiffAt_fst.comp _ contMDiffAt_fst)
    have hv : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun x : (Circle × ℝ) × ℝ => x.1.2) ((l₀, v₀), u₀) :=
      contMDiffAt_snd.comp _ contMDiffAt_fst
    have hpi : ContMDiffAt (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        (fun x : (Circle × ℝ) × ℝ =>
          ![Manifold.circleSection l₀ x.1.1 / c, x.1.2, x.2]) ((l₀, v₀), u₀) := by
      refine contMDiffAt_pi_space.2 fun i => ?_
      fin_cases i
      · exact hl.div_const c
      · exact hv
      · exact contMDiffAt_snd
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp _ hpi

/-! ### The shell -/

/-- The shell of the open solid torus: the point `((l, m), t)` of the thickened torus goes to
the point `(l, e^t · conj m)` of the circle times the plane, the plane being the complex line.
Its range is the complement of the core circle `Circle × 0`. -/
def shell (x : (Circle × Circle) × ℝ) : (Circle × ℝ) × ℝ :=
  ((x.1.1, Real.exp x.2 * (x.1.2 : ℂ).re), -(Real.exp x.2 * (x.1.2 : ℂ).im))

/-- The shell in angular coordinates. -/
theorem shell_exp (θ φ t : ℝ) :
    shell ((Circle.exp θ, Circle.exp φ), t) =
      ((Circle.exp θ, Real.exp t * Real.cos φ), -(Real.exp t * Real.sin φ)) := by
  simp [shell, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The shell is smooth. -/
theorem contMDiff_shell :
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      shell := by
  have ht : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => Real.exp q.2) :=
    Real.contDiff_exp.contMDiff.comp contMDiff_snd
  have hb : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ)) :=
    PlanarDomain.contMDiff_coe_circle.comp (contMDiff_snd.comp contMDiff_fst)
  have hbre : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ).re) :=
    Complex.reCLM.contDiff.contMDiff.comp hb
  have hbim : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : (Circle × Circle) × ℝ => (q.1.2 : ℂ).im) :=
    Complex.imCLM.contDiff.contMDiff.comp hb
  exact ((contMDiff_fst.comp contMDiff_fst).prodMk (ht.mul hbre)).prodMk (ht.mul hbim).neg

/-- The point of the plane of the solid torus under a point of the thickened torus. -/
theorem shell_plane (x : (Circle × Circle) × ℝ) :
    ((⟨(shell x).1.2, (shell x).2⟩ : ℂ)) = (Real.exp x.2 : ℂ) * (starRingEnd ℂ) (x.1.2 : ℂ) := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.conj_re]
    rfl
  · rw [Complex.im_ofReal_mul, Complex.conj_im, mul_neg]
    rfl

/-- The shell is injective. -/
theorem injective_shell : Injective shell := by
  rintro ⟨⟨l, m⟩, t⟩ ⟨⟨l', m'⟩, t'⟩ h
  have hl : l = l' := congrArg (fun y : (Circle × ℝ) × ℝ => y.1.1) h
  have hp : (Real.exp t : ℂ) * (starRingEnd ℂ) (m : ℂ) =
      (Real.exp t' : ℂ) * (starRingEnd ℂ) (m' : ℂ) := by
    rw [← shell_plane ((l, m), t), ← shell_plane ((l', m'), t'), h]
  have hn := congrArg (fun z : ℂ => ‖z‖) hp
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    RCLike.norm_conj, Circle.norm_coe, mul_one] at hn
  have ht : t = t' := Real.exp_injective hn
  subst ht
  have hE : (Real.exp t : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos t).ne'
  have hm : (m : ℂ) = (m' : ℂ) := (starRingEnd ℂ).injective (mul_left_cancel₀ hE hp)
  rw [hl, Circle.ext hm]

/-- The range of the shell is the complement of the core circle `Circle × 0` of the solid
torus. -/
theorem range_shell : range shell = {x : (Circle × ℝ) × ℝ | (x.1.2, x.2) ≠ (0, 0)} := by
  ext ⟨⟨l, v⟩, u⟩
  simp only [mem_range, mem_ofPred_eq, ne_eq, Prod.mk.injEq, not_and]
  constructor
  · rintro ⟨⟨⟨l', m⟩, t⟩, h⟩ hv hu
    have hp := shell_plane ((l', m), t)
    rw [h] at hp
    simp only [hv, hu] at hp
    have hE : (Real.exp t : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos t).ne'
    have hz : (⟨0, 0⟩ : ℂ) = 0 := rfl
    rw [hz] at hp
    rcases mul_eq_zero.1 hp.symm with h0 | h0
    · exact hE h0
    · exact Circle.coe_ne_zero m ((map_eq_zero _).1 h0)
  · intro hvu
    set ξ : ℂ := ⟨v, u⟩ with hξ
    have hξ0 : ξ ≠ 0 := by
      intro h0
      have h1 := congrArg Complex.re h0
      have h2 := congrArg Complex.im h0
      simp only [hξ, Complex.zero_re, Complex.zero_im] at h1 h2
      exact hvu h1 h2
    have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ0
    refine ⟨((l, (PlanarDomain.dir ξ)⁻¹), Real.log ‖ξ‖), ?_⟩
    have hp := shell_plane ((l, (PlanarDomain.dir ξ)⁻¹), Real.log ‖ξ‖)
    simp only [Real.exp_log hpos, Circle.coe_inv_eq_conj, starRingEnd_self_apply,
      PlanarDomain.norm_mul_dir hξ0] at hp
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · exact congrArg Complex.re hp
    · exact congrArg Complex.im hp

/-! ### Orientation -/

/-- The shell in the coordinates of the coverings: `(x, y, z) ↦ (x, e^z cos y, -e^z sin y)`. -/
def shellChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, Real.exp (p 2) * Real.cos (p 1), -(Real.exp (p 2) * Real.sin (p 1))]

/-- The first coordinate of the shell in coordinates. -/
theorem shellChart_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : shellChart p 0 = p 0 := by
  simp [shellChart]

/-- The second coordinate of the shell in coordinates. -/
theorem shellChart_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    shellChart p 1 = Real.exp (p 2) * Real.cos (p 1) := by
  simp [shellChart]

/-- The third coordinate of the shell in coordinates. -/
theorem shellChart_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    shellChart p 2 = -(Real.exp (p 2) * Real.sin (p 1)) := by
  simp [shellChart]

/-- The shell composed with the covering of the thickened torus is the covering of the solid
torus composed with the shell in coordinates. -/
theorem shell_comp_torusCover : shell ∘ torusCover = solidCover 1 ∘ shellChart := by
  funext p
  simp only [comp_apply, torusCover_apply, shell_exp, solidCover_apply, shellChart_apply_zero,
    shellChart_apply_one, shellChart_apply_two, one_mul]

/-- The shell in coordinates is smooth. -/
theorem contDiff_shellChart : ContDiff ℝ ∞ shellChart := by
  rw [contDiff_euclidean]
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hE : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => Real.exp (p 2) :=
    Real.contDiff_exp.comp h2
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, shellChart_apply_zero]
    exact h0
  · simp only [Fin.mk_one, shellChart_apply_one]
    exact hE.mul (Real.contDiff_cos.comp h1)
  · simp only [Fin.reduceFinMk, shellChart_apply_two]
    exact (hE.mul (Real.contDiff_sin.comp h1)).neg

/-- The matrix of the derivative of the shell in coordinates. -/
def shellJacobian (p : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
    0, -(Real.exp (p 2) * Real.sin (p 1)), Real.exp (p 2) * Real.cos (p 1);
    0, -(Real.exp (p 2) * Real.cos (p 1)), -(Real.exp (p 2) * Real.sin (p 1))]

/-- The determinant of the derivative of the shell in coordinates is positive. -/
theorem det_shellJacobian_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < (shellJacobian p).det := by
  have hE := Real.exp_pos (p 2)
  have h : (shellJacobian p).det = Real.exp (p 2) ^ 2 := by
    simp only [shellJacobian, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    have hcs := Real.sin_sq_add_cos_sq (p 1)
    linear_combination (Real.exp (p 2) ^ 2) * hcs
  rw [h]
  positivity

/-- The derivative of the shell in coordinates. -/
theorem hasFDerivAt_shellChart (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt shellChart (Matrix.toLpLin 2 2 (shellJacobian p)).toContinuousLinearMap p := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 0 : ℝ))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 1 : ℝ))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (x 2 : ℝ))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hE := h2.exp
  have hC := h1.cos
  have hS := h1.sin
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · simp only [Fin.zero_eta, shellChart_apply_zero]
    refine h0.congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  · simp only [Fin.mk_one, shellChart_apply_one]
    refine (hE.fun_mul hC).congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  · simp only [Fin.reduceFinMk, shellChart_apply_two]
    refine (hE.fun_mul hS).fun_neg.congr_fderiv ?_
    ext v
    simp [shellJacobian, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring

/-- The determinant of the derivative of the shell in coordinates is positive. -/
theorem det_fderiv_shellChart_pos (p : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ shellChart p).det := by
  rw [(hasFDerivAt_shellChart p).fderiv, ContinuousLinearMap.det]
  have : ((Matrix.toLpLin 2 2 (shellJacobian p)).toContinuousLinearMap :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (shellJacobian p) := rfl
  rw [this, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  exact det_shellJacobian_pos p

/-- The shell carries the orientation of the thickened torus to the orientation of the solid
torus. -/
theorem preserves_shell :
    (thickenedOrientation Surface.torusOrientation).Preserves
      (thickenedOrientation annulusOrientation) shell := by
  intro q
  obtain ⟨p, rfl⟩ := surjective_torusCover q
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_torusCover p) ?_
    (contMDiff_shell.mdifferentiableAt (by simp))
    (contMDiff_torusCover.mdifferentiableAt (by simp))
  rw [shell_comp_torusCover]
  exact Manifold.Orientation.PreservesAt.comp (preserves_solidCover one_pos (shellChart p))
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_shellChart_pos p))
    ((contMDiff_solidCover 1).mdifferentiableAt (by simp))
    (contDiff_shellChart.contMDiff.mdifferentiableAt (by simp))

end Skein.Lens
