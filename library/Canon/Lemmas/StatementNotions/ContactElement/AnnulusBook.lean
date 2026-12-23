/-
The open book of the product of the two-sphere and the circle with annular pages.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.CircleFlow
import Canon.Lemmas.StatementNotions.ContactElement.AnnulusForm

/-!
# The annulus open book of the product of the two-sphere and the circle

The poles of the sphere over all points of the circle are two circles, and the angle about the axis
through the poles fibres their complement by annuli.  The rotations about the axis turn the pages,
so the monodromy is the identity.

## Main definitions

* `StatementNotions.AnnulusBook.binding`, `StatementNotions.AnnulusBook.angle`: the open book.
* `StatementNotions.AnnulusBook.turn`: the rotations.

## Main results

* `StatementNotions.AnnulusBook.isSupportingOpenBook`: **the open book supports the contact form**.
-/

open scoped Manifold ContDiff
open Set Metric Module HeegaardFloer HeegaardFloer.SphereCircleModel

noncomputable section

namespace StatementNotions.AnnulusBook

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The coordinate `-x + i z` of the plane orthogonal to the axis. -/
def planar : E3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight (-1 : ℂ) +
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight Complex.I

/-- The angle about the axis. -/
def angle (p : Space) : ℂ := (‖planar p.1‖⁻¹ : ℝ) • planar p.1

/-- The coordinate of the plane. -/
theorem planar_apply (y : E3) : planar y = ⟨-y 0, y 2⟩ := by
  apply Complex.ext <;> simp [planar]

/-- The angle off the axis: it is smooth, of norm one, and its derivative is the form
`(z dx - x dz) / (x ^ 2 + z ^ 2)`. -/
theorem angle_spec {p : Space} (hp : planar p.1 ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ angle p ∧ ‖angle p‖ = 1 ∧ ∀ a : Fin 3 → ℝ,
      (starRingEnd ℂ (angle p) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) angle p
        (∑ k, (2 * a k) • frame k p))).im =
          (sphereCoords p 2 * a 0 - sphereCoords p 0 * a 2) / ‖planar p.1‖ ^ 2 := by
  have hn : ‖planar p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
  let G : E3 × ℂ → ℂ := fun y => ‖planar y.1‖⁻¹ • planar y.1
  have hN : ContDiffAt ℝ ∞ (fun y : E3 × ℂ => ‖planar y.1‖⁻¹) (embed p) :=
    ((contDiffAt_norm ℝ hp).comp (embed p)
      (f := fun y : E3 × ℂ => planar y.1) (by fun_prop)).inv hn
  have hG : ContDiffAt ℝ ∞ G (embed p) := hN.smul (by fun_prop)
  have he : angle = G ∘ embed := rfl
  refine ⟨he ▸ hG.contMDiffAt.comp p (contMDiff_embed p), ?_, fun a => ?_⟩
  · rw [angle, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hd : HasFDerivAt G _ (embed p) := (hN.differentiableAt (by simp)).hasFDerivAt.smul
    (planar.hasFDerivAt.comp (embed p) (hasFDerivAt_fst (𝕜 := ℝ) (p := embed p)))
  have hm : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) angle p (∑ k, (2 * a k) • frame k p) = fderiv ℝ G (embed p)
      (WithLp.toLp 2 fun i => a i - (∑ k, sphereCoords p k * a k) * sphereCoords p i,
        ((∑ k, sphereCoords p k * a k : ℝ) : ℂ) * Complex.I * (p.2 : ℂ)) := by
    rw [← mfderiv_embed, he, mfderiv_comp p (hG.differentiableAt (by simp)).mdifferentiableAt
      ((contMDiff_embed p).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  rw [hm, hd.fderiv]
  rw [planar_apply] at hn
  simp [angle, embed, planar_apply]
  field_simp
  ring

/-- The signs of the two poles. -/
def poleSign : Fin 2 → ℝ := ![1, -1]

/-- The point of the sphere over the point `w` of the plane, near a pole. -/
def cap (i : Fin 2) (w : ℂ) : E3 := (√(1 + ‖w‖ ^ 2))⁻¹ • !₂[-w.re, poleSign i, w.im]

/-- The square of a sign. -/
theorem poleSign_sq (i : Fin 2) : poleSign i ^ 2 = 1 := by
  fin_cases i <;> simp [poleSign]

/-- The caps lie on the sphere. -/
theorem norm_cap (i : Fin 2) (w : ℂ) : ‖cap i w‖ = 1 := by
  have h : 0 < 1 + ‖w‖ ^ 2 := by positivity
  have h1 : ‖(!₂[-w.re, poleSign i, w.im] : E3)‖ = √(1 + ‖w‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp [poleSign_sq, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [cap, norm_smul, h1, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']

/-- The solid tori about the circles over the poles. -/
def solidTorus (i : Fin 2) (p : ℝ × ℂ) : Space :=
  (⟨cap i p.2, mem_sphere_zero_iff_norm.2 (norm_cap i p.2)⟩, Circle.exp (-(poleSign i * p.1)))

/-- The caps are smooth. -/
theorem contDiff_cap (i : Fin 2) : ContDiff ℝ ∞ (cap i) := by
  refine ContDiff.smul (ContDiff.inv ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    fun w => by positivity) fun w => by positivity) (contDiff_euclidean.2 fun j => ?_)
  fin_cases j
  · exact Complex.reCLM.contDiff.neg
  · exact contDiff_const
  · exact Complex.imCLM.contDiff

/-- The solid tori are smooth. -/
theorem contMDiff_solidTorus (i : Fin 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (solidTorus i) :=
  contMDiff_ofProd.comp (ContMDiff.prodMk
    (((contDiff_cap i).comp_contMDiff contMDiff_snd).codRestrict_sphere _)
    (contMDiff_circleExp.comp ((contDiff_const.mul contDiff_id).neg.comp_contMDiff contMDiff_fst)))

/-- The plane coordinate of a cap, over its height, is the disc coordinate. -/
theorem planar_cap (i : Fin 2) (w : ℂ) :
    planar (cap i w) = ((√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) * w ∧
      cap i w 1 = (√(1 + ‖w‖ ^ 2))⁻¹ * poleSign i := by
  constructor
  · rw [planar_apply]
    apply Complex.ext <;> simp [cap]
  · simp [cap]

/-- The solid tori are immersed. -/
theorem mfderiv_solidTorus_injective (i : Fin 2) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (solidTorus i) p) := by
  have hT : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (solidTorus i) p :=
    (contMDiff_solidTorus i p).mdifferentiableAt (by simp)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hT ⊢
  replace hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (solidTorus i) p := hT
  let φ : E3 × ℂ → ℝ × ℂ := fun y =>
    (-(poleSign i * (Complex.exp ((poleSign i * p.1 : ℝ) * Complex.I) * y.2).im),
      (poleSign i * (y.1 1)⁻¹) • planar y.1)
  have hs : poleSign i ≠ 0 := fun h => by simpa [h] using poleSign_sq i
  have hr (w : ℂ) : √(1 + ‖w‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hφ : DifferentiableAt ℝ φ (embed (solidTorus i p)) := by
    have h1 : (embed (solidTorus i p)).1 1 ≠ 0 := by
      show cap i p.2 1 ≠ 0
      rw [(planar_cap i p.2).2]
      exact mul_ne_zero (inv_ne_zero (hr _)) hs
    have h2 : DifferentiableAt ℝ (fun y : E3 × ℂ => (y.1 1)⁻¹) (embed (solidTorus i p)) :=
      DifferentiableAt.inv (by fun_prop) h1
    have h3 : DifferentiableAt ℝ (fun y : E3 × ℂ =>
        (Complex.exp ((poleSign i * p.1 : ℝ) * Complex.I) * y.2).im) (embed (solidTorus i p)) :=
      Complex.imCLM.differentiableAt.comp _ (differentiableAt_snd.const_mul _)
    exact (h3.const_mul _).neg.prodMk ((h2.const_mul _).smul (by fun_prop))
  have hc : φ ∘ embed ∘ solidTorus i = fun q : ℝ × ℂ =>
      (poleSign i * Real.sin (poleSign i * (q.1 - p.1)), q.2) := by
    funext q
    refine Prod.ext ?_ ?_
    · show -(poleSign i * (Complex.exp ((poleSign i * p.1 : ℝ) * Complex.I) *
        (Circle.exp (-(poleSign i * q.1)) : ℂ)).im) = _
      rw [Circle.coe_exp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        Complex.exp_ofReal_mul_I_im, ← mul_neg, ← Real.sin_neg]
      congr 2
      ring
    · show (poleSign i * (cap i q.2 1)⁻¹) • planar (cap i q.2) = q.2
      rw [(planar_cap i q.2).1, (planar_cap i q.2).2, Complex.real_smul, ← mul_assoc,
        ← Complex.ofReal_mul, show poleSign i * ((√(1 + ‖q.2‖ ^ 2))⁻¹ * poleSign i)⁻¹ *
          (√(1 + ‖q.2‖ ^ 2))⁻¹ = 1 by
            have := hr q.2
            field_simp, Complex.ofReal_one, one_mul]
  have hd : HasFDerivAt (φ ∘ embed ∘ solidTorus i) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) p := by
    rw [hc]
    have h1 : HasDerivAt (fun t : ℝ => poleSign i * Real.sin (poleSign i * (t - p.1))) 1 p.1 := by
      simpa [← sq, poleSign_sq] using
        (((hasDerivAt_id p.1).sub_const p.1).const_mul (poleSign i)).sin.const_mul (poleSign i)
    exact ((h1.hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd).congr_fderiv
      (by ext <;> simp)
  have hm := mfderiv_comp p (hφ.mdifferentiableAt.comp _ ((contMDiff_embed _).mdifferentiableAt
    (by simp))) hT
  have hm' := hm.symm.trans hd.hasMFDerivAt.mfderiv
  exact Function.LeftInverse.injective (g := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (φ ∘ embed)
    (solidTorus i p)) fun v => DFunLike.congr_fun hm' v

/-- The solid tori are periodic in the circle variable. -/
theorem solidTorus_periodic (i : Fin 2) (t : ℝ) (w : ℂ) :
    solidTorus i (t + 2 * Real.pi, w) = solidTorus i (t, w) := by
  refine Prod.ext rfl ?_
  show Circle.exp _ = Circle.exp _
  fin_cases i
  · simp [poleSign, Circle.exp_add, Circle.exp_two_pi]
  · simp [poleSign, Circle.exp_add, Circle.exp_two_pi]

/-- The solid tori are embedded and disjoint. -/
theorem solidTorus_injective (i j : Fin 2) (s t : ℝ) (w w' : ℂ)
    (h : solidTorus i (s, w) = solidTorus j (t, w')) :
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  have h1 : cap i w = cap j w' := congrArg (fun p : Space => (p.1 : E3)) h
  have h2 : Circle.exp (-(poleSign i * s)) = Circle.exp (-(poleSign j * t)) :=
    congrArg (fun p : Space => p.2) h
  have hr (w : ℂ) : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
  have h3 := congrArg (fun y : E3 => y 1) h1
  simp only [(planar_cap _ _).2] at h3
  have hij : i = j := by
    revert h3
    have := hr w
    have := hr w'
    fin_cases i <;> fin_cases j <;> simp [poleSign] <;> intro h <;> linarith
  subst hij
  have hs : poleSign i ≠ 0 := fun h => by simpa [h] using poleSign_sq i
  have h4 := congrArg planar h1
  rw [(planar_cap _ _).1, (planar_cap _ _).1, mul_right_cancel₀ hs h3] at h4
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  refine ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr w').ne') h4, ?_⟩
  fin_cases i
  · exact ⟨-m, by simp [poleSign] at hm; push_cast; linarith⟩
  · exact ⟨m, by simp [poleSign] at hm; linarith⟩

/-- The circles over the poles. -/
def binding : Knot.Link (𝓡 3) Space 2 where
  toFun i t := solidTorus i (t, 0)
  contMDiff' i := Knot.Tube.contMDiff_comp_curve (contMDiff_solidTorus i) contDiff_id contDiff_const
  periodic' i t := solidTorus_periodic i t 0
  mfderiv_ne_zero' i t := Knot.Tube.mfderiv_comp_ne_zero (contMDiff_solidTorus i) (hasDerivAt_id t)
    (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_solidTorus_injective i _)
  injective' i j s t h :=
    ⟨(solidTorus_injective i j s t 0 0 h).1, (solidTorus_injective i j s t 0 0 h).2.2⟩

/-- The solid tori about the binding. -/
def bindingTube : Knot.Tube binding where
  toFun := solidTorus
  contMDiff' := contMDiff_solidTorus
  periodic' := solidTorus_periodic
  mfderiv_injective' := mfderiv_solidTorus_injective
  injective' := solidTorus_injective
  core' _ _ := rfl

/-- The differential of a cap at the origin. -/
theorem hasFDerivAt_cap (i : Fin 2) : HasFDerivAt (cap i)
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi ![-Complex.reCLM, 0, Complex.imCLM]) 0 := by
  have h1 : HasFDerivAt (fun w : ℂ => 1 + ‖w‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : ℂ)).hasFDerivAt.const_add 1
  have h2 : HasFDerivAt (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) (0 : ℂ →L[ℝ] ℝ) 0 := by
    exact ((hasDerivAt_inv (x := √(1 + ‖(0 : ℂ)‖ ^ 2)) (by simp)).comp_hasFDerivAt 0
      (h1.sqrt (by simp))).congr_fderiv (by simp)
  have h3 : HasFDerivAt (fun w : ℂ => (!₂[-w.re, poleSign i, w.im] : E3)) _ 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
      0 (hasFDerivAt_pi (φ' := ![-Complex.reCLM, 0, Complex.imCLM])
        (φ := fun j w => ![-w.re, poleSign i, w.im] j) |>.2 fun j => by
          fin_cases j
          · exact Complex.reCLM.hasFDerivAt.neg
          · exact hasFDerivAt_const _ _
          · exact Complex.imCLM.hasFDerivAt)
  refine (h2.smul h3).congr_fderiv ?_
  ext w
  simp

/-- The solid tori are positive for the opposite of the orientation of the frame. -/
theorem preservesOrientation_bindingTube : bindingTube.PreservesOrientation (-orientation) := by
  refine fun i => bindingTube.preserves_of_preservesAt i (x₀ := (0, 0)) ?_
  set p := bindingTube i (0, 0) with hp
  have hp1 : (p.1 : E3) = EuclideanSpace.single 1 (poleSign i) := by
    show cap i 0 = _
    ext j
    fin_cases j <;> simp [cap]
  have hp2 : (p.2 : ℂ) = 1 := by
    show ((Circle.exp (-(poleSign i * 0)) : Circle) : ℂ) = 1
    simp
  let F := isLocalFrameOn_frame.toBasisAt (mem_univ p)
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (bindingTube i) (0, 0) :=
    (bindingTube.contMDiff_self i _).mdifferentiableAt (by simp)
  have hd : HasFDerivAt (embed ∘ bindingTube i) _ (0, 0) :=
    ((hasFDerivAt_cap i).comp (0, 0) (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℂ))))).prodMk
      (((((hasDerivAt_id (0 : ℝ)).const_mul (poleSign i)).neg.ofReal_comp.mul_const
        Complex.I).cexp.hasFDerivAt.comp (0, 0)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℂ))))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun q => Circle.coe_exp _))
  have hv (u : ℝ × ℂ) : F.repr (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (bindingTube i) (0, 0) u) 0 =
      -2 * u.2.re ∧ F.repr (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (bindingTube i) (0, 0) u) 1 = -2 * u.1 ∧
        F.repr (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (bindingTube i) (0, 0) u) 2 = 2 * u.2.im := by
    set v := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (bindingTube i) (0, 0) u with hv
    have h1 : v = ∑ k, (2 * (F.repr v k / 2)) • frame k p := by
      refine (F.sum_repr v).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [mul_div_cancel₀ _ two_ne_zero, show F k = frame k p from IsLocalFrameOn.toBasisAt_coe ..]
    have h2 := mfderiv_embed p fun k => F.repr v k / 2
    have h3 : mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) embed p v = fderiv ℝ (embed ∘ bindingTube i) (0, 0) u := by
      rw [← mfderiv_eq_fderiv, mfderiv_comp (0, 0) ((contMDiff_embed p).mdifferentiableAt (by simp))
        hT]
      rfl
    rw [← h1, h3, hd.fderiv] at h2
    have h4 (j : Fin 3) := congrArg (fun y : E3 × ℂ => y.1 j) h2
    have h5 := congrArg (fun y : E3 × ℂ => y.2.im) h2
    have h6 := h4 0
    have h7 := h4 2
    simp [sphereCoords, hp1, hp2] at h5 h6 h7
    have hs : poleSign i ≠ 0 := fun h => by simpa [h] using poleSign_sq i
    exact ⟨by linarith, mul_left_cancel₀ hs (by linarith), by linarith⟩
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis F
    Manifold3.stdOrientationRealComplex_eq rfl ?_
  have hM : F.toMatrix (fun j => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (bindingTube i) (0, 0)
      (Manifold3.realComplexBasis j)) = !![0, -2, 0; -2, 0, 0; 0, 0, 2] := by
    have h0 := hv (Manifold3.realComplexBasis 0)
    have h1 := hv (Manifold3.realComplexBasis 1)
    have h2 := hv (Manifold3.realComplexBasis 2)
    ext k j
    fin_cases j <;> fin_cases k
    · exact h0.1.trans (by simp [Manifold3.realComplexBasis_zero])
    · exact h0.2.1.trans (by simp [Manifold3.realComplexBasis_zero])
    · exact h0.2.2.trans (by simp [Manifold3.realComplexBasis_zero])
    · exact h1.1.trans (by simp [Manifold3.realComplexBasis_one])
    · exact h1.2.1.trans (by simp [Manifold3.realComplexBasis_one])
    · exact h1.2.2.trans (by simp [Manifold3.realComplexBasis_one])
    · exact h2.1.trans (by simp [Manifold3.realComplexBasis_two])
    · exact h2.2.1.trans (by simp [Manifold3.realComplexBasis_two])
    · exact h2.2.2.trans (by simp [Manifold3.realComplexBasis_two])
  refine ((Basis.det_apply _ _).trans (congrArg Matrix.det hM)).trans_lt ?_
  simp [Matrix.det_fin_three]

/-- The rotation of the sphere about the axis by the angle `s`. -/
def rotate (s : ℝ) (y : E3) : E3 :=
  !₂[y 0 * Real.cos s + y 2 * Real.sin s, y 1, y 2 * Real.cos s - y 0 * Real.sin s]

/-- Rotations keep norms. -/
theorem norm_rotate (s : ℝ) (y : E3) : ‖rotate s y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, rotate]
  simp
  linear_combination (y 0 ^ 2 + y 2 ^ 2) * Real.sin_sq_add_cos_sq s

/-- Rotations compose. -/
theorem rotate_rotate (s t : ℝ) (y : E3) : rotate s (rotate t y) = rotate (s + t) y := by
  ext j
  fin_cases j
  · simp [rotate, Real.cos_add, Real.sin_add]
    ring
  · simp [rotate]
  · simp [rotate, Real.cos_add, Real.sin_add]
    ring

/-- The rotation by zero. -/
theorem rotate_zero (y : E3) : rotate 0 y = y := by
  ext j
  fin_cases j <;> simp [rotate]

/-- Rotations depend continuously on the angle and the point. -/
theorem continuous_rotate : Continuous fun q : ℝ × E3 => rotate q.1 q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · show Continuous fun q : ℝ × E3 => q.2 0 * Real.cos q.1 + q.2 2 * Real.sin q.1
    fun_prop
  · show Continuous fun q : ℝ × E3 => q.2 1
    fun_prop
  · show Continuous fun q : ℝ × E3 => q.2 2 * Real.cos q.1 - q.2 0 * Real.sin q.1
    fun_prop

/-- A rotation of the sphere, over each point of the circle. -/
def turnFun (s : ℝ) (p : Space) : Space :=
  (⟨rotate s p.1, mem_sphere_zero_iff_norm.2
    ((norm_rotate s _).trans (mem_sphere_zero_iff_norm.1 p.1.2))⟩, p.2)

/-- The rotations form a flow. -/
theorem turnFun_turnFun (s t : ℝ) (p : Space) : turnFun s (turnFun t p) = turnFun (s + t) p :=
  Prod.ext (Subtype.ext (rotate_rotate s t p.1)) rfl

/-- The flow starts at the identity. -/
theorem turnFun_zero (p : Space) : turnFun 0 p = p := Prod.ext (Subtype.ext (rotate_zero p.1)) rfl

/-- The flow is continuous. -/
theorem continuous_turnFun : Continuous fun q : ℝ × Space => turnFun q.1 q.2 :=
  ((continuous_rotate.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).subtype_mk _).prodMk
      (continuous_snd.comp continuous_snd)

/-- The rotations turn the pages. -/
def turn (s : ℝ) : Space ≃ₜ Space where
  toFun := turnFun s
  invFun := turnFun (-s)
  left_inv p := by rw [turnFun_turnFun, neg_add_cancel, turnFun_zero]
  right_inv p := by rw [turnFun_turnFun, add_neg_cancel, turnFun_zero]
  continuous_toFun := continuous_turnFun.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_turnFun.comp (continuous_const.prodMk continuous_id)

/-- The rotations depend continuously on the angle and the point. -/
theorem continuous_turn : Continuous fun q : ℝ × Space => turn q.1 q.2 := continuous_turnFun

/-- The rotation by zero is the identity. -/
theorem turn_zero (p : Space) : turn 0 p = p := turnFun_zero p

/-- The points of the binding: the poles over the points of the circle. -/
theorem binding_apply (i : Fin 2) (t : ℝ) :
    ((binding i t).1 : E3) = EuclideanSpace.single 1 (poleSign i) ∧
      (binding i t).2 = Circle.exp (-(poleSign i * t)) := by
  refine ⟨?_, rfl⟩
  show cap i 0 = _
  ext j
  fin_cases j <;> simp [cap]

/-- The binding is the set over the axis. -/
theorem mem_binding_iff (p : Space) :
    p ∈ ⋃ i, range (binding i) ↔ (p.1 : E3) 0 = 0 ∧ (p.1 : E3) 2 = 0 := by
  constructor
  · simp only [mem_iUnion, mem_range]
    rintro ⟨i, t, rfl⟩
    simp [binding_apply]
  · rintro ⟨h0, h2⟩
    have h := sum_sq_sphereCoords p
    simp only [Fin.sum_univ_three, sphereCoords, h0, h2] at h
    have h1 : (p.1 : E3) 1 = poleSign 0 ∨ (p.1 : E3) 1 = poleSign 1 := by
      simpa [poleSign] using h
    obtain ⟨i, hi⟩ : ∃ i, (p.1 : E3) 1 = poleSign i := h1.elim (⟨0, ·⟩) (⟨1, ·⟩)
    refine mem_iUnion_of_mem i ⟨-(poleSign i * Complex.arg (p.2 : ℂ)), Prod.ext (Subtype.ext ?_) ?_⟩
    · rw [(binding_apply i _).1]
      ext j
      fin_cases j
      · simp [h0]
      · simp [hi]
      · simp [h2]
    · rw [(binding_apply i _).2, mul_neg, neg_neg, ← mul_assoc, ← sq, poleSign_sq, one_mul,
        Circle.exp_arg]

/-- Off the binding the plane coordinate is not zero. -/
theorem planar_ne_zero {p : Space} (hp : p ∉ ⋃ i, range (binding i)) : planar p.1 ≠ 0 := by
  rw [mem_binding_iff] at hp
  rw [planar_apply]
  exact fun h => hp (by simpa [Complex.ext_iff] using h)

/-- The rotations fix the binding. -/
theorem turn_of_mem_binding (s : ℝ) {p : Space} (hp : p ∈ ⋃ i, range (binding i)) :
    turn s p = p := by
  obtain ⟨h0, h2⟩ := (mem_binding_iff p).1 hp
  refine Prod.ext (Subtype.ext ?_) rfl
  show rotate s p.1 = p.1
  ext j
  fin_cases j <;> simp [rotate, h0, h2]

/-- The rotations turn the angle. -/
theorem angle_turn (s : ℝ) (p : Space) : angle (turn s p) = Circle.exp s * angle p := by
  have h : planar (rotate s p.1) = Circle.exp s * planar p.1 := by
    rw [planar_apply, planar_apply, Circle.coe_exp]
    apply Complex.ext <;>
      simp [rotate, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  show (‖planar (rotate s p.1)‖⁻¹ : ℝ) • planar (rotate s p.1) = _
  rw [h, norm_mul, Circle.norm_coe, one_mul, angle, mul_smul_comm]

/-- The parts of the angle. -/
theorem angle_eq (p : Space) : angle p =
    ⟨-(‖planar p.1‖⁻¹ * (p.1 : E3) 0), ‖planar p.1‖⁻¹ * (p.1 : E3) 2⟩ := by
  rw [angle, planar_apply]
  apply Complex.ext <;> simp

/-- The page over `-1` is the half `x > 0` of the equatorial annulus. -/
theorem angle_eq_neg_one_iff (p : Space) :
    angle p = -1 ↔ 0 < (p.1 : E3) 0 ∧ (p.1 : E3) 2 = 0 := by
  rw [angle_eq, Complex.ext_iff]
  simp only [Complex.neg_re, Complex.one_re, neg_inj, Complex.neg_im, Complex.one_im, neg_zero]
  constructor
  · rintro ⟨h0, h2⟩
    have hn : 0 < ‖planar p.1‖⁻¹ := lt_of_le_of_ne (by positivity) fun h => by simp [← h] at h0
    exact ⟨(pos_iff_pos_of_mul_pos (by rw [h0]; exact one_pos)).1 hn,
      (mul_eq_zero.1 h2).resolve_left hn.ne'⟩
  · rintro ⟨h0, h2⟩
    have hn : ‖planar p.1‖ = (p.1 : E3) 0 := by
      rw [planar_apply, h2]
      exact (Complex.norm_real _).trans ((norm_neg _).trans (Real.norm_of_nonneg h0.le))
    rw [hn, h2, mul_zero]
    exact ⟨inv_mul_cancel₀ h0.ne', rfl⟩

/-- The pages with angle in `[0, π]` and the binding make the upper solid torus, and those with
angle in `[π, 2π]` the lower one. -/
theorem angle_im (p : Space) : (0 ≤ (angle p).im ↔ 0 ≤ (p.1 : E3) 2) ∧
    ((angle p).im ≤ 0 ↔ (p.1 : E3) 2 ≤ 0) := by
  rw [angle_eq]
  by_cases hp : planar p.1 = 0
  · have h2 : (p.1 : E3) 2 = 0 := by simpa [planar_apply] using congrArg Complex.im hp
    simp [h2]
  · have hn : 0 < ‖planar p.1‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hp)
    exact ⟨mul_nonneg_iff_of_pos_left hn, by
      rw [← neg_nonneg, ← mul_neg, mul_nonneg_iff_of_pos_left hn, neg_nonneg]⟩

/-- The angle is a fibre bundle of the complement of the binding over the circle. -/
theorem exists_isFiberBundle_angle : ∃ f : ↥((⋃ i, range (binding i))ᶜ) → Circle,
    (∀ p, (f p : ℂ) = angle p) ∧ Bundle.IsFiberBundle (f ⁻¹' {1}) f := by
  let f : ↥((⋃ i, range (binding i))ᶜ) → Circle := fun p =>
    ⟨angle p, mem_sphere_zero_iff_norm.2 (angle_spec (planar_ne_zero p.2)).2.1⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p =>
    (angle_spec (planar_ne_zero p.2)).1.continuousAt.comp continuous_subtype_val.continuousAt) _
  have hT (s : ℝ) (p : ↥((⋃ i, range (binding i))ᶜ)) : turn s p ∈ (⋃ i, range (binding i))ᶜ :=
    fun h => p.2 ((turn s).injective (turn_of_mem_binding s h) ▸ h)
  exact ⟨f, fun _ => rfl, Manifold3.isFiberBundle_of_flow f hf (fun s p => ⟨turn s p, hT s p⟩)
    (Continuous.subtype_mk (continuous_turn.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))) _) (fun p => Subtype.ext (turn_zero _))
    (fun s t p => Subtype.ext (turnFun_turnFun s t _)) fun s p => Circle.ext (angle_turn s _)⟩

/-- In the solid tori the angle is that of the disc coordinate. -/
theorem angle_solidTorus (i : Fin 2) (t : ℝ) (w : ℂ) :
    angle (solidTorus i (t, w)) = w / (‖w‖ : ℂ) := by
  have h : planar (cap i w) = _ := (planar_cap i w).1
  have hr : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
  show (‖planar (cap i w)‖⁻¹ : ℝ) • planar (cap i w) = _
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_inv, Complex.real_smul]
  push_cast
  have : ((√(1 + ‖w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_pos.1 hr).ne'
  field_simp

/-- The form is one on the binding. -/
theorem form_binding (i : Fin 2) (t : ℝ) :
    form (binding i t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (binding i) t (1 : ℝ)) = 1 := by
  have hd : HasDerivAt (embed ∘ binding i) ((0 : E3),
      Complex.exp (((-(poleSign i * t) : ℝ) : ℂ) * Complex.I) *
        (((-(poleSign i * 1) : ℝ) : ℂ) * Complex.I)) t := by
    have h1 : HasDerivAt (fun t => ((binding i t).1 : E3)) 0 t :=
      (hasDerivAt_const t (EuclideanSpace.single 1 (poleSign i))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => (binding_apply i t).1)
    exact h1.prodMk ((((hasDerivAt_id t).const_mul (poleSign i)).neg.ofReal_comp.mul_const
      Complex.I).cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => Circle.coe_exp _))
  have hm : mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) embed (binding i t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (binding i) t (1 : ℝ)) = ((0 : E3),
      Complex.exp (((-(poleSign i * t) : ℝ) : ℂ) * Complex.I) *
        (((-(poleSign i * 1) : ℝ) : ℂ) * Complex.I)) := by
    have h1 := mfderiv_comp t ((contMDiff_embed _).mdifferentiableAt (by simp))
      ((binding.contMDiff i t).mdifferentiableAt (by simp))
    exact (DFunLike.congr_fun h1 (1 : ℝ)).symm.trans
      ((DFunLike.congr_fun hd.hasFDerivAt.hasMFDerivAt.mfderiv (1 : ℝ)).trans (one_smul ℝ _))
  rw [← Circle.coe_exp, ← (binding_apply i t).2] at hm
  refine (congrArg (ambientForm (embed (binding i t))) (funext fun _ => hm)).trans ?_
  have hc : ((binding i t).2 : ℂ).re * ((binding i t).2 : ℂ).re +
      ((binding i t).2 : ℂ).im * ((binding i t).2 : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  simp [ambientForm, constForm, coord, realPart, imagPart, embed, (binding_apply i t).1]
  linear_combination poleSign i ^ 2 * hc + poleSign_sq i

/-- The algebra of a negative frame whose first two vectors are tangent to a page. -/
theorem area_pos {x z : ℝ} (h : ℝ) {a : Matrix (Fin 3) (Fin 3) ℝ} (h0 : z * a 0 0 - x * a 0 2 = 0)
    (h1 : z * a 1 0 - x * a 1 2 = 0) (h2 : 0 < z * a 2 0 - x * a 2 2)
    (hdet : a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 - a 0 1 * a 1 0 * a 2 2 +
      a 0 1 * a 1 2 * a 2 0 + a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0 < 0) :
    0 < (x * a 0 0 + h * a 0 1 + z * a 0 2) * a 1 1 - (x * a 1 0 + h * a 1 1 + z * a 1 2) * a 0 1 +
      2 * ((a 0 2 - (x * a 0 0 + h * a 0 1 + z * a 0 2) * z) *
          (a 1 0 - (x * a 1 0 + h * a 1 1 + z * a 1 2) * x) -
        (a 0 0 - (x * a 0 0 + h * a 0 1 + z * a 0 2) * x) *
          (a 1 2 - (x * a 1 0 + h * a 1 1 + z * a 1 2) * z)) := by
  have hr : 0 < x ^ 2 + z ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h3 => ?_
    have hx : x = 0 := by nlinarith [sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x]
    rw [hx, hz] at h2
    simp at h2
  have hA (k : Fin 3) (hk : z * a k 0 - x * a k 2 = 0) : ∃ A, a k 0 = A * x ∧ a k 2 = A * z :=
    ⟨(x * a k 0 + z * a k 2) / (x ^ 2 + z ^ 2), by
      rw [div_mul_eq_mul_div, eq_div_iff hr.ne']
      linear_combination z * hk, by
      rw [div_mul_eq_mul_div, eq_div_iff hr.ne']
      linear_combination -x * hk⟩
  obtain ⟨A, hA0, hA2⟩ := hA 0 h0
  obtain ⟨B, hB0, hB2⟩ := hA 1 h1
  rw [hA0, hA2, hB0, hB2] at hdet ⊢
  have hD : 0 < A * a 1 1 - B * a 0 1 := by
    by_contra! hD
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hD h2.le]
  refine (mul_pos hr hD).trans_eq ?_
  ring

/-- **The annulus open book supports the form.** -/
theorem isSupportingOpenBook :
    Manifold3.IsSupportingOpenBook (-orientation) form binding angle := by
  refine ⟨two_pos, ⟨fun p hp => ?_, exists_isFiberBundle_angle, bindingTube,
    preservesOrientation_bindingTube, fun i t w _ => angle_solidTorus i t w⟩, form,
    ⟨inferInstance, inferInstance, fun _ => form, fun x₀ => (isContactForm.1 x₀).comp
      contDiffOn_snd fun _ hp => hp.2, fun _ => isContactForm, rfl, rfl⟩,
    fun i t => (form_binding i t).symm ▸ one_pos, fun p hp b hb h01 h2 => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := angle_spec (planar_ne_zero hp)
    refine ⟨h1, h2, fun h => ?_⟩
    have h4 := h3 ![sphereCoords p 2, 0, -sphereCoords p 0]
    rw [h] at h4
    have h5 : (starRingEnd ℂ (angle p) * 0).im = (sphereCoords p 2 * sphereCoords p 2 -
      sphereCoords p 0 * -sphereCoords p 0) / ‖planar p.1‖ ^ 2 := h4
    rw [mul_zero, Complex.zero_im, eq_comm, div_eq_zero_iff] at h5
    refine hp ((mem_binding_iff p).2 ?_)
    have h6 := h5.resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 (planar_ne_zero hp)))
    have h7 := mul_self_add_mul_self_eq_zero.1 ((add_comm _ _).trans (by linarith) :
      sphereCoords p 0 * sphereCoords p 0 + sphereCoords p 2 * sphereCoords p 2 = 0)
    exact h7
  · obtain ⟨a, ha, hdet⟩ := exists_coords hb
    obtain ⟨-, -, h3⟩ := angle_spec (planar_ne_zero hp)
    have hpos : 0 < ‖planar p.1‖ ^ 2 := by
      have := norm_pos_iff.2 (planar_ne_zero hp)
      positivity
    have h0 := h01 0 (by norm_num)
    have h1 := h01 1 (by norm_num)
    rw [ha, h3] at h0 h1 h2
    rw [div_eq_zero_iff, or_iff_left hpos.ne'] at h0 h1
    rw [div_pos_iff_of_pos_right hpos] at h2
    rw [ha, ha, extDeriv_form]
    rw [Matrix.det_fin_three] at hdet
    simp only [Fin.sum_univ_three]
    exact area_pos _ h0 h1 h2 hdet

end StatementNotions.AnnulusBook
