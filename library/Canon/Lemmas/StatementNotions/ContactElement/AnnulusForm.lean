/-
A contact form on the product of the two-sphere and the circle.
-/
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Manifold3.Contact

/-!
# A contact form on the product of the two-sphere and the circle

With the coordinates `(x, h, z)` of the sphere and `exp (i t)` of the circle the form
`-h dt + z dx - x dz` is a contact form, positive for the opposite of the orientation in which the
global frame is positive.

## Main results

* `StatementNotions.AnnulusBook.extDeriv_form`: the exterior derivative in the frame.
* `StatementNotions.AnnulusBook.isContactForm`: the form is a contact form.
-/

open scoped Manifold ContDiff
open Set Module HeegaardFloer HeegaardFloer.SphereCircleModel

noncomputable section

namespace StatementNotions.AnnulusBook

attribute [local instance] fact_finrank chartedSpace isManifold

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The product of the sphere and the circle as a subset of `ℝ³ × ℂ`. -/
def embed (p : Space) : E3 × ℂ := (p.1, p.2)

/-- A linear function of `ℝ³ × ℂ` as a constant one-form. -/
def constForm (ℓ : E3 × ℂ →L[ℝ] ℝ) : (E3 × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (E3 × ℂ) ℝ (0 : Fin 1) ℓ

/-- The `i`-th coordinate of the first factor. -/
def coord (i : Fin 3) : E3 × ℂ →L[ℝ] ℝ :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) ∘L ContinuousLinearMap.fst ℝ E3 ℂ

/-- The real part of the second factor. -/
def realPart : E3 × ℂ →L[ℝ] ℝ := Complex.reCLM ∘L ContinuousLinearMap.snd ℝ E3 ℂ

/-- The imaginary part of the second factor. -/
def imagPart : E3 × ℂ →L[ℝ] ℝ := Complex.imCLM ∘L ContinuousLinearMap.snd ℝ E3 ℂ

/-- The form `-h dt + z dx - x dz` of `ℝ³ × ℂ`, where `dt` is the turning of the second factor. -/
def ambientForm (y : E3 × ℂ) : (E3 × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  coord 2 y • constForm (coord 0) - coord 0 y • constForm (coord 2) -
    coord 1 y • (realPart y • constForm imagPart - imagPart y • constForm realPart)

/-- The contact form `-h dt + z dx - x dz`. -/
def form : (p : Space) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, E3 × ℂ) embed ambientForm

/-- The embedding is smooth. -/
theorem contMDiff_embed : ContMDiff (𝓡 3) 𝓘(ℝ, E3 × ℂ) ∞ embed :=
  contMDiff_coe_fst.prodMk_space contMDiff_coe_snd

/-- The embedding along the frame. -/
theorem mfderiv_embed_frame (k : Fin 3) (p : Space) :
    mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) embed p (frame k p) =
      ((1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ) - (sphereCoords p k / 2) • (p.1 : E3),
        (sphereCoords p k / 2 : ℝ) * Complex.I * (p.2 : ℂ)) := by
  have h0 : moved k (p, 0) = (p.1 : E3) := by simp [moved]
  have h1 : ‖(p.1 : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
  have hm : HasDerivAt (fun s : ℝ => moved k (p, s))
      ((1 / 2 : ℝ) • EuclideanSpace.single k (1 : ℝ)) 0 := by
    have := (((Real.hasDerivAt_sin 0).div_const 2).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add (p.1 : E3)
    simpa [moved] using this
  have hn := hasDerivAt_norm_moved k p
  have hq := (hn.inv (by simp [h0, h1])).smul hm
  have hl : HasDerivAt (fun s : ℝ => ((Real.log ‖moved k (p, s)‖ : ℝ) : ℂ) * Complex.I)
      (((sphereCoords p k / 2 : ℝ) : ℂ) * Complex.I) 0 := by
    have := hn.log (by simp [h0, h1])
    simp only [h0, h1, div_one] at this
    exact this.ofReal_comp.mul_const Complex.I
  have hc := hl.cexp.const_mul (p.2 : ℂ)
  refine (hasDerivAt_comp_flow k p ((contMDiff_embed p).mdifferentiableAt (by simp))).unique
    (((hq.prodMk hc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv
      (Prod.ext ?_ ?_))
  · simp [embed, flow, Circle.coe_exp]
  · simp [h0, h1, sub_eq_add_neg]
  · simp [h0, h1]
    ring

/-- The embedding along a tangent vector given in the frame. -/
theorem mfderiv_embed (p : Space) (a : Fin 3 → ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) embed p (∑ k, (2 * a k) • frame k p) =
      (WithLp.toLp 2 fun i => a i - (∑ k, sphereCoords p k * a k) * sphereCoords p i,
        ((∑ k, sphereCoords p k * a k : ℝ) : ℂ) * Complex.I * (p.2 : ℂ)) := by
  have h : mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) embed p (∑ k, (2 * a k) • frame k p) =
      ∑ k, (2 * a k) • (show E3 × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, E3 × ℂ) embed p (frame k p)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  rw [h]
  simp only [mfderiv_embed_frame]
  refine Prod.ext (PiLp.ext fun i => ?_) ?_
  · rw [Prod.fst_sum, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i <;> simp [sphereCoords] <;> ring
  · rw [Prod.snd_sum, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [sphereCoords]
    ring

/-- The ambient form is smooth. -/
theorem isSmoothForm_ambientForm :
    Manifold.IsSmoothForm 𝓘(ℝ, E3 × ℂ) (M := E3 × ℂ) ambientForm := by
  refine (Manifold.isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  unfold ambientForm
  fun_prop

/-- The form on a tangent vector given in the frame. -/
theorem form_apply (p : Space) (a : Fin 3 → ℝ) {w : Fin 1 → TangentSpace (𝓡 3) p}
    (hw : w 0 = ∑ k, (2 * a k) • frame k p) :
    form p w = sphereCoords p 2 * a 0 - sphereCoords p 0 * a 2 -
      sphereCoords p 1 * ∑ k, sphereCoords p k * a k := by
  have hc : (p.2 : ℂ).re * (p.2 : ℂ).re + (p.2 : ℂ).im * (p.2 : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have h : form p w = ambientForm (embed p) fun _ =>
      (WithLp.toLp 2 fun i => a i - (∑ k, sphereCoords p k * a k) * sphereCoords p i,
        ((∑ k, sphereCoords p k * a k : ℝ) : ℂ) * Complex.I * (p.2 : ℂ)) :=
    congrArg (ambientForm (embed p)) (funext fun i => by
      rw [Subsingleton.elim i 0, hw]
      exact mfderiv_embed p a)
  rw [h]
  simp [ambientForm, constForm, coord, realPart, imagPart, embed, sphereCoords]
  linear_combination (-(p.1 : E3) 1 * ∑ k, (p.1 : E3) k * a k) * hc

/-- The exterior derivative of the form on tangent vectors given in the frame. -/
theorem extDeriv_form (p : Space) (a b : Fin 3 → ℝ) :
    Manifold.extDeriv (𝓡 3) form p ![∑ k, (2 * a k) • frame k p, ∑ k, (2 * b k) • frame k p] =
      (∑ k, sphereCoords p k * a k) * b 1 - (∑ k, sphereCoords p k * b k) * a 1 +
        2 * ((a 2 - (∑ k, sphereCoords p k * a k) * sphereCoords p 2) *
            (b 0 - (∑ k, sphereCoords p k * b k) * sphereCoords p 0) -
          (a 0 - (∑ k, sphereCoords p k * a k) * sphereCoords p 0) *
            (b 2 - (∑ k, sphereCoords p k * b k) * sphereCoords p 2)) := by
  have h (y u v : E3 × ℂ) : _root_.extDeriv ambientForm y ![u, v] =
      2 * (u.1 2 * v.1 0 - u.1 0 * v.1 2) - u.1 1 * (y.2.re * v.2.im - y.2.im * v.2.re) +
        v.1 1 * (y.2.re * u.2.im - y.2.im * u.2.re) -
          2 * y.1 1 * (u.2.re * v.2.im - u.2.im * v.2.re) := by
    have hd := (((coord 2).hasFDerivAt (x := y)).smul_const (constForm (coord 0))).sub
      (((coord 0).hasFDerivAt (x := y)).smul_const (constForm (coord 2))) |>.sub
      (((coord 1).hasFDerivAt (x := y)).smul
        (((realPart.hasFDerivAt (x := y)).smul_const (constForm imagPart)).sub
          ((imagPart.hasFDerivAt (x := y)).smul_const (constForm realPart))))
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ,
      show fderiv ℝ ambientForm y = _ from hd.fderiv]
    simp [constForm, coord, realPart, imagPart]
    ring
  have hc : (p.2 : ℂ).re * (p.2 : ℂ).re + (p.2 : ℂ).im * (p.2 : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have he : Manifold.extDeriv (𝓡 3) form p
      ![∑ k, (2 * a k) • frame k p, ∑ k, (2 * b k) • frame k p] =
      _root_.extDeriv ambientForm (embed p)
        ![(WithLp.toLp 2 fun i => a i - (∑ k, sphereCoords p k * a k) * sphereCoords p i,
          ((∑ k, sphereCoords p k * a k : ℝ) : ℂ) * Complex.I * (p.2 : ℂ)),
          (WithLp.toLp 2 fun i => b i - (∑ k, sphereCoords p k * b k) * sphereCoords p i,
          ((∑ k, sphereCoords p k * b k : ℝ) : ℂ) * Complex.I * (p.2 : ℂ))] := by
    rw [form, Manifold.extDeriv_pullback isSmoothForm_ambientForm contMDiff_embed,
      Manifold.pullback_apply, Manifold.extDeriv_self (E := E3 × ℂ) (V := ℝ) (k := 1) ambientForm]
    refine congrArg (_root_.extDeriv ambientForm (embed p)) (funext fun i => ?_)
    fin_cases i
    · exact mfderiv_embed p a
    · exact mfderiv_embed p b
  rw [he, h]
  simp [embed, sphereCoords]
  linear_combination ((∑ k, (p.1 : E3) k * a k) * b 1 - (∑ k, (p.1 : E3) k * b k) * a 1) * hc

/-- A basis that is negative for the frame has a negative determinant of coordinates. -/
theorem exists_coords {p : Space}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p)}
    (hb : b.orientation = (-orientation).toFun p) : ∃ a : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ m, b (finCongr finrank_euclideanSpace_fin.symm m) = ∑ k, (2 * a m k) • frame k p) ∧
        a.det < 0 := by
  let F := isLocalFrameOn_frame.toBasisAt (mem_univ p)
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  have hF : (F.reindex e).det b < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) (F.reindex e |>.isUnit_det b).ne_zero
    have h1 := ((F.reindex e).orientation_eq_iff_det_pos b).2 h
    rw [hb] at h1
    exact Module.Ray.ne_neg_self (F.reindex e).orientation h1
  rw [Basis.det_reindex, Basis.det_apply] at hF
  refine ⟨Matrix.of fun m k => F.repr (b (e m)) k / 2, fun m => ?_, ?_⟩
  · refine (F.sum_repr (b (e m))).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Matrix.of_apply, mul_div_cancel₀ _ two_ne_zero,
      show F k = frame k p from IsLocalFrameOn.toBasisAt_coe ..]
  · rw [Matrix.det_fin_three] at hF ⊢
    simp only [Basis.toMatrix_apply, Function.comp_apply, Matrix.of_apply] at hF ⊢
    linarith

/-- The form is a positive contact form for the opposite of the orientation of the frame. -/
theorem isContactForm : Manifold3.IsContactForm (-orientation) form := by
  refine ⟨isSmoothForm_ambientForm.pullback contMDiff_embed, fun p b hb => ?_⟩
  obtain ⟨a, ha, hdet⟩ := exists_coords hb
  have hv : (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![∑ k, (2 * a 0 k) • frame k p, ∑ k, (2 * a 1 k) • frame k p,
        ∑ k, (2 * a 2 k) • frame k p] := by
    funext i
    rw [ha]
    fin_cases i <;> rfl
  rw [hv, Manifold.wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_form, extDeriv_form, extDeriv_form, form_apply p (a 0) rfl, form_apply p (a 1) rfl,
    form_apply p (a 2) rfl]
  have hq := sum_sq_sphereCoords p
  rw [Fin.sum_univ_three] at hq
  have hpos : 0 < sphereCoords p 0 ^ 2 + 2 * sphereCoords p 1 ^ 2 + sphereCoords p 2 ^ 2 := by
    nlinarith [sq_nonneg (sphereCoords p 1)]
  refine (mul_pos hpos (neg_pos.2 hdet)).trans_eq ?_
  rw [Matrix.det_fin_three]
  simp only [Fin.sum_univ_three]
  ring

end StatementNotions.AnnulusBook
