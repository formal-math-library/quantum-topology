/-
The annulus open book of `S² × S¹` supports the standard contact structure.
-/
import Canon.Lemmas.ContactOpenBook.Existence
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold3.CircleFlow
import Canon.Models.FloerAnalysis.SphereCircleFingerSpinClass
import Canon.Models.FurtherNotions.AnnulusBook.Book

/-!
# The contact structure of the annulus open book

A tangent vector of `S² × S¹` at `(y, exp (i t))` is read as the vector of space whose part along
the sphere is its velocity on the sphere and whose radial part is its velocity on the circle.  In
these coordinates the frame of `S² × S¹` is constant, `α = y₂ dy₀ - y₀ dy₂ - y₁ dt` satisfies
`α ∧ dα = -(1 + y₁²) vol`, and the differential of the angle of the open book satisfies
`dθ ∧ dα = -vol`.  So for the orientation that the frame reverses `α` is a positive contact form
and the open book supports it.

## Main results

* `HeegaardFloer.AnnulusBook.isContactForm_form`: the contact form.
* `HeegaardFloer.AnnulusBook.isSupportingOpenBook`: the open book supports it.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Metric Module

noncomputable section

namespace HeegaardFloer.AnnulusBook

open SphereCircleModel (Space)
open FloerAnalysis.SphereCircleFinger (spaceVelocity)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The product lies smoothly in the ambient space. -/
theorem contMDiff_embedding : ContMDiff (𝓡 3) 𝓘(ℝ, Ambient) ∞ embedding :=
  SphereCircleModel.contMDiff_coe_fst.prodMk_space SphereCircleModel.contMDiff_coe_snd

/-- A function of the ambient space that is constant on the product has derivative zero along
it. -/
theorem fderiv_embedding_eq_zero {p : Space} {G : Ambient → ℝ} {G' : Ambient →L[ℝ] ℝ} {c : ℝ}
    (hG : HasFDerivAt G G' (embedding p)) (hc : ∀ q, G (embedding q) = c)
    (v : TangentSpace (𝓡 3) p) : G' (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding p v) = 0 := by
  have h := hG.hasMFDerivAt.comp p
    ((contMDiff_embedding p).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show G ∘ embedding = fun _ => c from funext hc] at h
  exact DFunLike.congr_fun (hasMFDerivAt_unique h (hasMFDerivAt_const c p)) v

/-- The radial part of a vector of space at a point of the product. -/
def radial (p : Space) (V : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p.1 : EuclideanSpace ℝ (Fin 3)) 0 * V 0 + (p.1 : EuclideanSpace ℝ (Fin 3)) 1 * V 1 +
    (p.1 : EuclideanSpace ℝ (Fin 3)) 2 * V 2

/-- The velocity in punctured space, read in the ambient space. -/
theorem spaceVelocity_eq_embedding (p : Space) (v : TangentSpace (𝓡 3) p) :
    spaceVelocity p v =
      (show Ambient from mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding p v).1 +
        (conj (p.2 : ℂ) * (show Ambient from mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding p v).2).im •
          (p.1 : EuclideanSpace ℝ (Fin 3)) := by
  have hfst := (SphereCircleModel.contMDiff_coe_fst.mdifferentiableAt (by simp)
    (x := p)).hasMFDerivAt
  have hsnd := (SphereCircleModel.contMDiff_coe_snd.mdifferentiableAt (by simp)
    (x := p)).hasMFDerivAt
  have hpair : HasMFDerivAt (𝓡 3) 𝓘(ℝ, Ambient) embedding p
      ((show TangentSpace (𝓡 3) p →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3))) p).prod
        (show TangentSpace (𝓡 3) p →L[ℝ] ℂ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun q : Space => (q.2 : ℂ)) p)) :=
    ⟨hfst.1.prodMk hsnd.1, hfst.2.prodMk hsnd.2⟩
  rw [hpair.mfderiv]
  rfl

/-- The velocity of a map into the product, from its derivative in the ambient space. -/
theorem spaceVelocity_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → Space}
    {q : E} (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 3) f q) {A : E →L[ℝ] Ambient}
    (hA : HasFDerivAt (embedding ∘ f) A q) (h : E) :
    spaceVelocity (f q) (mfderiv 𝓘(ℝ, E) (𝓡 3) f q h) =
      (A h).1 + (conj ((f q).2 : ℂ) * (A h).2).im • ((f q).1 : EuclideanSpace ℝ (Fin 3)) := by
  have h1 := hasMFDerivAt_unique (((contMDiff_embedding (f q)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp q hf.hasMFDerivAt) hA.hasMFDerivAt
  have h2 : (show Ambient from mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding (f q)
      (mfderiv 𝓘(ℝ, E) (𝓡 3) f q h)) = A h := DFunLike.congr_fun h1 h
  rw [spaceVelocity_eq_embedding]
  exact congrArg (fun a : Ambient => a.1 + (conj ((f q).2 : ℂ) * a.2).im •
    ((f q).1 : EuclideanSpace ℝ (Fin 3))) h2

/-- The vector of the ambient space over the vector `V` of space: the part of `V` along the sphere,
and its radial part along the circle. -/
def ambientVelocity (p : Space) (V : EuclideanSpace ℝ (Fin 3)) : Ambient :=
  (V - radial p V • (p.1 : EuclideanSpace ℝ (Fin 3)), radial p V • (Complex.I * p.2))

/-- A tangent vector in the ambient space. -/
theorem mfderiv_embedding (p : Space) (v : TangentSpace (𝓡 3) p) :
    (show Ambient from mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding p v) =
      ambientVelocity p (spaceVelocity p v) := by
  set A : Ambient := mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding p v with hA
  have hV : spaceVelocity p v = A.1 + (conj (p.2 : ℂ) * A.2).im •
      (p.1 : EuclideanSpace ℝ (Fin 3)) := spaceVelocity_eq_embedding p v
  let P : Fin 3 → Ambient →L[ℝ] ℝ := fun k =>
    (EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℂ)
  let Q : Ambient →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ)
  let R : Ambient →L[ℝ] ℝ :=
    Complex.imCLM.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ)
  have h1 := fderiv_embedding_eq_zero (c := 1)
    ((((P 0).hasFDerivAt (x := embedding p)).pow 2).add ((P 1).hasFDerivAt.pow 2) |>.add
      ((P 2).hasFDerivAt.pow 2)) (fun q => sum_sq q) v
  have h2 := fderiv_embedding_eq_zero (c := 1)
    (((Q.hasFDerivAt (x := embedding p)).pow 2).add (R.hasFDerivAt.pow 2)) (fun q => by
      have := Circle.normSq_coe q.2
      rw [Complex.normSq_apply] at this
      simpa [Q, R, embedding, sq] using this) v
  rw [← hA] at h1 h2
  simp [P, Q, R, embedding] at h1 h2
  have h3 := Circle.normSq_coe p.2
  rw [Complex.normSq_apply] at h3
  have hr : radial p (spaceVelocity p v) = (conj (p.2 : ℂ) * A.2).im := by
    rw [hV]
    simp only [radial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination h1 / 2 + (conj (p.2 : ℂ) * A.2).im * sum_sq p
  refine Prod.ext ?_ ?_
  · rw [ambientVelocity, hr, hV, add_sub_cancel_right]
  · rw [ambientVelocity, hr]
    apply Complex.ext
    · simp
      linear_combination ((p.2 : ℂ).re / 2) * h2 - A.2.re * h3
    · simp
      linear_combination ((p.2 : ℂ).im / 2) * h2 - A.2.im * h3

/-- A linear function of the ambient space as a one-form. -/
def constForm (f : Ambient →L[ℝ] ℝ) : Ambient [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Ambient ℝ (0 : Fin 1) f

/-- The coordinates of space on the ambient space. -/
def coordinate (k : Fin 3) : Ambient →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℂ)

/-- The ambient form as a combination of constant forms. -/
theorem ambientForm_eq : ambientForm = fun a : Ambient =>
    a.1 2 • constForm (coordinate 0) - a.1 0 • constForm (coordinate 2) -
      a.1 1 • (Complex.reCLM a.2 • constForm (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ _ ℂ)) -
        Complex.imCLM a.2 • constForm (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ _ ℂ))) := by
  funext a
  ext v
  simp [ambientForm, constForm, coordinate]

/-- The ambient form is smooth. -/
theorem isSmoothForm_ambientForm : Manifold.IsSmoothForm 𝓘(ℝ, Ambient) (M := Ambient)
    ambientForm := by
  refine (Manifold.isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 ?_
  rw [ambientForm_eq]
  fun_prop

/-- The value of the form. -/
theorem form_apply (p : Space) (v : TangentSpace (𝓡 3) p) (w : Fin 1 → TangentSpace (𝓡 3) p)
    (hw : w 0 = v) : form p w =
      (p.1 : EuclideanSpace ℝ (Fin 3)) 2 * spaceVelocity p v 0 -
        (p.1 : EuclideanSpace ℝ (Fin 3)) 0 * spaceVelocity p v 2 -
        height p * radial p (spaceVelocity p v) := by
  subst hw
  have h3 := Circle.normSq_coe p.2
  rw [Complex.normSq_apply] at h3
  have h : form p w = ambientForm (embedding p)
      (fun i => mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding p (w i)) := rfl
  have h' := mfderiv_embedding p (w 0)
  rw [h, show (fun i => mfderiv (𝓡 3) 𝓘(ℝ, Ambient) embedding p (w i)) = fun _ : Fin 1 =>
    ambientVelocity p (spaceVelocity p (w 0)) from funext fun i => by
      rw [Subsingleton.elim i 0]; exact h']
  simp [ambientForm, embedding, ambientVelocity]
  linear_combination -(height p * radial p (spaceVelocity p (w 0))) * h3

/-- The exterior derivative of the ambient form. -/
theorem extDeriv_ambientForm (x a b : Ambient) : _root_.extDeriv ambientForm x ![a, b] =
    2 * (a.1 2 * b.1 0 - a.1 0 * b.1 2) - 2 * x.1 1 * (a.2.re * b.2.im - a.2.im * b.2.re) -
      a.1 1 * (x.2.re * b.2.im - x.2.im * b.2.re) +
      b.1 1 * (x.2.re * a.2.im - x.2.im * a.2.re) := by
  have hc := fun k => (coordinate k).hasFDerivAt (x := x)
  have hr := (Complex.reCLM.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ)).hasFDerivAt (x := x)
  have hi := (Complex.imCLM.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ)).hasFDerivAt (x := x)
  let cI : Ambient [⋀^Fin 1]→L[ℝ] ℝ := constForm (Complex.imCLM.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ))
  let cR : Ambient [⋀^Fin 1]→L[ℝ] ℝ := constForm (Complex.reCLM.comp
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℂ))
  have h0 := (hc 2).smul_const (constForm (coordinate 0))
  have h1 := (hc 0).smul_const (constForm (coordinate 2))
  have h2 := (hr.smul_const cI).sub (hi.smul_const cR)
  have hd := ((h0.sub h1).sub ((hc 1).smul h2)).congr_of_eventuallyEq (f₁ := ambientForm)
    (Filter.Eventually.of_forall fun y => congrFun ambientForm_eq y)
  rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ, hd.fderiv]
  simp [constForm, coordinate, cI, cR]
  ring

/-- The exterior derivative of the form on vectors with the velocities `U` and `V`. -/
def area (p : Space) (U V : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let y : EuclideanSpace ℝ (Fin 3) := p.1
  2 * ((U 2 - radial p U * y 2) * (V 0 - radial p V * y 0) -
      (U 0 - radial p U * y 0) * (V 2 - radial p V * y 2)) -
    (U 1 - radial p U * y 1) * radial p V + (V 1 - radial p V * y 1) * radial p U

/-- The exterior derivative of the form. -/
theorem extDeriv_form (p : Space) (u v : TangentSpace (𝓡 3) p) :
    Manifold.extDeriv (𝓡 3) form p ![u, v] = area p (spaceVelocity p u) (spaceVelocity p v) := by
  rw [form, Manifold.extDeriv_pullback isSmoothForm_ambientForm contMDiff_embedding,
    Manifold.pullback_apply, Manifold.extDeriv_self (E := Ambient) (V := ℝ) (k := 1) ambientForm]
  have h3 := Circle.normSq_coe p.2
  rw [Complex.normSq_apply] at h3
  have hu := mfderiv_embedding p u
  have hv := mfderiv_embedding p v
  refine Eq.trans (congrArg (_root_.extDeriv ambientForm (embedding p))
    (a₂ := ![ambientVelocity p (spaceVelocity p u), ambientVelocity p (spaceVelocity p v)]) ?_)
    ((extDeriv_ambientForm _ _ _).trans ?_)
  · funext i
    fin_cases i
    exacts [hu, hv]
  · simp [area, embedding, ambientVelocity]
    linear_combination ((spaceVelocity p v 1 - radial p (spaceVelocity p v) * height p) *
      radial p (spaceVelocity p u) - (spaceVelocity p u 1 - radial p (spaceVelocity p u) *
        height p) * radial p (spaceVelocity p v)) * h3

/-- The volume of three vectors of space. -/
def volume (U V W : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  U 0 * (V 1 * W 2 - V 2 * W 1) - U 1 * (V 0 * W 2 - V 2 * W 0) + U 2 * (V 0 * W 1 - V 1 * W 0)

/-- The volume is a determinant. -/
theorem det_basisFun_eq_volume (V : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det V = volume (V 0) (V 1) (V 2) := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, volume]
  ring

/-- The volume of the velocities is a positive multiple of the determinant in the frame. -/
theorem volume_spaceVelocity (p : Space) (v : Fin 3 → TangentSpace (𝓡 3) p) :
    volume (spaceVelocity p (v 0)) (spaceVelocity p (v 1)) (spaceVelocity p (v 2)) =
      (1 / 2) ^ 3 * (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ p)).det v := by
  let B := SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ p)
  let D := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.compLinearMap (spaceVelocity p)
  have h1 : D B = (1 / 2) ^ 3 := by
    have h : (fun k => spaceVelocity p (B k)) =
        fun k => (1 / 2 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k := funext fun k => by
      rw [IsLocalFrameOn.toBasisAt_coe, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, FloerAnalysis.SphereCircleFinger.spaceVelocity_eq]
      exact SphereCircleModel.mfderiv_developing_frame k p
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (fun k => spaceVelocity p (B k)) = _
    rw [h, AlternatingMap.map_smul_univ, Basis.det_self]
    simp
  have h2 := DFunLike.congr_fun (D.eq_smul_basis_det B) v
  rw [h1] at h2
  exact (det_basisFun_eq_volume _).symm.trans h2

/-- The velocities of a basis that is negative for the frame have negative volume. -/
theorem volume_neg {p : Space}
    {b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p)}
    (hb : b.orientation = (-SphereCircleModel.orientation).toFun p) :
    volume (spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 0)))
      (spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 1)))
      (spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 2))) < 0 := by
  let B := SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ p)
  let e : Fin 3 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have h1 : (B.reindex e).det b < 0 :=
    lt_of_le_of_ne (not_lt.1 fun h => ((B.reindex e).orientation_ne_iff_eq_neg b.orientation).2 hb
      (((B.reindex e).orientation_eq_iff_det_pos b).2 h).symm) ((B.reindex e).isUnit_det b).ne_zero
  rw [Basis.det_reindex] at h1
  exact (volume_spaceVelocity p (b ∘ e)).trans_lt (mul_neg_of_pos_of_neg (by norm_num) h1)

/-- The form is a positive contact form for the orientation that the frame reverses. -/
theorem isContactForm_form : Manifold3.IsContactForm (-SphereCircleModel.orientation) form := by
  refine ⟨isSmoothForm_ambientForm.pullback contMDiff_embedding, fun p b hb => ?_⟩
  have hv := volume_neg hb
  rw [show (fun i => b (finCongr finrank_euclideanSpace_fin.symm i)) =
      ![b (finCongr finrank_euclideanSpace_fin.symm 0),
        b (finCongr finrank_euclideanSpace_fin.symm 1),
        b (finCongr finrank_euclideanSpace_fin.symm 2)] by funext i; fin_cases i <;> rfl,
    Manifold.wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_form, extDeriv_form, extDeriv_form, form_apply p _ _ rfl, form_apply p _ _ rfl,
    form_apply p _ _ rfl]
  simp only [Matrix.cons_val_zero]
  generalize spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 0)) = U at hv ⊢
  generalize spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 1)) = V at hv ⊢
  generalize spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 2)) = W at hv ⊢
  have h1 := sum_sq p
  refine lt_of_lt_of_eq (mul_pos_of_neg_of_neg
    (neg_neg_of_pos (by positivity : 0 < 1 + height p ^ 2)) hv) ?_
  simp only [area, radial, volume]
  linear_combination (U 0 * (V 1 * W 2 - V 2 * W 1) - U 1 * (V 0 * W 2 - V 2 * W 0) +
    U 2 * (V 0 * W 1 - V 1 * W 0)) * h1

/-- The function that vanishes on the binding, on the ambient space. -/
def ambientPage : Ambient →L[ℝ] ℂ :=
  (coordinate 2).smulRight Complex.I - (coordinate 0).smulRight (1 : ℂ)

/-- The function on the product. -/
theorem ambientPage_embedding (p : Space) : ambientPage (embedding p) = pageFun p := by
  apply Complex.ext <;> simp [ambientPage, embedding, pageFun, coordinate]

/-- The function is smooth. -/
theorem contMDiff_pageFun : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ pageFun :=
  (funext ambientPage_embedding : ambientPage ∘ embedding = pageFun) ▸
    ambientPage.contDiff.contMDiff.comp contMDiff_embedding

/-- The turning of the pages along a vector of space, times the square of the norm of
`pageFun`. -/
def turning (p : Space) (V : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p.1 : EuclideanSpace ℝ (Fin 3)) 2 * V 0 - (p.1 : EuclideanSpace ℝ (Fin 3)) 0 * V 2

/-- Off the binding the projection is smooth with values in the circle. -/
theorem contMDiffAt_angle {p : Space} (hp : pageFun p ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ angle p ∧ ‖angle p‖ = 1 := by
  refine ⟨(ContactOpenBook.contDiffAt_unit hp).contMDiffAt.comp p (contMDiff_pageFun p), ?_⟩
  simp [angle, hp]

/-- The derivative of the argument of the projection. -/
theorem im_conj_angle {p : Space} (hp : pageFun p ≠ 0) (v : TangentSpace (𝓡 3) p) :
    (conj (angle p) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) angle p v)).im =
      turning p (spaceVelocity p v) / ‖pageFun p‖ ^ 2 := by
  have hg := (ContactOpenBook.contDiffAt_unit hp).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h := mfderiv_comp_apply p hg.mdifferentiableAt
    ((contMDiff_pageFun p).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at h
  rw [show angle = (fun z : ℂ => z / (‖z‖ : ℂ)) ∘ pageFun from rfl, h]
  refine (ContactOpenBook.im_conj_unit_fderiv hp _).trans (congrArg (· / _) ?_)
  have h1 := ambientPage.hasMFDerivAt.comp p
    ((contMDiff_embedding p).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show ambientPage ∘ embedding = pageFun from funext ambientPage_embedding] at h1
  have h2 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) pageFun p v) =
      ambientPage (ambientVelocity p (spaceVelocity p v)) := by
    rw [h1.mfderiv]
    exact congrArg ambientPage (mfderiv_embedding p v)
  refine (congrArg (fun z : ℂ => (conj (pageFun p) * z).im) h2).trans ?_
  simp [ambientPage, ambientVelocity, coordinate, pageFun, turning]
  ring

/-- The reciprocal of the distance of the points `(-a, ±1, b)` from the origin. -/
def shrink (w : ℂ) : ℝ := (√(1 + ‖w‖ ^ 2))⁻¹

/-- The number is positive. -/
theorem shrink_pos (w : ℂ) : 0 < shrink w := by
  unfold shrink
  positivity

/-- Its square. -/
theorem shrink_sq (w : ℂ) : shrink w ^ 2 * (1 + w.re ^ 2 + w.im ^ 2) = 1 := by
  have h : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [shrink, inv_pow, Real.sq_sqrt (by positivity), h, ← add_assoc]
  exact inv_mul_cancel₀ (by positivity)

/-- It is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => by positivity).inv fun w => by positivity

/-- The point of space over a point of the plane, on the tangent plane of the sphere at a pole. -/
def tangentPoint (i : Fin 2) (w : ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[-w.re, -sign i, w.im]

/-- The point is smooth. -/
theorem contDiff_tangentPoint (i : Fin 2) : ContDiff ℝ ∞ (tangentPoint i) := by
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [Complex.reCLM.contDiff.neg, contDiff_const, Complex.imCLM.contDiff]

/-- A solid torus about a component of the binding. -/
def tubeFun (i : Fin 2) (q : ℝ × ℂ) : Space :=
  (⟨shrink q.2 • tangentPoint i q.2, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    have h1 := shrink_sq q.2
    have h2 := sign_mul_self i
    simp [Fin.sum_univ_three, tangentPoint, mul_pow, sq_abs]
    linear_combination h1 + shrink q.2 ^ 2 * h2⟩, Circle.exp (sign i * q.1))

/-- The solid tori are smooth. -/
theorem contMDiff_tubeFun (i : Fin 2) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (tubeFun i) :=
  SphereCircleModel.contMDiff_ofProd.comp (ContMDiff.prodMk (ContMDiff.codRestrict_sphere
    (((contDiff_shrink.comp contDiff_snd).smul
      ((contDiff_tangentPoint i).comp contDiff_snd)).contMDiff) _)
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff))

/-- The velocities of the solid tori. -/
theorem exists_spaceVelocity_tubeFun (i : Fin 2) (q : ℝ × ℂ) : ∃ r : ℂ →L[ℝ] ℝ, ∀ h : ℝ × ℂ,
    spaceVelocity (tubeFun i q) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubeFun i) q h) =
      shrink q.2 • !₂[-h.2.re, 0, h.2.im] +
        (r h.2 + sign i * h.1 * shrink q.2) • tangentPoint i q.2 := by
  have hs := (contDiff_shrink.differentiable (by simp) q.2).hasFDerivAt
  let Y : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Complex.reCLM.smulRight (EuclideanSpace.single 0 (-1)) +
      Complex.imCLM.smulRight (EuclideanSpace.single 2 1)
  have hY : HasFDerivAt (tangentPoint i) Y q.2 := by
    have h : tangentPoint i = fun w => Y w + EuclideanSpace.single 1 (-sign i) := by
      funext w
      ext k
      fin_cases k <;> simp [tangentPoint, Y]
    rw [h]
    exact Y.hasFDerivAt.add_const _
  have h1 := (hs.comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))).smul
    (hY.comp q (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))
  have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp q
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := q)).const_mul (sign i))).mul_const
      Complex.I).cexp
  have h3 : HasFDerivAt (embedding ∘ tubeFun i) _ q := (h1.prodMk h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => Prod.ext rfl (Circle.coe_exp _))
  refine ⟨fderiv ℝ shrink q.2, fun h => ?_⟩
  rw [spaceVelocity_mfderiv ((contMDiff_tubeFun i q).mdifferentiableAt (by simp)) h3]
  have h4 : Complex.exp (sign i * q.1 * Complex.I) = ((tubeFun i q).2 : ℂ) := by
    simp [tubeFun, Circle.coe_exp]
  have h5 := Circle.normSq_coe (tubeFun i q).2
  rw [Complex.normSq_apply] at h5
  have h6 : Y h.2 = !₂[-h.2.re, 0, h.2.im] := by
    ext k
    fin_cases k <;> simp [Y]
  have h7 : ((tubeFun i q).1 : EuclideanSpace ℝ (Fin 3)) = shrink q.2 • tangentPoint i q.2 := rfl
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', Complex.ofRealCLM_apply,
    smul_eq_mul, h6]
  push_cast
  rw [h4, h7, smul_smul, add_assoc, ← add_smul]
  congr 3
  simp [-mul_eq_mul_right_iff]
  linear_combination (sign i * h.1 * shrink q.2) * h5

/-- The solid tori are positive for the orientation that the frame reverses. -/
theorem preserves_tubeFun (i : Fin 2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (-SphereCircleModel.orientation) (tubeFun i) := by
  intro q
  obtain ⟨r, hr⟩ := exists_spaceVelocity_tubeFun i q
  refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ (tubeFun i q)))
    Manifold3.stdOrientationRealComplex_eq rfl ?_
  have h1 := volume_spaceVelocity (tubeFun i q)
    fun k => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubeFun i) q (Manifold3.realComplexBasis k)
  have h2 := sign_mul_self i
  rw [hr, hr, hr, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
    Manifold3.realComplexBasis_two] at h1
  simp [volume, tangentPoint] at h1
  have h3 := pow_pos (shrink_pos q.2) 3
  refine neg_of_mul_neg_right (a := ((2 : ℝ) ^ 3)⁻¹) (h1.symm.trans_lt ?_) (by positivity)
  refine lt_of_eq_of_lt ?_ (neg_neg_of_pos h3)
  linear_combination -(shrink q.2 ^ 3) * h2

/-- The solid tori are periodic. -/
theorem tubeFun_periodic (i : Fin 2) (t : ℝ) (w : ℂ) :
    tubeFun i (t + 2 * π, w) = tubeFun i (t, w) :=
  Prod.ext rfl (Circle.exp_eq_exp.2 ⟨if i = 0 then 1 else -1, by
    unfold sign; split_ifs <;> push_cast <;> ring⟩)

/-- The solid tori are embedded and disjoint. -/
theorem tubeFun_injective (i j : Fin 2) (s t : ℝ) (w w' : ℂ)
    (h : tubeFun i (s, w) = tubeFun j (t, w')) : i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * π) := by
  have h1 : ∀ k : Fin 3, shrink w * tangentPoint i w k = shrink w' * tangentPoint j w' k := fun k =>
    congrArg (fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3)) k) h
  have ha := shrink_pos w
  have hb := shrink_pos w'
  have e0 := h1 0
  have e1 := h1 1
  have e2 := h1 2
  simp [tangentPoint] at e0 e1 e2
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp [sign] at e1 ⊢ <;> linarith
  subst hij
  have hs : shrink w = shrink w' := by
    have := sign_mul_self i
    linear_combination sign i * e1 - (shrink w - shrink w') * this
  rw [hs] at e0 e2
  have he : Circle.exp (sign i * s) = Circle.exp (sign i * t) :=
    congrArg (fun p : Space => p.2) h
  exact ⟨rfl, Complex.ext (mul_left_cancel₀ hb.ne' e0) (mul_left_cancel₀ hb.ne' e2),
    (binding.injective' i i s t (Prod.ext rfl he)).2⟩

/-- The solid tori about the binding. -/
def tube : Knot.Tube binding where
  toFun := tubeFun
  contMDiff' i := by
    have h := contMDiff_tubeFun i
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  periodic' := tubeFun_periodic
  mfderiv_injective' i q := by
    obtain ⟨A, hA, -⟩ := preserves_tubeFun i q
    have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubeFun i) q) := fun u v h =>
      A.injective ((hA u).trans (h.trans (hA v).symm))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
    exact h1
  injective' := tubeFun_injective
  core' i t := Prod.ext (Subtype.ext (by
    ext k
    fin_cases k <;> simp [tubeFun, tangentPoint, shrink, binding, bindingFun, pole])) rfl

/-- In the solid tori the projection is the angle of the disc coordinate. -/
theorem angle_tubeFun (i : Fin 2) (t : ℝ) (w : ℂ) : angle (tubeFun i (t, w)) = w / (‖w‖ : ℂ) := by
  have h : pageFun (tubeFun i (t, w)) = shrink w * w := by
    apply Complex.ext <;> simp [pageFun, tubeFun, tangentPoint]
  have h1 := shrink_pos w
  rw [angle, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1.le, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 h1.ne')]

/-- The projection is a fibre bundle off the binding. -/
theorem exists_isFiberBundle_angle :
    ∃ p : ↥((⋃ i, range (binding i))ᶜ) → Circle,
      (∀ x, (p x : ℂ) = angle x) ∧ Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  have hne : ∀ x : ↥((⋃ i, range (binding i))ᶜ), pageFun (x : Space) ≠ 0 :=
    fun x h => x.2 ((mem_binding_iff x.1).2 h)
  let p : ↥((⋃ i, range (binding i))ᶜ) → Circle := fun x =>
    ⟨angle x, mem_sphere_zero_iff_norm.2 (contMDiffAt_angle (hne x)).2⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    exact (contMDiffAt_angle (hne x)).1.continuousAt.comp continuous_subtype_val.continuousAt
  have hT : ∀ s (x : ↥((⋃ i, range (binding i))ᶜ)), turn s x ∈ (⋃ i, range (binding i))ᶜ :=
    fun s x h => mul_ne_zero (Circle.coe_ne_zero _) (hne x)
      ((pageFun_turn s x).symm.trans ((mem_binding_iff _).1 h))
  refine ⟨p, fun x => rfl, Manifold3.isFiberBundle_of_flow p hp (fun s x => ⟨turn s x, hT s x⟩)
    ((continuous_turnFun continuous_fst (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    (fun x => Subtype.ext (Prod.ext (Subtype.ext (rotate_zero _)) rfl))
    (fun s t x => Subtype.ext (Prod.ext (Subtype.ext (rotate_add _ _ _)) rfl))
    fun s x => Subtype.ext (angle_turn s x)⟩

/-- The form is positive along the binding. -/
theorem form_binding_pos (i : Fin 2) (t : ℝ) :
    0 < form (binding i t) (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (binding i) t (1 : ℝ)) := by
  rw [form_apply _ _ _ rfl]
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((sign i * t : ℝ) * Complex.I))
      (Complex.exp ((sign i * t : ℝ) * Complex.I) * (sign i * Complex.I)) t := by
    have := (((hasDerivAt_id t).const_mul (sign i)).ofReal_comp.mul_const Complex.I).cexp
    simpa using this
  have h2 : HasFDerivAt (embedding ∘ binding i) _ t :=
    ((hasFDerivAt_const ((pole i : EuclideanSpace ℝ (Fin 3))) t).prodMk
      h1.hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => Prod.ext rfl (Circle.coe_exp _))
  have h3 : spaceVelocity (binding i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (binding i) t (1 : ℝ)) =
      sign i • (pole i : EuclideanSpace ℝ (Fin 3)) := by
    refine (spaceVelocity_mfderiv ((binding.contMDiff' i t).mdifferentiableAt (by simp)) h2
      (1 : ℝ)).trans ?_
    have h5 := Circle.normSq_coe (binding i t).2
    rw [Complex.normSq_apply] at h5
    have h4 : Complex.exp ((sign i * t : ℝ) * Complex.I) = ((binding i t).2 : ℂ) :=
      (Circle.coe_exp _).symm
    rw [h4]
    simp
    exact congrArg (· • (pole i : EuclideanSpace ℝ (Fin 3)))
      (show _ = sign i by linear_combination sign i * h5)
  rw [h3]
  have h4 := sign_mul_self i
  simp [radial, binding, bindingFun, pole]
  show -sign i * (sign i * (sign i * sign i)) < 0
  rw [h4, mul_one, neg_mul, h4]
  norm_num

/-- The square of the distance from the axis of the poles. -/
theorem norm_pageFun_sq (p : Space) : ‖pageFun p‖ ^ 2 =
    (p.1 : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pageFun]
  ring

/-- The turning of the pages and the exterior derivative of the form give the volume. -/
theorem turning_mul_area (p : Space) (U V W : EuclideanSpace ℝ (Fin 3)) :
    turning p U * area p V W - turning p V * area p U W + turning p W * area p U V =
      -‖pageFun p‖ ^ 2 * volume U V W := by
  rw [norm_pageFun_sq]
  simp only [turning, area, radial, volume]
  ring

/-- **The annulus open book supports the standard contact structure of `S² × S¹`.** -/
theorem isSupportingOpenBook :
    Manifold3.IsSupportingOpenBook (-SphereCircleModel.orientation) form binding angle := by
  have hne : ∀ p ∉ ⋃ i, range (binding i), pageFun p ≠ 0 := fun p hp h =>
    hp ((mem_binding_iff p).2 h)
  refine ⟨Nat.two_pos, ⟨fun p hp => ⟨(contMDiffAt_angle (hne p hp)).1,
    (contMDiffAt_angle (hne p hp)).2, fun h0 => ?_⟩, exists_isFiberBundle_angle, tube,
    preserves_tubeFun, fun i t w _ => angle_tubeFun i t w⟩, form,
    ⟨inferInstance, inferInstance, fun _ => form, fun x₀ =>
      (isContactForm_form.1 x₀).comp contDiffOn_snd fun _ hp => hp.2, fun _ => isContactForm_form,
      rfl, rfl⟩, form_binding_pos, fun p hp b hb h01 h2 => ?_⟩
  · have hsurj : Function.Surjective (spaceVelocity p) := by
      let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := spaceVelocity p
      refine (LinearMap.injective_iff_surjective (f := f)).1 fun u v h =>
        FloerAnalysis.SphereCircleFinger.coefficients_injective p
          (congrArg FloerAnalysis.SphereCircleFinger.lineTimesPlane h)
    obtain ⟨v, hv⟩ := hsurj !₂[(p.1 : EuclideanSpace ℝ (Fin 3)) 2, 0,
      -(p.1 : EuclideanSpace ℝ (Fin 3)) 0]
    have h := im_conj_angle (hne p hp) v
    have h1 : turning p !₂[(p.1 : EuclideanSpace ℝ (Fin 3)) 2, 0,
        -(p.1 : EuclideanSpace ℝ (Fin 3)) 0] = ‖pageFun p‖ ^ 2 := by
      rw [norm_pageFun_sq]
      simp [turning]
      ring
    rw [h0, hv, h1, div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (hne p hp)))] at h
    replace h : (conj (angle p) * (0 : ℂ)).im = 1 := h
    simp at h
  · have h3 := volume_neg hb
    have e0 := h01 0 (by decide)
    have e1 := h01 1 (by decide)
    have hn := pow_pos (norm_pos_iff.2 (hne p hp)) 2
    rw [im_conj_angle (hne p hp), div_eq_zero_iff, or_iff_left hn.ne'] at e0 e1
    rw [im_conj_angle (hne p hp), div_pos_iff_of_pos_right hn] at h2
    rw [extDeriv_form]
    generalize spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 0)) = U at *
    generalize spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 1)) = V at *
    generalize spaceVelocity p (b (finCongr finrank_euclideanSpace_fin.symm 2)) = W at *
    have key := turning_mul_area p U V W
    rw [e0, e1, zero_mul, zero_mul, sub_zero, zero_add] at key
    exact (pos_iff_pos_of_mul_pos
      (key.symm ▸ mul_pos_of_neg_of_neg (neg_neg_of_pos hn) h3)).1 h2

end HeegaardFloer.AnnulusBook

end
