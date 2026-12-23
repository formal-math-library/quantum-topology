/-
The Kähler identities for fields of forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerStar
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus

/-!
# The Kähler identities on `ℂ^d`

For a smooth closed field `w` of positive forms of degree two that `J` fixes, the codifferential
`codiff w = ⋆⁻¹ ∘ d ∘ ⋆` is the commutator of the contraction with `J⁻¹ ∘ d ∘ J`.  It follows
that it passes through the product with `w` up to `J⁻¹ ∘ d ∘ J` and that the Laplacian commutes
with `J`.

## Main results

* `HodgeRiemann.Form.IsKahlerField.codiff_mul`: the Kähler identity.
* `HodgeRiemann.Form.IsKahlerField.laplacian_J`: the Laplacian commutes with `J`.
-/

open Finset
open scoped ContDiff Matrix

noncomputable section

namespace HodgeRiemann

variable {d : ℕ}

variable (d) in
/-- The smooth functions on `ℂ^d`. -/
def smoothFun : Subalgebra ℝ ((Fin d → ℂ) → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :=
    show ContDiff ℝ ∞ (f * g) from hf.mul hg
  add_mem' {f g} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :=
    show ContDiff ℝ ∞ (f + g) from hf.add hg
  algebraMap_mem' r := show ContDiff ℝ ∞ fun _ : Fin d → ℂ => r from contDiff_const

variable (d) in
/-- The ring of the smooth functions on `ℂ^d`. -/
def SmoothFun : Type := smoothFun d

namespace SmoothFun

instance : CommRing (SmoothFun d) := inferInstanceAs (CommRing (smoothFun d))

instance : Algebra ℝ (SmoothFun d) := inferInstanceAs (Algebra ℝ (smoothFun d))

/-- A smooth function as an element of the ring. -/
def mk (f : (Fin d → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) : SmoothFun d := (⟨f, hf⟩ : smoothFun d)

/-- The underlying function. -/
def eval : SmoothFun d →ₐ[ℝ] (Fin d → ℂ) → ℝ := (smoothFun d).val

@[simp]
theorem eval_mk (f : (Fin d → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) : eval (mk f hf) = f := rfl

theorem contDiff (f : SmoothFun d) : ContDiff ℝ ∞ (eval f) :=
  Subtype.property f

@[ext]
theorem ext {f g : SmoothFun d} (h : ∀ z, eval f z = eval g z) : f = g :=
  Subtype.ext (funext h)

end SmoothFun

open SmoothFun (eval)

/-- The derivative of smooth functions along the coordinate `a`. -/
def partialDeriv (a : Coord d) : Derivation ℝ (SmoothFun d) (SmoothFun d) :=
  Derivation.mk'
    { toFun := fun f => SmoothFun.mk (fun z => fderiv ℝ (eval f) z (Form.coordVec a))
        (((SmoothFun.contDiff f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      map_add' := fun f g => SmoothFun.ext fun z => by
        simp [fderiv_add ((SmoothFun.contDiff f).differentiable (by simp) z)
          ((SmoothFun.contDiff g).differentiable (by simp) z)]
      map_smul' := fun r f => SmoothFun.ext fun z => by
        simp [fderiv_const_smul ((SmoothFun.contDiff f).differentiable (by simp) z)] }
    fun f g => SmoothFun.ext fun z => by
      simp [fderiv_mul ((SmoothFun.contDiff f).differentiable (by simp) z)
        ((SmoothFun.contDiff g).differentiable (by simp) z)]

theorem partialDeriv_comm (a b : Coord d) (f : SmoothFun d) :
    partialDeriv a (partialDeriv b f) = partialDeriv b (partialDeriv a f) := by
  refine SmoothFun.ext fun z => ?_
  have hf : ContDiffAt ℝ 2 (eval f) z :=
    (SmoothFun.contDiff f).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have h1 : DifferentiableAt ℝ (fderiv ℝ (eval f)) z :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  change fderiv ℝ (fun y => fderiv ℝ (eval f) y (Form.coordVec b)) z _ =
    fderiv ℝ (fun y => fderiv ℝ (eval f) y (Form.coordVec a)) z _
  rw [fderiv_clm_apply h1 (differentiableAt_const _),
    fderiv_clm_apply h1 (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- The evaluation of smooth functions at a point. -/
def evalHom (z : Fin d → ℂ) : SmoothFun d →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ => ℝ) z).comp eval

/-- The field of forms of a family of coefficients. -/
def toField (F : Finset (Coord d) → SmoothFun d) (z : Fin d → ℂ) : Form d :=
  Coord.mapHom (Coord d) (evalHom z) F

/-- The coefficients of a smooth field of forms. -/
def ofField {f : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ ∞ f) :
    Finset (Coord d) → SmoothFun d :=
  fun S => SmoothFun.mk (fun z => f z S) ((Form.coeffCLM S).contDiff.comp hf)

@[simp]
theorem toField_ofField {f : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ ∞ f) :
    toField (ofField hf) = f :=
  funext fun _ => Form.ext fun _ => rfl

theorem contDiff_toField (F : Finset (Coord d) → SmoothFun d) : ContDiff ℝ ∞ (toField F) :=
  contDiff_pi.2 fun S => SmoothFun.contDiff (F S)

namespace Form

/-- The matrix of `J⁻¹` on covectors. -/
def twistMatrix (c b : Coord d) : ℝ :=
  coordFun b (-Complex.I • coordVec c)

theorem Jinv_coordForm (b : Coord d) :
    Jinv d (coordForm b) = ∑ c, twistMatrix c b • coordForm c := by
  rw [Jinv, pullback_coordForm]
  rfl

theorem extD_comp_linear (G : Form d →ₗ[ℝ] Form d) {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    extD (fun y => G (f y)) z = ∑ a, coordForm a * G (fderiv ℝ f z (coordVec a)) := by
  refine sum_congr rfl fun a _ => ?_
  rw [(show HasFDerivAt (fun y => G (f y)) ((LinearMap.toContinuousLinearMap G).comp
    (fderiv ℝ f z)) z from
      (LinearMap.toContinuousLinearMap G).hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

/-- Conjugation of the exterior derivative by `J`. -/
def twistD (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ) : Form d :=
  Jinv d (extD (fun y => J d (f y)) z)

theorem twistD_eq_sum {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ}
    (hf : DifferentiableAt ℝ f z) :
    twistD f z = ∑ a, Jinv d (coordForm a) * fderiv ℝ f z (coordVec a) := by
  rw [twistD, show (fun y => J d (f y)) = fun y => (J d).toLinearMap (f y) from rfl,
    extD_comp_linear _ hf, map_sum]
  simp only [AlgHom.toLinearMap_apply, map_mul, Jinv_J]

theorem extD_J {f : (Fin d → ℂ) → Form d} (z : Fin d → ℂ) :
    extD (fun y => J d (f y)) z = J d (twistD f z) := by
  rw [twistD, J_Jinv]

/-- Applying `J` twice changes the sign of covectors. -/
theorem J_J_coordForm (a : Coord d) : J d (J d (coordForm a)) = -coordForm a := by
  rw [J, ← AlgHom.comp_apply, ← pullback_comp, pullback_coordForm]
  simp [coordFun_coordVec, smul_smul, neg_smul]

theorem twistD_J {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ} (hf : DifferentiableAt ℝ f z) :
    twistD (fun y => J d (f y)) z = -J d (extD f z) := by
  have h : extD (fun y => J d (J d (f y))) z = -J d (J d (extD f z)) := by
    rw [show (fun y => J d (J d (f y))) =
      fun y => ((J d).comp (J d)).toLinearMap (f y) from rfl, extD_comp_linear _ hf]
    simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, extD, map_sum, map_mul, J_J_coordForm,
      neg_mul, sum_neg_distrib, neg_neg]
  rw [twistD, h, map_neg, Jinv_J]

theorem fderiv_apply_coeff {f : (Fin d → ℂ) → Form d} {z : Fin d → ℂ}
    (hf : DifferentiableAt ℝ f z) (v : Fin d → ℂ) (S : Finset (Coord d)) :
    fderiv ℝ f z v S = fderiv ℝ (fun y => f y S) z v := by
  rw [(show HasFDerivAt (fun y => f y S) ((coeffCLM S).comp (fderiv ℝ f z)) z from
    (coeffCLM S).hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  rfl

theorem toField_derivOp (M : Coord d → Coord d → ℝ) (F : Finset (Coord d) → SmoothFun d)
    (z : Fin d → ℂ) : toField (Coord.derivOp partialDeriv M F) z =
      ∑ b, (∑ c, M c b • coordForm c) * fderiv ℝ (toField F) z (coordVec b) := by
  have hd : DifferentiableAt ℝ (toField F) z :=
    (contDiff_toField F).differentiable (by simp) z
  have hm : ∀ b, Coord.mapHom (Coord d) (evalHom z)
      (Coord.mapCoeff (Coord d) (partialDeriv b : SmoothFun d →ₗ[ℝ] SmoothFun d) F) =
        fderiv ℝ (toField F) z (coordVec b) := fun b => funext fun S => by
    rw [fderiv_apply_coeff hd]
    rfl
  simp only [toField, Coord.derivOp, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
    Module.End.mul_apply, Coord.mapHom_wedgeOne, hm]
  simp only [sum_mul, smul_mul_assoc, coordForm_mul_eq_wedgeOne]
  rfl

theorem toField_derivOp_one (F : Finset (Coord d) → SmoothFun d) :
    toField (Coord.derivOp partialDeriv (fun c b => if c = b then 1 else 0) F) =
      extD (toField F) := by
  funext z
  rw [toField_derivOp]
  simp [extD, ite_smul]

theorem toField_derivOp_twist (F : Finset (Coord d) → SmoothFun d) :
    toField (Coord.derivOp partialDeriv twistMatrix F) = twistD (toField F) := by
  funext z
  rw [toField_derivOp, twistD_eq_sum ((contDiff_toField F).differentiable (by simp) z)]
  simp only [Jinv_coordForm]

/-- Three contractions of the product of a covector with a form of degree two. -/
theorem contract_three (a b c e : Coord d) (f : Form d) :
    contract c (contract b (contract a (coordForm e * f))) ∅ =
      2 * ((if e = a then twoCoeff f b c else 0) + (if e = b then twoCoeff f c a else 0) +
        if e = c then twoCoeff f a b else 0) := by
  have hneg : ∀ g : Form d, (-g) ∅ = -(g ∅) := fun g => rfl
  have hz : (0 : Form d) ∅ = (0 : ℝ) := rfl
  simp only [contract_coordForm_mul, map_sub, apply_ite (contract b), apply_ite (contract c),
    map_zero]
  have := twoCoeff_antisymm f a c
  simp only [twoCoeff] at this ⊢
  split_ifs <;> simp [sub_eq_add_neg, add_apply, hneg, hz] <;> linarith

/-- A smooth closed field of positive forms of degree two that `J` fixes. -/
structure IsKahlerField (w : (Fin d → ℂ) → Form d) : Prop where
  contDiff : ContDiff ℝ ∞ w
  mem_gr : ∀ z, w z ∈ gr d 2
  closed : ∀ z, extD w z = 0
  invariant : ∀ z, J d (w z) = w z
  positive : ∀ z (v : Fin d → ℂ), v ≠ 0 → 0 < top 1 (pullback
    ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (w z))

/-- The star after the exterior derivative before the star: the codifferential. -/
def codiff (w : (Fin d → ℂ) → Form d) (f : (Fin d → ℂ) → Form d) (z : Fin d → ℂ) : Form d :=
  starInv (w z) (extD (fun y => star (w y) (f y)) z)

theorem lambda_J {w : Form d} (hJ : J d w = w) (f : Form d) :
    lambda w (J d f) = J d (lambda w f) := by
  have h := lambda_pullback
    (g := (Complex.I • LinearMap.id : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).restrictScalars ℝ)
    (h := (-Complex.I • LinearMap.id : (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ).restrictScalars ℝ)
    (LinearMap.ext fun v => by simp [smul_smul]) w f
  change lambda (J d w) (J d f) = J d (lambda w f) at h
  rwa [hJ] at h

namespace IsKahlerField

variable {w : (Fin d → ℂ) → Form d} (hw : IsKahlerField w)

/-- The matrix of a Kähler field. -/
def coeffFun (a b : Coord d) : SmoothFun d :=
  SmoothFun.mk (fun z => twoCoeff (w z) a b) (Form.contDiff_twoCoeff hw.contDiff a b)

/-- A quarter of the inverse matrix of a Kähler field. -/
def invFun (a b : Coord d) : SmoothFun d :=
  SmoothFun.mk (fun z => inverseCoeff (w z) a b)
    (Form.contDiff_inverseCoeff hw.contDiff (fun z => isUnit_twoMatrix (hw.positive z)) a b)

theorem coeffFun_antisymm (a b : Coord d) : hw.coeffFun b a = -hw.coeffFun a b :=
  SmoothFun.ext fun z => twoCoeff_antisymm (w z) a b

theorem invFun_antisymm (a b : Coord d) : hw.invFun b a = -hw.invFun a b :=
  SmoothFun.ext fun z => inverseCoeff_antisymm (w z) a b

theorem coeffFun_mul_invFun (a b : Coord d) : ∑ c, hw.coeffFun a c * hw.invFun c b =
    if a = b then algebraMap ℝ (SmoothFun d) (1 / 4) else 0 := by
  refine SmoothFun.ext fun z => ?_
  have h := twoCoeff_mul_inverseCoeff (isUnit_twoMatrix (hw.positive z)) a b
  split_ifs with hab <;> simpa [coeffFun, invFun, hab] using h

theorem invFun_mul_coeffFun (a b : Coord d) : ∑ c, hw.invFun a c * hw.coeffFun c b =
    if a = b then algebraMap ℝ (SmoothFun d) (1 / 4) else 0 := by
  refine SmoothFun.ext fun z => ?_
  have h := inverseCoeff_mul_twoCoeff (isUnit_twoMatrix (hw.positive z)) a b
  split_ifs with hab <;> simpa [coeffFun, invFun, hab] using h

theorem closed_along {M : Coord d → Coord d → ℝ}
    (hM : ∀ z, ∑ b, (∑ c, M c b • coordForm c) * fderiv ℝ w z (coordVec b) = 0)
    (a b c : Coord d) :
    (∑ e, M a e • partialDeriv e (hw.coeffFun b c)) +
      (∑ e, M b e • partialDeriv e (hw.coeffFun c a)) +
        ∑ e, M c e • partialDeriv e (hw.coeffFun a b) = 0 := by
  refine SmoothFun.ext fun z => ?_
  have hD : ∀ e x y, fderiv ℝ (fun y' => twoCoeff (w y') x y) z (coordVec e) =
      twoCoeff (fderiv ℝ w z (coordVec e)) x y := fun e x y => by
    rw [(show HasFDerivAt (fun y' => twoCoeff (w y') x y) _ z from
      (((LinearMap.toContinuousLinearMap ((coeffCLM (∅ : Finset (Coord d))).toLinearMap ∘ₗ
        contract y ∘ₗ contract x)).hasFDerivAt.comp z
          (hw.contDiff.differentiable (by simp) z).hasFDerivAt).mul_const (2 : ℝ)⁻¹)).fderiv]
    change (2 : ℝ)⁻¹ * _ = _ / 2
    rw [mul_comm, div_eq_mul_inv]
    rfl
  have h := congrArg (fun g : Form d => contract c (contract b (contract a g)) ∅) (hM z)
  simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, map_zero, sum_apply, smul_apply,
    zero_apply, contract_three] at h
  simp only [mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at h
  simp only [mul_left_comm _ (2 : ℝ), ← mul_sum] at h
  simp [partialDeriv, coeffFun, hD]
  linarith

theorem closed_one (a b c : Coord d) :
    (∑ e, (if a = e then (1 : ℝ) else 0) • partialDeriv e (hw.coeffFun b c)) +
      (∑ e, (if b = e then (1 : ℝ) else 0) • partialDeriv e (hw.coeffFun c a)) +
        ∑ e, (if c = e then (1 : ℝ) else 0) • partialDeriv e (hw.coeffFun a b) = 0 := by
  refine hw.closed_along (M := fun c b => if c = b then 1 else 0) (fun z => ?_) a b c
  refine Eq.trans ?_ (hw.closed z)
  simp [extD, ite_smul]

theorem closed_twist (a b c : Coord d) :
    (∑ e, twistMatrix a e • partialDeriv e (hw.coeffFun b c)) +
      (∑ e, twistMatrix b e • partialDeriv e (hw.coeffFun c a)) +
        ∑ e, twistMatrix c e • partialDeriv e (hw.coeffFun a b) = 0 := by
  refine hw.closed_along (M := twistMatrix) (fun z => ?_) a b c
  simp only [← Jinv_coordForm, ← twistD_eq_sum (hw.contDiff.differentiable (by simp) z), twistD,
    show (fun y => J d (w y)) = w from funext hw.invariant, hw.closed z, map_zero]

theorem toField_quadWedge (F : Finset (Coord d) → SmoothFun d) :
    toField (Coord.quadWedge hw.coeffFun F) = fun z => w z * toField F z :=
  funext fun z => (Coord.mapHom_quadWedge (evalHom z) _ F).trans
    (quadWedge_twoCoeff (hw.mem_gr z) _)

theorem toField_quadContract (F : Finset (Coord d) → SmoothFun d) :
    toField (Coord.quadContract hw.invFun F) = fun z => lambda (w z) (toField F z) :=
  funext fun z => Coord.mapHom_quadContract (evalHom z) _ F

theorem toField_reflection (F : Finset (Coord d) → SmoothFun d) :
    toField (Coord.reflection hw.coeffFun hw.invFun F) =
      fun z => reflection (w z) (toField F z) :=
  funext fun z => Coord.mapHom_reflection (evalHom z) _ _ F

include hw in
theorem contDiff_lambda {g : (Fin d → ℂ) → Form d} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun y => lambda (w y) (g y) := by
  simpa only [hw.toField_quadContract, toField_ofField] using
    contDiff_toField (Coord.quadContract hw.invFun (ofField hg))

theorem toField_sub (F G : Finset (Coord d) → SmoothFun d) :
    toField (F - G) = fun z => toField F z - toField G z :=
  funext fun z => map_sub (Coord.mapHom (Coord d) (evalHom z)) F G

include hw in
/-- The codifferential is the commutator of the contraction with `J⁻¹ ∘ d ∘ J`. -/
theorem codiff_eq {f : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ ∞ f) :
    codiff w f = fun z => lambda (w z) (twistD f z) - twistD (fun y => lambda (w y) (f y)) z := by
  have hJf : ContDiff ℝ ∞ fun y => J d (f y) :=
    (LinearMap.toContinuousLinearMap (J d).toLinearMap).contDiff.comp hf
  funext z
  have h := congrFun (congrArg toField (LinearMap.congr_fun (Coord.reflection_mul_codiff
    partialDeriv hw.coeffFun_antisymm hw.invFun_antisymm hw.coeffFun_mul_invFun
    hw.invFun_mul_coeffFun hw.closed_one
    (Coord.jacobi_of_closed partialDeriv hw.invFun_antisymm hw.coeffFun_mul_invFun
      hw.invFun_mul_coeffFun hw.closed_one)) (ofField hJf))) z
  simp only [Module.End.mul_apply, toField_derivOp_one, hw.toField_reflection, Coord.codiff,
    LinearMap.sub_apply, toField_sub, hw.toField_quadContract, toField_ofField] at h
  have hJl : (fun y => lambda (w y) (J d (f y))) = fun y => J d (lambda (w y) (f y)) :=
    funext fun y => lambda_J (hw.invariant y) (f y)
  rw [hJl, extD_J, extD_J, lambda_J (hw.invariant z), ← map_sub, ← star_apply] at h
  exact (congrArg (starInv (w z)) h.symm).trans (starInv_star _ _)

include hw in
/-- The Kähler identity between the product with the form and the codifferential. -/
theorem codiff_mul {f : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ ∞ f) (z : Fin d → ℂ) :
    codiff w (fun y => w y * f y) z = w z * codiff w f z - twistD f z := by
  have hwf : ContDiff ℝ ∞ fun y => w y * f y :=
    hw.toField_quadWedge (ofField hf) ▸ (by simpa using contDiff_toField _)
  have h := congrFun (congrArg toField (LinearMap.congr_fun (Coord.quadWedge_mul_codiff
    partialDeriv hw.coeffFun_antisymm hw.coeffFun_mul_invFun hw.invFun_mul_coeffFun
    hw.closed_twist) (ofField hf))) z
  have hadd : ∀ F G : Finset (Coord d) → SmoothFun d,
      toField (F + G) = fun z => toField F z + toField G z :=
    fun F G => funext fun z => map_add (Coord.mapHom (Coord d) (evalHom z)) F G
  simp only [Module.End.mul_apply, LinearMap.add_apply, hadd, hw.toField_quadWedge, Coord.codiff,
    LinearMap.sub_apply, toField_sub, hw.toField_quadContract, toField_derivOp_twist,
    toField_ofField] at h
  rw [hw.codiff_eq hwf, hw.codiff_eq hf]
  exact eq_sub_of_add_eq h.symm

/-- The commutator of the contraction with the exterior derivative. -/
def lefschetzCodiff (w g : (Fin d → ℂ) → Form d) (z : Fin d → ℂ) : Form d :=
  lambda (w z) (extD g z) - extD (fun y => lambda (w y) (g y)) z

theorem toField_codiff_one (F : Finset (Coord d) → SmoothFun d) :
    toField (Coord.codiff partialDeriv hw.invFun (fun c b => if c = b then 1 else 0) F) =
      lefschetzCodiff w (toField F) := by
  rw [Coord.codiff, LinearMap.sub_apply, toField_sub, Module.End.mul_apply, Module.End.mul_apply,
    hw.toField_quadContract, toField_derivOp_one, toField_derivOp_one, hw.toField_quadContract]
  rfl

theorem toField_codiff_twist (F : Finset (Coord d) → SmoothFun d) :
    toField (Coord.codiff partialDeriv hw.invFun twistMatrix F) = codiff w (toField F) := by
  rw [hw.codiff_eq (contDiff_toField F), Coord.codiff, LinearMap.sub_apply, toField_sub,
    Module.End.mul_apply, Module.End.mul_apply, hw.toField_quadContract, toField_derivOp_twist,
    toField_derivOp_twist, hw.toField_quadContract]

include hw in
/-- The codifferential after `J`. -/
theorem codiff_J {g : (Fin d → ℂ) → Form d} (hg : ContDiff ℝ ∞ g) :
    codiff w (fun y => J d (g y)) = fun z => -J d (lefschetzCodiff w g z) := by
  have hJg : ContDiff ℝ ∞ fun y => J d (g y) :=
    (LinearMap.toContinuousLinearMap (J d).toLinearMap).contDiff.comp hg
  funext z
  rw [hw.codiff_eq hJg]
  simp only [fun y => lambda_J (hw.invariant y) (g y), twistD_J (hg.differentiable (by simp) z),
    twistD_J ((hw.contDiff_lambda hg).differentiable (by simp) z), map_neg,
    lambda_J (hw.invariant z), lefschetzCodiff, map_sub]
  abel

include hw in
/-- The Laplacian commutes with `J`. -/
theorem laplacian_J {f : (Fin d → ℂ) → Form d} (hf : ContDiff ℝ ∞ f) (z : Fin d → ℂ) :
    extD (codiff w fun y => J d (f y)) z + codiff w (extD fun y => J d (f y)) z =
      J d (extD (codiff w f) z + codiff w (extD f) z) := by
  have htwist : ContDiff ℝ ∞ (twistD f) :=
    (congrArg (ContDiff ℝ ∞) ((toField_derivOp_twist (ofField hf)).trans
      (congrArg twistD (toField_ofField hf)))).mp (contDiff_toField _)
  have hδs : ContDiff ℝ ∞ (lefschetzCodiff w f) :=
    (congrArg (ContDiff ℝ ∞) ((hw.toField_codiff_one (ofField hf)).trans
      (congrArg (lefschetzCodiff w) (toField_ofField hf)))).mp (contDiff_toField _)
  have h := congrArg (fun F => toField F z) (LinearMap.congr_fun (Coord.derivOp_mul_codiff
    partialDeriv partialDeriv_comm hw.invFun (fun c b => if c = b then 1 else 0) twistMatrix)
      (ofField hf))
  have hadd : ∀ F G : Finset (Coord d) → SmoothFun d,
      toField (F + G) z = toField F z + toField G z :=
    fun F G => map_add (Coord.mapHom (Coord d) (evalHom z)) F G
  have hneg : ∀ F : Finset (Coord d) → SmoothFun d, toField (-F) z = -toField F z :=
    fun F => map_neg (Coord.mapHom (Coord d) (evalHom z)) F
  simp only [LinearMap.add_apply, LinearMap.neg_apply, Module.End.mul_apply, hadd, hneg,
    toField_derivOp_one, toField_derivOp_twist, hw.toField_codiff_one, hw.toField_codiff_twist,
    toField_ofField] at h
  rw [h, hw.codiff_J hf,
    show extD (fun y => J d (f y)) = fun y => J d (twistD f y) from funext fun y => extD_J y,
    hw.codiff_J htwist]
  rw [show (fun z => -J d (lefschetzCodiff w f z)) =
      fun z => (-(J d).toLinearMap) (lefschetzCodiff w f z) from rfl,
    extD_comp_linear _ (hδs.differentiable (by simp) z),
    twistD_eq_sum (hδs.differentiable (by simp) z)]
  simp only [LinearMap.neg_apply, AlgHom.toLinearMap_apply, mul_neg, sum_neg_distrib,
    neg_add, map_add, map_neg, map_sum, map_mul, J_Jinv]

end IsKahlerField

end Form

end HodgeRiemann
