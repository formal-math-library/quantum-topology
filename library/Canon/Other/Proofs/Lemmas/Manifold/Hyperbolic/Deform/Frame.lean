import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameOperator
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Chart
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Forms with values in the Lie algebra in the invariant frame

The value of a form at a point is read at the base point through the translation and the dilation
that carry one to the other. The fibre then has a fixed inner product, the frame derivatives of
such values differ from the values of the derivatives by constant endomorphisms, and the exterior
derivative becomes an operator with constant coefficients.

## Main results

* `Canon.EquivariantForm.frameDeriv_toFibre`
* `Canon.EquivariantForm.frameForm_extDeriv`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped ContDiff MatrixGroups

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- The fibre at the base point: the coordinates `(√2 a, b, c)` of `!![a, b; c, -a]`. -/
abbrev Fibre : Type := EuclideanSpace ℂ (Fin 3)

/-- The coordinates of the Lie algebra in which `fibreNormSq` is the square of the norm. -/
def fibreCoord : Sl2 ≃L[ℝ] Fibre :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => !₂[(Real.sqrt 2 : ℂ) * X 0, X 1, X 2]
      map_add' := fun X Y => PiLp.ext fun i => by fin_cases i <;> simp [mul_add]
      map_smul' := fun r X => PiLp.ext fun i => by
        fin_cases i <;> simp [Complex.real_smul]
        ring
      invFun := fun Y => !₂[Y 0 / (Real.sqrt 2 : ℂ), Y 1, Y 2]
      left_inv := fun X => PiLp.ext fun i => by fin_cases i <;> simp
      right_inv := fun Y => PiLp.ext fun i => by fin_cases i <;> simp [mul_div_cancel₀] }

/-- The coordinates of an element of the Lie algebra. -/
theorem fibreCoord_apply (X : Sl2) : fibreCoord X = !₂[(Real.sqrt 2 : ℂ) * X 0, X 1, X 2] := rfl

/-- The fibre norm is the norm of the coordinates. -/
theorem norm_fibreCoord_sq (X : Sl2) : ‖fibreCoord X‖ ^ 2 = fibreNormSq X := by
  simp [fibreCoord_apply, fibreNormSq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow]

/-- The brackets with `N = !![0, 1; 0, 0]`, `iN` and `H / 2`, for `H = !![1, 0; 0, -1]`, in the
coordinates of the fibre. -/
def frameShift (a : Fin 3) : Fibre →L[ℝ] Fibre :=
  ((Matrix.toEuclideanLin (![!![0, 0, (Real.sqrt 2 : ℂ); -(Real.sqrt 2 : ℂ), 0, 0; 0, 0, 0],
    !![0, 0, Complex.I * Real.sqrt 2; -(Complex.I * Real.sqrt 2), 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 1, 0; 0, 0, -1]] a)).toContinuousLinearMap).restrictScalars ℝ

/-- The bracket with `N`. -/
theorem frameShift_zero (Y : Fibre) :
    frameShift 0 Y = !₂[(Real.sqrt 2 : ℂ) * Y 2, -(Real.sqrt 2 : ℂ) * Y 0, 0] := by
  ext i
  fin_cases i <;> simp [frameShift, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The bracket with `iN`. -/
theorem frameShift_one (Y : Fibre) :
    frameShift 1 Y =
      !₂[Complex.I * Real.sqrt 2 * Y 2, -(Complex.I * Real.sqrt 2) * Y 0, 0] := by
  ext i
  fin_cases i <;> simp [frameShift, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The bracket with `H / 2`. -/
theorem frameShift_two (Y : Fibre) : frameShift 2 Y = !₂[0, Y 1, -Y 2] := by
  ext i
  fin_cases i <;> simp [frameShift, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The horizontal coordinate of a point. -/
def horizontal : Space →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

/-- An element of the Lie algebra at `v`, read at the base point. -/
def toFibre (v : Space) : Sl2 →L[ℝ] Fibre :=
  fibreCoord.toContinuousLinearMap.comp (Sl2.adjoint (toBasePoint v))

/-- The reading at the base point in coordinates. -/
theorem toFibre_apply {v : Space} (hv : v ∈ upperHalf) (X : Sl2) :
    toFibre v X = !₂[(Real.sqrt 2 : ℂ) * (X 0 - horizontal v * X 2),
      (X 1 + 2 * horizontal v * X 0 - horizontal v ^ 2 * X 2) / (v 2 : ℂ),
      (v 2 : ℂ) * X 2] := by
  have hs : (Real.sqrt (v 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hv).ne'
  have hsq : (Real.sqrt (v 2) : ℂ) ^ 2 = (v 2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hv)]
  have hz : (⟨v 0, v 1⟩ : ℂ) = horizontal v := by
    apply Complex.ext <;> simp [horizontal]
  rw [toFibre, ContinuousLinearMap.comp_apply, toBasePoint, dif_pos (show 0 < v 2 from hv),
    Sl2.adjoint_toIsometryEquiv, hz]
  generalize hw : horizontal v = z
  set r : ℂ := (Real.sqrt (v 2) : ℂ) with hr
  set A : SL(2, ℂ) := dilationMatrix (Units.mk0 r⁻¹ (inv_ne_zero hs)) * translationMatrix
    (-z) with hA0
  have hA : A.1 = !![r⁻¹, -(r⁻¹ * z); 0, r] := by
    simp only [hA0, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [translationMatrix, dilationMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hA' : (A⁻¹).1 = !![r, r⁻¹ * z; 0, r⁻¹] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hA, Matrix.adjugate_fin_two]
    simp
  rw [hA, hA']
  refine (fibreCoord_apply _).trans (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp [Sl2.ofMatrix, Sl2.toMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← hsq] <;>
    field_simp <;> ring

/-- Reading at the base point depends smoothly on the point. -/
theorem contDiffOn_toFibre : ContDiffOn ℝ ∞ toFibre upperHalf := by
  refine contDiffOn_clm_apply.2 fun X => ContDiffOn.congr ?_ fun w hw => toFibre_apply hw X
  have ht : ContDiffOn ℝ ∞ (fun w : Space => (w 2 : ℂ)) upperHalf :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))).contDiff.contDiffOn
  have hti : ContDiffOn ℝ ∞ (fun w : Space => (w 2 : ℂ)⁻¹) upperHalf :=
    ht.inv fun w hw => Complex.ofReal_ne_zero.2 (ne_of_gt hw)
  have hz : ContDiffOn ℝ ∞ (fun w => horizontal w) upperHalf := horizontal.contDiff.contDiffOn
  refine (contDiffOn_piLp 2).2 fun i => ?_
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, div_eq_mul_inv] <;> fun_prop

/-- Reading at the base point preserves differentiability. -/
theorem differentiableAt_toFibre {v : Space} (hv : v ∈ upperHalf) {Y : Space → Sl2}
    (hY : DifferentiableAt ℝ Y v) : DifferentiableAt ℝ (fun w => toFibre w (Y w)) v :=
  ((contDiffOn_toFibre.contDiffAt (isOpen_upperHalf.mem_nhds hv)).differentiableAt
    (by simp)).clm_apply hY

/-- The derivative of a value read at the base point. -/
theorem frameDeriv_toFibre {v : Space} (hv : v ∈ upperHalf) {Y : Space → Sl2}
    (hY : DifferentiableAt ℝ Y v) (a : Fin 3) :
    frameDeriv a (fun w => toFibre w (Y w)) v =
      toFibre v (frameDeriv a Y v) - frameShift a (toFibre v (Y v)) := by
  have hev : (fun w => toFibre w (Y w)) =ᶠ[𝓝 v] fun w =>
      !₂[(Real.sqrt 2 : ℂ) * (Y w 0 - horizontal w * Y w 2),
        (Y w 1 + 2 * horizontal w * Y w 0 - horizontal w ^ 2 * Y w 2) / (w 2 : ℂ),
        (w 2 : ℂ) * Y w 2] := by
    filter_upwards [isOpen_upperHalf.mem_nhds hv] with w hw
    exact toFibre_apply hw _
  have hv0 : (v 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hv)
  set Y' : Space →L[ℝ] Sl2 := fderiv ℝ Y v with hY'
  set p : Fin 3 → Sl2 →L[ℝ] ℂ := fun i => (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
    with hp
  have hc : ∀ i : Fin 3, HasFDerivAt (fun w => Y w i) ((p i).comp Y') v :=
    fun i => (p i).hasFDerivAt.comp v hY.hasFDerivAt
  have hz : HasFDerivAt (fun w => horizontal w) horizontal v := horizontal.hasFDerivAt
  have ht : HasFDerivAt (fun w : Space => (w 2 : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (2 : Fin 3))) v :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))).hasFDerivAt
  have h0 := ((hc 0).sub (hz.mul (hc 2))).const_mul (Real.sqrt 2 : ℂ)
  have h1 := (((hc 1).add ((hz.const_mul 2).mul (hc 0))).sub ((hz.pow 2).mul (hc 2))).mul
    (((hasDerivAt_inv hv0).hasFDerivAt.restrictScalars ℝ).comp v ht)
  have h2 := ht.mul (hc 2)
  have hd := differentiableAt_toFibre hv hY
  have hval : ∀ i : Fin 3, ∀ L : Space →L[ℝ] ℂ,
      HasFDerivAt (fun w => (!₂[(Real.sqrt 2 : ℂ) * (Y w 0 - horizontal w * Y w 2),
        (Y w 1 + 2 * horizontal w * Y w 0 - horizontal w ^ 2 * Y w 2) / (w 2 : ℂ),
        (w 2 : ℂ) * Y w 2] : Fibre) i) L v →
      ∀ e, fderiv ℝ (fun w => toFibre w (Y w)) v e i = L e := by
    intro i L hL e
    have hh := ((p i).hasFDerivAt.comp v hd.hasFDerivAt).congr_of_eventuallyEq
      (hev.symm.fun_comp (p i))
    exact congr($(hh.unique hL) e)
  refine PiLp.ext fun i => ?_
  have hb : horizontal (EuclideanSpace.single a (1 : ℝ)) = ![1, Complex.I, 0] a := by
    fin_cases a <;> simp [horizontal]
  have h22 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  fin_cases i
  · simp only [frameDeriv, PiLp.smul_apply, PiLp.sub_apply, Fin.zero_eta]
    rw [hval 0 _ h0]
    simp [toFibre_apply hv, hp, ← hY', hb]
    fin_cases a <;> simp [frameShift_zero, frameShift_one, frameShift_two] <;> ring
  · simp only [frameDeriv, PiLp.smul_apply, PiLp.sub_apply, Fin.mk_one]
    rw [hval 1 _ (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp [div_eq_mul_inv]))]
    simp [toFibre_apply hv, hp, ← hY', hb]
    fin_cases a <;> simp [frameShift_zero, frameShift_one, frameShift_two] <;> field_simp <;>
      ring_nf <;> simp only [h22]
  · simp only [frameDeriv, PiLp.smul_apply, PiLp.sub_apply, Fin.reduceFinMk]
    rw [hval 2 _ h2]
    simp [toFibre_apply hv, hp, ← hY']
    fin_cases a <;> simp [frameShift_zero, frameShift_one, frameShift_two]

/-- The value of a form at a point on frame vectors, read at the base point. -/
def frameForm {q : ℕ} (α : Form q) (v : Space) : Space [⋀^Fin q]→L[ℝ] Fibre :=
  ((toFibre v).compContinuousAlternatingMap (α v)).compContinuousLinearMap
    (v 2 • ContinuousLinearMap.id ℝ Space)

/-- The value of a form on multiples of frame vectors. -/
theorem frameForm_apply {q : ℕ} (α : Form q) (v : Space) (u : Fin q → Space) :
    frameForm α v u = v 2 ^ q • toFibre v (α v u) := by
  show toFibre v (α v ((v 2 • ContinuousLinearMap.id ℝ Space) ∘ u)) = _
  rw [show ((v 2 • ContinuousLinearMap.id ℝ Space) ∘ u : Fin q →
    Space) = fun j => v 2 • u j from rfl,
    (α v).map_smul_univ (fun _ => v 2) u, Fin.prod_const, map_smul]

/-- The exterior derivative in the frame: the frame derivative, shifted by the brackets and by
the degree, and alternated. -/
theorem frameForm_extDeriv {q : ℕ} {η : Form q} {v : Space} (hv : v ∈ upperHalf)
    (hη : DifferentiableAt ℝ η v) (u : Fin (q + 1) → Space) :
    frameForm (fun w => extDeriv η w) v u =
      ∑ k : Fin (q + 1), (-1 : ℤ) ^ (k : ℕ) • ∑ a, u k a •
        (frameDeriv a (fun w => frameForm η w (k.removeNth u)) v +
          frameShift a (frameForm η v (k.removeNth u)) -
          (if a = 2 then (q : ℝ) else 0) • frameForm η v (k.removeNth u)) := by
  rw [frameForm_apply, extDeriv_apply hη, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, smul_comm]
  congr 1
  set w := k.removeNth u
  have hw : DifferentiableAt ℝ (fun x => η x w) v :=
    hη.continuousAlternatingMap_apply_const w
  have hd := differentiableAt_toFibre hv hw
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (u k)]
  simp only [map_sum, map_smul, Finset.smul_sum, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_comm]
  congr 1
  have hp : HasFDerivAt (fun x : Space => x 2 ^ q)
      ((q • v 2 ^ (q - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) v := by
    simpa [smul_smul, nsmul_eq_mul] using
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.pow q
  have hfun : (fun x => frameForm η x w) = fun x => x 2 ^ q • toFibre x (η x w) :=
    funext fun x => frameForm_apply η x w
  have key := frameDeriv_toFibre hv hw a
  rw [hfun, frameForm_apply]
  simp only [frameDeriv] at key ⊢
  rw [(hp.fun_smul hd.hasFDerivAt).fderiv]
  simp only [map_smul, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add,
    smul_smul]
  rw [mul_comm (v 2) (v 2 ^ q), ← smul_smul, key]
  simp only [map_smul, smul_sub, smul_smul]
  have he : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (EuclideanSpace.single a 1) =
      if a = 2 then 1 else 0 := by
    fin_cases a <;> simp [EuclideanSpace.proj]
  have hq : v 2 * (q • v 2 ^ (q - 1)) • (if a = 2 then (1 : ℝ) else 0) =
      (if a = 2 then (q : ℝ) else 0) * v 2 ^ q := by
    rcases q with _ | n <;> split_ifs <;> simp [pow_succ]
    ring
  rw [he, hq, pow_succ]
  abel

end Canon.EquivariantForm

end
