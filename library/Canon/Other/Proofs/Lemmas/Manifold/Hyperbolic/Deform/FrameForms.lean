import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.InvariantOperator
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Staircase
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TripleTransport
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameExterior

/-!
# Forms as fields in the frame

A form with values in the Lie algebra is, in the invariant frame, a field with values in the fibre
or in triples of it. The exterior derivative becomes the operators `dZero`, `dOne` and `dTwo`, the
pullback by an isometry becomes the pullback of fields by its transport, and a form is equivariant
exactly when its field is invariant.

## Main results

* `Canon.EquivariantForm.isEquivariant_iff_isInvariantField_oneField`
* `Canon.EquivariantForm.dZero_zeroField`, `Canon.EquivariantForm.dOne_oneField`
* `Canon.EquivariantForm.isInvariantOperator_dZero`
-/

noncomputable section

open Set Topology MeasureTheory Filter ContinuousAlternatingMap
open scoped ContDiff

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- A function in the frame. -/
def zeroField (η : Form 0) (v : Space) : Fibre := frameForm η v ![]

/-- A one-form in the frame: its values on the frame vectors. -/
def oneField (α : Form 1) (v : Space) : Triple :=
  WithLp.toLp 2 fun a => frameForm α v ![EuclideanSpace.single a 1]

/-- A two-form in the frame, indexed by the missing direction. -/
def twoField (α : Form 2) (v : Space) : Triple :=
  WithLp.toLp 2 fun c =>
    frameForm α v ![EuclideanSpace.single (c + 1) 1, EuclideanSpace.single (c + 2) 1]

/-- A three-form in the frame. -/
def threeField (α : Form 3) (v : Space) : Fibre :=
  frameForm α v fun a => EuclideanSpace.single a 1

/-- The function with a given field. -/
def formZero (f : Space → Fibre) : Form 0 := fun v =>
  constOfIsEmpty ℝ Space (Fin 0) (fromFibre v (f v))

/-- The one-form with a given field. -/
def formOne (V : Space → Triple) : Form 1 := fun v =>
  ofSubsingleton ℝ Space Sl2 0
    (∑ a, (EuclideanSpace.proj a).smulRight ((v 2)⁻¹ • fromFibre v (V v a)))

/-- The two-form with a given field. -/
def formTwo (W : Space → Triple) : Form 2 := fun v =>
  ∑ c, alternatizeUncurryFin ((EuclideanSpace.proj (c + 1)).smulRight
    (ofSubsingleton ℝ Space Sl2 (0 : Fin 1)
      ((EuclideanSpace.proj (c + 2)).smulRight ((v 2 ^ 2)⁻¹ • fromFibre v (W v c)))))

/-- The pullback of a form by an isometry. -/
def pullForm {q : ℕ} (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (α : Form q) : Form q := fun v =>
  (Sl2.adjoint γ⁻¹).compContinuousAlternatingMap
    ((α (chartMap γ v)).compContinuousLinearMap (fderiv ℝ (chartMap γ) v))

/-- The transport of a three-form in the frame. -/
def threeTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) : Fibre →L[ℝ] Fibre :=
  (rotationMatrix γ v).det • fibreTransport γ v

variable {v : Space}

/-! ### The fields of given forms and the forms of given fields -/

/-- The field of the function of a field. -/
@[simp]
theorem zeroField_formZero (f : Space → Fibre) (v : Space) : zeroField (formZero f) v = f v := by
  simp [zeroField, frameForm_apply, formZero]

/-- The function of the field of a function. -/
@[simp]
theorem formZero_zeroField (η : Form 0) (v : Space) : formZero (zeroField η) v = η v := by
  ext1 u
  simp [formZero, zeroField, frameForm_apply, Subsingleton.elim u ![]]

/-- A one-form on a vector is the sum of its values on the coordinate vectors. -/
theorem map_vec_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space [⋀^Fin 1]→L[ℝ] F) (x : Space) :
    f ![x] = ∑ a, x a • f ![EuclideanSpace.single a 1] := by
  have h : ∀ y, f ![y] = f.curryLeft y ![] := fun y => (curryLeft_apply_apply f y ![]).symm
  simp only [h]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
  simp [ContinuousAlternatingMap.sum_apply]

/-- A two-form on two vectors is the sum over the coordinate planes. -/
theorem map_vec_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space [⋀^Fin 2]→L[ℝ] F) (x y : Space) :
    f ![x, y] = ∑ c, (x (c + 1) * y (c + 2) - x (c + 2) * y (c + 1)) •
      f ![EuclideanSpace.single (c + 1) 1, EuclideanSpace.single (c + 2) 1] := by
  have h : ∀ a b, f ![a, b] = (f.curryLeft a).curryLeft b ![] := fun a b => by
    rw [curryLeft_apply_apply, curryLeft_apply_apply]
  have h0 : ∀ a, f ![a, a] = 0 := fun a =>
    f.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl zero_ne_one
  have hs : ∀ a b, f ![b, a] = -f ![a, b] := fun a b => by
    exact (congrArg f (funext fun i => by fin_cases i <;> rfl)).trans
      (f.toAlternatingMap.map_swap ![a, b] (zero_ne_one : (0 : Fin 2) ≠ 1))
  have hexp : f ![x, y] = ∑ i, ∑ j, (x i * y j) •
      f ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
    simp only [h]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x,
      ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
    simp [ContinuousAlternatingMap.sum_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [hexp]
  simp only [Fin.sum_univ_three, h0, hs (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single 1 1), hs (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single 2 1), hs (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single 0 1), Fin.reduceAdd, smul_neg, sub_smul, smul_zero, zero_add, add_zero]
  abel

/-- The field of the one-form of a field. -/
theorem oneField_formOne (hv : v ∈ upperHalf) (V : Space → Triple) :
    oneField (formOne V) v = V v := by
  refine PiLp.ext fun a => ?_
  simp [oneField, frameForm_apply, formOne, (ne_of_gt hv : v 2 ≠ 0), PiLp.single_apply]

/-- The one-form of the field of a one-form. -/
theorem formOne_oneField (hv : v ∈ upperHalf) (α : Form 1) : formOne (oneField α) v = α v := by
  ext1 u
  rw [show u = ![u 0] from funext fun i => by fin_cases i; rfl, map_vec_one (α v)]
  simp [formOne, oneField, frameForm_apply, (ne_of_gt hv : v 2 ≠ 0)]

/-- The field of the two-form of a field. -/
theorem twoField_formTwo (hv : v ∈ upperHalf) (W : Space → Triple) :
    twoField (formTwo W) v = W v := by
  refine PiLp.ext fun c => ?_
  have h0 : ∀ x y : Space, (0 : Fin 2).removeNth ![x, y] = ![y] := fun x y =>
    funext fun i => by fin_cases i; rfl
  have h1 : ∀ x y : Space, (1 : Fin 2).removeNth ![x, y] = ![x] := fun x y =>
    funext fun i => by fin_cases i; rfl
  fin_cases c <;>
    simp [twoField, frameForm_apply, formTwo, Fin.sum_univ_three, Fin.sum_univ_two,
      alternatizeUncurryFin_apply, h0, h1, (ne_of_gt hv : v 2 ≠ 0), PiLp.single_apply]

/-! ### Smoothness and measurability -/

/-- The values of a smooth form on frame vectors are smooth. -/
theorem contDiffOn_frameForm {q : ℕ} {α : Form q} (hα : ContDiffOn ℝ ∞ α upperHalf)
    (u : Fin q → Space) : ContDiffOn ℝ ∞ (fun w => frameForm α w u) upperHalf := by
  simp only [frameForm_apply]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.pow q).smul
    (contDiffOn_toFibre.clm_apply
      ((ContinuousAlternatingMap.apply ℝ Space Sl2 u).contDiff.comp_contDiffOn hα))

/-- The field of a smooth one-form is smooth. -/
theorem contDiffOn_oneField {α : Form 1} (hα : ContDiffOn ℝ ∞ α upperHalf) :
    ContDiffOn ℝ ∞ (oneField α) upperHalf :=
  (contDiffOn_piLp 2).2 fun _ => contDiffOn_frameForm hα _

/-- The field of a smooth two-form is smooth. -/
theorem contDiffOn_twoField {α : Form 2} (hα : ContDiffOn ℝ ∞ α upperHalf) :
    ContDiffOn ℝ ∞ (twoField α) upperHalf :=
  (contDiffOn_piLp 2).2 fun _ => contDiffOn_frameForm hα _

/-- The function of a smooth field is smooth. -/
theorem contDiffOn_formZero {f : Space → Fibre} (hf : ContDiffOn ℝ ∞ f upperHalf) :
    ContDiffOn ℝ ∞ (formZero f) upperHalf :=
  (constOfIsEmptyLIE ℝ Space Sl2 (Fin 0)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_fromFibre.clm_apply hf)

/-- The one-form of a smooth field is smooth. -/
theorem contDiffOn_formOne {V : Space → Triple} (hV : ContDiffOn ℝ ∞ V upperHalf) :
    ContDiffOn ℝ ∞ (formOne V) upperHalf :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := Space) (F := Sl2)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (ContDiffOn.sum fun a _ => contDiffOn_const.smulRight
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.inv
        fun _ hw => ne_of_gt hw).smul
        (contDiffOn_fromFibre.clm_apply ((component a).contDiff.comp_contDiffOn hV))))

/-- The two-form of a smooth field is smooth. -/
theorem contDiffOn_formTwo {W : Space → Triple} (hW : ContDiffOn ℝ ∞ W upperHalf) :
    ContDiffOn ℝ ∞ (formTwo W) upperHalf := by
  refine ContDiffOn.sum fun c _ => ?_
  refine ((alternatizeUncurryFinCLM ℝ Space Sl2 (n := 1)).contDiff.comp_contDiffOn
    (contDiffOn_const.smulRight
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := Space) (F := Sl2)
          (0 : Fin 1)).toContinuousLinearEquiv.contDiff.comp_contDiffOn
        (contDiffOn_const.smulRight
          ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffOn.pow 2).inv
            fun w hw => pow_ne_zero _ (ne_of_gt hw)).smul
            (contDiffOn_fromFibre.clm_apply ((component c).contDiff.comp_contDiffOn hW))))))).congr
    fun w _ => (alternatizeUncurryFinCLM_apply _).symm

/-- The values of the function of a measurable field are measurable. -/
theorem aestronglyMeasurable_formZero {f : Space → Fibre}
    (hf : AEStronglyMeasurable f halfMeasure) (u : Fin 0 → Space) :
    AEStronglyMeasurable (fun w => formZero f w u) (volume.restrict upperHalf) :=
  (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fibre) (F := Sl2)).continuous.comp_aestronglyMeasurable
    ((contDiffOn_fromFibre.continuousOn.aestronglyMeasurable isOpen_upperHalf.measurableSet).prodMk
      (hf.mono_ac restrict_absolutelyContinuous_halfMeasure))

/-- The values of the one-form of a measurable field are measurable. -/
theorem aestronglyMeasurable_formOne {V : Space → Triple}
    (hV : AEStronglyMeasurable V halfMeasure) (u : Fin 1 → Space) :
    AEStronglyMeasurable (fun w => formOne V w u) (volume.restrict upperHalf) := by
  have hinv : AEStronglyMeasurable (fun w : Space => (w 2)⁻¹) (volume.restrict upperHalf) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable.inv).aestronglyMeasurable
  have h : ∀ a, AEStronglyMeasurable (fun w => fromFibre w (V w a)) (volume.restrict upperHalf) :=
    fun a => (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Fibre) (F := Sl2)).continuous
      |>.comp_aestronglyMeasurable ((contDiffOn_fromFibre.continuousOn.aestronglyMeasurable
        isOpen_upperHalf.measurableSet).prodMk ((component a).continuous.comp_aestronglyMeasurable
          (hV.mono_ac restrict_absolutelyContinuous_halfMeasure)))
  have heq : (fun w => formOne V w u) = fun w => ∑ a, u 0 a • (w 2)⁻¹ • fromFibre w (V w a) :=
    funext fun w => by simp [formOne]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum _ fun a _ => (hinv.smul (h a)).const_smul (u 0 a)

/-! ### Norms -/

/-- The norm of a form in the frame. -/
theorem normSq_eq_sum {q : ℕ} (α : Form q) (v : Space) :
    normSq α v = ∑ s : Fin q → Fin 3, ‖frameForm α v fun j => EuclideanSpace.single (s j) 1‖ ^ 2 :=
  Finset.sum_congr rfl fun _ _ => (norm_fibreCoord_sq _).symm

/-- The norm of a function is the norm of its field. -/
theorem normSq_zero (η : Form 0) (v : Space) : normSq η v = ‖zeroField η v‖ ^ 2 := by
  rw [normSq_eq_sum, Fintype.sum_unique]
  exact congrArg (fun u => ‖frameForm η v u‖ ^ 2) (Subsingleton.elim _ _)

/-- The norm of a one-form is the norm of its field. -/
theorem normSq_one (α : Form 1) (v : Space) : normSq α v = ‖oneField α v‖ ^ 2 := by
  rw [normSq_eq_sum, PiLp.norm_sq_eq_of_L2, ← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg (fun u => ‖frameForm α v u‖ ^ 2) (funext fun i => by fin_cases i; rfl)

/-- The norm of a two-form counts each plane twice. -/
theorem normSq_two (α : Form 2) (v : Space) : normSq α v = 2 * ‖twoField α v‖ ^ 2 := by
  have h0 : ∀ a, frameForm α v ![a, a] = 0 := fun a =>
    (frameForm α v).map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl zero_ne_one
  have hs : ∀ a b, ‖frameForm α v ![b, a]‖ = ‖frameForm α v ![a, b]‖ := fun a b => by
    rw [← norm_neg (frameForm α v ![a, b])]
    exact congrArg norm ((congrArg (frameForm α v) (funext fun i => by fin_cases i <;> rfl)).trans
      ((frameForm α v).toAlternatingMap.map_swap ![a, b] (zero_ne_one : (0 : Fin 2) ≠ 1)))
  rw [normSq_eq_sum, PiLp.norm_sq_eq_of_L2, ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,
    Fintype.sum_prod_type]
  have hu : ∀ a b : Fin 3,
      (fun j => EuclideanSpace.single ((finTwoArrowEquiv (Fin 3)).symm (a, b) j) (1 : ℝ)) =
        ![EuclideanSpace.single a 1, EuclideanSpace.single b 1] := fun a b =>
    funext fun i => by fin_cases i <;> simp
  simp only [hu, Fin.sum_univ_three, twoField, PiLp.toLp_apply, Fin.reduceAdd, h0, norm_zero,
    hs (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 1 1),
    hs (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 2 1),
    hs (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (EuclideanSpace.single 0 1)]
  ring

/-! ### Pullbacks -/

/-- The rotation of the inverse is the transpose. -/
theorem rotationMatrix_inv (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (hv : v ∈ upperHalf) :
    rotationMatrix γ⁻¹ (chartMap γ v) = (rotationMatrix γ v).transpose := by
  have h := rotationMatrix_mul γ⁻¹ γ hv
  rw [inv_mul_cancel, rotationMatrix_one hv] at h
  calc rotationMatrix γ⁻¹ (chartMap γ v)
      = rotationMatrix γ⁻¹ (chartMap γ v) *
          (rotationMatrix γ v * (rotationMatrix γ v).transpose) := by
        rw [mul_eq_one_comm.1 (transpose_mul_rotationMatrix γ hv), mul_one]
    _ = _ := by rw [← mul_assoc, ← h, one_mul]

/-- The value of a pullback on frame vectors. -/
theorem frameForm_pullForm {q : ℕ} (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (α : Form q)
    (hv : v ∈ upperHalf) (u : Fin q → Space) :
    frameForm (pullForm γ α) v u = fibreTransport γ⁻¹ (chartMap γ v)
      (frameForm α (chartMap γ v) fun j => frameRotation γ v (u j)) := by
  have hw : chartMap γ v 2 ≠ 0 := ne_of_gt (mapsTo_chartMap γ hv)
  have hr : (α (chartMap γ v) fun j => frameRotation γ v (u j)) =
      (v 2 / chartMap γ v 2) ^ q • α (chartMap γ v) fun j => fderiv ℝ (chartMap γ) v (u j) :=
    ((α (chartMap γ v)).map_smul_univ (fun _ => v 2 / chartMap γ v 2) _).trans
      (by rw [Fin.prod_const]; rfl)
  rw [frameForm_apply, frameForm_apply, hr]
  simp only [map_smul, fibreTransport_toFibre, chartMap_inv_apply γ hv, smul_smul]
  rw [← mul_pow, mul_div_cancel₀ _ hw]
  rfl

/-- The field of a pullback of a function. -/
theorem zeroField_pullForm (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (η : Form 0)
    (hv : v ∈ upperHalf) : zeroField (pullForm γ η) v =
      fibreTransport γ⁻¹ (chartMap γ v) (zeroField η (chartMap γ v)) := by
  rw [zeroField, frameForm_pullForm γ η hv, zeroField]
  exact congrArg (fun u => fibreTransport γ⁻¹ (chartMap γ v) (frameForm η (chartMap γ v) u))
    (Subsingleton.elim _ _)

/-- The field of a pullback of a one-form. -/
theorem oneField_pullForm (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (α : Form 1)
    (hv : v ∈ upperHalf) : oneField (pullForm γ α) v =
      oneTransport γ⁻¹ (chartMap γ v) (oneField α (chartMap γ v)) := by
  refine PiLp.ext fun a => ?_
  rw [oneTransport_apply, rotationMatrix_inv γ hv]
  simp only [oneField, PiLp.toLp_apply]
  rw [frameForm_pullForm γ α hv,
    show (fun j => frameRotation γ v (![EuclideanSpace.single a (1 : ℝ)] j)) =
      ![frameRotation γ v (EuclideanSpace.single a 1)] from funext fun i => by fin_cases i; rfl,
    map_vec_one, _root_.map_sum]
  exact Finset.sum_congr rfl fun b _ => map_smul _ _ _

/-- The minors of a rotation. -/
theorem adjugate_rotationMatrix (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (hv : v ∈ upperHalf) :
    (rotationMatrix γ v).adjugate = (rotationMatrix γ v).det • (rotationMatrix γ v).transpose :=
  calc _ = (rotationMatrix γ v).adjugate *
        (rotationMatrix γ v * (rotationMatrix γ v).transpose) := by
        rw [mul_eq_one_comm.1 (transpose_mul_rotationMatrix γ hv), mul_one]
    _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]

/-- The field of a pullback of a two-form. -/
theorem twoField_pullForm (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (α : Form 2)
    (hv : v ∈ upperHalf) : twoField (pullForm γ α) v =
      twoTransport γ⁻¹ (chartMap γ v) (twoField α (chartMap γ v)) := by
  refine PiLp.ext fun c => ?_
  simp only [twoTransport, _root_.smul_apply, PiLp.smul_apply]
  rw [oneTransport_apply, rotationMatrix_inv γ hv, Matrix.det_transpose, Finset.smul_sum]
  simp only [twoField, PiLp.toLp_apply]
  rw [frameForm_pullForm γ α hv,
    show (fun j => frameRotation γ v
        (![EuclideanSpace.single (c + 1) (1 : ℝ), EuclideanSpace.single (c + 2) 1] j)) =
      ![frameRotation γ v (EuclideanSpace.single (c + 1) 1),
        frameRotation γ v (EuclideanSpace.single (c + 2) 1)] from
      funext fun i => by fin_cases i <;> rfl,
    map_vec_two, _root_.map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_smul]
  congr 1
  have h := congrFun (congrFun (adjugate_rotationMatrix γ hv) c) b
  rw [Matrix.adjugate_fin_three] at h
  simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at h ⊢
  rw [← h]
  fin_cases c <;> fin_cases b <;> simp [rotationMatrix] <;> ring

/-- The field of a pullback of a three-form. -/
theorem threeField_pullForm (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (α : Form 3)
    (hv : v ∈ upperHalf) : threeField (pullForm γ α) v =
      threeTransport γ⁻¹ (chartMap γ v) (threeField α (chartMap γ v)) := by
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis with hb
  set f := (frameForm α (chartMap γ v)).toAlternatingMap
  have hf : f = (LinearMap.toSpanSingleton ℝ Fibre (f b)).compAlternatingMap b.det := by
    refine b.ext_alternating fun s hs => ?_
    set σ : Equiv.Perm (Fin 3) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
    have h1 : f (fun i => b (s i)) = Equiv.Perm.sign σ • f b := f.map_perm b σ
    have h2 : b.det (fun i => b (s i)) = Equiv.Perm.sign σ • b.det b := b.det.map_perm b σ
    simp [h1, h2, Module.Basis.det_self, Units.smul_def, Int.cast_smul_eq_zsmul]
  have hbe : (b : Fin 3 → Space) = fun a => EuclideanSpace.single a 1 := funext fun a => by
    simp [hb]
  have hdet : b.det (fun a => frameRotation γ v (EuclideanSpace.single a 1)) =
      (rotationMatrix γ v).det := by
    rw [Module.Basis.det_apply]
    congr 1
  rw [threeField, threeField, frameForm_pullForm γ α hv, threeTransport, _root_.smul_apply,
    rotationMatrix_inv γ hv, Matrix.det_transpose, ← map_smul]
  refine congrArg _ ((AlternatingMap.congr_fun hf _).trans ?_)
  rw [LinearMap.compAlternatingMap_apply, LinearMap.toSpanSingleton_apply, hdet, hbe]
  rfl

/-! ### Equivariance -/

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- The transport of functions. -/
theorem isTransport_fibreTransport : IsTransport (fun γ : Γ => fibreTransport γ.1) where
  norm_map γ _ hv := norm_fibreTransport γ.1 hv
  map_mul γ δ v _ Y := congr($(fibreTransport_mul γ.1 δ.1 v) Y)
  map_one _ hv Y := congr($(fibreTransport_one hv) Y)
  contDiffOn γ := contDiffOn_fibreTransport γ.1

/-- The transport of three-forms. -/
theorem isTransport_threeTransport : IsTransport (fun γ : Γ => threeTransport γ.1) where
  norm_map γ v hv Y := by
    have h : |(rotationMatrix γ.1 v).det| = 1 := by
      rcases mul_self_eq_one_iff.1 (det_rotationMatrix_mul_self γ.1 hv) with h | h <;> simp [h]
    simp [threeTransport, norm_smul, h, norm_fibreTransport γ.1 hv]
  map_mul γ δ v hv Y := by
    simp [threeTransport, rotationMatrix_mul γ.1 δ.1 hv, fibreTransport_mul, smul_smul, mul_comm]
  map_one v hv Y := by simp [threeTransport, rotationMatrix_one hv, fibreTransport_one hv]
  contDiffOn γ := by
    show ContDiffOn ℝ ∞ (fun v => (rotationMatrix γ.1 v).det • fibreTransport γ.1 v) upperHalf
    refine ContDiffOn.smul (f := fun v => (rotationMatrix γ.1 v).det) ?_
      (contDiffOn_fibreTransport γ.1)
    simp only [Matrix.det_fin_three]
    have h := contDiffOn_rotationMatrix γ.1
    have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2
    have h10 := h 1 0; have h11 := h 1 1; have h12 := h 1 2
    have h20 := h 2 0; have h21 := h 2 1; have h22 := h 2 2
    fun_prop

/-- A form is equivariant exactly when it is its own pullback. -/
theorem isEquivariant_iff_pullForm {q : ℕ} (α : Form q) :
    IsEquivariant Γ α ↔ ∀ (γ : Γ), ∀ v ∈ upperHalf, pullForm γ.1 α v = α v := by
  refine forall_congr' fun γ => forall₂_congr fun v _ => ?_
  rw [ContinuousAlternatingMap.ext_iff]
  refine forall_congr' fun u => ?_
  show _ ↔ Sl2.adjoint γ.1⁻¹ (α (chartMap γ.1 v) fun j => fderiv ℝ (chartMap γ.1) v (u j)) = _
  constructor <;> intro h
  · rw [h, ← Sl2.adjoint_mul, inv_mul_cancel, Sl2.adjoint_one]
  · rw [← h, ← Sl2.adjoint_mul, mul_inv_cancel, Sl2.adjoint_one]

/-- A field is invariant exactly when it is its own pullback. -/
theorem _root_.Canon.IsTransport.isInvariantField_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : Γ → Space → E →L[ℝ] E} (hR : IsTransport R) (f : Space → E) :
    IsInvariantField R f ↔ ∀ γ, ∀ v ∈ upperHalf, pullField R γ f v = f v := by
  refine ⟨fun h γ v hv => hR.pullField_of_isInvariantField γ h hv, fun h γ v hv => ?_⟩
  have hw := mapsTo_chartMap γ.1 hv
  have hinv : chartMap (γ⁻¹).1 (chartMap γ.1 v) = v := by
    rw [Subgroup.coe_inv, chartMap_inv_apply _ hv]
  conv_rhs => rw [← h γ v hv, pullField]
  rw [← congrArg (fun w => R γ w _) hinv, ← hR.map_mul γ γ⁻¹ _ hw, mul_inv_cancel,
    hR.map_one _ hw]

/-- A function is equivariant exactly when its field is invariant. -/
theorem isEquivariant_iff_isInvariantField_zeroField (η : Form 0) :
    IsEquivariant Γ η ↔ IsInvariantField (fun γ : Γ => fibreTransport γ.1) (zeroField η) := by
  rw [isEquivariant_iff_pullForm, isTransport_fibreTransport.isInvariantField_iff]
  refine forall_congr' fun γ => forall₂_congr fun v hv => ?_
  simp only [pullField, Subgroup.coe_inv]
  rw [← zeroField_pullForm γ.1 η hv]
  refine ⟨fun h => by simp [zeroField, frameForm_apply, h], fun h => ?_⟩
  rw [← formZero_zeroField (pullForm γ.1 η) v, ← formZero_zeroField η v, formZero, h]
  rfl

/-- A one-form is equivariant exactly when its field is invariant. -/
theorem isEquivariant_iff_isInvariantField_oneField (α : Form 1) :
    IsEquivariant Γ α ↔ IsInvariantField (fun γ : Γ => oneTransport γ.1) (oneField α) := by
  rw [isEquivariant_iff_pullForm, isTransport_oneTransport.isInvariantField_iff]
  refine forall_congr' fun γ => forall₂_congr fun v hv => ?_
  simp only [pullField, Subgroup.coe_inv]
  rw [← oneField_pullForm γ.1 α hv]
  refine ⟨fun h => by simp [oneField, frameForm_apply, h], fun h => ?_⟩
  rw [← formOne_oneField hv (pullForm γ.1 α), ← formOne_oneField hv α, formOne, h]
  rfl

/-- The field of an equivariant two-form is invariant. -/
theorem IsEquivariant.isInvariantField_twoField {α : Form 2} (h : IsEquivariant Γ α) :
    IsInvariantField (fun γ : Γ => twoTransport γ.1) (twoField α) := by
  rw [isTransport_twoTransport.isInvariantField_iff]
  intro γ v hv
  simp only [pullField, Subgroup.coe_inv]
  rw [← twoField_pullForm γ.1 α hv]
  simp [twoField, frameForm_apply, (isEquivariant_iff_pullForm α).1 h γ v hv]

/-! ### Exterior derivatives -/

/-- The values of a differentiable form on frame vectors are differentiable. -/
theorem differentiableAt_frameForm {q : ℕ} {α : Form q} (hv : v ∈ upperHalf)
    (hα : DifferentiableAt ℝ α v) (u : Fin q → Space) :
    DifferentiableAt ℝ (fun w => frameForm α w u) v := by
  simp only [frameForm_apply]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.pow q).smul
    (differentiableAt_toFibre hv (hα.continuousAlternatingMap_apply_const u))

/-- The exterior derivative of a function in the frame. -/
theorem dZero_zeroField {η : Form 0} (hv : v ∈ upperHalf) (hη : DifferentiableAt ℝ η v) :
    dZero.apply (zeroField η) v = oneField (extDeriv η) v := by
  refine PiLp.ext fun c => ?_
  rw [dZero_apply]
  show _ = frameForm (fun w => extDeriv η w) v _
  rw [frameForm_extDeriv hv hη]
  have h : ∀ u : Fin 1 → Space, (0 : Fin 1).removeNth u = ![] := fun u => funext fun i => i.elim0
  simp [zeroField, PiLp.single_apply, h, Finset.sum_add_distrib]
  rfl

/-- The exterior derivative of a one-form in the frame. -/
theorem dOne_oneField {α : Form 1} (hv : v ∈ upperHalf) (hα : DifferentiableAt ℝ α v) :
    dOne.apply (oneField α) v = twoField (extDeriv α) v := by
  refine PiLp.ext fun c => ?_
  rw [dOne_apply ((differentiableAt_piLp 2).2 fun _ => differentiableAt_frameForm hv hα _)]
  show _ = frameForm (fun w => extDeriv α w) v _
  have h0 : ∀ x y : Space, (0 : Fin 2).removeNth ![x, y] = ![y] := fun x y =>
    funext fun i => by fin_cases i; rfl
  have h1 : ∀ x y : Space, (1 : Fin 2).removeNth ![x, y] = ![x] := fun x y =>
    funext fun i => by fin_cases i; rfl
  rw [frameForm_extDeriv hv hα]
  simp [oneField, Fin.sum_univ_two, Fin.sum_univ_three, h0, h1, PiLp.single_apply, sub_eq_add_neg]
  fin_cases c <;> simp <;> abel

/-- The exterior derivative of a two-form in the frame. -/
theorem dTwo_twoField {α : Form 2} (hv : v ∈ upperHalf) (hα : DifferentiableAt ℝ α v) :
    dTwo.apply (twoField α) v = threeField (extDeriv α) v := by
  rw [dTwo_apply ((differentiableAt_piLp 2).2 fun _ => differentiableAt_frameForm hv hα _)]
  show _ = frameForm (fun w => extDeriv α w) v _
  rw [frameForm_extDeriv hv hα]
  set e : Fin 3 → Space := fun a => EuclideanSpace.single a 1
  have h0 : (0 : Fin (2 + 1)).removeNth e = ![e 1, e 2] := funext fun i => by fin_cases i <;> rfl
  have h1 : (1 : Fin (2 + 1)).removeNth e = ![e 0, e 2] := funext fun i => by fin_cases i <;> rfl
  have h2 : (2 : Fin (2 + 1)).removeNth e = ![e 0, e 1] := funext fun i => by fin_cases i <;> rfl
  have hsw : ∀ w, frameForm α w ![e 0, e 2] = -twoField α w 1 := fun w => by
    exact (congrArg (frameForm α w) (funext fun i => by fin_cases i <;> rfl)).trans
      ((frameForm α w).toAlternatingMap.map_swap ![e (1 + 1), e (1 + 2)]
        (zero_ne_one : (0 : Fin 2) ≠ 1))
  have hz : ∀ w, frameForm α w ![e 1, e 2] = twoField α w 0 := fun w => rfl
  have ht : ∀ w, frameForm α w ![e 0, e 1] = twoField α w 2 := fun w => rfl
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [h0, h1, h2, hsw, hz, ht]
  simp [PiLp.single_apply, Fin.sum_univ_three, frameDeriv, fderiv_fun_neg]
  module

/-- The exterior derivative commutes with pullbacks. -/
theorem extDeriv_pullForm {q : ℕ} (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {α : Form q}
    (hv : v ∈ upperHalf) (hα : DifferentiableAt ℝ α (chartMap γ v)) :
    extDeriv (pullForm γ α) v = pullForm γ (extDeriv α) v := by
  have hg : ContDiffAt ℝ ∞ (chartMap γ) v :=
    (contDiffOn_chartMap γ).contDiffAt (isOpen_upperHalf.mem_nhds hv)
  have hd : DifferentiableAt ℝ
      (fun w => (α (chartMap γ w)).compContinuousLinearMap (fderiv ℝ (chartMap γ) w)) v :=
    DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
      (hα.comp v (hg.differentiableAt (by simp)))
      ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  rw [pullForm, ← extDeriv_pullback (r := ∞) hα hg (by simp; exact WithTop.coe_le_coe.2 le_top)]
  exact extDeriv_compContinuousAlternatingMap _ hd

/-- The pullback of a differentiable form is differentiable. -/
theorem differentiableAt_pullForm {q : ℕ} (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {α : Form q}
    (hv : v ∈ upperHalf) (hα : DifferentiableAt ℝ α (chartMap γ v)) :
    DifferentiableAt ℝ (pullForm γ α) v := by
  have hg : ContDiffAt ℝ ∞ (chartMap γ) v :=
    (contDiffOn_chartMap γ).contDiffAt (isOpen_upperHalf.mem_nhds hv)
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ Space Sl2 Sl2 (Fin q)
    (Sl2.adjoint γ⁻¹)).differentiableAt.comp v
      (DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
        (hα.comp v (hg.differentiableAt (by simp)))
        ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)))

/-- The derivative of functions in the frame commutes with isometries. -/
theorem isInvariantOperator_dZero :
    IsInvariantOperator (fun γ : Γ => fibreTransport γ.1) (fun γ : Γ => oneTransport γ.1)
      dZero := by
  intro γ f hf v hv
  have hd : ∀ w ∈ upperHalf, DifferentiableAt ℝ (formZero f) w := fun w hw =>
    ((contDiffOn_formZero hf).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw)
  have hw := mapsTo_chartMap γ.1 hv
  have hev : pullField (fun γ : Γ => fibreTransport γ.1) γ f =ᶠ[𝓝 v]
      zeroField (pullForm γ.1 (formZero f)) := by
    filter_upwards [isOpen_upperHalf.mem_nhds hv] with w hw
    rw [zeroField_pullForm γ.1 _ hw, zeroField_formZero, pullField, Subgroup.coe_inv]
  rw [dZero.apply_congr hev, dZero_zeroField hv (differentiableAt_pullForm γ.1 hv (hd _ hw)),
    pullField, Subgroup.coe_inv,
    dZero.apply_congr (Filter.Eventually.of_forall fun w => (zeroField_formZero f w).symm),
    dZero_zeroField hw (hd _ hw), ← oneField_pullForm γ.1 _ hv]
  simp only [oneField, frameForm_apply, extDeriv_pullForm γ.1 hv (hd _ hw)]

/-- The derivative of one-forms in the frame commutes with isometries. -/
theorem isInvariantOperator_dOne :
    IsInvariantOperator (fun γ : Γ => oneTransport γ.1) (fun γ : Γ => twoTransport γ.1)
      dOne := by
  intro γ f hf v hv
  have hd : ∀ w ∈ upperHalf, DifferentiableAt ℝ (formOne f) w := fun w hw =>
    ((contDiffOn_formOne hf).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw)
  have hw := mapsTo_chartMap γ.1 hv
  have hev : pullField (fun γ : Γ => oneTransport γ.1) γ f =ᶠ[𝓝 v]
      oneField (pullForm γ.1 (formOne f)) := by
    filter_upwards [isOpen_upperHalf.mem_nhds hv] with w hw
    rw [oneField_pullForm γ.1 _ hw, oneField_formOne (mapsTo_chartMap γ.1 hw), pullField,
      Subgroup.coe_inv]
  rw [dOne.apply_congr hev, dOne_oneField hv (differentiableAt_pullForm γ.1 hv (hd _ hw)),
    pullField, Subgroup.coe_inv,
    dOne.apply_congr (Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hw)
      fun w hw => (oneField_formOne hw f).symm),
    dOne_oneField hw (hd _ hw), ← twoField_pullForm γ.1 _ hv]
  simp only [twoField, frameForm_apply, extDeriv_pullForm γ.1 hv (hd _ hw)]

/-- The derivative of two-forms in the frame commutes with isometries. -/
theorem isInvariantOperator_dTwo :
    IsInvariantOperator (fun γ : Γ => twoTransport γ.1) (fun γ : Γ => threeTransport γ.1)
      dTwo := by
  intro γ f hf v hv
  have hd : ∀ w ∈ upperHalf, DifferentiableAt ℝ (formTwo f) w := fun w hw =>
    ((contDiffOn_formTwo hf).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw)
  have hw := mapsTo_chartMap γ.1 hv
  have hev : pullField (fun γ : Γ => twoTransport γ.1) γ f =ᶠ[𝓝 v]
      twoField (pullForm γ.1 (formTwo f)) := by
    filter_upwards [isOpen_upperHalf.mem_nhds hv] with w hw
    rw [twoField_pullForm γ.1 _ hw, twoField_formTwo (mapsTo_chartMap γ.1 hw), pullField,
      Subgroup.coe_inv]
  rw [dTwo.apply_congr hev, dTwo_twoField hv (differentiableAt_pullForm γ.1 hv (hd _ hw)),
    pullField, Subgroup.coe_inv,
    dTwo.apply_congr (Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hw)
      fun w hw => (twoField_formTwo hw f).symm),
    dTwo_twoField hw (hd _ hw), ← threeField_pullForm γ.1 _ hv]
  simp only [threeField, frameForm_apply, extDeriv_pullForm γ.1 hv (hd _ hw)]

/-- The second derivative of a function in the frame vanishes. -/
theorem dOne_dZero_apply {f : Space → Fibre} (hf : ContDiffOn ℝ ∞ f upperHalf)
    (hv : v ∈ upperHalf) : dOne.apply (dZero.apply f) v = 0 := by
  have hη := contDiffOn_formZero hf
  have hev : dZero.apply f =ᶠ[𝓝 v] oneField (extDeriv (formZero f)) := by
    filter_upwards [isOpen_upperHalf.mem_nhds hv] with w hw
    rw [← dZero_zeroField hw
      ((hη.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hw)),
      funext (zeroField_formZero f)]
  rw [dOne.apply_congr hev, dOne_oneField hv
    (((contDiffOn_extDeriv isOpen_upperHalf hη).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv))]
  refine PiLp.ext fun c => ?_
  simp [twoField, frameForm_apply, extDeriv_extDeriv_apply
    (hη.contDiffAt (isOpen_upperHalf.mem_nhds hv)) (by simp; exact WithTop.coe_le_coe.2 le_top)]

/-- The second derivative of a one-form in the frame vanishes. -/
theorem dTwo_dOne_apply {V : Space → Triple} (hV : ContDiffOn ℝ ∞ V upperHalf)
    (hv : v ∈ upperHalf) : dTwo.apply (dOne.apply V) v = 0 := by
  have hα := contDiffOn_formOne hV
  have hev : dOne.apply V =ᶠ[𝓝 v] twoField (extDeriv (formOne V)) := by
    filter_upwards [isOpen_upperHalf.mem_nhds hv] with w hw
    rw [← dOne_oneField hw
      ((hα.differentiableOn (by simp)).differentiableAt (isOpen_upperHalf.mem_nhds hw))]
    exact dOne.apply_congr (Filter.eventually_of_mem (isOpen_upperHalf.mem_nhds hw)
      fun x hx => (oneField_formOne hx V).symm)
  rw [dTwo.apply_congr hev, dTwo_twoField hv
    (((contDiffOn_extDeriv isOpen_upperHalf hα).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv))]
  simp [threeField, frameForm_apply, extDeriv_extDeriv_apply
    (hα.contDiffAt (isOpen_upperHalf.mem_nhds hv)) (by simp; exact WithTop.coe_le_coe.2 le_top)]

end Canon.EquivariantForm

end
