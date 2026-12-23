/-
The index of a unitary matrix.
-/
import Canon.Lemmas.Walker.Frames.Lagrangian
import Mathlib.Topology.Homotopy.Lifting

/-!
# The index of a unitary matrix

Let two Lagrangian subspaces of a hermitian space with `n` positive and `n` negative directions be
given, and a unitary frame in which the second one is the graph of `1` and the first one is the
graph of the unitary matrix `U`.  They meet in the graph of the fixed vectors of `U`.  When the two
subspaces move and meet in a space of constant dimension, the argument of `det U` may turn, but this
is made up for by a continuous function of `U`: the angle by which the determinant turns when the
graph of `U` is shifted, along the graph of `1`, to that of an involution.  Their sum is the
index, an integer or half an integer.

## Main definitions

* `ComparisonTheorems.Walker.shiftBack k U`: the matrix of the graph of `U`, shifted back by `k`.
* `ComparisonTheorems.Walker.IsFixedProjection U P`: the matrix `P` is the orthogonal projection to the
  fixed vectors of `U`.
* `ComparisonTheorems.Walker.cornerAngle U P`: the angle, in turns, from `det U` to the determinant of
  the involution.  If `exp (2πi t)`, `0 < t < 1`, are the eigenvalues of `U` other than `1`, it is
  the sum of the `1 / 2 - t`.

## Main results

* `ComparisonTheorems.Walker.shiftBack_fixedShift`: the shifted matrix is the involution that fixes the
  fixed vectors of `U`.
* `ComparisonTheorems.Walker.continuous_cornerAngle`: the angle is continuous while the projection is.
* `ComparisonTheorems.Walker.isLocallyConstant_index`: the index is constant while the projection is
  continuous.
-/

open Matrix
open scoped unitInterval

noncomputable section

namespace ComparisonTheorems.Walker

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The first component of the vector `(y, U y)` of the graph of `U`, shifted back by `k`. -/
def shiftFactor (k U : Matrix n n ℂ) : Matrix n n ℂ := 1 - (Complex.I • k) * (1 - U)

/-- The two components of the shifted vector have the same norm. -/
theorem conjTranspose_shiftFactor_mul_self {k : Matrix n n ℂ} (hk : k.IsHermitian)
    (U : unitaryGroup n ℂ) :
    (shiftFactor k U.1)ᴴ * shiftFactor k U.1 =
      (shiftFactor k U.1 - (1 - U.1))ᴴ * (shiftFactor k U.1 - (1 - U.1)) := by
  have hI : (Complex.I • k)ᴴ = -(Complex.I • k) := by
    rw [conjTranspose_smul, hk.eq]; simp
  have hU : (U.1)ᴴ * U.1 = 1 := (mem_unitaryGroup_iff').1 U.2
  rw [shiftFactor]
  generalize Complex.I • k = K at hI
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_one, hI]
  rw [← sub_eq_zero]
  calc _ = 1 - (U.1)ᴴ * U.1 := by noncomm_ring
    _ = 0 := by rw [hU, sub_self]

/-- The shifted graph is a graph again. -/
theorem isUnit_shiftFactor {k : Matrix n n ℂ} (hk : k.IsHermitian) (U : unitaryGroup n ℂ) :
    IsUnit (shiftFactor k U.1) := by
  refine isUnit_of_conjTranspose_mul_eq (conjTranspose_shiftFactor_mul_self hk U) fun y h h' => ?_
  rw [sub_mulVec, h, zero_sub, neg_eq_zero] at h'
  rw [shiftFactor, sub_mulVec, one_mulVec, ← mulVec_mulVec, h', mulVec_zero, sub_zero] at h
  exact h

/-- The unitary matrix whose graph is mapped to the graph of `U` by the shift by `k`. -/
def shiftBack (k : selfAdjoint (Matrix n n ℂ)) (U : unitaryGroup n ℂ) : unitaryGroup n ℂ :=
  ⟨(shiftFactor k.1 U.1 - (1 - U.1)) * (shiftFactor k.1 U.1)⁻¹,
    mul_inv_mem_unitaryGroup (conjTranspose_shiftFactor_mul_self k.2 U)
      (isUnit_shiftFactor k.2 U)⟩

/-- The first component is continuous in the shift and the matrix. -/
theorem continuous_shiftFactor :
    Continuous fun p : selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ =>
      shiftFactor p.1.1 p.2.1 := by
  unfold shiftFactor
  fun_prop

/-- The shifted matrix is continuous in the shift and the matrix. -/
theorem continuous_shiftBack :
    Continuous fun p : selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ => shiftBack p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.matrix_mul ?_
    (continuous_matrix_inv continuous_shiftFactor fun p => isUnit_shiftFactor p.1.2 p.2)) _
  exact continuous_shiftFactor.sub (by fun_prop)

/-- The shift by zero changes nothing. -/
@[simp]
theorem shiftBack_zero (U : unitaryGroup n ℂ) : shiftBack 0 U = U := by
  refine Subtype.ext ?_
  simp [shiftBack, shiftFactor]

/-- The determinant of a unitary matrix, on the circle. -/
def unitaryDet (U : unitaryGroup n ℂ) : Circle :=
  ⟨U.1.det, mem_sphere_zero_iff_norm.2
    (CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary U.2))⟩

/-- The determinant is continuous. -/
theorem continuous_unitaryDet : Continuous (unitaryDet (n := n)) :=
  Continuous.subtype_mk (continuous_subtype_val.matrix_det) _

/-- A map to the circle that is homotopic to `1` has a continuous argument, in turns: the angle by
which the homotopy turns. -/
theorem exists_arg_of_homotopy {A : Type*} [TopologicalSpace A] (H : C(I × A, Circle))
    (h : ∀ a, H (0, a) = 1) : ∃ T : C(A, ℝ), (∀ a, Circle.exp (2 * Real.pi * T a) = H (1, a)) ∧
      ∀ a (γ : C(I, ℝ)), (∀ t, Circle.exp (2 * Real.pi * γ t) = H (t, a)) → T a = γ 1 - γ 0 := by
  have h0 : ∀ a, H (0, a) = Circle.exp ((0 : C(A, ℝ)) a) := fun a => by simp [h]
  obtain ⟨L, hL, hL0⟩ : ∃ L : C(I × A, ℝ), (∀ p, Circle.exp (L p) = H p) ∧ ∀ a, L (0, a) = 0 :=
    ⟨Circle.isCoveringMap_exp.liftHomotopy H 0 h0,
      fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H 0 h0) p,
      Circle.isCoveringMap_exp.liftHomotopy_zero H 0 h0⟩
  refine ⟨⟨fun a => L (1, a) / (2 * Real.pi), by fun_prop⟩, fun a => ?_, fun a γ hγ => ?_⟩
  · refine (congrArg Circle.exp ?_).trans (hL (1, a))
    exact mul_div_cancel₀ (L (1, a)) (by positivity)
  · let γ₁ : C(I, ℝ) := ⟨fun t => L (t, a), by fun_prop⟩
    let γ₂ : C(I, ℝ) := ⟨fun t => 2 * Real.pi * (γ t - γ 0), by fun_prop⟩
    have e : γ₁ = γ₂ := by
      have h1 : (⟨fun t => H (t, a), by fun_prop⟩ : C(I, Circle)) 0 = Circle.exp 0 := by simp [h]
      refine ((Circle.isCoveringMap_exp.eq_liftPath_iff' h1).2 ⟨funext fun t => hL _, hL0 a⟩).trans
        ((Circle.isCoveringMap_exp.eq_liftPath_iff' h1).2 ⟨funext fun t => ?_, ?_⟩).symm
      · change Circle.exp (2 * Real.pi * (γ t - γ 0)) = H (t, a)
        rw [mul_sub, Circle.exp_sub, hγ, hγ, h, div_one]
      · simp [γ₂]
    have h1 : L (1, a) = 2 * Real.pi * (γ 1 - γ 0) := congrArg (fun f : C(I, ℝ) => f 1) e
    change L (1, a) / (2 * Real.pi) = _
    rw [h1, mul_div_cancel_left₀ _ (by positivity)]

/-- The angle by which the determinant turns when a unitary matrix is shifted back by a Hermitian
matrix, in turns. -/
theorem exists_shiftAngle : ∃ T : C(selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ, ℝ),
    (∀ U, T (0, U) = 0) ∧ ∀ k U, Circle.exp (2 * Real.pi * T (k, U)) * unitaryDet U =
      unitaryDet (shiftBack k U) := by
  have hs : Continuous fun p : I × (selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ) =>
      (p.1 : ℝ) • p.2.1 := by
    refine continuous_induced_rng.2 ?_
    change Continuous fun p : I × (selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ) =>
      (p.1 : ℝ) • (p.2.1 : Matrix n n ℂ)
    fun_prop
  have hc : Continuous fun p : I × (selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ) =>
      ((p.1 : ℝ) • p.2.1, p.2.2) := hs.prodMk (by fun_prop)
  have hH : Continuous fun p : I × (selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ) =>
      unitaryDet (shiftBack ((p.1 : ℝ) • p.2.1) p.2.2) * (unitaryDet p.2.2)⁻¹ := by
    have h1 := continuous_shiftBack.comp hc
    have h2 := continuous_unitaryDet.comp h1
    have h3 := (continuous_snd (X := selfAdjoint (Matrix n n ℂ)) (Y := unitaryGroup n ℂ)).comp
      (continuous_snd (X := I))
    exact h2.mul (continuous_unitaryDet.comp h3).inv
  obtain ⟨T, hT, hT0⟩ := exists_arg_of_homotopy ⟨_, hH⟩ fun a => by simp
  refine ⟨T, fun U => by simpa using hT0 (0, U) 0 fun t => by simp, fun k U => ?_⟩
  rw [hT]
  simp

/-- The angle by which the determinant of `U` turns when `U` is shifted back by `k`, in turns. -/
def shiftAngle (k : selfAdjoint (Matrix n n ℂ)) (U : unitaryGroup n ℂ) : ℝ :=
  exists_shiftAngle.choose (k, U)

/-- The angle is continuous in the shift and the matrix. -/
theorem continuous_shiftAngle :
    Continuous fun p : selfAdjoint (Matrix n n ℂ) × unitaryGroup n ℂ => shiftAngle p.1 p.2 :=
  exists_shiftAngle.choose.continuous

/-- The shift by zero does not turn the determinant. -/
@[simp]
theorem shiftAngle_zero (U : unitaryGroup n ℂ) : shiftAngle 0 U = 0 :=
  exists_shiftAngle.choose_spec.1 U

/-- The determinant of the shifted matrix is that of `U`, turned by the angle. -/
theorem exp_shiftAngle_mul (k : selfAdjoint (Matrix n n ℂ)) (U : unitaryGroup n ℂ) :
    Circle.exp (2 * Real.pi * shiftAngle k U) * unitaryDet U = unitaryDet (shiftBack k U) :=
  exists_shiftAngle.choose_spec.2 k U

/-- The matrix `P` is the orthogonal projection to the space of the fixed vectors of `U`. -/
def IsFixedProjection (U P : Matrix n n ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P ∧ U * P = P ∧ IsUnit (U - 1 + P)

/-- A Hermitian matrix that is fixed by a unitary matrix from the left is so from the right. -/
theorem mul_eq_of_isHermitian {U : unitaryGroup n ℂ} {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (h : U.1 * P = P) : P * U.1 = P := by
  have hU : (U.1)ᴴ * U.1 = 1 := (mem_unitaryGroup_iff').1 U.2
  have h1 : (U.1)ᴴ * P = P := by
    calc (U.1)ᴴ * P = (U.1)ᴴ * (U.1 * P) := by rw [h]
      _ = P := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h2 := congrArg conjTranspose h1
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq] at h2

/-- The Hermitian matrix that gives, where `U` has no fixed vectors, the Cayley transform of `U`. -/
def fixedShift (U P : Matrix n n ℂ) : selfAdjoint (Matrix n n ℂ) :=
  ⟨(Complex.I / 2) • ((U - 1 + P)⁻¹ - ((U - 1 + P)⁻¹)ᴴ), by
    change star _ = _
    rw [star_eq_conjTranspose, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      ← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]⟩

/-- Up to a shift, a unitary matrix is an involution. -/
theorem shiftBack_fixedShift {U : unitaryGroup n ℂ} {P : Matrix n n ℂ}
    (h : IsFixedProjection U.1 P) : (shiftBack (fixedShift U.1 P) U).1 = 2 • P - 1 := by
  obtain ⟨hP, hPP, hUP, hu⟩ := h
  have hU : (U.1)ᴴ * U.1 = 1 := (mem_unitaryGroup_iff').1 U.2
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_shiftFactor (fixedShift U.1 P).2 U)
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hPU : P * U.1 = P := mul_eq_of_isHermitian hP hUP
  set W := U.1 - 1 + P with hW
  have e1 : W⁻¹ * (1 - U.1) = P - 1 := by
    have : W * (P - 1) = 1 - U.1 := by
      rw [hW]
      calc _ = U.1 * P - U.1 - P + 1 + P * P - P := by noncomm_ring
        _ = _ := by rw [hUP, hPP]; abel
    rw [← this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd1, Matrix.one_mul]
  have e2 : (W⁻¹)ᴴ * (1 - U.1) = U.1 - P := by
    have : Wᴴ * (U.1 - P) = 1 - U.1 := by
      rw [hW, conjTranspose_add, conjTranspose_sub, conjTranspose_one, hP.eq]
      have h1 : (U.1)ᴴ * P = P := by
        have h2 := congrArg conjTranspose hPU
        rwa [conjTranspose_mul, hP.eq] at h2
      calc _ = (U.1)ᴴ * U.1 - (U.1)ᴴ * P - U.1 + P + P * U.1 - P * P := by noncomm_ring
        _ = _ := by rw [hU, h1, hPU, hPP]; abel
    rw [← this, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_nonsing_inv _ hd1,
      conjTranspose_one, Matrix.one_mul]
  have e3 : shiftFactor (fixedShift U.1 P).1 U.1 = (1 / 2 : ℂ) • (1 - U.1) + P := by
    rw [shiftFactor, fixedShift, smul_smul, smul_mul_assoc, sub_mul, e1, e2]
    have : Complex.I * (Complex.I / 2) = -(1 / 2) := by
      linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
    rw [this]
    module
  have e4 : shiftFactor (fixedShift U.1 P).1 U.1 - (1 - U.1) =
      (2 • P - 1) * shiftFactor (fixedShift U.1 P).1 U.1 := by
    rw [e3]
    simp only [sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hPU, hPP]
    module
  change (shiftFactor (fixedShift U.1 P).1 U.1 - (1 - U.1)) *
    (shiftFactor (fixedShift U.1 P).1 U.1)⁻¹ = _
  rw [e4, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, mul_one]

/-- The angle by which the determinant of `U` turns when `U` is shifted back to an involution. -/
def cornerAngle (U : unitaryGroup n ℂ) (P : Matrix n n ℂ) : ℝ :=
  shiftAngle (fixedShift U.1 P) U

/-- The angle is zero if the unitary matrix is an involution. -/
theorem cornerAngle_of_sq_eq_one {U : unitaryGroup n ℂ} {P : Matrix n n ℂ} (hP : P.IsHermitian)
    (hU : U ^ 2 = 1) : cornerAngle U P = 0 := by
  have h1 : U⁻¹ = U := inv_eq_of_mul_eq_one_left (by rwa [← pow_two])
  have h2 : (U.1)ᴴ = U.1 := congrArg Subtype.val h1
  have h3 : fixedShift U.1 P = 0 := by
    refine Subtype.ext ?_
    change (Complex.I / 2) • ((U.1 - 1 + P)⁻¹ - ((U.1 - 1 + P)⁻¹)ᴴ) = 0
    rw [conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_sub, conjTranspose_one, h2,
      hP.eq, sub_self, smul_zero]
  rw [cornerAngle, h3, shiftAngle_zero]

/-- A continuous function is locally constant if its values are integers or half integers. -/
theorem isLocallyConstant_of_exp_sq_eq_one {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, Circle.exp (2 * Real.pi * f x) ^ 2 = 1) :
    IsLocallyConstant f := by
  have h' : ∀ x, ∃ m : ℤ, (m : ℝ) = 2 * f x := fun x => by
    have h1 := h x
    rw [← Circle.exp_nsmul, Circle.exp_eq_one] at h1
    obtain ⟨m, hm⟩ := h1
    refine ⟨m, ?_⟩
    have := Real.pi_ne_zero
    rw [nsmul_eq_mul] at hm
    push_cast at hm
    exact mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) (by linear_combination -hm)
  choose m hm using h'
  have hc : Continuous m := by
    refine Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
    refine (continuous_const.mul hf).congr fun x => (hm x).symm
  have e : f = (fun k : ℤ => (k : ℝ) / 2) ∘ m := funext fun x => by
    rw [Function.comp_apply, hm]
    ring
  rw [e]
  exact ((IsLocallyConstant.iff_continuous m).2 hc).comp _

/-- The determinant of an involution is a sign. -/
theorem unitaryDet_sq {U : unitaryGroup n ℂ} {P : Matrix n n ℂ} (h : IsFixedProjection U.1 P) :
    (Circle.exp (2 * Real.pi * cornerAngle U P) * unitaryDet U) ^ 2 = 1 := by
  rw [cornerAngle, exp_shiftAngle_mul]
  refine Subtype.ext ?_
  have h1 : (2 • P - 1) * (2 • P - 1) = 1 := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, h.2.1]
    module
  change (shiftBack (fixedShift U.1 P) U).1.det ^ 2 = 1
  rw [shiftBack_fixedShift h, pow_two, ← det_mul, h1, det_one]

/-- The angle at a corner is continuous while the space of fixed vectors is constant. -/
theorem continuous_cornerAngle {X : Type*} [TopologicalSpace X] {U : X → unitaryGroup n ℂ}
    (hU : Continuous U) {P : X → Matrix n n ℂ} (hP : Continuous P)
    (h : ∀ x, IsFixedProjection (U x).1 (P x)) :
    Continuous fun x => cornerAngle (U x) (P x) := by
  have h1 := continuous_matrix_inv (A := fun x => (U x).1 - 1 + P x) (by fun_prop)
    fun x => (h x).2.2.2
  have h2 : Continuous fun x => fixedShift (U x).1 (P x) :=
    continuous_induced_rng.2 ((h1.sub h1.matrix_conjTranspose).const_smul (Complex.I / 2))
  exact continuous_shiftAngle.comp (h2.prodMk hU)

/-- **The index is constant while the space of fixed vectors is.**  Let `U` be a continuous family
of unitary matrices with a continuous argument `θ` of the determinant, and let the projections `P`
to the fixed vectors form a continuous family.  The index is locally constant. -/
theorem isLocallyConstant_index {X : Type*} [TopologicalSpace X] {U : X → unitaryGroup n ℂ}
    (hU : Continuous U) {P : X → Matrix n n ℂ} (hP : Continuous P)
    (h : ∀ x, IsFixedProjection (U x).1 (P x)) {θ : X → ℝ} (hθ : Continuous θ)
    (hdet : ∀ x, unitaryDet (U x) = Circle.exp (2 * Real.pi * θ x)) :
    IsLocallyConstant fun x => θ x + cornerAngle (U x) (P x) := by
  refine isLocallyConstant_of_exp_sq_eq_one (hθ.add (continuous_cornerAngle hU hP h)) fun x => ?_
  rw [← unitaryDet_sq (h x), hdet, ← Circle.exp_add]
  ring_nf

end ComparisonTheorems.Walker

end
