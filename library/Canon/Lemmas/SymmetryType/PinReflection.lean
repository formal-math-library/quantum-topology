/-
The covering of the orthogonal group by the group `Pin⁺`: reflections and the determinant.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Pin
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Reflections and the determinant for the covering `Pin⁺ₙ → O(n)`

The group `Pin⁺ₙ` acts on `ℝⁿ` by twisted conjugation, `v ↦ α(u) v u⁻¹` for the grading involution
`α` of the Clifford algebra; this defines the homomorphism `pinPlusCover n : Pin⁺ₙ → O(n)`.

* A unit vector covers the reflection in the hyperplane orthogonal to it
  (`CliffordAlgebra.pinPlusCover_mulVec_of_eq_ι`).
* The determinant of the matrix covered by `u` is the sign `±1` with `α(u) = ± u`
  (`CliffordAlgebra.det_pinPlusCover_smul`), so that the even elements, the group `Spinₙ`, are the
  elements over the matrices of determinant `1` (`CliffordAlgebra.mem_spinOfPinPlus_iff_det`).
* The element `-1` of `Pin⁺ₙ` is not the unit (`CliffordAlgebra.pinPlusNegOne_ne_one`), and in
  positive dimension the first basis vector is an involution of `Pin⁺ₙ` that covers a reflection
  (`CliffordAlgebra.exists_mul_self_eq_one_and_pinPlusCover_mulVec`), a matrix of determinant `-1`
  (`CliffordAlgebra.exists_det_pinPlusCover_eq_neg_one`).
-/

open Matrix

noncomputable section

namespace CliffordAlgebra

/-- The quadratic form `x₁² + ⋯ + xₙ²` on `ℝⁿ`, in whose Clifford algebra the group `Pin⁺ₙ`
lies. -/
abbrev sumSquaresForm (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

variable {n : ℕ}

/-- The form `x₁² + ⋯ + xₙ²` is the dot product of a vector with itself. -/
theorem sumSquaresForm_apply (v : Fin n → ℝ) : sumSquaresForm n v = v ⬝ᵥ v := by
  simp only [QuadraticMap.weightedSumSquares_apply, one_smul, dotProduct]

/-- The polar form of `x₁² + ⋯ + xₙ²` is twice the dot product. -/
theorem polar_sumSquaresForm (v w : Fin n → ℝ) :
    QuadraticMap.polar (sumSquaresForm n) v w = 2 * (v ⬝ᵥ w) := by
  simp only [QuadraticMap.polar, sumSquaresForm_apply, add_dotProduct, dotProduct_add,
    dotProduct_comm w v]
  ring

/-- An element of `Pin⁺ₙ` that is a unit vector `v` of the Clifford algebra covers the reflection
in the hyperplane orthogonal to `v`, the map `w ↦ w - 2 (v · w) v`. -/
theorem pinPlusCover_mulVec_of_eq_ι (u : pinPlus n) (v : Fin n → ℝ)
    (hu : ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) =
      ι (sumSquaresForm n) v)
    (hv : v ⬝ᵥ v = 1) (w : Fin n → ℝ) :
    (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w = w - (2 * (v ⬝ᵥ w)) • v := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hQ : sumSquaresForm n v = 1 := by rw [sumSquaresForm_apply, hv]
  have hinv : (((u : (CliffordAlgebra (sumSquaresForm n))ˣ)⁻¹ :
      (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) =
      ι (sumSquaresForm n) v :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hu, ι_sq_scalar, hQ, map_one])
  change LinearMap.toMatrix' _ *ᵥ w = _
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  change ExteriorAlgebra.ιInv (equivExterior (sumSquaresForm n)
    (involute ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) *
      ι (sumSquaresForm n) w *
      (((u : (CliffordAlgebra (sumSquaresForm n))ˣ)⁻¹ : (CliffordAlgebra (sumSquaresForm n))ˣ) :
        CliffordAlgebra (sumSquaresForm n)))) = _
  rw [hinv, hu, involute_ι, neg_mul, neg_mul, ι_mul_ι_mul_ι, ← map_neg,
    polar_sumSquaresForm, hQ, one_smul, neg_sub]
  change ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι _ _)) = _
  rw [changeForm_ι]
  exact ExteriorAlgebra.ι_leftInverse _

/-- The reflection `1 - 2 v vᵀ` in the hyperplane orthogonal to a unit vector `v` has
determinant `-1`. -/
theorem det_one_sub_two_smul_vecMulVec (v : Fin n → ℝ) (hv : v ⬝ᵥ v = 1) :
    (1 - (2 : ℝ) • vecMulVec v v).det = -1 := by
  have h : (1 - (2 : ℝ) • vecMulVec v v) =
      1 + replicateCol Unit ((-2 : ℝ) • v) * replicateRow Unit v := by
    rw [sub_eq_add_neg, ← neg_smul, Matrix.vecMulVec_eq (ι := Unit), Matrix.replicateCol_smul,
      Matrix.smul_mul]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hv]
  norm_num

/-- The determinant of the matrix covered by an element `u` of `Pin⁺ₙ` is its parity: the
grading involution `α` of the Clifford algebra satisfies `α(u) = det(p(u)) u`. -/
theorem det_pinPlusCover_smul (u : pinPlus n) :
    (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ).det •
        ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) =
      involute
        ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) := by
  have key : ∀ x ∈ pinPlus n, ∀ u : pinPlus n, (u : (CliffordAlgebra (sumSquaresForm n))ˣ) = x →
      (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ).det • (x : CliffordAlgebra (sumSquaresForm n)) =
        involute (x : CliffordAlgebra (sumSquaresForm n)) := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      intro u hu
      rcases hx with rfl | ⟨v, hxv, hv⟩
      · have h1 : u = pinPlusNegOne n := Subtype.ext hu
        rw [h1, MonoidHom.mem_ker.mp (pinPlusNegOne n).2, OneMemClass.coe_one, det_one, one_smul,
          Units.val_neg, Units.val_one, map_neg, map_one]
      · have hvv : v ⬝ᵥ v = 1 := by
          have h0 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
          rw [sumSquaresForm_apply] at hv
          exact hv.resolve_right fun h => by linarith
        have hM : (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) =
            1 - (2 : ℝ) • vecMulVec v v := by
          apply Matrix.toLin'.injective
          refine LinearMap.ext fun w => ?_
          rw [Matrix.toLin'_apply, pinPlusCover_mulVec_of_eq_ι u v (hu ▸ hxv) hvv,
            Matrix.toLin'_apply, Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec,
            vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
        rw [hM, det_one_sub_two_smul_vecMulVec v hvv, hxv, involute_ι, neg_one_smul]
    | one =>
      intro u hu
      have h1 : u = 1 := Subtype.ext hu
      rw [h1, map_one, OneMemClass.coe_one, det_one, one_smul, Units.val_one, map_one]
    | mul x y hx hy ihx ihy =>
      intro u hu
      have h1 : u = (⟨x, hx⟩ : pinPlus n) * ⟨y, hy⟩ := Subtype.ext hu
      rw [h1, map_mul, Submonoid.coe_mul, det_mul, Units.val_mul, map_mul, ← ihx ⟨x, hx⟩ rfl,
        ← ihy ⟨y, hy⟩ rfl, smul_mul_smul_comm]
    | inv x hx ihx =>
      intro u hu
      have h1 : u = (⟨x, hx⟩ : pinPlus n)⁻¹ := Subtype.ext hu
      have hd : (pinPlusCover n ⟨x, hx⟩ : Matrix (Fin n) (Fin n) ℝ).det *
          ((pinPlusCover n ⟨x, hx⟩)⁻¹ : orthogonalGroup (Fin n) ℝ).1.det = 1 := by
        rw [← det_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, det_one]
      have hi : involute ((x⁻¹ : (CliffordAlgebra (sumSquaresForm n))ˣ) :
            CliffordAlgebra (sumSquaresForm n)) *
          involute (x : CliffordAlgebra (sumSquaresForm n)) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [h1, map_inv]
      calc ((pinPlusCover n ⟨x, hx⟩)⁻¹ : orthogonalGroup (Fin n) ℝ).1.det •
            ((x⁻¹ : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n))
          = involute ((x⁻¹ : (CliffordAlgebra (sumSquaresForm n))ˣ) :
                CliffordAlgebra (sumSquaresForm n)) *
              (involute (x : CliffordAlgebra (sumSquaresForm n)) *
                (((pinPlusCover n ⟨x, hx⟩)⁻¹ : orthogonalGroup (Fin n) ℝ).1.det •
                  ((x⁻¹ : (CliffordAlgebra (sumSquaresForm n))ˣ) :
                    CliffordAlgebra (sumSquaresForm n)))) := by
            rw [← mul_assoc, hi, one_mul]
        _ = involute ((x⁻¹ : (CliffordAlgebra (sumSquaresForm n))ˣ) :
              CliffordAlgebra (sumSquaresForm n)) := by
            rw [← ihx ⟨x, hx⟩ rfl, smul_mul_smul_comm, hd, Units.mul_inv, one_smul, mul_one]
  exact key u u.2 u rfl

/-- An element of `Pin⁺ₙ` is even, that is, lies in `Spinₙ`, if and only if the matrix that it
covers has determinant `1`. -/
theorem mem_spinOfPinPlus_iff_det (u : pinPlus n) :
    u ∈ spinOfPinPlus n ↔ (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  have h := det_pinPlusCover_smul u
  have hmem : u ∈ spinOfPinPlus n ↔
      involute ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) =
        ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) :=
    ⟨fun hu => congrArg Units.val hu, fun hu => Units.ext hu⟩
  rw [hmem, ← h]
  constructor
  · intro hu
    have h2 : ((pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ).det - 1) •
        ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) = 0 := by
      rw [sub_smul, one_smul, hu, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (Units.ne_zero _))
  · intro hd
    rw [hd, one_smul]

/-- The element `-1` of `Pin⁺ₙ` is not the unit. -/
theorem pinPlusNegOne_ne_one (n : ℕ) : (pinPlusNegOne n : pinPlus n) ≠ 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  intro h
  have h1 : -(1 : CliffordAlgebra (sumSquaresForm n)) = 1 :=
    congrArg (fun x : pinPlus n =>
      ((x : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n))) h
  have h2 : (2 : ℝ) • (1 : CliffordAlgebra (sumSquaresForm n)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  exact one_ne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- In positive dimension the first basis vector is an involution of `Pin⁺ₙ`; it covers the
reflection in the hyperplane orthogonal to that vector. -/
theorem exists_mul_self_eq_one_and_pinPlusCover_mulVec (hn : 0 < n) :
    ∃ u : pinPlus n, u * u = 1 ∧ ∀ w : Fin n → ℝ,
      (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ) *ᵥ w =
        w - (2 * w ⟨0, hn⟩) • Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  have hQ : sumSquaresForm n (Pi.single (⟨0, hn⟩ : Fin n) 1) = 1 := by
    rw [sumSquaresForm_apply, single_dotProduct, one_mul, Pi.single_eq_same]
  have hsq : ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1) *
      ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1) = 1 := by
    rw [ι_sq_scalar, hQ, map_one]
  let u : pinPlus n := ⟨⟨ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1),
    ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1), hsq, hsq⟩,
    Subgroup.subset_closure (Or.inr ⟨_, rfl, Or.inl hQ⟩)⟩
  refine ⟨u, Subtype.ext (Units.ext hsq), fun w => ?_⟩
  have hvv : (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) ⬝ᵥ Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) = 1 := by
    rw [single_dotProduct, one_mul, Pi.single_eq_same]
  rw [pinPlusCover_mulVec_of_eq_ι u _ rfl hvv w, single_dotProduct, one_mul]

/-- In positive dimension some element of `Pin⁺ₙ` covers a matrix of determinant `-1`: a unit
vector covers a reflection. -/
theorem exists_det_pinPlusCover_eq_neg_one (hn : 0 < n) :
    ∃ u : pinPlus n, (pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have hQ : sumSquaresForm n (Pi.single (⟨0, hn⟩ : Fin n) 1) = 1 := by
    rw [sumSquaresForm_apply, single_dotProduct, one_mul, Pi.single_eq_same]
  have hsq : ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1) *
      ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1) = 1 := by
    rw [ι_sq_scalar, hQ, map_one]
  let u : pinPlus n := ⟨⟨ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1),
    ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1), hsq, hsq⟩,
    Subgroup.subset_closure (Or.inr ⟨_, rfl, Or.inl hQ⟩)⟩
  refine ⟨u, ?_⟩
  have h := det_pinPlusCover_smul u
  have hu : ((u : (CliffordAlgebra (sumSquaresForm n))ˣ) : CliffordAlgebra (sumSquaresForm n)) =
      ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1) := rfl
  rw [hu, involute_ι] at h
  have h2 : ((pinPlusCover n u : Matrix (Fin n) (Fin n) ℝ).det + 1) •
      ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1) = 0 := by
    rw [add_smul, one_smul, h, neg_add_cancel]
  have hne : ι (sumSquaresForm n) (Pi.single (⟨0, hn⟩ : Fin n) 1) ≠ 0 := fun h0 => by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [h0, mul_zero] at hsq
    exact zero_ne_one hsq
  exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h2).resolve_right hne)

end CliffordAlgebra
