/-
Multiplications by polynomials that are homotopic to zero on a graded factorization.
-/
import Canon.MatrixFactorization.Complex

/-!
# Null-homotopic multiplications on graded factorizations

The multiplication by a polynomial `r` on a graded factorization `M` is *null-homotopic*
(`GradedFactorization.IsNullHomotopic`) when `r = d h + h d` for some linear map `h` of the
module of `M`.  The polynomials with this property form an ideal, and the property passes to
tensor products with any factorization on either side, to direct sums, and to shifts of the
grading.

## Main results

* `MatrixFactorization.GradedFactorization.IsNullHomotopic.tensor_left`, `tensor_right`: tensor
  products.
* `MatrixFactorization.GradedFactorization.IsNullHomotopic.directSum`: direct sums.
-/

open CategoryTheory TensorProduct

namespace MatrixFactorization

namespace GradedFactorization

variable {ι : Type} {n : ℕ} {w w₁ w₂ : MvPolynomial ι ℚ}

/-- The multiplication by the polynomial `r` on the graded factorization `M` is homotopic to
zero: there is a linear map `h` of the module of `M` with `d h + h d = r`. -/
def IsNullHomotopic (M : GradedFactorization ι n w) (r : MvPolynomial ι ℚ) : Prop :=
  ∃ h : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier, ∀ x, M.d (h x) + h (M.d x) = r • x

/-- The multiplication by zero is null-homotopic. -/
theorem IsNullHomotopic.zero (M : GradedFactorization ι n w) : M.IsNullHomotopic 0 :=
  ⟨0, fun x => by simp⟩

/-- The sum of two polynomials with null-homotopic multiplications has a null-homotopic
multiplication. -/
theorem IsNullHomotopic.add {M : GradedFactorization ι n w} {r s : MvPolynomial ι ℚ}
    (hr : M.IsNullHomotopic r) (hs : M.IsNullHomotopic s) : M.IsNullHomotopic (r + s) := by
  obtain ⟨h, hh⟩ := hr
  obtain ⟨k, hk⟩ := hs
  refine ⟨h + k, fun x => ?_⟩
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_smul, ← hh x, ← hk x]
  abel

/-- A multiple of a polynomial with null-homotopic multiplication has a null-homotopic
multiplication. -/
theorem IsNullHomotopic.mul_left {M : GradedFactorization ι n w} {r : MvPolynomial ι ℚ}
    (hr : M.IsNullHomotopic r) (p : MvPolynomial ι ℚ) : M.IsNullHomotopic (p * r) := by
  obtain ⟨h, hh⟩ := hr
  refine ⟨p • h, fun x => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, ← smul_add, hh x, smul_smul]

/-- The polynomials whose multiplication on a graded factorization is null-homotopic form an
ideal. -/
def nullHomotopicIdeal (M : GradedFactorization ι n w) : Ideal (MvPolynomial ι ℚ) where
  carrier := {r | M.IsNullHomotopic r}
  add_mem' hr hs := hr.add hs
  zero_mem' := IsNullHomotopic.zero M
  smul_mem' p _ hr := hr.mul_left p

/-- Membership in the ideal of the null-homotopic multiplications. -/
theorem mem_nullHomotopicIdeal (M : GradedFactorization ι n w) (r : MvPolynomial ι ℚ) :
    r ∈ M.nullHomotopicIdeal ↔ M.IsNullHomotopic r :=
  Iff.rfl

/-- Rewriting the potential along an equality does not change the null-homotopic
multiplications. -/
theorem IsNullHomotopic.ofEq {M : GradedFactorization ι n w} {r : MvPolynomial ι ℚ}
    (hr : M.IsNullHomotopic r) {w' : MvPolynomial ι ℚ} (e : w = w') :
    (M.ofEq e).IsNullHomotopic r :=
  hr

/-- Shifting the grading does not change the null-homotopic multiplications. -/
theorem IsNullHomotopic.gradingShift {M : GradedFactorization ι n w} {r : MvPolynomial ι ℚ}
    (hr : M.IsNullHomotopic r) (k : ℤ) : (M.gradingShift k).IsNullHomotopic r :=
  hr

/-- The differential anticommutes with the parity operator. -/
theorem sign_d (M : GradedFactorization ι n w) (x : M.carrier) :
    M.sign (M.d x) = -M.d (M.sign x) :=
  sign_comp_of_odd M.d_graded x

/-- A null-homotopic multiplication has a homotopy that anticommutes with the parity
operator. -/
theorem IsNullHomotopic.exists_odd {M : GradedFactorization ι n w} {r : MvPolynomial ι ℚ}
    (hr : M.IsNullHomotopic r) :
    ∃ h : M.carrier →ₗ[MvPolynomial ι ℚ] M.carrier,
      (∀ x, M.d (h x) + h (M.d x) = r • x) ∧ ∀ x, M.sign (h x) = -h (M.sign x) := by
  obtain ⟨h, hh⟩ := hr
  refine ⟨(MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) • (h - M.sign ∘ₗ h ∘ₗ M.sign),
    fun x => ?_, fun x => ?_⟩
  · have h1 : M.d (M.sign (h (M.sign x))) + M.sign (h (M.sign (M.d x))) = -(r • x) := by
      have e := hh (M.sign x)
      have e' := congrArg M.sign e
      rw [map_add, sign_d, map_smul, sign_sign] at e'
      have e2 : M.sign (M.d x) = -M.d (M.sign x) := sign_d M x
      rw [e2, map_neg, map_neg, ← e']
      have e3 : M.d (M.sign (h (M.sign x))) = -M.sign (M.d (h (M.sign x))) := by
        rw [sign_d, neg_neg]
      rw [e3]
      abel
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub]
    rw [← smul_add]
    have e4 : M.d (h x) - M.d (M.sign (h (M.sign x))) + (h (M.d x) - M.sign (h (M.sign (M.d x))))
        = (2 : MvPolynomial ι ℚ) • (r • x) := by
      have := hh x
      rw [two_smul]
      calc _ = (M.d (h x) + h (M.d x))
            - (M.d (M.sign (h (M.sign x))) + M.sign (h (M.sign (M.d x)))) := by abel
        _ = _ := by rw [this, h1]; abel
    rw [e4, smul_smul]
    have : (MvPolynomial.C (1 / 2 : ℚ) : MvPolynomial ι ℚ) * 2 = 1 := by
      rw [← map_ofNat (MvPolynomial.C (σ := ι) (R := ℚ)) 2, ← map_mul]
      norm_num
    rw [this, one_smul]
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul, map_sub,
      sign_sign]
    rw [← smul_neg, neg_sub]

/-- A null-homotopic multiplication on `M` is null-homotopic on `M ⊗ N`. -/
theorem IsNullHomotopic.tensor_left {M : GradedFactorization ι n w₁} {r : MvPolynomial ι ℚ}
    (hr : M.IsNullHomotopic r) (N : GradedFactorization ι n w₂) :
    (M.tensor N).IsNullHomotopic r := by
  obtain ⟨h, hh, hs⟩ := hr.exists_odd
  have key : (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d :
        M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
          ∘ₗ TensorProduct.map h LinearMap.id
      + TensorProduct.map h LinearMap.id
        ∘ₗ (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d)
      = r • LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_coe, id_eq, map_add, LinearMap.smul_apply]
    rw [hs x, TensorProduct.neg_tmul, TensorProduct.smul_tmul', ← hh x, TensorProduct.add_tmul]
    abel
  exact ⟨TensorProduct.map h LinearMap.id, fun x => LinearMap.congr_fun key x⟩

/-- A null-homotopic multiplication on `N` is null-homotopic on `M ⊗ N`. -/
theorem IsNullHomotopic.tensor_right (M : GradedFactorization ι n w₁)
    {N : GradedFactorization ι n w₂} {r : MvPolynomial ι ℚ} (hr : N.IsNullHomotopic r) :
    (M.tensor N).IsNullHomotopic r := by
  obtain ⟨h, hh⟩ := hr
  have key : (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d :
        M.carrier ⊗[MvPolynomial ι ℚ] N.carrier →ₗ[MvPolynomial ι ℚ] _)
          ∘ₗ TensorProduct.map M.sign h
      + TensorProduct.map M.sign h
        ∘ₗ (TensorProduct.map M.d LinearMap.id + TensorProduct.map M.sign N.d)
      = r • LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_coe, id_eq, map_add, LinearMap.smul_apply]
    rw [sign_sign, sign_d, TensorProduct.neg_tmul, ← TensorProduct.tmul_smul, ← hh y,
      TensorProduct.tmul_add]
    abel
  exact ⟨TensorProduct.map M.sign h, fun x => LinearMap.congr_fun key x⟩

/-- A multiplication that is null-homotopic on every summand is null-homotopic on the direct
sum. -/
theorem IsNullHomotopic.directSum {J : Type} (F : J → GradedFactorization ι n w)
    {r : MvPolynomial ι ℚ} (hr : ∀ j, (F j).IsNullHomotopic r) :
    (GradedFactorization.directSum F).IsNullHomotopic r := by
  choose h hh using hr
  have key : ∀ x : Π₀ j, (F j).carrier,
      DFinsupp.mapRange.linearMap (fun j => (F j).d) (DFinsupp.mapRange.linearMap h x)
        + DFinsupp.mapRange.linearMap h (DFinsupp.mapRange.linearMap (fun j => (F j).d) x)
        = r • x := by
    intro x
    refine DFinsupp.ext fun j => ?_
    simp only [DFinsupp.add_apply, DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply,
      DFinsupp.smul_apply]
    exact hh j (x j)
  exact ⟨DFinsupp.mapRange.linearMap h, key⟩

end GradedFactorization

end MatrixFactorization
