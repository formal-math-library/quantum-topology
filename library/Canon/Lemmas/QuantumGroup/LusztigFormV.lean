/-
Lusztig's form on `f` in his own variable, and its canonical elements.
-/
import Canon.QuantumGroup.CanonicalElement
import Canon.Lemmas.QuantumGroup.CanonicalElement

/-!
# Lusztig's form in his variable `v`

The parameter `q` of the form `LusztigAlgebraB.form C` on Lusztig's algebra `f` is his `v⁻¹`.  Here
`q` is his `v`: the form `LusztigAlgebraB.formV C` has `(θ_i, θ_i) = (1 - q_i⁻²)⁻¹`.  The two forms
are exchanged by the bar involution of `f` (`LusztigAlgebraB.formV_apply`), and so are their
canonical elements, the sums `∑ b ⊗ b*` over dual bases of a weight space
(`LusztigAlgebraB.exists_canonicalElementV_eq_sum`).

## Main definitions

* `QuantumGroup.LusztigFree.derV C i`, `QuantumGroup.LusztigFree.formV C`: the skew derivation
  `_i r` and the form on the free algebra `'f`.
* `QuantumGroup.LusztigAlgebraB.formV C`: the form on `f`.
* `QuantumGroup.LusztigAlgebraB.canonicalElementV C ν`: the canonical element of `f_ν`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace LusztigFree

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- The values on monomials of Lusztig's skew derivation `_i r` in his variable `v = q`:
`_i r (1) = 0` and `_i r (θ_j x) = δ_ij x + q^(i·j) θ_j _i r (x)`. -/
noncomputable def derVWord (i : I) : List I → FreeAlgebra (RatFunc ℚ) I
  | [] => 0
  | j :: w => (if j = i then word w else 0) +
      ((RatFunc.X : RatFunc ℚ) ^ C.pairing i j) • (FreeAlgebra.ι (RatFunc ℚ) j * derVWord i w)

/-- Lusztig's linear map `_i r` on the free algebra `'f` in his variable `v = q`: the
`ℚ(q)`-linear map with `_i r (1) = 0` and `_i r (θ_j x) = δ_ij x + q^(i·j) θ_j _i r (x)`. -/
noncomputable def derV (i : I) :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
    fun w => derVWord C i (FreeMonoid.toList w)

/-- The functional `y ↦ (θ_{i₁} ⋯ θ_{iₙ}, y)` of Lusztig's form in his variable `v = q`: the
constant term of `y` for the empty word, and `(θ_i x, y) = (1 - q_i⁻²)⁻¹ (x, _i r (y))` with
`q_i = q^(d i)`. -/
noncomputable def formVWord : List I → (FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ)
  | [] => (FreeAlgebra.algebraMapInv : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] RatFunc ℚ).toLinearMap
  | i :: w => (1 - (((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹)⁻¹ • (formVWord w).comp (derV C i)

/-- Lusztig's bilinear form on the free algebra `'f` in his variable `v = q`: `(1, y)` is the
constant term of `y`, and `(θ_i x, y) = (1 - q_i⁻²)⁻¹ (x, _i r (y))`. -/
noncomputable def formV :
    FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ :=
  (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr (RatFunc ℚ)
    fun w => formVWord C (FreeMonoid.toList w)

/-- On a monomial, `_i r` is given by the recursion `derVWord`. -/
theorem derV_word (i : I) (w : List I) : derV C i (word w) = derVWord C i w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => derVWord C i (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- Against a monomial in the first variable, the form is the functional `formVWord`. -/
theorem formV_word (w : List I) : formV C (word w) = formVWord C w := by
  have := (FreeAlgebra.basisFreeMonoid (RatFunc ℚ) I).constr_basis (RatFunc ℚ)
    (fun w => formVWord C (FreeMonoid.toList w)) (FreeMonoid.ofList w)
  rw [basisFreeMonoid_eq_word] at this
  exact this

/-- The map `_i r` in the variable `v = q` is the bar-conjugate of the one in the variable
`v = q⁻¹`. -/
theorem derV_apply (i : I) (x : FreeAlgebra (RatFunc ℚ) I) :
    derV C i x = bar (der C i (bar x)) := by
  classical
  induction x using induction_word with
  | hw w =>
    rw [derV_word, bar_word, der_word]
    induction w with
    | nil => exact (map_zero bar).symm
    | cons j w ih =>
      rw [derVWord, derWord, ih, map_add, bar_smul, map_mul, bar_ι, ratFuncBar_X_zpow, neg_neg]
      split_ifs
      · rw [bar_word]
      · rw [map_zero]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul a x hx => rw [bar_smul, map_smul, map_smul, bar_smul, ratFuncBar_ratFuncBar, hx]

/-- The form in the variable `v = q` is the bar-conjugate of the one in the variable `v = q⁻¹`. -/
theorem formV_apply (x y : FreeAlgebra (RatFunc ℚ) I) :
    formV C x y = ratFuncBar (form C (bar x) (bar y)) := by
  induction x using induction_word generalizing y with
  | hw w =>
    rw [formV_word, bar_word, form_word]
    induction w generalizing y with
    | nil =>
      exact (ratFuncBar_ratFuncBar _).symm.trans (congrArg ratFuncBar (algebraMapInv_bar y).symm)
    | cons i w ih =>
      rw [formVWord, formWord, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, ih, derV_apply, bar_bar, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀,
        map_sub, map_one, map_pow, map_pow, ratFuncBar_X, inv_pow, inv_pow]
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, map_add,
      LinearMap.add_apply, map_add]
  | hsmul a x hx => rw [bar_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      hx, smul_eq_mul, smul_eq_mul, map_mul, ratFuncBar_ratFuncBar]

end LusztigFree

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- Lusztig's bilinear form on `f` in his variable `v = q`, induced by the form
`LusztigFree.formV C` on the free algebra `'f`: `(1, 1) = 1`, `(θ_i, θ_j) = δ_ij (1 - q_i⁻²)⁻¹` with
`q_i = q^(d i)`, and `(θ_i x, y) = (1 - q_i⁻²)⁻¹ (x, _i r (y))`. -/
noncomputable def formV :
    LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ :=
  liftLinear C
    (liftLinear C (LusztigFree.formV C).flip fun y hy => LinearMap.ext fun x => by
      rw [LinearMap.flip_apply, LusztigFree.formV_apply, LusztigFree.form_symm,
        LusztigFree.bar_mem_radical C hy, map_zero, LinearMap.zero_apply]).flip
    fun x hx => LinearMap.ext fun y => by
      induction y using Submodule.Quotient.induction_on with
      | H y =>
        exact (LusztigFree.formV_apply C x y).trans
          ((congrArg ratFuncBar (LusztigFree.bar_mem_radical C hx _)).trans (map_zero _))

/-- The forms in the variables `v = q` and `v = q⁻¹` are exchanged by the bar involution. -/
theorem formV_apply (x y : LusztigAlgebraB C) :
    formV C x y = ratFuncBar (form C (bar C x) (bar C y)) := by
  induction x using induction_on with
  | h x =>
    induction y using induction_on with
    | h y => exact LusztigFree.formV_apply C x y

/-- The restriction of Lusztig's form in his variable `v = q` to the weight space `f_ν` is
nondegenerate. -/
theorem nondegenerate_formV_weightSpace (ν : I →₀ ℕ) :
    LinearMap.BilinForm.Nondegenerate
      ((formV C).domRestrict₁₂ (weightSpace C ν) (weightSpace C ν)) := by
  have key : ∀ x ∈ weightSpace C ν, (∀ y ∈ weightSpace C ν, form C (bar C x) (bar C y) = 0) →
      x = 0 := fun x hx h => by
    have h0 : bar C x = 0 := eq_zero_of_form_eq_zero_of_mem_weightSpace C
      (bar_mem_weightSpace C hx) fun y hy => by
        rw [← bar_bar C y]
        exact h _ (bar_mem_weightSpace C hy)
    rw [← bar_bar C x, h0, map_zero]
  refine ⟨fun x hx => Subtype.ext (key x x.2 fun y hy => ?_),
    fun y hy => Subtype.ext (key y y.2 fun x hx => ?_)⟩
  · refine ratFuncBar.injective ?_
    rw [map_zero, ← formV_apply]
    exact hx ⟨y, hy⟩
  · refine ratFuncBar.injective ?_
    rw [map_zero, form_symm, ← formV_apply]
    exact hy ⟨x, hx⟩

/-- The canonical element of Lusztig's form in his variable `v = q` on the weight space `f_ν`: the
sum of the `b ⊗ b*` over a basis `b` of `f_ν`, with `b*` the dual basis for the form. -/
noncomputable def canonicalElementV (ν : I →₀ ℕ) :
    LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  TensorProduct.map
    ((weightSpace C ν).subtype ∘ₗ
      (LinearMap.BilinForm.toDual _ (nondegenerate_formV_weightSpace C ν)).symm.toLinearMap)
    (weightSpace C ν).subtype
    ((dualTensorHomEquiv (RatFunc ℚ) (weightSpace C ν) (weightSpace C ν)).symm LinearMap.id)

/-- The canonical element of a nondegenerate bilinear form `B` on a finite-dimensional space is the
sum of the `a ⊗ b` if and only if `∑ B(a, x) b = x` for all `x`. -/
theorem map_toDual_symm_eq_sum_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (S : Finset (V × V)) :
    TensorProduct.map (B.toDual hB).symm.toLinearMap LinearMap.id
        ((dualTensorHomEquiv K V V).symm LinearMap.id) = ∑ p ∈ S, p.1 ⊗ₜ[K] p.2 ↔
      ∀ x, ∑ p ∈ S, B p.1 x • p.2 = x := by
  let e := (TensorProduct.congr (B.toDual hB) (LinearEquiv.refl K V)).trans
    (dualTensorHomEquiv K V V)
  change e.symm LinearMap.id = _ ↔ _
  rw [LinearEquiv.symm_apply_eq, LinearMap.ext_iff]
  refine forall_congr' fun x => ?_
  have h : e (∑ p ∈ S, p.1 ⊗ₜ[K] p.2) x = ∑ p ∈ S, B p.1 x • p.2 := by
    rw [map_sum, LinearMap.sum_apply]
    rfl
  rw [h, LinearMap.id_apply, eq_comm]

/-- The canonical elements of `f_ν` for the forms in the variables `v = q⁻¹` and `v = q` are
exchanged by the bar involution. -/
theorem exists_canonicalElementV_eq_sum (ν : I →₀ ℕ) :
    ∃ S : Finset (weightSpace C ν × weightSpace C ν),
      canonicalElement C ν = ∑ p ∈ S, (p.1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ]
          (p.2 : LusztigAlgebraB C) ∧
        canonicalElementV C ν = ∑ p ∈ S, bar C p.1 ⊗ₜ[RatFunc ℚ] bar C p.2 := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (TensorProduct.map
    (LinearMap.BilinForm.toDual _ (nondegenerate_form_weightSpace C ν)).symm.toLinearMap
    LinearMap.id
    ((dualTensorHomEquiv (RatFunc ℚ) (weightSpace C ν) (weightSpace C ν)).symm LinearMap.id))
  have hx := (map_toDual_symm_eq_sum_iff _ S).1 hS
  let β : weightSpace C ν → weightSpace C ν := fun x => ⟨bar C x, bar_mem_weightSpace C x.2⟩
  have hβ : Function.Injective (Prod.map β β) :=
    Function.Injective.prodMap (fun x y h => Subtype.ext ((bar_bijective C).1 (congrArg Subtype.val h)))
      fun x y h => Subtype.ext ((bar_bijective C).1 (congrArg Subtype.val h))
  have hV := (map_toDual_symm_eq_sum_iff (nondegenerate_formV_weightSpace C ν)
    (S.image (Prod.map β β))).2 fun x => by
      rw [Finset.sum_image hβ.injOn]
      refine Subtype.ext ?_
      have h := congrArg (fun y => bar C (Subtype.val y)) (hx (β x))
      simp only [AddSubmonoidClass.coe_finsetSum, map_sum, Submodule.coe_smul, bar_smul] at h ⊢
      refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (h.trans (bar_bar C x))
      rw [LinearMap.domRestrict₁₂_apply, LinearMap.domRestrict₁₂_apply, formV_apply]
      simp only [Prod.map, β, bar_bar]
  refine ⟨S, ?_, ?_⟩
  · have h := congrArg (TensorProduct.map (weightSpace C ν).subtype (weightSpace C ν).subtype) hS
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, map_sum] at h
    exact h
  · have h := congrArg (TensorProduct.map (weightSpace C ν).subtype (weightSpace C ν).subtype) hV
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, map_sum,
      Finset.sum_image hβ.injOn] at h
    exact h

end LusztigAlgebraB

end QuantumGroup
