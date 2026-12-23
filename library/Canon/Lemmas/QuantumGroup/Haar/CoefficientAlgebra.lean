/-
The basis and the Hopf structure of the coefficients of irreducible corepresentations.
-/
import Canon.Lemmas.QuantumGroup.Haar.Irreducible
import Canon.Lemmas.Analysis.CStarAlgebra.MinTensorNorm
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# The coefficient algebra

Representatives of the classes of irreducible unitary comultiplicative matrices give a basis of
their coefficient span. This span is a `*`-subalgebra, and on the basis the comultiplication, the
counit `v_ij ↦ δ_ij` and the antipode `v_ij ↦ v_ji*` satisfy the laws of a Hopf algebra.

## Main definitions

* `QuantumHaar.coeffAlgebra`: the `*`-subalgebra of coefficients.
* `QuantumHaar.coeffBasis`: its basis.
* `QuantumHaar.coeffComul`, `QuantumHaar.coeffCounit`, `QuantumHaar.coeffAntipode`.
-/

noncomputable section

open Matrix FreeOrth CStarAlgebra CStarMinTensor
open scoped TensorProduct Kronecker ComplexOrder

universe u

namespace QuantumHaar

variable {A : Type u} [CStarAlgebra A] (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)

/-- An irreducible unitary comultiplicative matrix. -/
structure Irr where
  /-- The size. -/
  dim : ℕ
  /-- The matrix. -/
  mat : Matrix (Fin dim) (Fin dim) A
  comul : IsComulMat Δ mat
  mem_unitary : mat ∈ unitary (Matrix (Fin dim) (Fin dim) A)
  irred : IsIrred mat

/-- Two irreducible matrices are related when a nonzero intertwiner connects them. -/
instance irrSetoid : Setoid (Irr Δ) where
  r v w := ∃ T ∈ intertwiners v.mat w.mat, T ≠ 0
  iseqv := by
    refine ⟨fun v => ⟨1, one_mem_intertwiners _, ?_⟩, ?_, ?_⟩
    · have := v.irred.nonempty
      exact one_ne_zero
    · rintro v w ⟨T, hT, h0⟩
      exact ⟨Tᴴ, conjTranspose_mem_intertwiners v.mem_unitary w.mem_unitary hT,
        fun h => h0 (by simpa using congrArg conjTranspose h)⟩
    · rintro u v w ⟨S, hS, hS0⟩ ⟨T, hT, hT0⟩
      obtain ⟨U, hU, hUU, -⟩ := exists_unitary_of_irreducible u.mem_unitary v.mem_unitary
        u.irred.eq_smul_one v.irred.eq_smul_one hS hS0
      obtain ⟨V, hV, hVV, -⟩ := exists_unitary_of_irreducible v.mem_unitary w.mem_unitary
        v.irred.eq_smul_one w.irred.eq_smul_one hT hT0
      refine ⟨V * U, mul_mem_intertwiners hV hU, fun h0 => ?_⟩
      have := u.irred.nonempty
      have h1 : (V * U)ᴴ * (V * U) = 1 := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hVV, Matrix.one_mul, hUU]
      exact one_ne_zero (h1.symm.trans (by rw [h0, Matrix.mul_zero]))

/-- The indices of the basis: a class and a pair of indices of its representative. -/
abbrev CoeffIndex : Type u :=
  Σ q : Quotient (irrSetoid Δ), Fin q.out.dim × Fin q.out.dim

/-- The entry of a representative. -/
def coeff (p : CoeffIndex Δ) : A := p.1.out.mat p.2.1 p.2.2

/-- The entries of the representatives lie in the span of the irreducible coefficients. -/
theorem coeff_mem (p : CoeffIndex Δ) : coeff Δ p ∈ irredSpan Δ :=
  Submodule.subset_span ⟨_, _, p.1.out.comul, p.1.out.mem_unitary, p.1.out.irred, _, _, rfl⟩

/-- The entries of the representatives span the coefficients. -/
theorem span_coeff : Submodule.span ℂ (Set.range (coeff Δ)) = irredSpan Δ := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 (coeff_mem Δ)))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨m, v, hv, hvu, hvi, i, j, rfl⟩
  set q : Quotient (irrSetoid Δ) := ⟦⟨m, v, hv, hvu, hvi⟩⟧
  obtain ⟨T, hT, hT0⟩ := Setoid.symm (Quotient.mk_out (⟨m, v, hv, hvu, hvi⟩ : Irr Δ))
  obtain ⟨U, hU, hUU, -⟩ := exists_unitary_of_irreducible hvu q.out.mem_unitary
    hvi.eq_smul_one q.out.irred.eq_smul_one hT hT0
  have hvw : v = scalarMat A Uᴴ * q.out.mat * scalarMat A U := by
    rw [Matrix.mul_assoc, ← hU, ← Matrix.mul_assoc, ← scalarMat_mul, hUU, scalarMat_one,
      Matrix.one_mul]
  rw [hvw]
  exact scalarMat_mul_mul_mem (M := Submodule.span ℂ (Set.range (coeff Δ)))
    (fun a b => Submodule.subset_span ⟨⟨q, a, b⟩, rfl⟩) _ _ i j

variable {Δ} {h : StrongDual ℂ A}

section Closure

variable (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A))

include hh hl hd

/-- Every entry of a representative has a dual element for the pairing `(y, x) ↦ h (y * x)`. -/
theorem exists_dual_coeff (p : CoeffIndex Δ) :
    ∃ y : A, h (y * coeff Δ p) = 1 ∧ ∀ p' ≠ p, h (y * coeff Δ p') = 0 := by
  obtain ⟨q, a, b⟩ := p
  obtain ⟨y, hy, hy'⟩ := q.out.irred.exists_dual_mul hh hl
    (q.out.irred.isGood hh hl hd q.out.comul q.out.mem_unitary) a b
  refine ⟨y, (hy a b).trans (if_pos ⟨rfl, rfl⟩), ?_⟩
  rintro ⟨q', i, j⟩ hne
  by_cases hq : q' = q
  · subst hq
    exact (hy i j).trans (if_neg fun ⟨hi, hj⟩ => hne (by rw [hi, hj]))
  · refine hy' _ q'.out.mat q'.out.comul (fun T hT => ?_) i j
    by_contra h0
    exact hq (Quotient.out_equiv_out.1 ⟨T, hT, h0⟩)

/-- A combination of the entries of the representatives is trivial if the pairing kills it. -/
theorem eq_zero_of_forall_mul_linearCombination {l : CoeffIndex Δ →₀ ℂ}
    (h0 : ∀ y, h (y * Finsupp.linearCombination ℂ (coeff Δ) l) = 0) : l = 0 := by
  ext p
  obtain ⟨y, hy, hy'⟩ := exists_dual_coeff hh hl hd p
  have := h0 y
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, map_sum,
    Finset.sum_eq_single p (fun p' _ hne => by rw [mul_smul_comm, map_smul, hy' p' hne, smul_zero])
      (fun hp => by rw [Finsupp.notMem_support_iff.1 hp, zero_smul, mul_zero, map_zero]),
    mul_smul_comm, map_smul, hy, smul_eq_mul, mul_one] at this
  exact this

/-- The entries of the representatives are linearly independent. -/
theorem linearIndependent_coeff : LinearIndependent ℂ (coeff Δ) :=
  linearIndependent_iff.2 fun l hsum =>
    eq_zero_of_forall_mul_linearCombination hh hl hd fun y => by rw [hsum, mul_zero, map_zero]

/-- The invariant state is faithful on the coefficients. -/
theorem eq_zero_of_mem_irredSpan {a : A} (ha : a ∈ irredSpan Δ) (h0 : h (star a * a) = 0) :
    a = 0 := by
  rw [← span_coeff] at ha
  obtain ⟨l, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 ha
  have := eq_zero_of_forall_mul_linearCombination hh hl hd (l := l) fun y => hh.mul_eq_zero h0 y
  rw [this, Finsupp.sum_zero_index]

/-- The coefficients are closed under the involution. -/
theorem star_mem_irredSpan {a : A} (ha : a ∈ irredSpan Δ) : star a ∈ irredSpan Δ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, v, hv, hvu, hvi, i, j, rfl⟩ := hx
    have hg := hvi.isGood hh hl hd hv hvu
    obtain ⟨R, S, hRS, -, hc, hm⟩ := exists_unitarise hh hl hv.map_star hg.isUnit_map_star
    have hvv : v.map star =
        scalarMat A R * (scalarMat A S * v.map star * scalarMat A R) * scalarMat A S := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← scalarMat_mul, hRS, scalarMat_one,
        Matrix.one_mul, Matrix.mul_assoc, ← scalarMat_mul, hRS, scalarMat_one, Matrix.mul_one]
    change (v.map star) i j ∈ _
    rw [hvv]
    exact scalarMat_mul_mul_mem (mem_irredSpan hc hm) R S i j
  | zero => simp
  | add c d _ _ hc hd => rw [star_add]; exact add_mem hc hd
  | smul r c _ hc => rw [star_smul]; exact Submodule.smul_mem _ _ hc

omit hh hl hd in
/-- The unit lies in the span of the irreducible coefficients. -/
theorem one_mem_irredSpan : (1 : A) ∈ irredSpan Δ := by
  simpa using mem_irredSpan (isComulMat_one (Δ := Δ)) (one_mem _) (0 : Fin 1) 0

omit hh hl hd in
/-- The span of the irreducible coefficients is closed under products. -/
theorem mul_mem_irredSpan {a b : A} (ha : a ∈ irredSpan Δ) (hb : b ∈ irredSpan Δ) :
    a * b ∈ irredSpan Δ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, v, hv, hvu, -, i, j, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, w, hw, hwu, -, k, r, rfl⟩ := hy
      exact mem_irredSpan (hv.kronecker hw) (kronecker_mem_unitary hvu hwu) (i, k) (j, r)
    | zero => simp
    | add c d _ _ hc hd => rw [mul_add]; exact add_mem hc hd
    | smul r c _ hc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc
  | zero => simp
  | add c d _ _ hc hd => rw [add_mul]; exact add_mem hc hd
  | smul r c _ hc => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hc

end Closure

/-- The `*`-subalgebra of coefficients. -/
def coeffAlgebra (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hd : Dense (goodSpan Δ : Set A)) : StarSubalgebra ℂ A where
  carrier := irredSpan Δ
  mul_mem' := mul_mem_irredSpan
  one_mem' := one_mem_irredSpan
  add_mem' := add_mem
  zero_mem' := zero_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (irredSpan Δ).smul_mem r one_mem_irredSpan
  star_mem' := star_mem_irredSpan hh hl hd

variable (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hd : Dense (goodSpan Δ : Set A))

/-- The entry of a representative in the coefficient algebra. -/
def coeffElem (p : CoeffIndex Δ) : (coeffAlgebra hh hl hd) := ⟨coeff Δ p, coeff_mem Δ p⟩

/-- The basis of the coefficient algebra. -/
def coeffBasis : Module.Basis (CoeffIndex Δ) ℂ (coeffAlgebra hh hl hd) :=
  Module.Basis.mk (v := coeffElem hh hl hd)
    (LinearIndependent.of_comp (coeffAlgebra hh hl hd).subtype.toAlgHom.toLinearMap
      (linearIndependent_coeff hh hl hd))
    (fun x _ => by
      have hx : (x : A) ∈ Submodule.span ℂ (Set.range (coeff Δ)) := (span_coeff Δ).symm ▸ x.2
      rw [show Set.range (coeff Δ) = (coeffAlgebra hh hl hd).subtype.toAlgHom.toLinearMap ''
        Set.range (coeffElem hh hl hd) from
          Set.range_comp (coeffAlgebra hh hl hd).subtype.toAlgHom.toLinearMap (coeffElem hh hl hd),
        Submodule.span_image] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [show x = y from Subtype.ext hyx.symm])

/-- The basis of the coefficient algebra consists of the entries of the representatives. -/
theorem coeffBasis_apply (p : CoeffIndex Δ) : coeffBasis hh hl hd p = coeffElem hh hl hd p := by
  simp [coeffBasis]

/-- The algebraic tensor square inside `A ⊗ A`. -/
def coeffTensor : ((coeffAlgebra hh hl hd) ⊗[ℂ] (coeffAlgebra hh hl hd)) →ₐ[ℂ] CStarMinTensor A A :=
  (ofAlgTensor A A).toAlgHom.comp
    (Algebra.TensorProduct.map (coeffAlgebra hh hl hd).subtype.toAlgHom
      (coeffAlgebra hh hl hd).subtype.toAlgHom)

/-- The inclusion of the algebraic tensor square sends `x ⊗ y` to `x ⊗ y`. -/
theorem coeffTensor_tmul (x y : (coeffAlgebra hh hl hd)) :
    coeffTensor hh hl hd (x ⊗ₜ y) = tmul (x : A) (y : A) := rfl

/-- The inclusion of the algebraic tensor square respects the involution. -/
theorem coeffTensor_star (z : (coeffAlgebra hh hl hd) ⊗[ℂ] (coeffAlgebra hh hl hd)) :
    coeffTensor hh hl hd (star z) = star (coeffTensor hh hl hd z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [TensorProduct.star_tmul, coeffTensor_tmul, coeffTensor_tmul, star_tmul]; rfl
  | add a b ha hb => rw [star_add, map_add, ha, hb, map_add, star_add]

/-- The algebraic tensor square embeds in `A ⊗ A`. -/
theorem coeffTensor_injective : Function.Injective (coeffTensor hh hl hd) :=
  ofAlgTensor_injective.comp
    (TensorProduct.map_injective_of_flat_flat (coeffAlgebra hh hl hd).subtype.toAlgHom.toLinearMap
      (coeffAlgebra hh hl hd).subtype.toAlgHom.toLinearMap
      Subtype.val_injective Subtype.val_injective)

/-- The comultiplication as a linear map. -/
def coeffComulLin :
    coeffAlgebra hh hl hd →ₗ[ℂ] coeffAlgebra hh hl hd ⊗[ℂ] coeffAlgebra hh hl hd :=
  (coeffBasis hh hl hd).constr ℂ fun p =>
    ∑ k, coeffElem hh hl hd ⟨p.1, p.2.1, k⟩ ⊗ₜ coeffElem hh hl hd ⟨p.1, k, p.2.2⟩

/-- On a basis element the comultiplication is matrix multiplication of tensors. -/
theorem coeffComulLin_elem (p : CoeffIndex Δ) :
    coeffComulLin hh hl hd (coeffElem hh hl hd p) =
      ∑ k, coeffElem hh hl hd ⟨p.1, p.2.1, k⟩ ⊗ₜ coeffElem hh hl hd ⟨p.1, k, p.2.2⟩ := by
  rw [← coeffBasis_apply, coeffComulLin, Module.Basis.constr_basis]

/-- The comultiplication of the coefficient algebra is the restriction of `Δ`. -/
theorem coeffTensor_comulLin (x : (coeffAlgebra hh hl hd)) :
    coeffTensor hh hl hd (coeffComulLin hh hl hd x) = Δ (x : A) := by
  refine DFunLike.congr_fun ((coeffBasis hh hl hd).ext
    (f₁ := (coeffTensor hh hl hd).toLinearMap ∘ₗ coeffComulLin hh hl hd)
    (f₂ := Δ.toAlgHom.toLinearMap ∘ₗ (coeffAlgebra hh hl hd).subtype.toAlgHom.toLinearMap)
    fun p => ?_) x
  simp only [LinearMap.comp_apply, coeffBasis_apply, coeffComulLin_elem, map_sum,
    AlgHom.toLinearMap_apply, coeffTensor_tmul]
  exact (p.1.out.comul p.2.1 p.2.2).symm

/-- The comultiplication of the coefficient algebra. -/
def coeffComul : (coeffAlgebra hh hl hd) →⋆ₐ[ℂ] (coeffAlgebra hh hl hd) ⊗[ℂ]
    (coeffAlgebra hh hl hd) where
  toFun := coeffComulLin hh hl hd
  map_one' := coeffTensor_injective hh hl hd (by
    rw [coeffTensor_comulLin, map_one]; exact map_one Δ)
  map_mul' x y := coeffTensor_injective hh hl hd (by
    rw [map_mul (coeffTensor hh hl hd), coeffTensor_comulLin, coeffTensor_comulLin,
      coeffTensor_comulLin]
    exact map_mul Δ _ _)
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := coeffTensor_injective hh hl hd (by
    rw [coeffTensor_comulLin, AlgHom.commutes]; exact AlgHomClass.commutes Δ r)
  map_star' x := coeffTensor_injective hh hl hd (by
    rw [coeffTensor_star, coeffTensor_comulLin, coeffTensor_comulLin]
    exact StarHomClass.map_star Δ _)

/-- The counit as a linear map. -/
def coeffCounitLin : (coeffAlgebra hh hl hd) →ₗ[ℂ] ℂ :=
  (coeffBasis hh hl hd).constr ℂ fun p => if p.2.1 = p.2.2 then 1 else 0

/-- The counit is a left counit of the comultiplication. -/
theorem coeffCounitLin_rTensor :
    (coeffCounitLin hh hl hd).rTensor (coeffAlgebra hh hl hd) ∘ₗ coeffComulLin hh hl hd =
        TensorProduct.mk ℂ ℂ (coeffAlgebra hh hl hd) 1 := by
  refine (coeffBasis hh hl hd).ext fun p => ?_
  simp only [LinearMap.comp_apply, coeffComulLin, Module.Basis.constr_basis, map_sum,
    LinearMap.rTensor_tmul, TensorProduct.mk_apply]
  simp only [coeffCounitLin, ← coeffBasis_apply, Module.Basis.constr_basis, TensorProduct.ite_tmul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The counit is a right counit of the comultiplication. -/
theorem coeffCounitLin_lTensor :
    (coeffCounitLin hh hl hd).lTensor (coeffAlgebra hh hl hd) ∘ₗ coeffComulLin hh hl hd =
      (TensorProduct.mk ℂ (coeffAlgebra hh hl hd) ℂ).flip 1 := by
  refine (coeffBasis hh hl hd).ext fun p => ?_
  simp only [LinearMap.comp_apply, coeffComulLin, Module.Basis.constr_basis, map_sum,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply]
  simp only [coeffCounitLin, ← coeffBasis_apply, Module.Basis.constr_basis, TensorProduct.tmul_ite,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable [Nontrivial A]

/-- The counit is `δ_ij` on every unitary comultiplicative matrix. -/
theorem coeffCounitLin_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {v : Matrix ι ι A}
    (hv : IsComulMat Δ v) (hvu : v ∈ unitary (Matrix ι ι A)) (i j : ι) :
    coeffCounitLin hh hl hd ⟨v i j, mem_irredSpan hv hvu i j⟩ = if i = j then 1 else 0 := by
  set e : ι → ι → (coeffAlgebra hh hl hd) := fun a b => ⟨v a b, mem_irredSpan hv hvu a b⟩
  set E : Matrix ι ι ℂ := Matrix.of fun a b => coeffCounitLin hh hl hd (e a b)
  have hδ : ∀ a b, coeffComulLin hh hl hd (e a b) = ∑ k, e a k ⊗ₜ e k b := fun a b =>
    coeffTensor_injective hh hl hd (by
      rw [coeffTensor_comulLin, map_sum]; exact hv a b)
  have hEv : scalarMat A E * v = v := by
    ext a b
    have := congrArg (fun z => ((TensorProduct.lid ℂ (coeffAlgebra hh hl hd)) z : A))
      (DFunLike.congr_fun (coeffCounitLin_rTensor hh hl hd) (e a b))
    simp only [LinearMap.comp_apply, hδ, map_sum, LinearMap.rTensor_tmul, TensorProduct.mk_apply,
      TensorProduct.lid_tmul, one_smul, AddSubmonoidClass.coe_finsetSum,
      SetLike.val_smul] at this
    simp only [Matrix.mul_apply, scalarMat_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, E, of_apply]
    exact this
  have hE : scalarMat A E = 1 := by
    calc scalarMat A E = scalarMat A E * (v * star v) := by rw [hvu.2, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, hEv, hvu.2]
  have := congr_fun (congr_fun hE i) j
  rw [scalarMat_apply, Matrix.one_apply] at this
  refine (algebraMap ℂ A).injective (this.trans ?_)
  split_ifs <;> simp

/-- The counit of the coefficient algebra. -/
def coeffCounit : (coeffAlgebra hh hl hd) →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap (coeffCounitLin hh hl hd)
    (by
      have h1 := coeffCounitLin_apply hh hl hd isComulMat_one (one_mem _) (0 : Fin 1) 0
      refine (congrArg _ (Subtype.ext ?_)).trans (h1.trans (if_pos rfl))
      exact (Matrix.one_apply_eq (0 : Fin 1)).symm)
    (fun x y => by
      refine DFunLike.congr_fun (DFunLike.congr_fun ((coeffBasis hh hl hd).ext
        (f₁ := (LinearMap.mul ℂ (coeffAlgebra hh hl hd)).compr₂ (coeffCounitLin hh hl hd))
        (f₂ := (LinearMap.mul ℂ ℂ).compl₁₂ (coeffCounitLin hh hl hd) (coeffCounitLin hh hl hd))
        fun p => (coeffBasis hh hl hd).ext fun q => ?_) x) y
      have hp := p.1.out
      have hk := coeffCounitLin_apply hh hl hd (p.1.out.comul.kronecker q.1.out.comul)
        (kronecker_mem_unitary p.1.out.mem_unitary q.1.out.mem_unitary) (p.2.1, q.2.1)
        (p.2.2, q.2.2)
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
      refine (Eq.trans ?_ hk).trans ?_
      · rw [coeffBasis_apply, coeffBasis_apply]
        rfl
      · simp only [coeffCounitLin, Module.Basis.constr_basis, Prod.mk.injEq]
        by_cases h1 : p.2.1 = p.2.2 <;> simp [h1])

/-- The antipode, `v_ij ↦ v_ji*`. -/
def coeffAntipode : (coeffAlgebra hh hl hd) →ₗ[ℂ] (coeffAlgebra hh hl hd) :=
  (coeffBasis hh hl hd).constr ℂ fun p => star (coeffElem hh hl hd ⟨p.1, p.2.2, p.2.1⟩)

omit [Nontrivial A] in
/-- The antipode satisfies the left law of a Hopf algebra. -/
theorem coeffAntipode_rTensor :
    LinearMap.mul' ℂ (coeffAlgebra hh hl hd) ∘ₗ (coeffAntipode hh hl hd).rTensor
        (coeffAlgebra hh hl hd) ∘ₗ coeffComulLin hh hl hd =
      Algebra.linearMap ℂ (coeffAlgebra hh hl hd) ∘ₗ coeffCounitLin hh hl hd := by
  refine (coeffBasis hh hl hd).ext fun p => ?_
  simp only [LinearMap.comp_apply, coeffComulLin, coeffCounitLin, Module.Basis.constr_basis,
    map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply, Algebra.linearMap_apply]
  simp only [coeffAntipode, ← coeffBasis_apply, Module.Basis.constr_basis]
  apply Subtype.ext
  simp only [coeffBasis_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
    StarMemClass.coe_star, coeffElem, coeff]
  have := congr_fun (congr_fun p.1.out.mem_unitary.1 p.2.1) p.2.2
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
  rw [this]
  split_ifs <;> simp

omit [Nontrivial A] in
/-- The antipode satisfies the right law of a Hopf algebra. -/
theorem coeffAntipode_lTensor :
    LinearMap.mul' ℂ (coeffAlgebra hh hl hd) ∘ₗ (coeffAntipode hh hl hd).lTensor
        (coeffAlgebra hh hl hd) ∘ₗ coeffComulLin hh hl hd =
      Algebra.linearMap ℂ (coeffAlgebra hh hl hd) ∘ₗ coeffCounitLin hh hl hd := by
  refine (coeffBasis hh hl hd).ext fun p => ?_
  simp only [LinearMap.comp_apply, coeffComulLin, coeffCounitLin, Module.Basis.constr_basis,
    map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply, Algebra.linearMap_apply]
  simp only [coeffAntipode, ← coeffBasis_apply, Module.Basis.constr_basis]
  apply Subtype.ext
  simp only [coeffBasis_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
    StarMemClass.coe_star, coeffElem, coeff]
  have := congr_fun (congr_fun p.1.out.mem_unitary.2 p.2.1) p.2.2
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
  rw [this]
  split_ifs <;> simp

omit [Nontrivial A] in
/-- The comultiplication of the coefficient algebra is coassociative. -/
theorem coeffComulLin_coassoc :
    (TensorProduct.assoc ℂ (coeffAlgebra hh hl hd) (coeffAlgebra hh hl hd)
        (coeffAlgebra hh hl hd)).toLinearMap ∘ₗ (coeffComulLin hh hl hd).rTensor
        (coeffAlgebra hh hl hd) ∘ₗ
        coeffComulLin hh hl hd =
      (coeffComulLin hh hl hd).lTensor (coeffAlgebra hh hl hd) ∘ₗ coeffComulLin hh hl hd := by
  refine (coeffBasis hh hl hd).ext fun p => ?_
  simp only [LinearMap.comp_apply, coeffBasis_apply, coeffComulLin_elem, map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  let F : Fin p.1.out.dim → Fin p.1.out.dim → (coeffAlgebra hh hl hd) ⊗[ℂ]
      ((coeffAlgebra hh hl hd) ⊗[ℂ] (coeffAlgebra hh hl hd)) := fun k l =>
    coeffElem hh hl hd ⟨p.1, p.2.1, k⟩ ⊗ₜ[ℂ]
      (coeffElem hh hl hd ⟨p.1, k, l⟩ ⊗ₜ[ℂ] coeffElem hh hl hd ⟨p.1, l, p.2.2⟩)
  change ∑ l, ∑ k, F k l = ∑ k, ∑ l, F k l
  exact Finset.sum_comm

end QuantumHaar
