/-
A Morita context between an algebra and an opposite algebra to which it is not isomorphic.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Matrix.Basis
import Canon.Lemmas.Morita.SurjectivePairing
import Canon.Morita.ConjugateMap

/-!
# A block triangular algebra and its opposite

Let `k` be a commutative ring and `A` the algebra of the `3 × 3` matrices over `k` whose first
column vanishes below the diagonal: the block upper triangular matrices with blocks of sizes `1`
and `2`.

* `Morita.BlockTriangular.context k`: the Morita context between `A` and `Aᵒᵖ` on the matrices
  `m` with `m 0 0 = 0` and the matrices `n` with `n i j = 0` for `i, j ≠ 0`, where an element of
  `Aᵒᵖ` acts through its transpose and the two pairings are the products of matrices.
* `Morita.BlockTriangular.conjIso k`: the transpose, an isomorphism from this context to its
  conjugate, which composed with its conjugate is the canonical isomorphism onto the double
  conjugate (`Morita.BlockTriangular.conjIso_conjMap`).
* `Morita.BlockTriangular.isEmpty_algEquiv`: over a field, `A` is not isomorphic to its
  opposite algebra.
-/

universe u

open CategoryTheory Bicategory MulOpposite Matrix

namespace Morita

namespace BlockTriangular

open Bimodule

variable (k : Type u) [CommRing k]

variable {k} in
theorem mul_apply_eq_zero {a b : Matrix (Fin 3) (Fin 3) k} {i j : Fin 3}
    (h₀ : a i 0 = 0 ∨ b 0 j = 0) (h : ∀ l ≠ 0, a i l = 0 ∨ b l j = 0) : (a * b) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases eq_or_ne l 0 with rfl | hl
  · exact h₀.elim (mul_eq_zero_of_left · _) (mul_eq_zero_of_right _ ·)
  · exact (h l hl).elim (mul_eq_zero_of_left · _) (mul_eq_zero_of_right _ ·)

/-- The algebra of the `3 × 3` matrices whose first column vanishes below the diagonal. -/
def algebra : Subalgebra k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {a | ∀ i ≠ 0, a i 0 = 0}
  mul_mem' ha hb i hi := mul_apply_eq_zero (.inl (ha i hi)) fun j hj => .inr (hb j hj)
  add_mem' {a b} ha hb i hi := by
    show a i 0 + b i 0 = 0
    rw [ha i hi, hb i hi, add_zero]
  algebraMap_mem' r i hi := Matrix.algebraMap_matrix_apply.trans (if_neg hi)

/-- The matrices `m` with `m 0 0 = 0`. -/
def moduleM : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {m | m 0 0 = 0}
  add_mem' {m m'} hm hm' := by
    show m 0 0 + m' 0 0 = 0
    rw [hm, hm', add_zero]
  zero_mem' := rfl
  smul_mem' c m hm := mul_eq_zero_of_right c hm

/-- The matrices `n` with `n i j = 0` for `i, j ≠ 0`. -/
def moduleN : Submodule k (Matrix (Fin 3) (Fin 3) k) where
  carrier := {n | ∀ i ≠ 0, ∀ j ≠ 0, n i j = 0}
  add_mem' {n n'} hn hn' i hi j hj := by
    show n i j + n' i j = 0
    rw [hn i hi j hj, hn' i hi j hj, add_zero]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c n hn i hi j hj := mul_eq_zero_of_right c (hn i hi j hj)

variable {k}

theorem mul_mem_algebra {n m : Matrix (Fin 3) (Fin 3) k} (hn : n ∈ moduleN k)
    (hm : m ∈ moduleM k) : n * m ∈ algebra k := fun i hi =>
  mul_apply_eq_zero (.inr hm) fun j hj => .inl (hn i hi j hj)

theorem transpose_mul_mem_algebra {m n : Matrix (Fin 3) (Fin 3) k} (hm : m ∈ moduleM k)
    (hn : n ∈ moduleN k) : (m * n)ᵀ ∈ algebra k := fun i hi =>
  mul_apply_eq_zero (.inl hm) fun j hj => .inr (hn j hj i hi)

theorem mul_mem_moduleN {a n : Matrix (Fin 3) (Fin 3) k} (ha : a ∈ algebra k)
    (hn : n ∈ moduleN k) : a * n ∈ moduleN k := fun i hi j hj =>
  mul_apply_eq_zero (.inl (ha i hi)) fun l hl => .inr (hn l hl j hj)

theorem mul_mem_moduleM {m a : Matrix (Fin 3) (Fin 3) k} (hm : m ∈ moduleM k)
    (ha : a ∈ algebra k) : m * a ∈ moduleM k :=
  mul_apply_eq_zero (.inl hm) fun l hl => .inr (ha l hl)

theorem transpose_mem_moduleN {n : Matrix (Fin 3) (Fin 3) k} (hn : n ∈ moduleN k) :
    nᵀ ∈ moduleN k := fun i hi j hj => hn j hj i hi

theorem transpose_mem_moduleM {m : Matrix (Fin 3) (Fin 3) k} (hm : m ∈ moduleM k) :
    mᵀ ∈ moduleM k := hm

/-- The action of `A` on the matrices `n` with `n i j = 0` for `i, j ≠ 0`, by `a * n`. -/
def actN : algebra k →ₐ[k] Module.End k (moduleN k) :=
  AlgHom.ofLinearMap
    { toFun := fun a => (LinearMap.mulLeft k a.1).restrict fun _ hn => mul_mem_moduleN a.2 hn
      map_add' := fun a b => LinearMap.ext fun n => Subtype.ext (Matrix.add_mul a.1 b.1 n.1)
      map_smul' := fun c a => LinearMap.ext fun n => Subtype.ext (Matrix.smul_mul c a.1 n.1) }
    (LinearMap.ext fun n => Subtype.ext (Matrix.one_mul n.1))
    fun a b => LinearMap.ext fun n => Subtype.ext (Matrix.mul_assoc a.1 b.1 n.1)

/-- The right action of `A` on the matrices `m` with `m 0 0 = 0`, by `m * a`. -/
def actM : (algebra k)ᵐᵒᵖ →ₐ[k] Module.End k (moduleM k) :=
  AlgHom.ofLinearMap
    { toFun := fun a =>
        (LinearMap.mulRight k a.unop.1).restrict fun _ hm => mul_mem_moduleM hm a.unop.2
      map_add' := fun a b =>
        LinearMap.ext fun m => Subtype.ext (Matrix.mul_add m.1 a.unop.1 b.unop.1)
      map_smul' := fun c a =>
        LinearMap.ext fun m => Subtype.ext (Matrix.mul_smul m.1 c a.unop.1) }
    (LinearMap.ext fun m => Subtype.ext (Matrix.mul_one m.1))
    fun a b => LinearMap.ext fun m => Subtype.ext (Matrix.mul_assoc m.1 b.unop.1 a.unop.1).symm

/-- The transpose of the matrices `n` with `n i j = 0` for `i, j ≠ 0`. -/
def transposeN : moduleN k ≃ₗ[k] moduleN k :=
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) k k).ofSubmodules (moduleN k) (moduleN k)
    (le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ hn => transpose_mem_moduleN hn)
      fun n hn => ⟨nᵀ, transpose_mem_moduleN hn, transpose_transpose n⟩)

/-- The transpose of the matrices `m` with `m 0 0 = 0`. -/
def transposeM : moduleM k ≃ₗ[k] moduleM k :=
  (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) k k).ofSubmodules (moduleM k) (moduleM k)
    (le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ hm => transpose_mem_moduleM hm)
      fun m hm => ⟨mᵀ, transpose_mem_moduleM hm, transpose_transpose m⟩)

variable (k) in
/-- The matrices `n` with `n i j = 0` for `i, j ≠ 0` as an `(A, Aᵒᵖ)`-bimodule:
`a · n · b = a * n * bᵀ`. -/
def strN : Bimodule k (algebra k) (algebra k)ᵐᵒᵖ (moduleN k) where
  lsmul := actN
  rsmul := (transposeN.conjAlgEquiv k).toAlgHom.comp
    (actN.comp (AlgEquiv.opOp k (algebra k)).symm.toAlgHom)
  lsmul_rsmul a b n := Subtype.ext (by
    show a.1 * (b.unop.unop.1 * n.1ᵀ)ᵀ = (b.unop.unop.1 * (a.1 * n.1)ᵀ)ᵀ
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc])

variable (k) in
/-- The matrices `m` with `m 0 0 = 0` as an `(Aᵒᵖ, A)`-bimodule: `b · m · a = bᵀ * m * a`. -/
def strM : Bimodule k (algebra k)ᵐᵒᵖ (algebra k) (moduleM k) where
  lsmul := (transposeM.conjAlgEquiv k).toAlgHom.comp actM
  rsmul := actM
  lsmul_rsmul b a m := Subtype.ext (by
    show ((m.1 * a.unop.1)ᵀ * b.unop.1)ᵀ = (m.1ᵀ * b.unop.1)ᵀ * a.unop.1
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc])

/-- The pairing `n ⊗ m ↦ n * m` with values in `A`. -/
def pairing : Tensor (strN k) (strM k) →ₗ[k] algebra k :=
  Tensor.lift
    (LinearMap.mk₂ k (fun n m => ⟨n.1 * m.1, mul_mem_algebra n.2 m.2⟩)
      (fun n n' m => Subtype.ext (Matrix.add_mul n.1 n'.1 m.1))
      (fun c n m => Subtype.ext (Matrix.smul_mul c n.1 m.1))
      (fun n m m' => Subtype.ext (Matrix.mul_add n.1 m.1 m'.1))
      (fun c n m => Subtype.ext (Matrix.mul_smul n.1 c m.1)))
    fun b n m => Subtype.ext (by
      show (b.unop.1 * n.1ᵀ)ᵀ * m.1 = n.1 * (m.1ᵀ * b.unop.1)ᵀ
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc])

/-- The pairing `m ⊗ n ↦ m * n`, with values in `Aᵒᵖ` through the transpose. -/
def pairingOp : Tensor (strM k) (strN k) →ₗ[k] (algebra k)ᵐᵒᵖ :=
  Tensor.lift
    (LinearMap.mk₂ k (fun m n => op ⟨(m.1 * n.1)ᵀ, transpose_mul_mem_algebra m.2 n.2⟩)
      (fun m m' n => congrArg op (Subtype.ext (congrArg transpose (Matrix.add_mul m.1 m'.1 n.1))))
      (fun c m n => congrArg op (Subtype.ext (congrArg transpose (Matrix.smul_mul c m.1 n.1))))
      (fun m n n' => congrArg op (Subtype.ext (congrArg transpose (Matrix.mul_add m.1 n.1 n'.1))))
      (fun c m n => congrArg op (Subtype.ext (congrArg transpose (Matrix.mul_smul m.1 c n.1)))))
    fun a m n => congrArg op (Subtype.ext (congrArg transpose (Matrix.mul_assoc m.1 a.1 n.1)))

/-- The pairing `n ⊗ m ↦ n * m` as a map of `(A, A)`-bimodules. -/
theorem isHom_pairing : IsHom ((strN k).tensor (strM k)) (regular k (algebra k)) pairing :=
  Tensor.isHom_of_tmul (fun a n m => Subtype.ext (Matrix.mul_assoc a.1 n.1 m.1))
    fun a n m => Subtype.ext (Matrix.mul_assoc n.1 m.1 a.unop.1).symm

/-- The pairing `m ⊗ n ↦ m * n` as a map of `(Aᵒᵖ, Aᵒᵖ)`-bimodules. -/
theorem isHom_pairingOp : IsHom ((strM k).tensor (strN k)) (regular k (algebra k)ᵐᵒᵖ) pairingOp :=
  Tensor.isHom_of_tmul
    (fun b m n => unop_injective (Subtype.ext (by
      show ((m.1ᵀ * b.unop.1)ᵀ * n.1)ᵀ = (m.1 * n.1)ᵀ * b.unop.1
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc])))
    fun b m n => unop_injective (Subtype.ext (by
      show (m.1 * (b.unop.unop.1 * n.1ᵀ)ᵀ)ᵀ = b.unop.unop.1 * (m.1 * n.1)ᵀ
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]))

theorem single_mem_moduleN {i j : Fin 3} (h : i = 0 ∨ j = 0) : single i j (1 : k) ∈ moduleN k :=
  fun _ hi' _ hj' => single_apply_of_ne _ _ _ _ _ fun e =>
    h.elim (fun h => hi' (e.1.symm.trans h)) fun h => hj' (e.2.symm.trans h)

theorem single_mem_moduleM {i j : Fin 3} (h : i ≠ 0 ∨ j ≠ 0) : single i j (1 : k) ∈ moduleM k :=
  single_apply_of_ne _ _ _ _ _ fun e => h.elim (· e.1) (· e.2)

variable (k)

/-- An index `j = other i` such that exactly one of `i` and `j` is `0`. -/
def other : Fin 3 → Fin 3 :=
  ![1, 0, 0]

/-- The element `∑ i, E i j ⊗ E j i` of `N ⊗ M`, with `j = other i`. -/
def unitNM : Tensor (strN k) (strM k) :=
  ∑ i, tmul (strN k) (strM k)
    ⟨single i (other i) 1, single_mem_moduleN (by revert i; decide)⟩
    ⟨single (other i) i 1, single_mem_moduleM (by revert i; decide)⟩

/-- The element `∑ i, E i j ⊗ E j i` of `M ⊗ N`, with `j = other i`. -/
def unitMN : Tensor (strM k) (strN k) :=
  ∑ i, tmul (strM k) (strN k)
    ⟨single i (other i) 1, single_mem_moduleM (by revert i; decide)⟩
    ⟨single (other i) i 1, single_mem_moduleN (by revert i; decide)⟩

theorem pairing_unitNM : pairing (unitNM k) = 1 := by
  refine Subtype.ext ?_
  rw [unitNM, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans Matrix.sum_single_one
  show single i (other i) (1 : k) * single (other i) i 1 = single i i 1
  rw [single_mul_single_same, mul_one]

theorem pairingOp_unitMN : pairingOp (unitMN k) = 1 := by
  refine unop_injective (Subtype.ext ?_)
  rw [unitMN, map_sum, Finset.unop_sum, AddSubmonoidClass.coe_finsetSum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans Matrix.sum_single_one
  show (single i (other i) (1 : k) * single (other i) i 1)ᵀ = single i i 1
  rw [single_mul_single_same, mul_one, transpose_single]

/-- The Morita context between `A` and `Aᵒᵖ` on the matrices `m` with `m 0 0 = 0` and the matrices
`n` with `n i j = 0` for `i, j ≠ 0`. -/
def context : Context (Alg2.of k (algebra k)) (Alg2.of k (algebra k)).op :=
  Context.ofMapOne (M := BimoduleCat.of (strM k)) (N := BimoduleCat.of (strN k))
    (BimoduleCat.Hom.mk' pairing isHom_pairing) (BimoduleCat.Hom.mk' pairingOp isHom_pairingOp)
    (fun (m : moduleM k) (n : moduleN k) (m' : moduleM k) => Subtype.ext (by
      show m.1 * (n.1 * m'.1) = (m'.1ᵀ * (m.1 * n.1)ᵀ)ᵀ
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]))
    (fun (n : moduleN k) (m : moduleM k) (n' : moduleN k) => Subtype.ext (by
      show n.1 * m.1 * n'.1 = ((m.1 * n'.1)ᵀ * n.1ᵀ)ᵀ
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]))
    (unitNM k) (pairing_unitNM k) (unitMN k) (pairingOp_unitMN k)

/-- The transpose, as an isomorphism from the Morita context between `A` and `Aᵒᵖ` to its
conjugate. -/
def conjIso : context k ≅ (context k).conj :=
  Context.isoMk
    (BimoduleCat.isoMk (M := (context k).M) (N := (context k).conj.M) transposeM
      ⟨fun b (m : moduleM k) => Subtype.ext (transpose_transpose (m.1ᵀ * b.unop.1)),
        fun a (m : moduleM k) => Subtype.ext (by
          show (m.1 * a.unop.1)ᵀ = (m.1ᵀᵀ * a.unop.1)ᵀ
          rw [transpose_transpose])⟩)
    (BimoduleCat.isoMk (M := (context k).N) (N := (context k).conj.N) transposeN
      ⟨fun a (n : moduleN k) => Subtype.ext (by
          show (a.1 * n.1)ᵀ = (a.1 * n.1ᵀᵀ)ᵀ
          rw [transpose_transpose]),
        fun b (n : moduleN k) => Subtype.ext (transpose_transpose (b.unop.unop.1 * n.1ᵀ))⟩)
    (Alg2.hom₂_ext₂ fun (m : moduleM k) (n : moduleN k) =>
      unop_injective (Subtype.ext (transpose_mul m.1 n.1).symm))
    (Alg2.hom₂_ext₂ fun (n : moduleN k) (m : moduleM k) => Subtype.ext (by
      show (m.1ᵀ * n.1ᵀ)ᵀ = n.1 * m.1
      rw [transpose_mul, transpose_transpose, transpose_transpose]))

/-- The transpose composed with its conjugate is the canonical isomorphism from the Morita context
between `A` and `Aᵒᵖ` to the conjugate of its conjugate. -/
theorem conjIso_conjMap :
    (conjIso k).hom ≫ Context.conjMap (conjIso k).hom = (Context.conjConj (context k)).hom :=
  Context.Hom.ext
    (Alg2.hom₂_ext_apply fun (m : moduleM k) => Subtype.ext (transpose_transpose m.1))
    (Alg2.hom₂_ext_apply fun (n : moduleN k) => Subtype.ext (transpose_transpose n.1))

variable {k} in
theorem single_mem_algebra {i j : Fin 3} (h : j ≠ 0) : single i j (1 : k) ∈ algebra k :=
  fun i' _ => single_apply_of_col_ne i i' h 1

variable {k} in
/-- The matrix unit `E 0 1` spans a left ideal of `A`. -/
theorem mul_single_eq_smul {a : Matrix (Fin 3) (Fin 3) k} (ha : a ∈ algebra k) :
    a * single 0 1 1 = a 0 0 • single 0 1 (1 : k) := by
  ext i j
  rcases eq_or_ne j 1 with rfl | hj
  · rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [ha i hi, single_apply_of_row_ne hi.symm]
  · simp [mul_single_apply_of_ne _ _ _ _ _ hj, single_apply_of_col_ne _ _ hj.symm]

/-- Over a field, a matrix `y` whose products `y * a` with the elements `a` of `A` are scalar
multiples of `y` vanishes. -/
theorem eq_zero_of_forall_mul_eq_smul (k : Type u) [Field k] (y : Matrix (Fin 3) (Fin 3) k)
    (h : ∀ a ∈ algebra k, ∃ c : k, y * a = c • y) : y = 0 := by
  ext i j
  obtain ⟨l, hl, hjl⟩ : ∃ l : Fin 3, l ≠ 0 ∧ j ≠ l := by
    revert j
    decide
  obtain ⟨c, hc⟩ := h _ (single_mem_algebra (i := j) hl)
  have h₁ := congrFun₂ hc i j
  have h₂ := congrFun₂ hc i l
  rw [mul_single_apply_of_ne _ _ _ _ _ hjl] at h₁
  rw [mul_single_apply_same, mul_one] at h₂
  rcases mul_eq_zero.1 h₁.symm with hc | hy
  · exact h₂.trans (mul_eq_zero_of_left hc _)
  · exact hy

/-- Over a field, `A` is not isomorphic to its opposite algebra: it has a one-dimensional left
ideal and no one-dimensional right ideal. -/
theorem isEmpty_algEquiv (k : Type u) [Field k] : IsEmpty (algebra k ≃ₐ[k] (algebra k)ᵐᵒᵖ) := by
  refine ⟨fun e => ?_⟩
  let x : algebra k := ⟨single 0 1 1, single_mem_algebra (by decide)⟩
  have hx : x ≠ 0 := fun h => one_ne_zero (α := k) (congrFun₂ (congrArg Subtype.val h) 0 1)
  refine hx (e.injective ?_)
  rw [map_zero]
  refine unop_injective (Subtype.ext (eq_zero_of_forall_mul_eq_smul k _ fun b hb => ?_))
  obtain ⟨a, ha⟩ := e.surjective (op ⟨b, hb⟩)
  refine ⟨a.1 0 0, ?_⟩
  have h : a * x = a.1 0 0 • x := Subtype.ext (mul_single_eq_smul a.2)
  have h' := congrArg (fun z => (unop (e z)).1) h
  simp only [map_mul, map_smul, ha] at h'
  exact h'

end BlockTriangular

end Morita
