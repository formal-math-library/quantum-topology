import Canon.Lemmas.PerronFrobenius.LeftMul

/-!
# Unital based rings: transitivity and the canonical regular element

This file imports Mathlib and `Canon.Lemmas.PerronFrobenius.LeftMul` only; every notion is spelled
out.  A ring `A` with a `ℤ`-basis `b` is given together with

* `hb`: the products `b i * b j` have coordinates `≥ 0`;
* `h1 : b i₀ = 1`: the identity is a basis element, so that the coordinate at `i₀` is the
  coefficient of `1`;
* a map `star` of the index set, an involution (`hinv`) whose linear extension
  `b.constr ℤ fun i => b (star i)` reverses products (`hanti`), and such that the coefficient of
  `1` in `b i * b j` is `1` when `i = star j` (`hτ1`) and `0` otherwise (`hτ0`).

These are the data of a unital based ring.  The results are Etingof–Gelaki–Nikshych–Ostrik,
Exercise 3.3.2, Corollary 3.3.10, Proposition 3.3.11 and Proposition 3.3.13 (3):

* `ZPlusRingB.UnitalBased.transitive`: such a ring is transitive (no finiteness is needed);
* `ZPlusRingB.UnitalBased.repr_mul_rotate`: the structure constants satisfy
  `c i j k = c (star i) k j`;
* `ZPlusRingB.UnitalBased.map_star`: the Perron map takes the same value at `b (star i)` and at
  `b i`;
* `ZPlusRingB.UnitalBased.mul_star_eq_one`: if the Perron map takes the value `1` at `b i` then
  `b i * b (star i) = 1 = b (star i) * b i`;
* `ZPlusRingB.UnitalBased.leftMulReal_mulVec_basis_values`,
  `ZPlusRingB.UnitalBased.rightMulReal_mulVec_basis_values`: the vector of the values of the
  Perron map at the basis elements is a regular vector; its coordinate at `i₀` is `1`;
* `ZPlusRingB.UnitalBased.map_basis_values`, `ZPlusRingB.UnitalBased.isIntegral_sum_sq_div_sum_sq`:
  a homomorphism with matrix entries `≥ 0` that reaches every basis element of the target
  carries this vector to the corresponding vector of the target times the quotient of the sums
  of squares, and this quotient is an algebraic integer.
-/

open Module Matrix

namespace ZPlusRingB

variable {ι A : Type*} [Ring A]

/-- In a ring with a basis whose products have coordinates `≥ 0`, the product of two elements
with coordinates `≥ 0` has coordinates `≥ 0`. -/
theorem repr_mul_nonneg (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {x y : A}
    (hx : ∀ i, 0 ≤ b.repr x i) (hy : ∀ i, 0 ≤ b.repr y i) (k : ι) : 0 ≤ b.repr (x * y) k := by
  have hx' := b.linearCombination_repr x
  have hy' := b.linearCombination_repr y
  rw [← hx', ← hy', Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [smul_mul_smul_comm, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (mul_nonneg (hx i) (hy j)) (hb i j k)

/-- A basis element has coordinates `≥ 0`. -/
theorem repr_basis_nonneg (b : Basis ι ℤ A) (i k : ι) : 0 ≤ b.repr (b i) k := by
  classical
  rw [Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> norm_num

namespace UnitalBased

section Unit

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {i₀ : ι} (h1 : b i₀ = 1)

include hb h1

/-- If the coefficient of `1` in the product of two basis elements is `1`, then the product
minus `1` has coordinates `≥ 0`. -/
theorem repr_mul_sub_one_nonneg {i j : ι} (hτ : b.repr (b i * b j) i₀ = 1) (k : ι) :
    0 ≤ b.repr (b i * b j - 1) k := by
  classical
  rw [map_sub, Finsupp.sub_apply, ← h1, Basis.repr_self, Finsupp.single_apply]
  by_cases hk : i₀ = k
  · subst hk
    rw [if_pos rfl, hτ, sub_self]
  · rw [if_neg hk, sub_zero]
    exact hb i j k

/-- **A unital based ring is transitive.**  Let `b` be a basis containing `1 = b i₀` whose
products have coordinates `≥ 0`, and `star` a map of the index set such that the coefficient of
`1` in `b (star j) * b j` and in `b j * b (star j)` is `1` for all `j`.  Then for all basis
elements `X`, `Z` some product `X * Y₁` and some product `Y₂ * X` with basis elements `Y₁`, `Y₂`
have a nonzero coordinate at `Z`. -/
theorem transitive (star : ι → ι) (hτ : ∀ j, b.repr (b (star j) * b j) i₀ = 1)
    (hτ' : ∀ j, b.repr (b j * b (star j)) i₀ = 1) (x z : ι) :
    (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0 := by
  classical
  constructor
  · by_contra hcon
    push Not at hcon
    have hlin : (Finsupp.lapply z : (ι →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (b.repr : A →ₗ[ℤ] ι →₀ ℤ) ∘ₗ
        LinearMap.mulLeft ℤ (b x) = 0 := by
      refine b.ext fun y => ?_
      simpa using hcon y
    have h0 : b.repr (b x * (b (star x) * b z)) z = 0 :=
      congrArg (fun F : A →ₗ[ℤ] ℤ => F (b (star x) * b z)) hlin
    have h2 : b x * (b (star x) * b z) = b z + (b x * b (star x) - 1) * b z := by
      noncomm_ring
    rw [h2, map_add, Finsupp.add_apply, Basis.repr_self, Finsupp.single_eq_same] at h0
    have h3 := repr_mul_nonneg b hb (repr_mul_sub_one_nonneg b hb h1 (hτ' x))
      (repr_basis_nonneg b z) z
    omega
  · by_contra hcon
    push Not at hcon
    have hlin : (Finsupp.lapply z : (ι →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (b.repr : A →ₗ[ℤ] ι →₀ ℤ) ∘ₗ
        LinearMap.mulRight ℤ (b x) = 0 := by
      refine b.ext fun y => ?_
      simpa using hcon y
    have h0 : b.repr ((b z * b (star x)) * b x) z = 0 :=
      congrArg (fun F : A →ₗ[ℤ] ℤ => F (b z * b (star x))) hlin
    have h2 : (b z * b (star x)) * b x = b z + b z * (b (star x) * b x - 1) := by
      noncomm_ring
    rw [h2, map_add, Finsupp.add_apply, Basis.repr_self, Finsupp.single_eq_same] at h0
    have h3 := repr_mul_nonneg b hb (repr_basis_nonneg b z)
      (repr_mul_sub_one_nonneg b hb h1 (hτ x)) z
    omega

end Unit

section Star

variable (b : Basis ι ℤ A) {i₀ : ι} (h1 : b i₀ = 1) (star : ι → ι)
  (hinv : Function.Involutive star)
  (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
    b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
  (hτ1 : ∀ j, b.repr (b (star j) * b j) i₀ = 1)
  (hτ0 : ∀ i j, i ≠ star j → b.repr (b i * b j) i₀ = 0)

include hinv

/-- The linear extension of `star` is an involution. -/
theorem constr_star_constr_star (x : A) :
    b.constr ℤ (fun i => b (star i)) (b.constr ℤ (fun i => b (star i)) x) = x := by
  have h : (b.constr ℤ fun i => b (star i)) ∘ₗ (b.constr ℤ fun i => b (star i))
      = LinearMap.id := by
    refine b.ext fun i => ?_
    simp [Basis.constr_basis, hinv i]
  exact congrArg (fun F : A →ₗ[ℤ] A => F x) h

/-- The linear extension of `star` permutes the coordinates: the coordinate at `star k` of the
image of `x` is the coordinate at `k` of `x`. -/
theorem repr_constr_star (x : A) (k : ι) :
    b.repr (b.constr ℤ (fun i => b (star i)) x) (star k) = b.repr x k := by
  classical
  have h : (Finsupp.lapply (star k) : (ι →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (b.repr : A →ₗ[ℤ] ι →₀ ℤ) ∘ₗ
      (b.constr ℤ fun i => b (star i))
      = (Finsupp.lapply k : (ι →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (b.repr : A →ₗ[ℤ] ι →₀ ℤ) := by
    refine b.ext fun i => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Basis.constr_basis, Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hik : i = k
    · subst hik
      simp
    · rw [if_neg hik, if_neg fun h => hik (hinv.injective h)]
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F x) h

include hanti

/-- The linear extension of `star` fixes `1`. -/
theorem constr_star_one : b.constr ℤ (fun i => b (star i)) 1 = 1 := by
  have h := hanti (b.constr ℤ (fun i => b (star i)) 1) 1
  rw [constr_star_constr_star b star hinv, mul_one, constr_star_constr_star b star hinv] at h
  exact h.symm

include h1

/-- The involution fixes the index of the identity. -/
theorem star_unit : star i₀ = i₀ := by
  have h := constr_star_one b star hinv hanti
  rw [← h1, Basis.constr_basis] at h
  exact b.injective h

/-- The linear extension of `star` preserves the coefficient of `1`. -/
theorem repr_unit_constr_star (x : A) :
    b.repr (b.constr ℤ (fun i => b (star i)) x) i₀ = b.repr x i₀ := by
  have h := repr_constr_star b star hinv x i₀
  rwa [star_unit b h1 star hinv hanti] at h

include hτ1 hτ0

omit h1 hanti in
/-- The coefficient of `1` in `b (star k) * w` is the coordinate at `k` of `w`. -/
theorem repr_unit_star_mul (k : ι) (w : A) : b.repr (b (star k) * w) i₀ = b.repr w k := by
  classical
  have h : (Finsupp.lapply i₀ : (ι →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (b.repr : A →ₗ[ℤ] ι →₀ ℤ) ∘ₗ
      LinearMap.mulLeft ℤ (b (star k))
      = (Finsupp.lapply k : (ι →₀ ℤ) →ₗ[ℤ] ℤ) ∘ₗ (b.repr : A →ₗ[ℤ] ι →₀ ℤ) := by
    refine b.ext fun j => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulLeft_apply, Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      exact hτ1 j
    · rw [if_neg hjk]
      exact hτ0 (star k) j fun h => hjk (hinv.injective h).symm
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F w) h

/-- **Rotation of the structure constants** of a unital based ring: the coordinate at `k` of
`b i * b j` is the coordinate at `j` of `b (star i) * b k`. -/
theorem repr_mul_rotate (i j k : ι) :
    b.repr (b i * b j) k = b.repr (b (star i) * b k) j := by
  rw [← repr_unit_star_mul b star hinv hτ1 hτ0 k (b i * b j),
    ← repr_unit_constr_star b h1 star hinv hanti, hanti, hanti, Basis.constr_basis,
    Basis.constr_basis, Basis.constr_basis, hinv k, mul_assoc,
    repr_unit_star_mul b star hinv hτ1 hτ0 j]

end Star

section Dimension

variable (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {i₀ : ι} (h1 : b i₀ = 1)
  (star : ι → ι) (hinv : Function.Involutive star)
  (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
    b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
  (hτ1 : ∀ j, b.repr (b (star j) * b j) i₀ = 1)
  (hτ0 : ∀ i j, i ≠ star j → b.repr (b i * b j) i₀ = 0)
  (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})

include hb h1 hinv hτ1

/-- A unital based ring is transitive: the form of `transitive` for an involution. -/
theorem transitive_of_involutive (x z : ι) :
    (∃ y, b.repr (b x * b y) z ≠ 0) ∧ ∃ y, b.repr (b y * b x) z ≠ 0 :=
  transitive b hb h1 star hτ1 (fun j => by have h := hτ1 (star j); rwa [hinv j] at h) x z

include hD

/-- The Perron map of a unital based ring of finite rank takes the value `1` at the identity. -/
theorem basis_values_unit [Finite ι] : D (b i₀) = 1 := by
  have ht := transitive_of_involutive b hb h1 star hinv hτ1
  have : Nonempty ι := ⟨i₀⟩
  rw [h1]
  exact PerronMap.map_one b hb ht D hD

include hanti

/-- **The Perron map of a unital based ring of finite rank is invariant under the involution.** -/
theorem map_star [Finite ι] (i : ι) : D (b (star i)) = D (b i) := by
  have h := PerronMap.antiHom b hb (transitive_of_involutive b hb h1 star hinv hτ1) D hD
    (b.constr ℤ fun i => b (star i)).toAddMonoidHom (constr_star_one b star hinv hanti) hanti
    (fun j => ⟨star j, b.constr_basis ℤ (fun i => b (star i)) j⟩) (b i)
  rw [← h]
  exact congrArg D (b.constr_basis ℤ (fun i => b (star i)) i).symm

/-- **Basis elements of dimension `1` are invertible.**  In a unital based ring of finite rank,
if the Perron map takes the value `1` at `b i` then `b i * b (star i) = 1` and
`b (star i) * b i = 1`. -/
theorem mul_star_eq_one [Finite ι] (i : ι) (hi : D (b i) = 1) :
    b i * b (star i) = 1 ∧ b (star i) * b i = 1 := by
  classical
  cases nonempty_fintype ι
  have ht := transitive_of_involutive b hb h1 star hinv hτ1
  have hstar : D (b (star i)) = 1 := by
    rw [map_star b hb h1 star hinv hanti hτ1 D hD i, hi]
  have h1D : D 1 = 1 := by
    have : Nonempty ι := ⟨i⟩
    exact PerronMap.map_one b hb ht D hD
  have key : ∀ u : A, (∀ k, 0 ≤ b.repr u k) → D u = 0 → u = 0 := by
    intro u hu hDu
    have hsum : ∑ k, (b.repr u k : ℝ) * D (b k) = 0 := by
      rw [← hDu]
      conv_rhs => rw [← b.sum_repr u]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, zsmul_eq_mul]
    have hzero : ∀ k, (b.repr u k : ℝ) * D (b k) = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast hu j) (PerronMap.basis_pos b hb ht D hD j).le).1 hsum k
        (Finset.mem_univ k)
    apply b.repr.injective
    ext k
    have hk := hzero k
    rcases mul_eq_zero.1 hk with h | h
    · simpa using h
    · exact absurd h (PerronMap.basis_pos b hb ht D hD k).ne'
  have hτ1' : b.repr (b i * b (star i)) i₀ = 1 := by
    have h := hτ1 (star i)
    rwa [hinv i] at h
  constructor
  · have h := key (b i * b (star i) - 1) (repr_mul_sub_one_nonneg b hb h1 hτ1')
      (by rw [map_sub, PerronMap.map_mul b hb ht D hD, hi, hstar, h1D]; norm_num)
    exact sub_eq_zero.1 h
  · have h := key (b (star i) * b i - 1) (repr_mul_sub_one_nonneg b hb h1 (hτ1 i))
      (by rw [map_sub, PerronMap.map_mul b hb ht D hD, hi, hstar, h1D]; norm_num)
    exact sub_eq_zero.1 h

include hτ0

/-- **The canonical regular vector, left multiplication.**  In a unital based ring of finite
rank, left multiplication by `x` multiplies the vector of the values of the Perron map at the
basis elements by `D x`. -/
theorem leftMulReal_mulVec_basis_values [Fintype ι] [DecidableEq ι] (x : A) :
    leftMulReal b x *ᵥ (fun i => D (b i)) = D x • fun i => D (b i) := by
  have ht := transitive_of_involutive b hb h1 star hinv hτ1
  have hbasis : ∀ i, leftMulReal b (b i) *ᵥ (fun i => D (b i)) = D (b i) • fun i => D (b i) := by
    intro i
    funext k
    simp only [Matrix.mulVec, dotProduct, leftMulReal_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : ∑ j, (b.repr (b i * b j) k : ℝ) * D (b j)
        = ∑ j, (b.repr (b (star i) * b k) j : ℝ) * D (b j) :=
      Finset.sum_congr rfl fun j _ => by
        rw [repr_mul_rotate b h1 star hinv hanti hτ1 hτ0 i j k]
    have h3 : ∑ j, (b.repr (b (star i) * b k) j : ℝ) * D (b j) = D (b (star i) * b k) := by
      conv_rhs => rw [← b.sum_repr (b (star i) * b k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, zsmul_eq_mul]
    rw [h2, h3, PerronMap.map_mul b hb ht D hD, map_star b hb h1 star hinv hanti hτ1 D hD i]
  have hlin : ∀ y : A, leftMulReal b y *ᵥ (fun i => D (b i)) = D y • fun i => D (b i) := by
    intro y
    rw [← b.sum_repr y, map_sum, map_sum, Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, Matrix.smul_mulVec, hbasis i, smul_assoc]
  exact hlin x

/-- **The canonical regular vector, right multiplication.**  In a unital based ring of finite
rank, right multiplication by `y` multiplies the vector of the values of the Perron map at the
basis elements by `D y`. -/
theorem rightMulReal_mulVec_basis_values [Fintype ι] [DecidableEq ι] (y : A) :
    rightMulReal b y *ᵥ (fun i => D (b i)) = D y • fun i => D (b i) := by
  have ht := transitive_of_involutive b hb h1 star hinv hτ1
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨r, hr, -, hl, hright⟩ := PerronMap.exists_regular_vector b hb ht D hD
  obtain ⟨c, hc⟩ := PerronMap.regular_vector_unique b hb ht hr (hl _)
    (leftMulReal_mulVec_basis_values b hb h1 star hinv hanti hτ1 hτ0 D hD (∑ i, b i))
  rw [hc, Matrix.mulVec_smul, hright, smul_comm]

end Dimension

section Hom

variable {ι' A' : Type*} [Ring A'] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (b : Basis ι ℤ A) (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {i₀ : ι} (h1 : b i₀ = 1)
  (star : ι → ι) (hinv : Function.Involutive star)
  (hanti : ∀ x y : A, b.constr ℤ (fun i => b (star i)) (x * y) =
    b.constr ℤ (fun i => b (star i)) y * b.constr ℤ (fun i => b (star i)) x)
  (hτ1 : ∀ j, b.repr (b (star j) * b j) i₀ = 1)
  (hτ0 : ∀ i j, i ≠ star j → b.repr (b i * b j) i₀ = 0)
  (D : A →+ ℝ)
  (hD : ∀ i, D (b i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A (b i)).baseChange ℝ) r})
  (b' : Basis ι' ℤ A') (hb' : ∀ i j k, 0 ≤ b'.repr (b' i * b' j) k) {j₀ : ι'} (h1' : b' j₀ = 1)
  (star' : ι' → ι') (hinv' : Function.Involutive star')
  (hanti' : ∀ x y : A', b'.constr ℤ (fun i => b' (star' i)) (x * y) =
    b'.constr ℤ (fun i => b' (star' i)) y * b'.constr ℤ (fun i => b' (star' i)) x)
  (hτ1' : ∀ j, b'.repr (b' (star' j) * b' j) j₀ = 1)
  (hτ0' : ∀ i j, i ≠ star' j → b'.repr (b' i * b' j) j₀ = 0)
  (D' : A' →+ ℝ)
  (hD' : ∀ i, D' (b' i) = sSup {r : ℝ | 0 ≤ r ∧
    Module.End.HasEigenvalue ((LinearMap.mul ℤ A' (b' i)).baseChange ℝ) r})
  (f : A →+* A') (hf : ∀ i j, 0 ≤ b'.repr (f (b i)) j)
  (hsurj : ∀ j, ∃ i, b'.repr (f (b i)) j ≠ 0)

include hb h1 hinv hanti hτ1 hτ0 hD hb' h1' hinv' hanti' hτ1' hτ0' hD' hf hsurj

/-- **Images of canonical regular vectors** (Proposition 3.3.13 (3)).  Let `f` be a ring
homomorphism between unital based rings of finite rank whose matrix has entries `≥ 0` and such
that every basis element of the target occurs in the image of a basis element of the source.
Then `f` carries the vector of the values of the Perron map `D` at the basis elements of the
source to the vector of the values of `D'` at the basis elements of the target, multiplied by
the quotient of the sums of the squares of these values. -/
theorem map_basis_values (j : ι') :
    ∑ i, (b'.repr (f (b i)) j : ℝ) * D (b i)
      = (∑ i, D (b i) ^ 2) / (∑ j, D' (b' j) ^ 2) * D' (b' j) := by
  have ht := transitive_of_involutive b hb h1 star hinv hτ1
  have ht' := transitive_of_involutive b' hb' h1' star' hinv' hτ1'
  have : Nonempty ι' := ⟨j₀⟩
  have hpos' : ∀ j, 0 < D' (b' j) := PerronMap.basis_pos b' hb' ht' D' hD'
  have hreg := PerronMap.map_regular_vector b hb ht D hD b' hb' ht' D' hD' f hf hsurj
    (leftMulReal_mulVec_basis_values b hb h1 star hinv hanti hτ1 hτ0 D hD)
  obtain ⟨c, hc⟩ := PerronMap.regular_vector_unique b' hb' ht' hpos'
    (leftMulReal_mulVec_basis_values b' hb' h1' star' hinv' hanti' hτ1' hτ0' D' hD' (∑ i, b' i))
    (hreg (∑ i, b' i))
  have hcj : ∀ j, ∑ i, (b'.repr (f (b i)) j : ℝ) * D (b i) = c * D' (b' j) := by
    intro j
    have h := congrFun hc j
    rwa [homMatrixReal_mulVec] at h
  have hsum : ∑ i, D (b i) ^ 2 = c * ∑ j, D' (b' j) ^ 2 := by
    calc ∑ i, D (b i) ^ 2 = ∑ i, D (b i) * D' (f (b i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [PerronMap.comp_ringHom b hb ht D hD b' hb' ht' D' hD' f hf (b i), pow_two]
      _ = ∑ i, D (b i) * ∑ j, (b'.repr (f (b i)) j : ℝ) * D' (b' j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          conv_lhs => rw [← b'.sum_repr (f (b i))]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_zsmul, zsmul_eq_mul]
      _ = ∑ j, (∑ i, (b'.repr (f (b i)) j : ℝ) * D (b i)) * D' (b' j) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          ring
      _ = c * ∑ j, D' (b' j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcj j]
          ring
  have hden : 0 < ∑ j, D' (b' j) ^ 2 :=
    Finset.sum_pos (fun j _ => pow_pos (hpos' j) 2) Finset.univ_nonempty
  rw [hcj j, hsum, mul_div_assoc, div_self hden.ne', mul_one]

/-- In the situation of `map_basis_values` the quotient of the sums of the squares of the values
of the Perron maps at the basis elements is an algebraic integer: it is the coefficient of `1`
in the image of the canonical regular element. -/
theorem isIntegral_sum_sq_div_sum_sq :
    IsIntegral ℤ ((∑ i, D (b i) ^ 2) / (∑ j, D' (b' j) ^ 2)) := by
  have ht := transitive_of_involutive b hb h1 star hinv hτ1
  have h := map_basis_values b hb h1 star hinv hanti hτ1 hτ0 D hD b' hb' h1' star' hinv' hanti'
    hτ1' hτ0' D' hD' f hf hsurj j₀
  rw [basis_values_unit b' hb' h1' star' hinv' hτ1' D' hD', mul_one] at h
  rw [← h]
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (PerronMap.isIntegral_basis b hb D hD i)
  exact isIntegral_algebraMap (x := b'.repr (f (b i)) j₀)

end Hom

end UnitalBased

end ZPlusRingB
