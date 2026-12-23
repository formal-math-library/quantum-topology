/-
The commutators of the first Macdonald difference operators twisted by powers of the variables.
-/
import Canon.Lemmas.SkeinStructure.Deformation.PoleExpansion
import Mathlib.Tactic.LinearCombination

/-!
# Commutators of twisted Macdonald operators

Let `σ i` be commuting automorphisms of a field `F` over `K` which multiply `x i` by `q` and fix
the other variables, and put `D_k = ∑ A_i(t) x_i^k σ_i` and `D'_k = ∑ A_i(t⁻¹) x_i^k σ_i⁻¹`.
The commutator of `D'_k` with `D_0` is the multiplication by a symmetric function given by a
product of linear factors, a normal form of the relations of the empty triangles of the elliptic
Hall algebra.

## Main results

* `SkeinStructure.Deformation.differenceOp_commutator`: the normal form.
* `SkeinStructure.Deformation.smul_thetaValue`: the symmetric function as a product.
-/

noncomputable section

namespace SkeinStructure.Deformation

open Finset

variable {K F : Type*} [Field K] [Field F] [_root_.Algebra K F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient `∏_(j ≠ i) (t x_i - x_j) / (x_i - x_j)` of Macdonald's operator. -/
def macdonaldWeight (t : F) (x : ι → F) (i : ι) : F :=
  ∏ j ∈ univ.erase i, (t * x i - x j) / (x i - x j)

/-- The operator `D_k = ∑ A_i x_i^k σ_i`. -/
def differenceOp (t : K) (x : ι → F) (σ : ι → F ≃ₐ[K] F) (k : ℤ) : Module.End K F :=
  ∑ i, LinearMap.mulLeft K (macdonaldWeight (algebraMap K F t) x i * x i ^ k) ∘ₗ
    (σ i).toLinearMap

/-- The product of the coefficient of `D` at `i` and the shifted coefficient of `D'` at `i`. -/
def crossWeight (q t : F) (x : ι → F) (i : ι) : F :=
  ∏ j ∈ univ.erase i,
    ((t * x i - x j) * (q / t * x i - x j)) / ((x i - x j) * (q * x i - x j))

/-- The symmetric function which is the commutator of `D'_k` and `D_0`. -/
def thetaValue (q t : F) (x : ι → F) (k : ℤ) : F :=
  ∑ i, (crossWeight q⁻¹ t⁻¹ x i - q ^ k * crossWeight q t x i) * x i ^ k

variable {q t : K} {x : ι → F} {σ : ι → F ≃ₐ[K] F}

/-- The value of a twisted operator. -/
theorem differenceOp_apply (k : ℤ) (f : F) :
    differenceOp t x σ k f =
      ∑ i, macdonaldWeight (algebraMap K F t) x i * x i ^ k * σ i f := by
  simp [differenceOp, mul_assoc]

variable (hσ : ∀ i j, σ i (x j) = algebraMap K F (if i = j then q else 1) * x j)

include hσ

omit [Fintype ι] in
/-- The inverse automorphisms divide by `q`. -/
theorem symm_apply_var (hq : q ≠ 0) (i j : ι) :
    (σ i).symm (x j) = algebraMap K F (if i = j then q⁻¹ else 1) * x j := by
  apply (σ i).injective
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.commutes, hσ, ← mul_assoc, ← map_mul]
  split_ifs <;> simp [hq]

variable (hcomm : ∀ i j f, σ i (σ j f) = σ j (σ i f))
  (hx : Function.Injective x) (hqx : ∀ i j, algebraMap K F q * x i ≠ x j)

omit hσ in
/-- An automorphism which moves the single variable `x i` changes one factor of another weight. -/
theorem map_macdonaldWeight (φ : F ≃ₐ[K] F) (c : K) {i j : ι} (hij : i ≠ j)
    (hφ : ∀ l, φ (x l) = algebraMap K F (if i = l then c else 1) * x l) :
    φ (macdonaldWeight (algebraMap K F t) x j) =
      (algebraMap K F t * x j - algebraMap K F c * x i) / (x j - algebraMap K F c * x i) *
        ∏ l ∈ (univ.erase j).erase i, (algebraMap K F t * x j - x l) / (x j - x l) := by
  rw [macdonaldWeight, ← mul_prod_erase _ _ (mem_erase.2 ⟨hij, mem_univ i⟩)]
  simp only [map_mul, map_div₀, map_sub, map_prod, AlgEquiv.commutes, hφ, if_pos, if_neg hij,
    map_one, one_mul]
  refine congrArg _ (prod_congr rfl fun l hl => ?_)
  rw [if_neg (ne_of_mem_erase hl).symm, map_one, one_mul]

/-- Distinct places give no cross term. -/
theorem weight_cross (hq : q ≠ 0) (ht : t ≠ 0) (hx : Function.Injective x)
    (hqx : ∀ i j, algebraMap K F q * x i ≠ x j) {i j : ι} (hij : i ≠ j) :
    macdonaldWeight (algebraMap K F t⁻¹) x i *
        (σ i).symm (macdonaldWeight (algebraMap K F t) x j) =
      macdonaldWeight (algebraMap K F t) x j *
        σ j (macdonaldWeight (algebraMap K F t⁻¹) x i) := by
  rw [map_macdonaldWeight _ q⁻¹ hij (symm_apply_var hσ hq i),
    map_macdonaldWeight _ q hij.symm (hσ j), macdonaldWeight, macdonaldWeight,
    ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    ← mul_prod_erase _ _ (mem_erase.2 ⟨hij, mem_univ i⟩)]
  generalize ∏ l ∈ (univ.erase i).erase j,
    (algebraMap K F t⁻¹ * x i - x l) / (x i - x l) = A
  generalize ∏ l ∈ (univ.erase j).erase i, (algebraMap K F t * x j - x l) / (x j - x l) = B
  simp only [map_inv₀]
  set Q := algebraMap K F q with hQdef
  set T := algebraMap K F t with hTdef
  have hQ : Q ≠ 0 := (map_ne_zero _).2 hq
  have hT : T ≠ 0 := (map_ne_zero _).2 ht
  have h₁ : x i - x j ≠ 0 := sub_ne_zero.2 fun h => hij (hx h)
  have h₂ : x j - x i ≠ 0 := sub_ne_zero.2 fun h => hij (hx h).symm
  have h₃ : x i - x j * Q ≠ 0 := sub_ne_zero.2 (by rw [mul_comm]; exact (hqx j i).symm)
  have h₄ : x j * Q - x i ≠ 0 := sub_ne_zero.2 (by rw [mul_comm]; exact hqx j i)
  field_simp
  ring

include hcomm hx hqx

/-- **The second normal form**: `[D'_k, D_0]` is the multiplication by a symmetric function. -/
theorem differenceOp_commutator (hq : q ≠ 0) (ht : t ≠ 0) (k : ℤ) (f : F) :
    differenceOp t⁻¹ x (fun i => (σ i).symm) k (differenceOp t x σ 0 f) -
        differenceOp t x σ 0 (differenceOp t⁻¹ x (fun i => (σ i).symm) k f) =
      thetaValue (algebraMap K F q) (algebraMap K F t) x k * f := by
  have hswap : ∀ i j g, (σ i).symm (σ j g) = σ j ((σ i).symm g) := fun i j g =>
    (σ i).injective (by rw [AlgEquiv.apply_symm_apply, hcomm, AlgEquiv.apply_symm_apply])
  simp only [differenceOp_apply, zpow_zero, mul_one, map_sum, map_mul, map_zpow₀,
    thetaValue, sum_mul]
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (mem_univ i) h)]
  · have hsq : ∀ g, σ i ((σ i).symm g) = g := (σ i).apply_symm_apply
    have hqs : ∀ g, (σ i).symm (σ i g) = g := (σ i).symm_apply_apply
    have e₁ : macdonaldWeight (algebraMap K F t⁻¹) x i *
        (σ i).symm (macdonaldWeight (algebraMap K F t) x i) =
          crossWeight (algebraMap K F q)⁻¹ (algebraMap K F t)⁻¹ x i := by
      simp only [macdonaldWeight, crossWeight, map_prod, map_div₀, map_sub, map_mul,
        AlgEquiv.commutes, symm_apply_var hσ hq, if_pos, ← prod_mul_distrib, map_inv₀]
      refine prod_congr rfl fun j hj => ?_
      rw [if_neg (ne_of_mem_erase hj).symm, map_one, one_mul, div_mul_div_comm, div_inv_eq_mul]
      ring
    have e₂ : macdonaldWeight (algebraMap K F t) x i *
        σ i (macdonaldWeight (algebraMap K F t⁻¹) x i) =
          crossWeight (algebraMap K F q) (algebraMap K F t) x i := by
      simp only [macdonaldWeight, crossWeight, map_prod, map_div₀, map_sub, map_mul,
        AlgEquiv.commutes, hσ, if_pos, ← prod_mul_distrib, map_inv₀]
      refine prod_congr rfl fun j hj => ?_
      rw [if_neg (ne_of_mem_erase hj).symm, map_one, one_mul, div_mul_div_comm, div_eq_mul_inv
        (algebraMap K F q)]
      ring
    rw [hqs, hsq, hσ, if_pos rfl, mul_zpow, sub_mul, sub_mul, ← e₁, ← e₂]
    ring
  · rw [hswap, hσ, if_neg hj, map_one, one_mul]
    linear_combination (x i ^ k * σ j ((σ i).symm f)) *
      weight_cross hσ hq ht hx hqx (Ne.symm hj)

omit hσ hcomm hx hqx

/-- **The symmetric function as a product**: up to the factor `(t - 1) (q - t) / (t (q - 1))`,
`thetaValue` is minus a coefficient of `∏ (1 - t x z) (1 - q/t x z) / ((1 - q x z) (1 - x z))`. -/
theorem smul_thetaValue (q t : F) (hq : q ≠ 0) (ht : t ≠ 0) (hx0 : ∀ i, x i ≠ 0)
    (hx : Function.Injective x) (hqx : ∀ i j, q * x i ≠ x j) {k : ℕ} (hk : k ≠ 0) :
    (t - 1) * (q - t) / (t * (q - 1)) * thetaValue q t x k =
      -PowerSeries.coeff k (poleSeries (Sum.elim (fun i => q * x i) x)
        (Sum.elim (fun i => t * x i) fun i => q / t * x i)) := by
  set y : ι ⊕ ι → F := Sum.elim (fun i => q * x i) x with hy
  set c : ι ⊕ ι → F := Sum.elim (fun i => t * x i) fun i => q / t * x i with hc
  have hy0 : ∀ i, y i ≠ 0 := by rintro (i | i) <;> simp [hy, hq, hx0]
  have hinj : Function.Injective y := by
    rintro (i | i) (j | j) h <;> simp only [hy, Sum.elim_inl, Sum.elim_inr] at h
    · rw [hx (mul_left_cancel₀ hq h)]
    · exact absurd h (hqx i j)
    · exact absurd h.symm (hqx j i)
    · rw [hx h]
  have hne : ∀ i, ∀ j ∈ univ.erase i, x i - x j ≠ 0 ∧ x i - q * x j ≠ 0 ∧ q * x i - x j ≠ 0 :=
    fun i j hj => ⟨sub_ne_zero.2 fun h => ne_of_mem_erase hj (hx h).symm,
      sub_ne_zero.2 (hqx j i).symm, sub_ne_zero.2 (hqx i j)⟩
  have herase₁ : ∀ i : ι, (univ : Finset (ι ⊕ ι)).erase (Sum.inl i) =
      (univ.erase i).disjSum univ := fun i => by ext (j | j) <;> simp
  have herase₂ : ∀ i : ι, (univ : Finset (ι ⊕ ι)).erase (Sum.inr i) =
      univ.disjSum (univ.erase i) := fun i => by ext (j | j) <;> simp
  have hR₁ : ∀ i, poleResidue y c (Sum.inl i) =
      (t - 1) * (q - t) / (t * (q - 1)) * crossWeight q t x i := fun i => by
    have hi := hx0 i
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 fun h => hqx i i (by rw [h, one_mul])
    rw [poleResidue, herase₁, prod_disjSum, Fintype.prod_sum_type]
    simp only [hy, hc, Sum.elim_inl, Sum.elim_inr]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => 1 - x j / (q * x i)) (mem_univ i), crossWeight,
      mul_mul_mul_comm, ← prod_mul_distrib, mul_left_comm _ (1 - x i / (q * x i)),
      ← prod_mul_distrib, mul_div_mul_comm, ← prod_div_distrib]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => ?_)
    · field_simp
    · obtain ⟨h₁, h₂, h₃⟩ := hne i j hj
      field_simp
  have hR₂ : ∀ i, poleResidue y c (Sum.inr i) =
      -((t - 1) * (q - t) / (t * (q - 1))) * crossWeight q⁻¹ t⁻¹ x i := fun i => by
    have hi := hx0 i
    have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 fun h => hqx i i (by rw [h, one_mul])
    have hq1' : 1 - q ≠ 0 := sub_ne_zero.2 fun h => hqx i i (by rw [← h, one_mul])
    rw [poleResidue, herase₂, prod_disjSum, Fintype.prod_sum_type]
    simp only [hy, hc, Sum.elim_inl, Sum.elim_inr]
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => 1 - q * x j / x i) (mem_univ i), crossWeight,
      mul_mul_mul_comm, ← prod_mul_distrib, mul_assoc (1 - q * x i / x i),
      ← prod_mul_distrib, mul_div_mul_comm, ← prod_div_distrib]
    refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun j hj => ?_)
    · field_simp
      ring
    · obtain ⟨h₁, h₂, h₃⟩ := hne i j hj
      have h₄ : x i * q⁻¹ - x j ≠ 0 := by
        rw [show x i * q⁻¹ - x j = (x i - q * x j) / q by field_simp]
        exact div_ne_zero h₂ hq
      field_simp
  rw [coeff_poleSeries _ hy0 hinj hk, Fintype.sum_sum_type, thetaValue, mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [hR₁, hR₂, zpow_natCast, zpow_natCast]
  simp only [hy, Sum.elim_inl, Sum.elim_inr, mul_pow]
  ring

end SkeinStructure.Deformation
