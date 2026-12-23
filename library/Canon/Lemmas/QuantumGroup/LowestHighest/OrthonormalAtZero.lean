/-
Lattices spanned by families that are orthonormal at zero.
-/
import Canon.Lemmas.Crystal.Global.NormOne
import Canon.Lemmas.Crystal.Global.OrthogonalFamily
import Canon.Lemmas.Crystal.Loop.SelfDual
import Canon.Lemmas.Crystal.Loop.Uniqueness
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Families that are orthonormal at `q = 0`

A family `G` in a vector space over `ℚ(q)` is orthonormal at `q = 0` for a bilinear form when the
values of the form on its members are regular at `q = 0` and form the identity matrix there.  The
vectors of its span over the ring `A₀` of the functions regular at `0` are then the combinations `x`
with `(x, x)` regular at `0`.  Tensor products of such families are orthonormal at `0`.

## Main definitions and results

* `Crystal.IsOrthonormalAtZero`: such families.
* `Crystal.IsOrthonormalAtZero.mem_span`: the criterion for the span over `A₀`.
* `Crystal.IsOrthonormalAtZero.tmul`: tensor products.
* `Crystal.IsOrthonormalAtZero.linearIndependent`: such families are linearly independent.
-/

open scoped TensorProduct Pointwise

namespace Crystal

open QuantumGroup (laurentSubalgebra)

/-- A Laurent polynomial over the integers that is regular at `q = 0` is a polynomial. -/
theorem mem_adjoin_X_of_mem_regularAtZero {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ)
    (h0 : a ∈ regularAtZero) : a ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)} := by
  obtain ⟨N, hN⟩ := QuantumGroup.exists_pow_mul_mem_adjoin_X ha
  induction N with
  | zero => rwa [pow_zero, one_mul] at hN
  | succ N ih =>
    refine ih ?_
    obtain ⟨z, c, hc, he⟩ := QuantumGroup.exists_eq_intCast_add_X_mul hN
    have h1 := congrArg evalZero he
    rw [QuantumGroup.evalZero_intCast_add_X_mul z hc, pow_succ', mul_assoc,
      evalZero_X_mul (mul_mem (pow_mem X_mem_regularAtZero N) h0)] at h1
    have hz : z = 0 := by exact_mod_cast h1.symm
    rw [hz, Int.cast_zero, zero_add, pow_succ', mul_assoc] at he
    rwa [mul_left_cancel₀ RatFunc.X_ne_zero he]

variable {V W : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [AddCommGroup W]
  [Module (RatFunc ℚ) W]

/-- A family is orthonormal at `q = 0` for a bilinear form when the values of the form on its
members are regular at `q = 0`, with value `1` there on the diagonal and `0` off it. -/
structure IsOrthonormalAtZero (B : LinearMap.BilinForm (RatFunc ℚ) V) {J : Type*} (G : J → V) :
    Prop where
  /-- The values are regular at `0`. -/
  regular : ∀ j k, B (G j) (G k) ∈ regularAtZero
  /-- The diagonal values are `1` at `0`. -/
  diag : ∀ j, evalZero (B (G j) (G j)) = 1
  /-- The other values are `0` at `0`. -/
  offDiag : ∀ j k, j ≠ k → evalZero (B (G j) (G k)) = 0

namespace IsOrthonormalAtZero

variable {B : LinearMap.BilinForm (RatFunc ℚ) V} {J : Type*} {G : J → V}

/-- Such a family is linearly independent. -/
theorem linearIndependent (h : IsOrthonormalAtZero B G) : LinearIndependent (RatFunc ℚ) G :=
  linearIndependent_of_evalZero_bilin B G h.regular h.offDiag h.diag

/-- The values of the form at `0`. -/
theorem evalZero_eq_ite [DecidableEq J] (h : IsOrthonormalAtZero B G) (j k : J) :
    evalZero (B (G j) (G k)) = if j = k then 1 else 0 := by
  split_ifs with hjk
  exacts [hjk ▸ h.diag j, h.offDiag j k hjk]

/-- The form is anisotropic on the span of such a family. -/
theorem eq_zero_of_form_sum_self (h : IsOrthonormalAtZero B G) (s : Finset J) (a : J → RatFunc ℚ)
    (h0 : B (∑ j ∈ s, a j • G j) (∑ j ∈ s, a j • G j) = 0) : ∀ j ∈ s, a j = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨k, hk, j, hj, hjne⟩ := exists_X_zpow_mul_mem_regularAtZero s a hne
  have h1 := (evalZero_bilin_sum_smul_self B G h.regular h.evalZero_eq_ite s
    (fun j => RatFunc.X ^ k * a j) hk).2
  have h2 : ∑ j ∈ s, (RatFunc.X ^ k * a j) • G j =
      (RatFunc.X : RatFunc ℚ) ^ k • ∑ j ∈ s, a j • G j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
  rw [h2, map_smul, map_smul, LinearMap.smul_apply, h0, smul_zero, smul_zero, evalZero_zero] at h1
  exact hjne (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1.symm j hj))

/-- A vector congruent modulo `q` to a member of such a family has square length `1` at `0`. -/
theorem form_self_of_sub_mem (h : IsOrthonormalAtZero B G) {x : V} {j : J}
    (hx : x - G j ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (Set.range G)) :
    B x x ∈ regularAtZero ∧ evalZero (B x x) = 1 := by
  classical
  rw [mem_X_smul_iff] at hx
  obtain ⟨d, hd⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  let c : J → RatFunc ℚ := fun k => (if k = j then 1 else 0) + RatFunc.X * (d k : RatFunc ℚ)
  have h1 : ∀ k, (if k = j then (1 : RatFunc ℚ) else 0) ∈ regularAtZero := fun k => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h2 : x = ∑ k ∈ insert j d.support, c k • G k := by
    have h3 : ∑ k ∈ insert j d.support, (d k : RatFunc ℚ) • G k =
        (RatFunc.X : RatFunc ℚ)⁻¹ • (x - G j) := by
      rw [← hd, Finsupp.sum]
      refine (Finset.sum_subset (Finset.subset_insert _ _) fun k _ hk => ?_).symm
      rw [Finsupp.notMem_support_iff.1 hk, ZeroMemClass.coe_zero, zero_smul]
    simp only [c, add_smul, mul_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_insert_self, if_true, ← Finset.smul_sum]
    rw [h3, smul_inv_smul₀ RatFunc.X_ne_zero, add_sub_cancel]
  have h4 : ∀ k, evalZero (c k) ^ 2 = if k = j then 1 else 0 := fun k => by
    rw [evalZero_add (h1 k) (mul_mem X_mem_regularAtZero (d k).2), evalZero_X_mul (d k).2, add_zero]
    split_ifs
    · rw [evalZero_one, one_pow]
    · rw [evalZero_zero, zero_pow two_ne_zero]
  have h5 := evalZero_bilin_sum_smul_self B G h.regular h.evalZero_eq_ite (insert j d.support) c
    fun k _ => add_mem (h1 k) (mul_mem X_mem_regularAtZero (d k).2)
  rw [← h2, Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_ite_eq',
    if_pos (Finset.mem_insert_self _ _)] at h5
  exact h5

/-- A vector of the `A₀`-span whose square length vanishes at `0` is divisible by `q` there. -/
theorem mem_X_smul_span (h : IsOrthonormalAtZero B G) {x : V}
    (hx : x ∈ Submodule.span regularAtZero (Set.range G)) (h0 : evalZero (B x x) = 0) :
    x ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (Set.range G) := by
  classical
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  have e : (c.sum fun j a => a • G j) = ∑ j ∈ c.support, ((c j : RatFunc ℚ)) • G j := rfl
  have h1 := (evalZero_bilin_sum_smul_self B G h.regular h.evalZero_eq_ite c.support
    (fun j => (c j : RatFunc ℚ)) fun j _ => (c j).2).2
  rw [e] at h0 ⊢
  rw [h0] at h1
  rw [mem_X_smul_iff, Finset.smul_sum]
  refine sum_mem fun j hj => ?_
  have h2 : evalZero (c j : RatFunc ℚ) = 0 := by
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1.symm j hj
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  obtain ⟨y, hy, hcy⟩ := (evalZero_eq_zero_iff (c j).2).1 h2
  rw [hcy, mul_smul, inv_smul_smul₀ RatFunc.X_ne_zero]
  exact Submodule.smul_mem _ (⟨y, hy⟩ : regularAtZero) (Submodule.subset_span ⟨j, rfl⟩)

/-- A vector whose square length is regular at `0` lies in the `A₀`-span of such a
family that spans the space. -/
theorem mem_span (h : IsOrthonormalAtZero B G)
    (hspan : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤) {x : V} (hx : B x x ∈ regularAtZero) :
    x ∈ Submodule.span regularAtZero (Set.range G) := by
  classical
  have hex := exists_X_pow_smul_mem_span hspan x
  cases hm : Nat.find hex with
  | zero =>
    have h1 := Nat.find_spec hex
    rwa [hm, pow_zero, one_smul] at h1
  | succ k =>
    exfalso
    have h1 := Nat.find_spec hex
    rw [hm] at h1
    refine Nat.find_min hex (m := k) (by rw [hm]; exact Nat.lt_succ_self k) ?_
    have h5 : B ((RatFunc.X : RatFunc ℚ) ^ (k + 1) • x) ((RatFunc.X : RatFunc ℚ) ^ (k + 1) • x) =
        RatFunc.X * (RatFunc.X ^ (2 * k + 1) * B x x) := by
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h6 := h.mem_X_smul_span h1
      (by rw [h5, evalZero_X_mul (mul_mem (pow_mem X_mem_regularAtZero _) hx)])
    rwa [mem_X_smul_iff, pow_succ', mul_smul, inv_smul_smul₀ RatFunc.X_ne_zero] at h6

/-- A vector of the span over `ℤ[q, q⁻¹]` that lies in `q` times the span over the functions regular
at `q = 0` lies in `q` times the span over `ℤ[q]`. -/
theorem mem_span_X_smul (h : IsOrthonormalAtZero B G) {x : V}
    (hx : x ∈ Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range G))
    (h0 : x ∈ (RatFunc.X : RatFunc ℚ) • Submodule.span regularAtZero (Set.range G)) :
    x ∈ Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
      (Set.range fun j => (RatFunc.X : RatFunc ℚ) • G j) := by
  rw [mem_X_smul_iff] at h0
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hx
  obtain ⟨d, hd⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h0
  have h1 : Finsupp.linearCombination (RatFunc ℚ) G
      ((RatFunc.X : RatFunc ℚ) • d.mapRange (fun a : regularAtZero => (a : RatFunc ℚ)) rfl) =
      Finsupp.linearCombination (RatFunc ℚ) G
        (c.mapRange (fun a : laurentSubalgebra ℤ ℚ => (a : RatFunc ℚ)) rfl) := by
    rw [map_smul, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (h := fun j (a : RatFunc ℚ) => a • G j) fun _ => zero_smul _ _,
      Finsupp.sum_mapRange_index (h := fun j (a : RatFunc ℚ) => a • G j) fun _ => zero_smul _ _]
    have h2 : (d.sum fun j a => (a : RatFunc ℚ) • G j) = d.sum fun j a => a • G j := rfl
    rw [h2, hd, smul_inv_smul₀ RatFunc.X_ne_zero]
    rfl
  have h3 := h.linearIndependent h1
  refine sum_mem fun j _ => ?_
  have h4 : (c j : RatFunc ℚ) = RatFunc.X * (d j : RatFunc ℚ) :=
    (DFunLike.congr_fun h3 j).symm
  have h5 : (d j : RatFunc ℚ) ∈ Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)} := by
    refine mem_adjoin_X_of_mem_regularAtZero ?_ (d j).2
    rw [← inv_mul_cancel_left₀ RatFunc.X_ne_zero (d j : RatFunc ℚ), ← h4]
    exact mul_mem (QuantumGroup.inv_X_mem_laurentSubalgebra ℤ) (c j).2
  have h6 : c j • G j = (⟨_, h5⟩ : Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)}) •
      ((RatFunc.X : RatFunc ℚ) • G j) := by
    show (c j : RatFunc ℚ) • G j = (d j : RatFunc ℚ) • ((RatFunc.X : RatFunc ℚ) • G j)
    rw [h4, smul_smul, mul_comm]
  dsimp only
  rw [h6]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The tensor products of the members of two such families form such a
family. -/
theorem tmul {B' : LinearMap.BilinForm (RatFunc ℚ) W} {J' : Type*} {G' : J' → W}
    (h : IsOrthonormalAtZero B G) (h' : IsOrthonormalAtZero B' G') :
    IsOrthonormalAtZero (LinearMap.BilinForm.tmul B B')
      (fun p : J × J' => G p.1 ⊗ₜ[RatFunc ℚ] G' p.2) where
  regular p r := by
    rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
    exact mul_mem (h'.regular _ _) (h.regular _ _)
  diag p := by
    rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul,
      evalZero_mul (h'.regular _ _) (h.regular _ _), h.diag, h'.diag, one_mul]
  offDiag p r hpr := by
    rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul,
      evalZero_mul (h'.regular _ _) (h.regular _ _)]
    by_cases h1 : p.1 = r.1
    · rw [h'.offDiag _ _ fun h2 => hpr (Prod.ext h1 h2), zero_mul]
    · rw [h.offDiag _ _ h1, mul_zero]

end IsOrthonormalAtZero

end Crystal
