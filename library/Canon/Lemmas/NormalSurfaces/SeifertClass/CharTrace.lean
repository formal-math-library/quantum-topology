/-
Infinite cyclic normal subgroups and the characteristic of a resolution.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Traces on a two-step resolution

A complex `P → k[G]^κ → k[G] → k` is given by matrices, `P` being the image of a diagonal
idempotent `e`. If it is exact and `s` is a central element of augmentation zero, multiplication
by `s` is null-homotopic, so the coefficients at `1` of its traces alternate to zero. For an
infinite cyclic normal subgroup `⟨t⟩` the element `t + t⁻¹ - 2` is central, and these coefficients
are twice those of the identity, negated: the characteristic of the complex is zero.

## Main results

* `NormalSurfaces.SeifertClass.sum_coeff_one_of_central`: the alternating trace.
* `NormalSurfaces.SeifertClass.char_eq_zero_of_normal_zpowers`: the characteristic is zero.
-/

namespace NormalSurfaces.SeifertClass

open Matrix MonoidAlgebra

variable {k : Type*} [CommRing k] {G : Type*} [Group G]

/-- The coefficient at `1` of the trace of a matrix over a group ring. -/
noncomputable def traceOne {ι : Type*} [Fintype ι] (A : Matrix ι ι (MonoidAlgebra k G)) : k :=
  A.trace.coeff 1

/-- The coefficient at `1` does not change when the factors are exchanged. -/
theorem coeff_one_mul_comm (a b : MonoidAlgebra k G) : (a * b).coeff 1 = (b * a).coeff 1 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc => simp [add_mul, mul_add, ha, hc]
  | single g r =>
    simp [coeff_mul_single_apply, coeff_single_mul_apply, mul_comm]

/-- The trace of a product does not change when the factors are exchanged. -/
theorem traceOne_mul_comm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ (MonoidAlgebra k G)) (B : Matrix κ ι (MonoidAlgebra k G)) :
    traceOne (A * B) = traceOne (B * A) := by
  simp only [traceOne, Matrix.trace, Matrix.diag, Matrix.mul_apply, coeff_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => coeff_one_mul_comm _ _

/-- **A central element of augmentation zero has alternating trace zero** on an exact complex
given by matrices, the last term being the image of an idempotent. -/
theorem sum_coeff_one_of_central {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {D₁ : Matrix κ Unit (MonoidAlgebra k G)}
    {D₂ : Matrix ι κ (MonoidAlgebra k G)} {e : ι → MonoidAlgebra k G}
    (he : ∀ i, e i * e i = e i) (heD : Matrix.diagonal e * D₂ = D₂) (hD : D₂ * D₁ = 0)
    (exact₁ : ∀ v : κ → MonoidAlgebra k G, v ᵥ* D₁ = 0 → ∃ w, w ᵥ* D₂ = v)
    (exact₂ : ∀ w : ι → MonoidAlgebra k G, (∀ i, w i * e i = w i) → w ᵥ* D₂ = 0 → w = 0)
    {s : MonoidAlgebra k G} (hs : ∀ a, a * s = s * a)
    (exact₀ : ∃ v : κ → MonoidAlgebra k G, v ᵥ* D₁ = fun _ => s) :
    ∑ i, (s * e i).coeff 1 = (Fintype.card κ : k) * s.coeff 1 - s.coeff 1 := by
  obtain ⟨h₀, hh₀⟩ := exact₀
  let H₀ : Matrix Unit κ (MonoidAlgebra k G) := Matrix.of fun _ j => h₀ j
  have hH₀ : H₀ * D₁ = Matrix.diagonal fun _ => s := by
    refine Matrix.ext fun i j => ?_
    simpa [H₀, Matrix.mul_apply, vecMul, dotProduct] using congrFun hh₀ j
  let S : Matrix κ κ (MonoidAlgebra k G) := Matrix.diagonal (fun _ => s) - D₁ * H₀
  have hSD : S * D₁ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hH₀, sub_eq_zero]
    refine Matrix.ext fun i j => ?_
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hs]
  choose w hw using fun j => exact₁ (S j) (funext fun u => congrFun (congrFun hSD j) u)
  let H₁ : Matrix κ ι (MonoidAlgebra k G) := Matrix.of w * Matrix.diagonal e
  have hH₁ : H₁ * D₂ = S := by
    rw [Matrix.mul_assoc, heD]
    refine Matrix.ext fun j l => ?_
    exact congrFun (hw j) l
  let T : Matrix ι ι (MonoidAlgebra k G) := Matrix.diagonal (fun i => s * e i) - D₂ * H₁
  have hTD : T * D₂ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hH₁, Matrix.mul_sub, ← Matrix.mul_assoc, hD,
      Matrix.zero_mul, sub_zero, sub_eq_zero]
    conv_rhs => rw [← heD, Matrix.mul_assoc]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc, hs]
    rw [← mul_assoc (e i) s, hs, mul_assoc]
  have hT : T = 0 := by
    refine funext fun i => exact₂ (T i) (fun j => ?_) (congrFun hTD i)
    have : T * Matrix.diagonal e = T := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      simp only [T, H₁, mul_assoc, he]
    simpa [Matrix.mul_diagonal] using congrFun (congrFun this i) j
  have h₂ : traceOne (Matrix.diagonal fun i => s * e i) = traceOne (H₁ * D₂) := by
    rw [sub_eq_zero.1 hT, traceOne_mul_comm]
  have h₁ : traceOne (D₁ * H₀) = traceOne (Matrix.diagonal fun _ : Unit => s) := by
    rw [traceOne_mul_comm, hH₀]
  rw [hH₁] at h₂
  simp only [traceOne, S, Matrix.trace_sub, Matrix.trace_diagonal, coeff_sub, Finsupp.sub_apply,
    coeff_sum, Finsupp.finsetSum_apply] at h₁ h₂
  rw [h₂, h₁]
  simp [Finset.card_univ]

/-- A generator of infinite order of a normal subgroup is conjugate only to itself and its
inverse. -/
theorem conj_eq_or_eq_inv_of_normal_zpowers {t : G} (ht : ¬ IsOfFinOrder t)
    (hN : (Subgroup.zpowers t).Normal) (g : G) : g * t * g⁻¹ = t ∨ g * t * g⁻¹ = t⁻¹ := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hN.conj_mem t (Subgroup.mem_zpowers t) g)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hN.conj_mem t (Subgroup.mem_zpowers t) g⁻¹)
  have he : t ^ (m * n) = t := by
    rw [zpow_mul, hm, conj_zpow, hn]
    group
  have h1 : m * n = 1 := injective_zpow_iff_not_isOfFinOrder.2 ht (by simpa using he)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl
  · exact Or.inl (by simpa using hm.symm)
  · exact Or.inr (by simpa using hm.symm)

/-- **An infinite cyclic normal subgroup makes the characteristic zero.** The idempotents are
supported on elements of finite order. -/
theorem char_eq_zero_of_normal_zpowers {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {D₁ : Matrix κ Unit (MonoidAlgebra k G)}
    {D₂ : Matrix ι κ (MonoidAlgebra k G)} {e : ι → MonoidAlgebra k G}
    (he : ∀ i, e i * e i = e i) (heD : Matrix.diagonal e * D₂ = D₂) (hD : D₂ * D₁ = 0)
    (exact₁ : ∀ v : κ → MonoidAlgebra k G, v ᵥ* D₁ = 0 → ∃ w, w ᵥ* D₂ = v)
    (exact₂ : ∀ w : ι → MonoidAlgebra k G, (∀ i, w i * e i = w i) → w ᵥ* D₂ = 0 → w = 0)
    (exact₀ : ∀ a : MonoidAlgebra k G, (a.coeff.sum fun _ r => r) = 0 →
      ∃ v : κ → MonoidAlgebra k G, v ᵥ* D₁ = fun _ => a)
    (hfin : ∀ i g, (e i).coeff g ≠ 0 → IsOfFinOrder g)
    {t : G} (ht : ¬ IsOfFinOrder t) (hN : (Subgroup.zpowers t).Normal)
    (h2 : IsUnit (2 : k)) : ∑ i, (e i).coeff 1 + 1 = (Fintype.card κ : k) := by
  classical
  set s : MonoidAlgebra k G := single t 1 + single t⁻¹ 1 - single 1 2 with hsdef
  have hpair := conj_eq_or_eq_inv_of_normal_zpowers ht hN
  have hs : ∀ a, a * s = s * a := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a c ha hc => simp [add_mul, mul_add, ha, hc]
    | single g r =>
      simp only [hsdef, mul_add, mul_sub, add_mul, sub_mul, single_mul_single, mul_one, one_mul]
      rcases hpair g with h | h
      · have e₁ : g * t = t * g := eq_mul_inv_iff_mul_eq.1 h.symm |>.symm
        have e₂ : g * t⁻¹ = t⁻¹ * g := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e₁, mul_inv_cancel_right]
        rw [e₁, e₂, mul_comm r 2]
      · have e₁ : g * t = t⁻¹ * g := eq_mul_inv_iff_mul_eq.1 h.symm |>.symm
        have e₂ : g * t⁻¹ = t * g := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, e₁, mul_inv_cancel_left]
        rw [e₁, e₂, mul_comm r 2, add_comm]
  have hε : (s.coeff.sum fun _ r => r) = 0 := by
    have : ∀ a b : MonoidAlgebra k G, ((a + b).coeff.sum fun _ r => r) =
        (a.coeff.sum fun _ r => r) + b.coeff.sum fun _ r => r := fun a b => by
      rw [coeff_add]
      exact Finsupp.sum_add_index (fun _ _ => rfl) fun _ _ _ _ => rfl
    have hsub : ((s + single 1 2).coeff.sum fun _ r => r) = 2 := by
      rw [hsdef, sub_add_cancel, this]
      simp [Finsupp.sum_single_index, one_add_one_eq_two]
    rw [this] at hsub
    simpa [Finsupp.sum_single_index] using hsub
  have key := sum_coeff_one_of_central he heD hD exact₁ exact₂ hs (exact₀ s hε)
  have hne : t ≠ 1 := fun h => ht (h ▸ IsOfFinOrder.one)
  have hs1 : s.coeff 1 = -2 := by simp [hsdef, hne]
  have hse : ∀ i, (s * e i).coeff 1 = -2 * (e i).coeff 1 := fun i => by
    have h₁ : (e i).coeff t⁻¹ = 0 := by
      by_contra h
      exact ht (by simpa using (hfin i _ h).inv)
    have h₂ : (e i).coeff t = 0 := by
      by_contra h
      exact ht (hfin i _ h)
    simp [hsdef, add_mul, sub_mul, h₁, h₂]
  rw [Finset.sum_congr rfl fun i _ => hse i, ← Finset.mul_sum, hs1] at key
  refine h2.mul_left_cancel ?_
  linear_combination -key

end NormalSurfaces.SeifertClass
