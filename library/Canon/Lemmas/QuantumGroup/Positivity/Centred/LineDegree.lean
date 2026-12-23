/-
The total degree on polynomials in a further variable.
-/
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Polynomial.Div

/-!
# The total degree on polynomials in a further variable

Polynomials in `t` over a polynomial ring are graded with `t` of degree `1`.  Multiples of a
homogeneous polynomial and remainders by a homogeneous monic polynomial respect the grading.

## Main definitions and results

* `QuantumGroup.PositivityRoute.lineDegree`, `QuantumGroup.PositivityRoute.lineComponent`
* `QuantumGroup.PositivityRoute.lineComponent_mul`
* `QuantumGroup.PositivityRoute.modByMonic_mem_lineDegree`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable {σ R : Type*} [CommRing R]

/-- The polynomials in `t` that are homogeneous of total degree `n`. -/
def lineDegree (σ R : Type*) [CommRing R] (n : ℕ) :
    Submodule R (Polynomial (MvPolynomial σ R)) where
  carrier := {g | ∀ k, (k ≤ n → (g.coeff k).IsHomogeneous (n - k)) ∧ (n < k → g.coeff k = 0)}
  add_mem' {f g} hf hg k := by
    rw [Polynomial.coeff_add]
    exact ⟨fun h => ((hf k).1 h).add ((hg k).1 h),
      fun h => by rw [(hf k).2 h, (hg k).2 h, add_zero]⟩
  zero_mem' k := ⟨fun _ => by simpa using MvPolynomial.isHomogeneous_zero σ R (n - k),
    fun _ => Polynomial.coeff_zero k⟩
  smul_mem' r f hf k := by
    rw [Polynomial.coeff_smul]
    exact ⟨fun h => Submodule.smul_mem (MvPolynomial.homogeneousSubmodule σ R _) r ((hf k).1 h),
      fun h => by rw [(hf k).2 h, smul_zero]⟩

theorem C_mem_lineDegree {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    Polynomial.C p ∈ lineDegree σ R n := fun k => by
  rw [Polynomial.coeff_C]
  split_ifs with h
  · subst h
    exact ⟨fun _ => by simpa using hp, fun h => absurd h (Nat.not_lt_zero n)⟩
  · exact ⟨fun _ => MvPolynomial.isHomogeneous_zero σ R _, fun _ => rfl⟩

theorem X_mem_lineDegree : (Polynomial.X : Polynomial (MvPolynomial σ R)) ∈ lineDegree σ R 1 :=
  fun k => by
  rw [Polynomial.coeff_X]
  split_ifs with h
  · subst h
    exact ⟨fun _ => MvPolynomial.isHomogeneous_one σ R, fun h => absurd h (lt_irrefl 1)⟩
  · exact ⟨fun _ => MvPolynomial.isHomogeneous_zero σ R _, fun _ => rfl⟩

theorem one_mem_lineDegree : (1 : Polynomial (MvPolynomial σ R)) ∈ lineDegree σ R 0 := by
  simpa using C_mem_lineDegree (MvPolynomial.isHomogeneous_one σ R)

theorem mul_mem_lineDegree {m n : ℕ} {f g : Polynomial (MvPolynomial σ R)}
    (hf : f ∈ lineDegree σ R m) (hg : g ∈ lineDegree σ R n) : f * g ∈ lineDegree σ R (m + n) := by
  intro k
  rw [Polynomial.coeff_mul]
  refine ⟨fun hk => ?_, fun hk => sum_eq_zero fun x hx => ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.lt_or_ge m x.1 with h1 | h1
    · rw [(hf x.1).2 h1, zero_mul]; exact MvPolynomial.isHomogeneous_zero σ R _
    rcases Nat.lt_or_ge n x.2 with h2 | h2
    · rw [(hg x.2).2 h2, mul_zero]; exact MvPolynomial.isHomogeneous_zero σ R _
    rw [show m + n - k = (m - x.1) + (n - x.2) by omega]
    exact ((hf x.1).1 h1).mul ((hg x.2).1 h2)
  · rw [HasAntidiagonal.mem_antidiagonal] at hx
    rcases Nat.lt_or_ge m x.1 with h1 | h1
    · rw [(hf x.1).2 h1, zero_mul]
    · rw [(hg x.2).2 (by omega), mul_zero]

theorem pow_mem_lineDegree {n : ℕ} {f : Polynomial (MvPolynomial σ R)}
    (hf : f ∈ lineDegree σ R n) (a : ℕ) : f ^ a ∈ lineDegree σ R (a * n) := by
  induction a with
  | zero => simpa using one_mem_lineDegree
  | succ a ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_lineDegree ih hf

theorem exists_prod_mem_lineDegree {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ R)) (hf : ∀ i ∈ s, ∃ n, f i ∈ lineDegree σ R n) :
    ∃ n, ∏ i ∈ s, f i ∈ lineDegree σ R n := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simpa using one_mem_lineDegree⟩
  | insert a s ha ih =>
    obtain ⟨m, hm⟩ := hf a (mem_insert_self a s)
    obtain ⟨n, hn⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    exact ⟨m + n, by rw [prod_insert ha]; exact mul_mem_lineDegree hm hn⟩

theorem natDegree_le_of_mem_lineDegree {n : ℕ} {g : Polynomial (MvPolynomial σ R)}
    (hg : g ∈ lineDegree σ R n) : g.natDegree ≤ n :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun _ hk => (hg _).2 hk

theorem eq_natDegree_of_monic [Nontrivial R] {n : ℕ} {g : Polynomial (MvPolynomial σ R)}
    (hg : g ∈ lineDegree σ R n) (hm : g.Monic) : n = g.natDegree := by
  have hle := natDegree_le_of_mem_lineDegree hg
  have h := (hg g.natDegree).1 hle
  rw [hm.coeff_natDegree] at h
  have := h.inj_right (MvPolynomial.isHomogeneous_one σ R) one_ne_zero
  omega

open Classical in
/-- The component of total degree `n`. -/
noncomputable def lineComponent (n : ℕ) :
    Polynomial (MvPolynomial σ R) →ₗ[R] Polynomial (MvPolynomial σ R) :=
  ∑ k ∈ range (n + 1), ((Polynomial.monomial k).restrictScalars R) ∘ₗ
    (MvPolynomial.homogeneousComponent (n - k)) ∘ₗ
      (Polynomial.lcoeff (MvPolynomial σ R) k).restrictScalars R

theorem coeff_lineComponent (n k : ℕ) (g : Polynomial (MvPolynomial σ R)) :
    (lineComponent n g).coeff k =
      if k ≤ n then MvPolynomial.homogeneousComponent (n - k) (g.coeff k) else 0 := by
  classical
  simp only [lineComponent, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, Polynomial.lcoeff_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [sum_ite_eq']
  simp

theorem lineComponent_mem (n : ℕ) (g : Polynomial (MvPolynomial σ R)) :
    lineComponent n g ∈ lineDegree σ R n := fun k => by
  rw [coeff_lineComponent]
  exact ⟨fun h => by rw [if_pos h]; exact MvPolynomial.homogeneousComponent_isHomogeneous _ _,
    fun h => if_neg (by omega)⟩

theorem lineComponent_of_mem {m n : ℕ} {g : Polynomial (MvPolynomial σ R)}
    (hg : g ∈ lineDegree σ R m) : lineComponent n g = if n = m then g else 0 := by
  classical
  ext1 k
  rw [coeff_lineComponent]
  rcases Nat.lt_or_ge m k with hk | hk
  · split_ifs <;> simp [(hg k).2 hk]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, MvPolynomial.homogeneousComponent_of_mem ((hg k).1 hk)]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rw [Polynomial.coeff_zero]
  · rw [if_neg hkn, if_neg (by omega), Polynomial.coeff_zero]

/-- Every polynomial is the sum of its components. -/
theorem exists_sum_lineComponent (g : Polynomial (MvPolynomial σ R)) :
    ∃ B : ℕ, ∑ n ∈ range B, lineComponent n g = g := by
  classical
  refine ⟨g.natDegree + (range (g.natDegree + 1)).sup (fun k => (g.coeff k).totalDegree) + 1, ?_⟩
  ext1 k
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_lineComponent]
  rcases Nat.lt_or_ge g.natDegree k with hk | hk
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  have hsup : (g.coeff k).totalDegree ≤
      (range (g.natDegree + 1)).sup fun k => (g.coeff k).totalDegree :=
    le_sup (f := fun k => (g.coeff k).totalDegree) (mem_range.2 (by omega))
  set B := g.natDegree + (range (g.natDegree + 1)).sup (fun k => (g.coeff k).totalDegree) + 1
  rw [← sum_filter]
  refine Eq.trans ?_ (MvPolynomial.sum_homogeneousComponent (g.coeff k))
  conv_rhs => rw [sum_subset (s₁ := range ((g.coeff k).totalDegree + 1)) (s₂ := range (B - k))
    (range_subset_range.2 (by omega)) fun j _ hj =>
      MvPolynomial.homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using hj)]
  refine (sum_bij (fun j _ => j + k) (fun j hj => ?_) (fun a _ b _ h => by omega) (fun n hn => ?_)
    fun j _ => by rw [Nat.add_sub_cancel]).symm
  · simp only [mem_range, mem_filter] at hj ⊢; omega
  · simp only [mem_range, mem_filter] at hn
    exact ⟨n - k, mem_range.2 (by omega), by omega⟩

/-- The components of a multiple of a homogeneous polynomial. -/
theorem lineComponent_mul {d : ℕ} {r : Polynomial (MvPolynomial σ R)}
    (hr : r ∈ lineDegree σ R d) (n : ℕ) (g : Polynomial (MvPolynomial σ R)) :
    lineComponent n (r * g) = if d ≤ n then r * lineComponent (n - d) g else 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_sum_lineComponent g
  conv_lhs => rw [← hB, mul_sum, map_sum]
  rw [sum_congr rfl fun i _ => lineComponent_of_mem (mul_mem_lineDegree hr (lineComponent_mem i g))]
  split_ifs with h
  · conv_rhs => rw [← hB, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [lineComponent_of_mem (lineComponent_mem i g)]
    by_cases hi : n = d + i
    · rw [if_pos hi, if_pos (by omega)]
    · rw [if_neg hi, if_neg (by omega), mul_zero]
  · exact sum_eq_zero fun i _ => if_neg (by omega)

/-- The remainder of a homogeneous polynomial by a homogeneous monic one is homogeneous. -/
theorem modByMonic_mem_lineDegree [Nontrivial R] {d n : ℕ}
    {r g : Polynomial (MvPolynomial σ R)} (hr : r ∈ lineDegree σ R d) (hm : r.Monic)
    (hg : g ∈ lineDegree σ R n) : g %ₘ r ∈ lineDegree σ R n := by
  classical
  set q := g /ₘ r
  have hdiv : g %ₘ r + r * q = g := Polynomial.modByMonic_add_div g r
  have hcomp : lineComponent n (g %ₘ r) + (if d ≤ n then r * lineComponent (n - d) q else 0)
    = g := by
    rw [← lineComponent_mul hr, ← map_add, hdiv, lineComponent_of_mem hg, if_pos rfl]
  have hdeg : (lineComponent n (g %ₘ r)).degree < r.degree := by
    refine lt_of_le_of_lt ?_ (Polynomial.degree_modByMonic_lt g hm)
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro k hk
    rw [coeff_lineComponent, Polynomial.coeff_eq_zero_of_degree_lt hk, map_zero, ite_self]
  have huniq := (Polynomial.div_modByMonic_unique
    (if d ≤ n then lineComponent (n - d) q else 0) _ hm
    ⟨by rw [mul_ite, mul_zero], hdeg⟩).2
  rw [hcomp] at huniq
  rw [huniq]
  exact lineComponent_mem n _

theorem isHomogeneous_of_isWeightedHomogeneous_int {f : MvPolynomial σ R} {m : ℕ}
    (hf : MvPolynomial.IsWeightedHomogeneous (1 : σ → ℤ) f (m : ℤ)) : f.IsHomogeneous m := by
  intro d hd
  have := hf hd
  rw [Finsupp.weight_apply] at this
  rw [Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, nsmul_eq_mul] at this ⊢
  exact_mod_cast this

theorem isWeightedHomogeneous_int_of_isHomogeneous {f : MvPolynomial σ R} {m : ℕ}
    (hf : f.IsHomogeneous m) : MvPolynomial.IsWeightedHomogeneous (1 : σ → ℤ) f (m : ℤ) := by
  intro d hd
  have := hf hd
  rw [Finsupp.weight_apply] at this
  rw [Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, nsmul_eq_mul] at this ⊢
  exact_mod_cast this

theorem eq_zero_of_isWeightedHomogeneous_neg {f : MvPolynomial σ R} {m : ℤ} (hm : m < 0)
    (hf : MvPolynomial.IsWeightedHomogeneous (1 : σ → ℤ) f m) : f = 0 := by
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_contra hd
  have := hf hd
  rw [Finsupp.weight_apply] at this
  have h0 : (0 : ℤ) ≤ d.sum fun i c => c • (1 : σ → ℤ) i :=
    Finset.sum_nonneg fun i _ => by simp
  omega

end QuantumGroup.PositivityRoute
