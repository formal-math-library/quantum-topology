/-
The two sums of the bracket of the recursion as differentials of two points.
-/
import Canon.Lemmas.TopologicalRecursion.LinearLoopEquation

/-!
# The bracket as a differential of two points

At fixed further test functions an invariant at two points is a finite sum of products, and so is
the sum over the splittings of genus and test functions, which is symmetric in the two points.

## Main results

* `TopologicalRecursion.testInvariant_eq_zero_of_apply_eq_zero`: linearity at the zero function.
* `TopologicalRecursion.exists_testInvariant_pair_eq`: the invariant at two points.
* `TopologicalRecursion.vanishesAt_splitting_sum`: the sum over splittings at conjugate points.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}

section Invariant

variable (hdx : ∀ a ∈ R, AnalyticAt ℂ dx a) (hdy : ∀ a ∈ R, AnalyticAt ℂ dy a)
  (hσ : ∀ a ∈ R, IsDeckInvolution dx a (σ a))
include hdx hdy hσ

/-- An invariant at the zero test function is zero. -/
theorem testInvariant_eq_zero_of_apply_eq_zero {g n : ℕ} (h : 2 ≤ 2 * g + n)
    {E : Fin (n + 1) → ℂ → ℂ} (hE : IsAdmissible R E) (i : Fin (n + 1))
    (hi : E i = fun _ => 0) : testInvariant dx dy R σ g (n + 1) E = 0 := by
  obtain ⟨u, hu, he⟩ := exists_testInvariant_eq_monomial hdx hdy hσ h
  rw [he E hE]
  clear he
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨q, -, rfl⟩ := hu
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi, taylorCoeff]
  | zero => rfl
  | add u u' _ _ hu hu' => rw [Pi.add_apply, hu, hu', add_zero]
  | smul c u _ hu => rw [Pi.smul_apply, hu, smul_zero]

/-- **An invariant at two points** is a finite sum of products, and so are its coefficients in a
coordinate at the origin. -/
theorem exists_testInvariant_pair_eq {ρ : ℂ → ℂ} (hρ : AnalyticAt ℂ ρ 0) (hR0 : (0 : ℂ) ∉ R)
    {g n : ℕ} (h : 2 ≤ 2 * g + (n + 1)) {E : Fin n → ℂ → ℂ} (hE : IsAdmissible R E) :
    ∃ (N : ℕ) (U V : Fin N → ℂ → ℂ),
      (∀ i, ∀ s ∉ R, AnalyticAt ℂ (U i) s) ∧ (∀ i, ∀ s ∉ R, AnalyticAt ℂ (V i) s) ∧
      (∀ x ∉ R, ∀ y ∉ R, testInvariant dx dy R σ g (n + 2)
        (Fin.cons (pointTest x) (Fin.cons (pointTest y) E)) = ∑ i, U i x * V i y) ∧
      (∀ x ∉ R, ∀ m, testInvariant dx dy R σ g (n + 2)
        (Fin.cons (pointTest x) (Fin.cons (coordTest ρ m) E)) =
          ∑ i, coordCoeff ρ (V i) m * U i x) ∧
      ∀ k m, testInvariant dx dy R σ g (n + 2)
        (Fin.cons (coordTest ρ k) (Fin.cons (coordTest ρ m) E)) =
          ∑ i, coordCoeff ρ (U i) k * coordCoeff ρ (V i) m := by
  obtain ⟨u, hu, he⟩ := exists_testInvariant_eq_monomial hdx hdy hσ h
  obtain ⟨N, c, G, hG⟩ := Submodule.mem_span_set'.1 hu
  choose q hq hGq using fun i => (G i).2
  set C : Fin N → ℂ := fun i =>
    c i * ∏ j : Fin n, taylorCoeff (q i j.succ.succ).1 (q i j.succ.succ).2 (E j) with hC
  set U : Fin N → ℂ → ℂ := fun i x =>
    C i * ((x - (q i 0).1) ^ ((q i 0).2 + 1))⁻¹ with hU
  set V : Fin N → ℂ → ℂ := fun i y =>
    ((y - (q i (Fin.succ 0)).1) ^ ((q i (Fin.succ 0)).2 + 1))⁻¹ with hV
  have hb : ∀ i j, (q i j).1 ∈ R := fun i j => hq i j (Finset.mem_univ j)
  have hpole : ∀ i j, ∀ s ∉ R,
      AnalyticAt ℂ (fun x => ((x - (q i j).1) ^ ((q i j).2 + 1))⁻¹) s := fun i j s hs =>
    AnalyticAt.fun_inv (by fun_prop)
      (pow_ne_zero _ (sub_ne_zero.2 (ne_of_mem_of_not_mem (hb i j) hs).symm))
  have hU' : ∀ i k, coordCoeff ρ (U i) k =
      C i * taylorCoeff (q i 0).1 (q i 0).2 (coordTest ρ k) := fun i k => by
    rw [taylorCoeff_coordTest hρ k (ne_of_mem_of_not_mem (hb i 0) hR0),
      ← coordCoeff_const_mul hρ (hpole i 0 0 hR0)]
  have hV' : ∀ i m, coordCoeff ρ (V i) m =
      taylorCoeff (q i (Fin.succ 0)).1 (q i (Fin.succ 0)).2 (coordTest ρ m) := fun i m => by
    rw [taylorCoeff_coordTest hρ m (ne_of_mem_of_not_mem (hb i (Fin.succ 0)) hR0)]
  have hu' : ∀ e e', u (Fin.cons e (Fin.cons e' E)) = ∑ i,
      C i * taylorCoeff (q i 0).1 (q i 0).2 e *
        taylorCoeff (q i (Fin.succ 0)).1 (q i (Fin.succ 0)).2 e' := fun e e' => by
    rw [← hG, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hGq i]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hC]
    ring
  have hp : ∀ x ∉ R, ∀ b ∈ R, AnalyticAt ℂ (pointTest x) b := fun x hx b hb =>
    analyticAt_pointTest fun e => hx (e ▸ hb)
  have he' : ∀ m, ∀ b ∈ R, AnalyticAt ℂ (coordTest ρ m) b := fun m b hb =>
    analyticAt_coordTest hρ m (ne_of_mem_of_not_mem hb hR0)
  refine ⟨N, U, V, fun i s hs => analyticAt_const.fun_mul (hpole i 0 s hs),
    fun i s hs => hpole i _ s hs, fun x hx y hy => ?_, fun x hx m => ?_, fun k m => ?_⟩
  · rw [he _ ((hE.cons (hp y hy)).cons (hp x hx)), hu']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [taylorCoeff_pointTest (ne_of_mem_of_not_mem (hb i 0) hx).symm,
      taylorCoeff_pointTest (ne_of_mem_of_not_mem (hb i _) hy).symm]
  · rw [he _ ((hE.cons (he' m)).cons (hp x hx)), hu']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hV', taylorCoeff_pointTest (ne_of_mem_of_not_mem (hb i 0) hx).symm, hU, mul_comm]
  · rw [he _ ((hE.cons (he' m)).cons (he' k)), hu']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hU', hV']

end Invariant

/-- The sum over the splittings of genus and indices, the two trivial ones left out. -/
def splittingSum {n : ℕ} (A : ℕ → Finset (Fin n) → ℂ → ℂ) (g : ℕ) (z w : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (g + 1), ∑ J : Finset (Fin n),
    if (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ) then 0 else A m J z * A (g - m) Jᶜ w

variable {n : ℕ} {A : ℕ → Finset (Fin n) → ℂ → ℂ} {a : ℂ}

/-- The sum over the splittings is symmetric. -/
theorem splittingSum_comm (A : ℕ → Finset (Fin n) → ℂ → ℂ) (g : ℕ) (z w : ℂ) :
    splittingSum A g z w = splittingSum A g w z := by
  classical
  simp only [splittingSum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (g - x.1, x.2ᶜ)) (fun x => (g - x.1, x.2ᶜ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_range]
      at hx ⊢; omega
  · intro x hx; simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_range]
      at hx ⊢; omega
  · intro x hx; simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_range]
      at hx; exact Prod.ext (by simp only; omega) (compl_compl _)
  · intro x hx; simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_range]
      at hx; exact Prod.ext (by simp only; omega) (compl_compl _)
  rintro ⟨m, J⟩ hx
  simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_range] at hx
  have hP : ((g - m = 0 ∧ Jᶜ = ∅) ∨ (g - m = g ∧ Jᶜ = Finset.univ)) ↔
      ((m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ)) := by
    rw [Finset.compl_eq_empty_iff, Finset.compl_eq_univ_iff]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by omega, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
    · exact Or.inr ⟨by omega, h2⟩
    · exact Or.inl ⟨by omega, h2⟩
  simp only [hP, compl_compl, Nat.sub_sub_self (Nat.lt_succ_iff.1 hx), mul_comm (A m J z)]

/-- **The sum over the splittings at conjugate points** is minus half the sum on the diagonal, up
to a term that vanishes at `a`. -/
theorem vanishesAt_splitting_sum {g : ℕ} (hA : ∀ m ≤ g, ∀ J : Finset (Fin n),
      ¬((m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ)) →
      A m J ∈ loopSubmodule σ R ∧ A (g - m) Jᶜ ∈ loopSubmodule σ R) (ha : a ∈ R) :
    VanishesAt (fun z => 2 * splittingSum A g z (σ a z) * deriv (σ a) z +
      (splittingSum A g z z + splittingSum A g (σ a z) (σ a z) * deriv (σ a) z ^ 2)) a := by
  refine ((VanishesAt.sum (Finset.range (g + 1)) fun m hm => VanishesAt.sum Finset.univ
    (Fs := fun J z =>
      if (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ) then 0 else
        (A m J z * A (g - m) Jᶜ (σ a z) + A m J (σ a z) * A (g - m) Jᶜ z) * deriv (σ a) z +
          (A m J z * A (g - m) Jᶜ z +
            A m J (σ a z) * A (g - m) Jᶜ (σ a z) * deriv (σ a) z ^ 2)) fun J _ => ?_)).congr
    (Eventually.of_forall fun z => ?_)
  · by_cases hc : (m = 0 ∧ J = ∅) ∨ (m = g ∧ J = Finset.univ)
    · simp only [if_pos hc]
      exact vanishesAt_zero
    · simp only [if_neg hc]
      obtain ⟨h1, h2⟩ := hA m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) J hc
      exact vanishesAt_symmetrised h1 h2 ha
  · beta_reduce
    rw [two_mul, add_mul]
    nth_rewrite 2 [splittingSum_comm A g z (σ a z)]
    simp only [splittingSum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> ring

end TopologicalRecursion
