/-
Eigenvalues of the Cartan series of one colour on a finite-dimensional space.
-/
import Canon.Lemmas.YangianWord.SimpleModule

/-!
# Eigenvalues of one colour

Operators of one colour that satisfy the triangular relations act on a finite-dimensional space.
Every series of eigenvalues of the Cartan operators is then a rational function, and along each
coset of the multiples of `b` it has as many zeros as poles: this is so for a vector killed by
raising, whose series is `P (u + b) / P u`, and raising multiplies a series by a factor with one
zero and one pole that are `2 b` apart.

## Main declarations

* `YangianWord.exists_raised_eigenvector`: the effect of raising on the series of eigenvalues.
* `YangianWord.IsBalanced S c`: the rational function has as many zeros as poles outside `S`.
* `YangianWord.isBalanced_of_eigenvector`: this holds when `S` is stable under translation by `b`.
-/

noncomputable section

open Polynomial

namespace YangianWord

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The simple quotient is finite dimensional if its highest weight is that of a vector of a
finite-dimensional space. -/
theorem finiteDimensional_irreducible_of_vector [CharZero K] [FiniteDimensional K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {B : ι → ι → K} {δ : ι → ℕ → K} {e f h : ι → ℕ → Module.End K V}
    {z : ι → K} (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1) (hT : IsTriangular B e f h) {v : V}
    (hv0 : v ≠ 0) (he : ∀ i r, e i r v = 0) (hv : ∀ i r, h i r v = δ i r • v) :
    FiniteDimensional K (Irreducible B δ) := by
  have := (lift f v).quotKerEquivRange.symm.finiteDimensional
  exact Module.Finite.of_surjective _ (Submodule.factor_surjective (ker_lift_le hz hT hv0 he hv))

variable {b : K} {e f h : Unit → ℕ → Module.End K V} {δ : ℕ → K} {v : V}

/-- **Raising an eigenvector.**  If some raising operator does not kill a common eigenvector of
the Cartan operators, then a combination of its images is again one, and the two series of
eigenvalues differ by a factor with one zero and one pole. -/
theorem exists_raised_eigenvector [IsAlgClosed K] [FiniteDimensional K V]
    (hT : IsTriangular (fun _ _ => b) e f h) (hb : 2 * b ≠ 0) (hv : ∀ r, h () r v = δ r • v)
    {s : ℕ} (hs : e () s v ≠ 0) :
    ∃ (δ' : ℕ → K) (v' : V) (p : K), v' ≠ 0 ∧ (∀ r, h () r v' = δ' r • v') ∧
      δ' 0 = δ 0 + 2 * b ∧
      series (fun _ : Unit => δ') () * (1 - PowerSeries.C (p + b) * PowerSeries.X) =
        series (fun _ : Unit => δ) () * (1 - PowerSeries.C (p - b) * PowerSeries.X) := by
  set D := fun n => PowerSeries.coeff n (series (fun _ : Unit => δ) ())
  have hD : ∀ n, cartanTerm h () n v = D n • v := by
    rintro (_ | n) <;> simp [D, hv]
  have hrel : ∀ n r, cartanTerm h () (n + 1) (e () r v) = cartanTerm h () n (e () (r + 1) v) +
      b • cartanTerm h () n (e () r v) + (D (n + 1) + b * D n) • e () r v -
        D n • e () (r + 1) v := by
    intro n r
    have h1 := LinearMap.congr_fun (hT.raise_shift () () n r) v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, hD, map_smul] at h1
    linear_combination (norm := module) h1
  set N := Submodule.span K (Set.range fun r => e () r v)
  have hmem : ∀ r, e () r v ∈ N := fun r => Submodule.subset_span ⟨r, rfl⟩
  have hmaps : ∀ n, ∀ x ∈ N, cartanTerm h () n x ∈ N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, rfl⟩ := hx
        exact hrel n r ▸ sub_mem (add_mem (add_mem (ih _ (hmem _)) (N.smul_mem _ (ih _ (hmem _))))
          (N.smul_mem _ (hmem _))) (N.smul_mem _ (hmem _))
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact N.smul_mem c hx
  obtain ⟨v', hv', hv0, hH⟩ := LinearMap.exists_mem_ne_zero_forall_apply_eq_smul (h ()) N
    (fun hN => hs ((Submodule.mem_bot K).1 (hN ▸ hmem s)))
    (fun r s x _ => LinearMap.congr_fun (hT.cartan_comm () r () s).eq x)
    fun r => hmaps (r + 1)
  choose δ' hδ' using hH
  set D' := fun n => PowerSeries.coeff n (series (fun _ : Unit => δ') ())
  have hD' : ∀ n, cartanTerm h () n v' = D' n • v' := by
    rintro (_ | n) <;> simp [D', hδ']
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
  set w := a.sum fun r c => c • e () (r + 1) v
  have hrel' : ∀ n, D' (n + 1) • v' = cartanTerm h () n w + (b * D' n) • v' +
      (D (n + 1) + b * D n) • v' - D n • w := by
    intro n
    rw [← hD', mul_smul, ← hD', ← ha]
    simp only [w, Finsupp.sum, map_sum, map_smul, hrel, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by module
  have hw0 : cartanTerm h () 1 w = (D 1 + 2 * b) • w := by
    simp only [w, Finsupp.sum, map_sum, map_smul, Finset.smul_sum, hrel 0, cartanTerm_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [D]
    module
  have h0 : D' 1 = D 1 + 2 * b := by
    refine smul_left_injective K hv0 ?_
    have := hrel' 0
    simp only [zero_add, cartanTerm_zero, Module.End.one_apply] at this
    simp only [this]
    simp [D, D']
    module
  set p := (D' 2 - b * D' 1 - D 2 - b * D 1) / (2 * b) with hp
  have h1 : w = p • v' := by
    have := hrel' 1
    rw [hw0] at this
    rw [hp, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hb]
    linear_combination (norm := module) -this
  refine ⟨δ', v', p, hv0, hδ', by simpa [D, D'] using h0, ?_⟩
  ext (_ | n)
  · have hc : ∀ δ : ℕ → K, PowerSeries.constantCoeff (series (fun _ : Unit => δ) ()) = 1 :=
      fun δ => (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans (coeff_zero_series _ _)
    simp [hc]
  · have hc : ∀ (S : PowerSeries K) (x : K),
        PowerSeries.coeff (n + 1) (S * (1 - PowerSeries.C x * PowerSeries.X)) =
          PowerSeries.coeff (n + 1) S - x * PowerSeries.coeff n S := fun S x => by
      rw [mul_sub, mul_one, map_sub, mul_left_comm, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_mul_X]
    rw [hc, hc]
    refine smul_left_injective K hv0 ?_
    have := hrel' n
    rw [h1, map_smul, hD'] at this
    linear_combination (norm := module) this

open Classical in
/-- The series `1 + ∑ r, c r u^(-r-1)` is the quotient of two monic polynomials of the same degree
that have equally many roots outside `S`. -/
def IsBalanced (S : Set K) (c : ℕ → K) : Prop :=
  ∃ A B : K[X], A.Monic ∧ B.Monic ∧ A.natDegree = B.natDegree ∧
    A.roots.countP (· ∉ S) = B.roots.countP (· ∉ S) ∧
      series (fun _ : Unit => c) () * (B.reverse : PowerSeries K) = (A.reverse : PowerSeries K)

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
  (hT : IsTriangular (fun _ _ => b) e f h) (hb : b ≠ 0) {S : Set K} (hS : ∀ z, z + b ∈ S ↔ z ∈ S)
  (hv0 : v ≠ 0) (hv : ∀ r, h () r v = δ r • v)

include hT hb hS hv0 hv

/-- The eigenvalues of a vector killed by raising are balanced. -/
theorem isBalanced_of_highest (he : ∀ r, e () r v = 0) : IsBalanced S δ := by
  have hb2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have := finiteDimensional_irreducible_of_vector (δ := fun _ => δ) (z := fun _ => (2 * b)⁻¹)
    (fun _ => by rw [Fintype.sum_unique, inv_mul_cancel₀ hb2]) hT hv0 (fun _ => he) (fun _ => hv)
  obtain ⟨P, hP, hPc⟩ :=
    exists_monic_ratio (fun _ _ : Unit => b) (fun _ => δ) (fun _ _ => rfl) () hb
  refine ⟨_, P, hP.comp_X_add_C b, hP, by simp [natDegree_comp], ?_, hPc⟩
  have hroots : (P.comp (X + C b)).roots = P.roots.map fun r => r - b := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP, multiset_prod_comp,
      Multiset.map_map]
    rw [← roots_multiset_prod_X_sub_C (P.roots.map fun r => r - b), Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [sub_eq_add_neg, add_assoc]
  rw [hroots, Multiset.countP_map, Multiset.countP_eq_card_filter]
  congr 2
  ext r
  rw [← hS (r - b), sub_add_cancel]

/-- **The eigenvalues of every common eigenvector are balanced.** -/
theorem isBalanced_of_eigenvector : IsBalanced S δ := by
  have hb2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  by_contra hnot
  have hall : ∀ n : ℕ, ∃ (δ' : ℕ → K) (v' : V), v' ≠ 0 ∧ (∀ r, h () r v' = δ' r • v') ∧
      δ' 0 = δ 0 + n * (2 * b) ∧ ¬ IsBalanced S δ' := by
    intro n
    induction n with
    | zero => exact ⟨δ, v, hv0, hv, by simp, hnot⟩
    | succ n ih =>
      obtain ⟨δ₁, v₁, h1, h2, h3, h4⟩ := ih
      obtain ⟨s, hs⟩ : ∃ s, e () s v₁ ≠ 0 := by
        by_contra! hall
        exact h4 (isBalanced_of_highest hT hb hS h1 h2 hall)
      obtain ⟨δ', v', p, h5, h6, h7, h8⟩ := exists_raised_eigenvector hT hb2 h2 hs
      refine ⟨δ', v', h5, h6, by rw [h7, h3]; push_cast; ring,
        fun ⟨A, B, hA, hB, hd, hc, hAB⟩ => h4 ⟨(X - C (p + b)) * A, (X - C (p - b)) * B,
          (monic_X_sub_C _).mul hA, (monic_X_sub_C _).mul hB, ?_, ?_, ?_⟩⟩
      · rw [(monic_X_sub_C _).natDegree_mul hA, (monic_X_sub_C _).natDegree_mul hB, hd,
          natDegree_X_sub_C, natDegree_X_sub_C]
      · rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hA.ne_zero),
          roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hB.ne_zero), Multiset.countP_add,
          Multiset.countP_add, hc, roots_X_sub_C, roots_X_sub_C]
        have : p + b ∈ S ↔ p - b ∈ S := by rw [hS, ← hS (p - b), sub_add_cancel]
        by_cases hm : p - b ∈ S <;>
          simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, this, hm]
      · rw [coe_reverse_X_sub_C_mul _ hA, coe_reverse_X_sub_C_mul _ hB, ← hAB]
        linear_combination -(B.reverse : PowerSeries K) * h8
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => δ 0 + n * (2 * b)) fun m n hmn => ?_)
    ((Module.End.finite_hasEigenvalue (h () 0)).subset ?_)
  · simpa [hb] using hmn
  · rintro _ ⟨n, rfl⟩
    obtain ⟨δ', v', h1, h2, h3, -⟩ := hall n
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [h2, h3]), h1⟩

end YangianWord
