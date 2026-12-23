import Canon.Lemmas.SUnitEquation.Abv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two algebraic steps of the vanishing lemma

* `SUnitEquation.exists_eq_sum_smul_of_sum_mul_eq_zero`: linearly independent vectors, one
  fewer than the coordinates, that lie in a hyperplane span it.
* `SUnitEquation.isSInteger_coeff_aeval`: substituting polynomials with `S`-integral
  coefficients in a polynomial with integer coefficients gives a polynomial with `S`-integral
  coefficients.
-/

open NumberField

namespace SUnitEquation

/-- Independent vectors `y a`, one fewer than the coordinates, in the hyperplane with the
non-zero normal vector `b` span it. -/
theorem exists_eq_sum_smul_of_sum_mul_eq_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {r : ℕ} (hr : r + 1 = Fintype.card ι) (y : Fin r → ι → K) (hy : LinearIndependent K y)
    (b : ι → K) (hb : b ≠ 0) (hby : ∀ a, ∑ j, b j * y a j = 0) (x : ι → K)
    (hx : ∑ j, b j * x j = 0) : ∃ z : Fin r → K, x = ∑ a, z a • y a := by
  classical
  let φ : (ι → K) →ₗ[K] K :=
    { toFun := fun x => ∑ j, b j * x j
      map_add' := fun x x' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum, mul_left_comm] }
  have hφ : ∀ x, φ x = ∑ j, b j * x j := fun _ => rfl
  obtain ⟨j₀, hj₀⟩ : ∃ j, b j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb (funext hcon)
  have hsurj : Function.Surjective φ := fun c => by
    refine ⟨(c / b j₀) • Pi.single j₀ 1, ?_⟩
    rw [map_smul, hφ, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hj₀]
  have hker : Module.finrank K (LinearMap.ker φ) = r := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, ← hr] at h1
    omega
  have hle : Submodule.span K (Set.range y) ≤ LinearMap.ker φ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun a => LinearMap.mem_ker.2 (hby a))
  have heq : Submodule.span K (Set.range y) = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_span_eq_card hy, Fintype.card_fin, hker])
  have hxmem : x ∈ Submodule.span K (Set.range y) := by
    rw [heq]
    exact LinearMap.mem_ker.2 hx
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hxmem
  exact ⟨z, hz.symm⟩

/-- The coefficients of an integer polynomial in polynomials with `S`-integral coefficients
are `S`-integers. -/
theorem isSInteger_coeff_aeval {K : Type*} [Field K] [NumberField K]
    {S : Finset (FinitePlace K)} {σ τ : Type*} (F : MvPolynomial σ ℤ)
    (ξ : σ → MvPolynomial τ K) (hξ : ∀ i β, IsSInteger K S ((ξ i).coeff β)) (β : τ →₀ ℕ) :
    IsSInteger K S ((MvPolynomial.aeval ξ F).coeff β) := by
  classical
  revert β
  induction F using MvPolynomial.induction_on with
  | C a =>
    intro β
    have h : (algebraMap ℤ (MvPolynomial τ K)) a = MvPolynomial.C (a : K) := by
      rw [eq_intCast, map_intCast]
    rw [MvPolynomial.aeval_C, h, MvPolynomial.coeff_C]
    split_ifs
    · simpa using isSInteger_intCast (K := K) (S := S) a
    · exact IsSInteger.zero
  | add p q hp hq =>
    intro β
    rw [map_add, MvPolynomial.coeff_add]
    exact (hp β).add (hq β)
  | mul_X p i hp =>
    intro β
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]
    exact IsSInteger.sum fun x _ => (hp x.1).mul (hξ i x.2)

end SUnitEquation
