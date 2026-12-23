import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Submodules and degrees

Let `T` be a submodule of a module over a quotient of a polynomial ring, and let finitely many
elements of the module be given. There are finitely many elements of `T` such that all elements of
`T` that are combinations of the former with coefficients of degree at most `j` are combinations
of the latter with coefficients of degree at most `j`.
-/

noncomputable section

open MvPolynomial

namespace MvPolynomial

variable {k τ ι S Q : Type*} [Field k] [CommRing S] [Algebra k S] [AddCommGroup Q] [Module S Q]
  [Module k Q] [IsScalarTower k S Q] [Fintype ι]

/-- Every polynomial of degree at most `j` is the dehomogenisation of a form of degree `j`. -/
theorem exists_isHomogeneous_aeval_eq {j : ℕ} {x : MvPolynomial τ k}
    (hx : x ∈ restrictTotalDegree τ k j) :
    ∃ y : MvPolynomial (Option τ) k, y.IsHomogeneous j ∧
      aeval (fun o => Option.elim o 1 X) y = x := by
  rw [mem_restrictTotalDegree] at hx
  rw [x.as_sum]
  refine Finset.sum_induction _ (fun x => ∃ y : MvPolynomial (Option τ) k, y.IsHomogeneous j ∧
      aeval (fun o => Option.elim o 1 X) y = x) ?_ ⟨0, isHomogeneous_zero _ _ _, map_zero _⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, ha.add hb, map_add _ _ _⟩
  · intro a ha
    have h1 : a.degree ≤ j := (le_totalDegree ha).trans hx
    refine ⟨X none ^ (j - a.degree) * rename some (monomial a (coeff a x)), ?_, ?_⟩
    · have := ((isHomogeneous_X k (none : Option τ)).pow (j - a.degree)).mul
        ((isHomogeneous_monomial (coeff a x) (rfl : a.degree = a.degree)).rename_isHomogeneous
          (f := some))
      rwa [one_mul, Nat.sub_add_cancel h1] at this
    · rw [map_mul, map_pow, aeval_X, Option.elim_none, one_pow, one_mul, aeval_rename]
      exact aeval_X_left_apply _

theorem homogeneousComponent_X_mul (u : τ) (e : ℕ) (b : MvPolynomial τ k) :
    homogeneousComponent (e + 1) (X u * b) = X u * homogeneousComponent e b := by
  classical
  ext a
  simp only [coeff_homogeneousComponent, coeff_X_mul']
  by_cases ha : u ∈ a.support
  · obtain ⟨a', rfl⟩ : ∃ a', a = Finsupp.single u 1 + a' :=
      ⟨a - Finsupp.single u 1, (add_tsub_cancel_of_le
        (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 ha)))).symm⟩
    simp [ha, add_comm 1]
  · simp [ha]

variable (Ψ : MvPolynomial τ k →ₐ[k] S) (η : ι → Q)

/-- The families of polynomials whose forms of degree `e` all land in the subspace `W e`. -/
def componentsIn (W : ℕ → Submodule k Q) (hW : ∀ u e, ∀ q ∈ W e, Ψ (X u) • q ∈ W (e + 1)) :
    Submodule (MvPolynomial τ k) (ι → MvPolynomial τ k) where
  carrier := {x | ∀ e, ∑ i, Ψ (homogeneousComponent e (x i)) • η i ∈ W e}
  zero_mem' e := by simp
  add_mem' {x y} hx hy e := by
    simpa [add_smul, Finset.sum_add_distrib] using add_mem (hx e) (hy e)
  smul_mem' b x hx := by
    induction b using MvPolynomial.induction_on generalizing x with
    | C r =>
      intro e
      have := (W e).smul_mem r (hx e)
      simpa [Finset.smul_sum, homogeneousComponent_C_mul, ← algebraMap_eq, mul_smul] using this
    | add s t hs ht =>
      intro e
      have := add_mem (hs x hx e) (ht x hx e)
      simpa [add_smul, add_mul, Finset.sum_add_distrib] using this
    | mul_X s u hs =>
      rw [mul_smul]
      refine hs _ fun e => ?_
      rcases e with _ | e
      · classical
        have (i : ι) : homogeneousComponent 0 (X u * x i) = 0 := by
          rw [homogeneousComponent_zero, coeff_X_mul', if_neg (by simp), C_0]
        simp [this]
      · have := hW u e _ (hx e)
        simpa [homogeneousComponent_X_mul, Finset.smul_sum, mul_smul] using this

/-- The linear combinations of a family, as a function of their coefficients. -/
def combination (ψ : MvPolynomial τ k →ₐ[k] S) (t : ι → Q) :
    (ι → MvPolynomial τ k) →ₗ[k] Q where
  toFun y := ∑ l, ψ (y l) • t l
  map_add' y z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r y := by simp [Finset.smul_sum]

/-- The combinations of a family with coefficients of degree at most `j`. -/
def boundedSpan (ψ : MvPolynomial τ k →ₐ[k] S) (t : ι → Q) (j : ℕ) : Submodule k Q :=
  (Submodule.pi Set.univ fun _ => restrictTotalDegree τ k j).map (combination ψ t)

theorem mem_boundedSpan {ψ : MvPolynomial τ k →ₐ[k] S} {t : ι → Q} {j : ℕ} {q : Q} :
    q ∈ boundedSpan ψ t j ↔ ∃ y : ι → MvPolynomial τ k,
      (∀ l, y l ∈ restrictTotalDegree τ k j) ∧ ∑ l, ψ (y l) • t l = q := by
  simp [boundedSpan, combination, Submodule.mem_map]

/-- The elements of a submodule that are combinations of a given family with coefficients of degree
at most `j` are combinations with such coefficients of finitely many elements of the submodule. -/
theorem exists_boundedSpan_inf_le [Finite τ] (ψ : MvPolynomial τ k →ₐ[k] S) (η : ι → Q)
    (T : Submodule S Q) : ∃ (κ : Type) (_ : Fintype κ) (t : κ → T), ∀ j,
      boundedSpan ψ η j ⊓ T.restrictScalars k ≤ boundedSpan ψ (fun l => (t l : Q)) j := by
  classical
  set Ψ : MvPolynomial (Option τ) k →ₐ[k] S := ψ.comp (aeval fun o => Option.elim o 1 X) with hΨ
  let H := componentsIn Ψ η (fun _ => T.restrictScalars k) fun u _ q hq => T.smul_mem (Ψ (X u)) hq
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian H)
  have hsH (a : Fin m) : s a ∈ H := hs ▸ Submodule.subset_span ⟨a, rfl⟩
  let N := Finset.univ.sup (fun a : Fin m × ι => (s a.1 a.2).totalDegree) + 1
  let t : Fin m × Fin N → T := fun a => ⟨_, hsH a.1 a.2⟩
  refine ⟨Fin m × Fin N, inferInstance, t, fun j => ?_⟩
  have hΨX (u : Option τ) : Ψ (X u) = ψ (u.elim 1 X) := by rw [hΨ, AlgHom.comp_apply, aeval_X]
  have hle : H ≤ componentsIn Ψ η (boundedSpan ψ fun l => (t l : Q)) fun u e q hq => by
      obtain ⟨y, hy, rfl⟩ := mem_boundedSpan.1 hq
      refine mem_boundedSpan.2 ⟨fun l => u.elim 1 X * y l, fun l => ?_, by
        simp [Finset.smul_sum, mul_smul, hΨX]⟩
      have h1 := (mem_restrictTotalDegree _ _ _).1 (hy l)
      have h2 : (u.elim 1 X : MvPolynomial τ k).totalDegree ≤ 1 := by
        cases u <;> simp
      rw [mem_restrictTotalDegree, add_comm e]
      exact (totalDegree_mul _ _).trans (add_le_add h2 h1) := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨a, rfl⟩ e
    by_cases he : e < N
    · refine mem_boundedSpan.2 ⟨Pi.single (a, ⟨e, he⟩) 1, fun l => ?_, ?_⟩
      · rcases eq_or_ne l (a, ⟨e, he⟩) with rfl | h
        · rw [Pi.single_eq_same, mem_restrictTotalDegree, totalDegree_one]
          exact Nat.zero_le e
        · rw [Pi.single_eq_of_ne h]
          exact zero_mem _
      · rw [Finset.sum_eq_single (a, ⟨e, he⟩) (fun l _ h => by rw [Pi.single_eq_of_ne h]; simp)
          (by simp), Pi.single_eq_same, map_one, one_smul]
    · have h0 (i : ι) : homogeneousComponent e (s a i) = 0 :=
        homogeneousComponent_eq_zero _ _ ((Nat.lt_succ_of_le (Finset.le_sup
          (f := fun a : Fin m × ι => (s a.1 a.2).totalDegree) (Finset.mem_univ (a, i)))).trans_le
            (not_lt.1 he))
      simp [h0]
  rintro q ⟨hq, hqT⟩
  obtain ⟨y, hy, rfl⟩ := mem_boundedSpan.1 hq
  choose z hz hzy using fun i => exists_isHomogeneous_aeval_eq (hy i)
  have hcomp (e : ℕ) : ∑ i, Ψ (homogeneousComponent e (z i)) • η i =
      if e = j then ∑ i, ψ (y i) • η i else 0 := by
    split_ifs with h
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [h, homogeneousComponent_eq_self (hz i), hΨ, AlgHom.comp_apply, hzy]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 (hz i)), if_neg h,
        map_zero, zero_smul]
  have hzH : z ∈ H := fun e => by
    rw [hcomp]
    split_ifs
    exacts [hqT, zero_mem _]
  have := hle hzH j
  rwa [hcomp, if_pos rfl] at this

end MvPolynomial
