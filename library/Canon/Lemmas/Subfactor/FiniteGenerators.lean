import Canon.Lemmas.Subfactor.FiniteIndexModule
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Algebras that are free of finite rank over a subalgebra

Free left modules of finite rank are finitely generated and projective, which is what finite
index asks of a complex algebra over a subalgebra. The examples here are free: crossed products,
matrices over a subalgebra, and finite-dimensional algebras over the scalars.
-/

namespace Subfactor

variable {M : Type*} [Ring M] [Algebra ℂ M]

/-- If every element of `M` is a combination `∑ i, a i * g i` with coefficients `a i` in the
subalgebra `N`, in one way only, then `M` is a finitely generated projective left `N`-module. -/
theorem finite_and_projective_of_free (N : Subalgebra ℂ M) {ι : Type*} [Fintype ι] (g : ι → M)
    (hdec : ∀ m : M, ∃ a : ι → M, (∀ i, a i ∈ N) ∧ m = ∑ i, a i * g i)
    (hind : ∀ a : ι → M, (∀ i, a i ∈ N) → ∑ i, a i * g i = 0 → ∀ i, a i = 0) :
    Module.Finite N M ∧ Module.Projective N M := by
  have hli : LinearIndependent N g := Fintype.linearIndependent_iff.2 fun a ha i =>
    Subtype.ext (hind (fun j => (a j : M)) (fun j => (a j).2)
      (by simpa [Subalgebra.smul_def] using ha) i)
  have hspan : ⊤ ≤ Submodule.span N (Set.range g) := fun m _ => by
    obtain ⟨a, ha, rfl⟩ := hdec m
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (⟨a i, ha i⟩ : N) (Submodule.subset_span ⟨i, rfl⟩)
  let b := Module.Basis.mk hli hspan
  have := Module.Free.of_basis b
  exact ⟨Module.Finite.of_basis b, inferInstance⟩

/-- A finite-dimensional algebra is finitely generated projective over the scalars. -/
theorem finite_and_projective_bot [Module.Finite ℂ M] :
    Module.Finite (⊥ : Subalgebra ℂ M) M ∧ Module.Projective (⊥ : Subalgebra ℂ M) M := by
  let b := Module.finBasis ℂ M
  refine finite_and_projective_of_free ⊥ b (fun m => ⟨fun i => algebraMap ℂ M (b.repr m i),
    fun i => Subalgebra.algebraMap_mem _ _, ?_⟩) fun a ha h i => ?_
  · simp only [← Algebra.smul_def, b.sum_repr]
  · choose c hc using fun j => Algebra.mem_bot.1 (ha j)
    simp only [← hc, ← Algebra.smul_def] at h
    rw [← hc i, Fintype.linearIndependent_iff.1 b.linearIndependent c h i, map_zero]

/-- An algebra with matrix units `E i j` whose corner at `i₀` consists of the multiples of
`E i₀ i₀` is finite-dimensional: it is spanned by the matrix units. -/
theorem finite_of_matrixUnits {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → M) (i₀ : ι)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) : Module.Finite ℂ M := by
  have hone : ∀ i j k, E i j * E j k = E i k := fun i j k => by rw [hmul, if_pos rfl]
  have hij : ∀ (m : M) (x : ι × ι), ∃ c : ℂ, E x.1 x.1 * m * E x.2 x.2 = c • E x.1 x.2 := by
    rintro m ⟨i, j⟩
    obtain ⟨c, hc⟩ := hcorner (E i₀ i * m * E j i₀)
    refine ⟨c, ?_⟩
    have h1 := congrArg (fun z => E i i₀ * z * E i₀ j) hc
    simp only [mul_smul_comm, smul_mul_assoc, ← mul_assoc, hone] at h1
    simp only [mul_assoc, hone] at h1 ⊢
    exact h1
  refine Module.Finite.of_surjective
    (Fintype.linearCombination ℂ fun x : ι × ι => E x.1 x.2) fun m => ?_
  choose c hc using hij m
  refine ⟨c, ?_⟩
  rw [Fintype.linearCombination_apply]
  simp only [← hc]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hsum, mul_one]
  rw [← Finset.sum_mul, hsum, one_mul]

omit [Algebra ℂ M] in
/-- Coefficients in front of matrix units that commute with them are unique. -/
theorem eq_zero_of_sum_mul_matrixUnits {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ι → M)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (a : ι × ι → M) (hcomm : ∀ x i j, E i j * a x = a x * E i j)
    (h : ∑ x, a x * E x.1 x.2 = 0) (x : ι × ι) : a x = 0 := by
  have key : ∀ k, a x * E k k = 0 := fun k => by
    have h1 := congrArg (fun z => E k x.1 * z * E x.2 k) h
    simp only [mul_zero, zero_mul, Finset.mul_sum, Finset.sum_mul] at h1
    rw [Finset.sum_eq_single x] at h1
    · rwa [← mul_assoc (E k x.1), hcomm, mul_assoc (a x), mul_assoc (a x), hmul, if_pos rfl, hmul,
        if_pos rfl] at h1
    · intro y _ hy
      rw [← mul_assoc (E k x.1), hcomm, mul_assoc (a y), mul_assoc (a y), hmul]
      split_ifs with h2
      · rw [hmul, if_neg (fun h3 => hy (Prod.ext h2.symm h3)), mul_zero]
      · rw [zero_mul, mul_zero]
    · exact fun hx => absurd (Finset.mem_univ x) hx
  rw [← mul_one (a x), ← hsum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun k _ => key k

/-- For a simple ring `N` and a unit `u` outside it with `u⁻¹ N u ⊆ N` and `M = N + N u`, the
algebra `M` is free over `N` on `1` and `u`. -/
theorem finite_and_projective_of_normalizing_unit (N : Subalgebra ℂ M) (u : Mˣ)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u)
    (hzero : ∀ a ∈ N, ∀ b ∈ N, a + b * (↑u : M) = 0 → a = 0 ∧ b = 0) :
    Module.Finite N M ∧ Module.Projective N M := by
  refine finite_and_projective_of_free N ![1, (↑u : M)] (fun m => ?_) fun a ha h => ?_
  · obtain ⟨a, ha, b, hb, hm⟩ := hdec m
    exact ⟨![a, b], Fin.forall_fin_two.2 ⟨ha, hb⟩, by simpa using hm⟩
  · exact Fin.forall_fin_two.2 (hzero _ (ha 0) _ (ha 1) (by simpa using h))

end Subfactor
