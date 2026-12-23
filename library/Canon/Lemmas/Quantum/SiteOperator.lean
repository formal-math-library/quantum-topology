import Canon.Quantum.SiteOperator
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Lemmas on operators that act on a set of sites

Facts about the operators `A ⊗ Id` of `Quantum.localOpOn`: the zero matrix gives the zero
operator, a Hermitian matrix a Hermitian operator, a diagonal matrix a diagonal operator, a
multiple of the identity matrix the same multiple of the identity, and an operator on the
sites of a set is an operator on the sites of every larger set.
-/

namespace Quantum

section LocalOpOn

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- `0 ⊗ Id` is the zero operator. -/
theorem localOpOn_zero (S : Finset X) :
    localOpOn S (0 : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) = 0 := by
  have h : (Matrix.of fun x y : ∀ x, L x =>
      if ∀ i, i ∉ S → x i = y i then (0 : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ)
        (fun i => x i) (fun i => y i) else 0) = 0 := by
    ext x y
    simp
  rw [localOpOn, h, map_zero]

/-- `A ⊗ Id` is Hermitian when the matrix `A` is. -/
theorem isSelfAdjoint_localOpOn (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ)
    (hA : A.IsHermitian) : IsSelfAdjoint (localOpOn S A) := by
  rw [IsSelfAdjoint, localOpOn, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [if_pos h, if_pos fun i hi => (h i hi).symm]
    exact hA.apply _ _
  · rw [if_neg h, if_neg fun h' => h fun i hi => (h' i hi).symm, star_zero]

/-- An operator that acts only on the sites of `S` acts only on the sites of every larger set:
`A ⊗ Id` for `S` is `B ⊗ Id` for each set `T` of sites that contains `S`. -/
theorem exists_localOpOn_eq_of_subset {S T : Finset X} (hST : S ⊆ T)
    (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) : ∃ B, localOpOn S A = localOpOn T B := by
  refine ⟨Matrix.of fun u v : ∀ i : T, L i =>
    if ∀ i : T, (i : X) ∉ S → u i = v i then
      A (fun i => u ⟨i, hST i.2⟩) (fun i => v ⟨i, hST i.2⟩) else 0, ?_⟩
  rw [localOpOn, localOpOn]
  congr 1
  ext x y
  simp only [Matrix.of_apply]
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [if_pos h, if_pos fun i hi => h i fun hS => hi (hST hS),
      if_pos fun (i : T) hi => h i hi]
  · rw [if_neg h]
    by_cases h' : ∀ i, i ∉ T → x i = y i
    · rw [if_pos h', if_neg]
      intro h''
      refine h fun i hi => ?_
      by_cases hiT : i ∈ T
      · exact h'' ⟨i, hiT⟩ hi
      · exact h' i hiT
    · rw [if_neg h']

/-- A diagonal matrix on the sites of `S`, tensored with the identity, is diagonal: its entry at
a configuration is the entry of the matrix at the restriction of the configuration to `S`. -/
theorem localOpOn_diagonal (S : Finset X) (D : (∀ i : S, L i) → ℂ) :
    localOpOn S (Matrix.diagonal D) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun x : ∀ x, L x => D fun i => x i) := by
  rw [localOpOn]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    by_cases h : ∀ i, i ∉ S → x i = y i
    · rw [if_pos h, if_neg]
      intro h'
      refine hxy (funext fun i => ?_)
      by_cases hi : i ∈ S
      · exact congrFun h' ⟨i, hi⟩
      · exact h i hi
    · rw [if_neg h]

/-- A multiple of the identity matrix on the sites of `S`, tensored with the identity, is the
same multiple of the identity operator. -/
theorem localOpOn_smul_one (S : Finset X) (a : ℂ) :
    localOpOn S (a • (1 : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ)) = a • 1 := by
  rw [Matrix.smul_one_eq_diagonal, localOpOn_diagonal, ← Matrix.smul_one_eq_diagonal, map_smul,
    map_one]

end LocalOpOn

end Quantum
