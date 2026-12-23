import Canon.Lemmas.Quantum.SiteOperator
import Canon.Lemmas.Quantum.GroundSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates of operators on a set of sites

The coordinates of `A ⊗ Id` applied to a vector, for a matrix `A` on the configurations of a
set of sites; the operators on the empty set of sites are the multiples of the identity; the
ground space of the zero operator is the whole space.
-/

namespace Quantum

section LocalOpOn

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The coordinate of `(A ⊗ Id) ψ` at a configuration `y`: the sum, over the configurations
`x` that agree with `y` outside `S`, of the entry of `A` at the restrictions of `y` and `x`,
times the coordinate of `ψ` at `x`. -/
theorem localOpOn_apply (S : Finset X) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ)
    (ψ : EuclideanSpace ℂ (∀ x, L x)) (y : ∀ x, L x) :
    (localOpOn S A ψ).ofLp y = ∑ x : ∀ x, L x,
      (if ∀ i, i ∉ S → y i = x i then A (fun i => y i) (fun i => x i) else 0) * ψ.ofLp x := by
  rw [localOpOn, Matrix.ofLp_toEuclideanCLM]
  rfl

/-- The coordinate of `(D ⊗ Id) ψ` at a configuration `y`, for a diagonal matrix `D`: the
entry of `D` at the restriction of `y`, times the coordinate of `ψ` at `y`. -/
theorem localOpOn_diagonal_apply (S : Finset X) (D : (∀ i : S, L i) → ℂ)
    (ψ : EuclideanSpace ℂ (∀ x, L x)) (y : ∀ x, L x) :
    (localOpOn S (Matrix.diagonal D) ψ).ofLp y = D (fun i => y i) * ψ.ofLp y := by
  rw [localOpOn_diagonal, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- `1 ⊗ Id` is the identity. -/
theorem localOpOn_one (S : Finset X) :
    localOpOn S (1 : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) = 1 := by
  have h := localOpOn_smul_one (L := L) S 1
  rwa [one_smul, one_smul] at h

/-- An operator on the empty set of sites is a multiple of the identity. -/
theorem localOpOn_empty (A : Matrix (∀ i : (∅ : Finset X), L i) (∀ i : (∅ : Finset X), L i) ℂ)
    (u : ∀ i : (∅ : Finset X), L i) : localOpOn ∅ A = A u u • 1 := by
  have hA : A = A u u • 1 := by
    ext a b
    have ha : a = u := funext fun i => absurd i.2 (Finset.notMem_empty _)
    have hb : b = u := funext fun i => absurd i.2 (Finset.notMem_empty _)
    rw [ha, hb]
    simp
  rw [hA, localOpOn_smul_one]
  simp

end LocalOpOn

/-- The ground energy of the zero operator is `0`. -/
theorem groundEnergy_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    groundEnergy (0 : E →L[ℂ] E) = 0 := by
  rw [groundEnergy]
  have hsub : {μ : ℝ | Module.End.HasEigenvalue ((0 : E →L[ℂ] E) : E →ₗ[ℂ] E) (μ : ℂ)} ⊆
      {0} := by
    intro μ hμ
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have h1 := hx.apply_eq_smul
    simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply] at h1
    have h2 : (μ : ℂ) = 0 := by
      rcases smul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hx.2
    exact_mod_cast h2
  rcases Set.subset_singleton_iff_eq.1 hsub with h | h
  · rw [h, Real.sInf_empty]
  · rw [h, csInf_singleton]

/-- The ground space of the zero operator on `ℂ^ι` is the whole space. -/
theorem groundSpace_zero {ι : Type*} [Fintype ι] :
    groundSpace (0 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) = ⊤ := by
  rw [groundSpace_eq_eigenspace
    (IsSelfAdjoint.zero (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)), groundEnergy_zero]
  ext x
  simp

end Quantum
