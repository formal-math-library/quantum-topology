import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.EntireVectors
import Canon.Lemmas.QuantumTeichmuller.Projective.Transfer

/-!
# Entire vectors of the representations of quantum Teichmüller theory

The vectors with an entire orbit are dense, and in a direction in which the operators are scalars
the orbit is exponential.
-/

noncomputable section

open FurtherTheory.WeylOrbit

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {T : IdealTriangulation G p cusp ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ħ : ℝ} {lam : C → ℝ}
  {W : (ι → ℝ) → H →L[ℂ] H}

/-- The Weyl relations with the matrix `π ħ σ`, for the adjacency matrix `σ`. -/
theorem IsHeisenbergRepresentation.mul_eq (hW : T.IsHeisenbergRepresentation ħ lam W)
    (u v : ι → ℝ) : W u * W v = Complex.exp
      ((-∑ e, ∑ f, u e * v f * (Real.pi * ħ * T.adjacency e f) : ℝ) * Complex.I) • W (u + v) := by
  rw [hW.map_mul]
  congr 4
  simp only [Finset.mul_sum, neg_inj]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring

/-- The form of the matrix `π ħ σ` is alternating. -/
theorem sum_mul_adjacency_self (T : IdealTriangulation G p cusp ι) (ħ : ℝ) (u : ι → ℝ) :
    ∑ e, ∑ f, u e * u f * (Real.pi * ħ * T.adjacency e f) = 0 := by
  have h : ∑ e, ∑ f, u e * u f * (Real.pi * ħ * T.adjacency e f) =
      -∑ e, ∑ f, u e * u f * (Real.pi * ħ * T.adjacency e f) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    rw [T.adjacency_antisymm f e]
    push_cast
    ring
  linarith

/-- The entire vectors of a representation are dense. -/
theorem IsHeisenbergRepresentation.dense_entireVectors [CompleteSpace H]
    (hW : T.IsHeisenbergRepresentation ħ lam W) : Dense (entireVectors W : Set H) :=
  FurtherTheory.WeylOrbit.dense_entireVectors hW.mul_eq (T.sum_mul_adjacency_self ħ) hW.map_zero
    hW.norm_map hW.continuous

/-- A representation has an entire vector that is not zero. -/
theorem IsHeisenbergRepresentation.exists_isEntireOrbit [CompleteSpace H]
    (hW : T.IsHeisenbergRepresentation ħ lam W) : ∃ x F, x ≠ 0 ∧ IsEntireOrbit W x F := by
  have := hW.nontrivial
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  obtain ⟨x, ⟨F, hF⟩, hx⟩ := hW.dense_entireVectors.exists_mem_open isOpen_compl_singleton ⟨y, hy⟩
  exact ⟨x, F, hx, hF⟩

end FareySet.IdealTriangulation

namespace Published5

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {W : (ι → ℝ) → H →L[ℂ] H}

/-- In a direction in which the operators are scalars the orbit is exponential. -/
theorem apply_smul_of_isEntireOrbit [CompleteSpace H] {x : H} {F : (ι → ℂ) → H}
    (hF : IsEntireOrbit W x F) {k : ι → ℝ} {θ : ℝ}
    (hk : ∀ t : ℝ, W (t • k) = Complex.exp ((t * θ : ℝ) * Complex.I) • 1) (z : ℂ) :
    F (fun i => z * k i) = Complex.exp (z * θ * Complex.I) • x := by
  have hd := hF.contDiff.differentiable (by simp)
  refine congrFun (eq_of_forall_ofReal (f := fun z => F fun i => z * k i)
    (g := fun z => Complex.exp (z * θ * Complex.I) • x) (by fun_prop) (by fun_prop) fun t => ?_) z
  have h := hF.apply_real (t • k)
  rw [hk t] at h
  simpa using h

end Published5
