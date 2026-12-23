/-
The monodromy of the abelian difference equation of one sign.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopRMatrix

/-!
# The monodromy of the abelian difference equation

The symmetric windows `R^ε(s + N) ⋯ R^ε(s - N)` of the R-matrix of the Yangian whose step points
into the upper half plane tend to the R-matrix of the loop algebra at `exp (2πis)`.

## Main results

* `QuantumGroup.GTL.RepPair.eventually_tendsto_window_rMatrix`
* `QuantumGroup.GTL.eventually_tendsto_prod_rMatrixOp_loop`
-/

noncomputable section

open Filter Topology Finset
open scoped Matrix.Norms.Operator TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v w

/-- The symmetric product read from the top. -/
theorem window_eq_prod_sub {R : Type*} [NormedCommRing R] (ξ : ℂ → R) (N : ℕ) (u : ℂ) :
    window ξ N u = ∏ k ∈ range (2 * N + 1), ξ (u + N - k) := by
  rw [window, ← prod_range_reflect]
  refine prod_congr rfl fun k hk => congrArg ξ ?_
  rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  push_cast
  ring

/-- An algebra map out of a commutative algebra takes a symmetric product to the ordered one. -/
theorem map_window {R A : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [Semiring A]
    [Algebra ℂ A] (ψ : R →ₐ[ℂ] A) (ξ : ℂ → R) (N : ℕ) (u : ℂ) :
    ψ (window ξ N u) = ((List.range (2 * N + 1)).map fun k : ℕ => ψ (ξ (u + N - k))).prod := by
  rw [window_eq_prod_sub]
  generalize 2 * N + 1 = n
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, prod_range_succ, ih]

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {l : ℕ}
  {c : I → I → LaurentPolynomial ℤ} {σ : Bool}

section Pair

variable [DecidableEq I] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ}

/-- **The windows of the R-matrix** tend to the limit of the windows. -/
theorem RepPair.eventually_tendsto_window_rMatrix (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hc : C.IsTCartanInverse l c) (hω : (stepShift ħ l σ).im ≠ 0) :
    ∀ᶠ s in codiscrete ℂ,
      Tendsto (fun N => window (π.rMatrix l c σ) N s) atTop (𝓝 (π.windowLim l c σ s)) := by
  classical
  obtain ⟨F₁, F, G, hF, hF₁, hF₁', hinv⟩ := RepPair.exists_isStep_swap h hc σ
  set ω := stepShift ħ l σ
  have hω₀ := ne_ofReal_of_im_ne_zero (ω := ω) hω
  have hω' := ne_ofReal_of_im_ne_zero (ω := -ω) (by simpa using hω)
  filter_upwards [windowSet_mem_codiscrete hω₀ hω' F F₁ G] with s hs
  have hs' : -s ∈ regStepSet F₁ (-ω) := fun n m hn =>
    hs.2.2 n m (mem_union_left _ (mem_union_left _ hn))
  have hlim := hF.tendsto_window_regStepSolution hω₀ hF₁' hω' hinv hs
  rw [RepPair.neg_inv_smul_stepLog, RepPair.regStepSolution_swap hc hω' hF₁ hs'] at hlim
  exact hlim

end Pair

section Modules

variable [DecidableEq I]
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
  [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]

/-- The windows of the operator of the R-matrix tend to that of the limit of the windows. -/
theorem eventually_tendsto_prod_rMatrixOp (hc : C.IsTCartanInverse l c)
    (hω : (stepShift ħ l σ).im ≠ 0) :
    ∀ᶠ s in codiscrete ℂ, ∀ (x : V ⊗[ℂ] W) (φ : Module.Dual ℂ (V ⊗[ℂ] W)), Tendsto
      (fun N : ℕ => φ (((List.range (2 * N + 1)).map fun k : ℕ =>
        rMatrixOp C ħ V W l c σ (s + N - k)).prod x))
      atTop (𝓝 (φ (windowOp C ħ V W l c σ s x))) := by
  obtain ⟨P, K, h⟩ := RepPair.exists_isPoleBound_ofModules C ħ V W
  set π := RepPair.ofModules C ħ V W
  refine (RepPair.eventually_tendsto_window_rMatrix h hc hω).mono fun s hs x φ => ?_
  refine (RepPair.tendsto_linearMap (π := π)
    ((φ ∘ₗ LinearMap.applyₗ x) ∘ₗ (tensorMatrix V W).symm.toLinearMap) hs).congr fun N => ?_
  exact congrArg (fun T : Module.End ℂ (V ⊗[ℂ] W) => φ (T x))
    (map_window ((tensorMatrix V W).symm.toAlgHom.comp π.cartan.val) _ N s)

variable {q : ℂˣ} {GV : Type*} [AddCommGroup GV] [Module ℂ GV] [Module (QuantumAffine C q) GV]
  [IsScalarTower ℂ (QuantumAffine C q) GV]
  {GW : Type*} [AddCommGroup GW] [Module ℂ GW] [Module (QuantumAffine C q) GW]
  [IsScalarTower ℂ (QuantumAffine C q) GW]
  {P : Bool → I → Finset ℂ} {K : ℕ} {g : Bool → I → ℂ} {gV : V ≃ₗ[ℂ] GV} {gW : W ≃ₗ[ℂ] GW}
  (hħ : ∀ r : ℚ, ħ ≠ r)
  (hbV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) (P true) K)
  (hbW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] Module.End ℂ W) (P false) K)
  (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ))
  (hgV : IsGTLAction (q := q) C ħ g gV) (hgW : IsGTLAction (q := q) C ħ g gW)

include hħ hbV hbW hP hgV hgW

/-- **The monodromy of the difference equation of the sign `ε`.** -/
theorem eventually_tendsto_prod_rMatrixOp_loop (hc : C.IsTCartanInverse l c)
    (hω : 0 < (stepShift ħ l σ).im) {RU : ℂ → Module.End ℂ (GV ⊗[ℂ] GW)}
    (hRU : QuantumAffine.IsCommutativeRMatrix (V := GV) (W := GW) C q ħ l c RU) :
    ∀ᶠ s in codiscrete ℂ, ∀ (x : V ⊗[ℂ] W) (φ : Module.Dual ℂ (V ⊗[ℂ] W)), Tendsto
      (fun N : ℕ => φ (((List.range (2 * N + 1)).map fun k : ℕ =>
        rMatrixOp C ħ V W l c σ (s + N - k)).prod x))
      atTop (𝓝 (φ ((TensorProduct.congr gV gW).symm
        (RU (cycExp s) (TensorProduct.congr gV gW x))))) := by
  obtain ⟨R₀, hR₀, hs₀⟩ := exists_loopRMatrix hħ hbV hbW hP hgV hgW hc hω
  refine (((eventually_tendsto_prod_rMatrixOp (C := C) (V := V) (W := W) hc hω.ne').and hs₀).and
    (tendsto_cycExp_codiscrete.eventually
      (isCommutativeRMatrix_loop_unique hħ hbV hbW hP hgV hgW hRU hR₀))).mono fun s hs x φ => ?_
  simpa [hs.2, ← hs.1.2 x] using hs.1.1 x φ

end Modules

end QuantumGroup.GTL

end
