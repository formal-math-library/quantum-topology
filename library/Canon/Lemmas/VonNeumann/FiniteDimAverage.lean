/-
Averaging a bounded operator over a finite-dimensional `*`-algebra of operators.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Trace

/-!
# Averaging over a finite-dimensional `*`-algebra of operators

Let `A` be a finite-dimensional unital `*`-algebra of bounded operators on a Hilbert space and
`τ x` the trace of the left multiplication by `x` on `A`.  Then `τ (a* a)` is positive for
`a ≠ 0`, and for a basis `b` of `A` which is orthonormal for `(a, c) ↦ τ (a* c)` one has
`∑ i, b i * (b i)* = 1`.  The operator `∑ i, b i * T * (b i)*` commutes with `A` for every
bounded operator `T`, which plays the role of the average of `u * T * u*` over the unitaries
`u` of `A`.

## Main statements

* `FiniteDimAverage.exists_average`: such a family `b` exists.
-/

open scoped InnerProductSpace ComplexConjugate

namespace FiniteDimAverage

/-- A positive definite hermitian form on a finite-dimensional complex vector space has an
orthonormal basis, in which the coordinates of a vector are given by the form. -/
theorem exists_basis_of_posDef {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : V → V → ℂ) (hsymm : ∀ x y, conj (B y x) = B x y)
    (hadd : ∀ x y z, B (x + y) z = B x z + B y z)
    (hsmul : ∀ x y (r : ℂ), B (r • x) y = conj r * B x y)
    (hnonneg : ∀ x, 0 ≤ (B x x).re) (hdef : ∀ x, B x x = 0 → x = 0) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℂ V), ∀ x i, b.repr x i = B (b i) x := by
  let cd : InnerProductSpace.Core ℂ V :=
    { inner := B
      conj_inner_symm := hsymm
      re_inner_nonneg := hnonneg
      add_left := hadd
      smul_left := hsmul
      definite := hdef }
  let _ := cd.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  exact ⟨_, (stdOrthonormalBasis ℂ V).toBasis, fun x i => by
    rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Finitely many vectors separate the elements of a finite-dimensional space of operators. -/
theorem exists_finset_separating (K : Submodule ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ K] :
    ∃ s : Finset H, ∀ a ∈ K, (∀ ξ ∈ s, a ξ = 0) → a = 0 := by
  classical
  suffices h : ∀ (d : ℕ) (L : Submodule ℂ (H →L[ℂ] H)), L ≤ K → Module.finrank ℂ L ≤ d →
      ∃ s : Finset H, ∀ a ∈ L, (∀ ξ ∈ s, a ξ = 0) → a = 0 from h _ K le_rfl le_rfl
  intro d
  induction d with
  | zero =>
    intro L hL hd
    have : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le hL
    refine ⟨∅, fun a ha _ => ?_⟩
    have h0 : L = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hd)
    simpa [h0] using ha
  | succ d ih =>
    intro L hL hd
    have : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le hL
    by_cases h : ∀ a ∈ L, a = 0
    · exact ⟨∅, fun a ha _ => h a ha⟩
    push Not at h
    obtain ⟨a₀, ha₀, hne⟩ := h
    obtain ⟨ξ, hξ⟩ : ∃ ξ, a₀ ξ ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hne (ContinuousLinearMap.ext hh)
    let L' : Submodule ℂ (H →L[ℂ] H) :=
      L ⊓ LinearMap.ker (ContinuousLinearMap.apply ℂ H ξ).toLinearMap
    have hlt : L' < L := lt_of_le_of_ne inf_le_left fun he => hξ <| by
      have : a₀ ∈ L' := he ▸ ha₀
      exact this.2
    obtain ⟨s, hs⟩ := ih L' (inf_le_left.trans hL)
      (Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hd))
    exact ⟨insert ξ s, fun a ha h' =>
      hs a ⟨ha, h' ξ (Finset.mem_insert_self _ _)⟩ fun η hη => h' η (Finset.mem_insert_of_mem hη)⟩

/-- A finite-dimensional unital `*`-algebra of operators has a finite family `b` with
`∑ i, b i * (b i)* = 1` such that `∑ i, b i * T * (b i)*` commutes with the algebra for every
bounded operator `T`. -/
theorem exists_average (A : StarSubalgebra ℂ (H →L[ℂ] H)) [FiniteDimensional ℂ A] :
    ∃ (d : ℕ) (b : Fin d → H →L[ℂ] H), (∀ i, b i ∈ A) ∧ ∑ i, b i * star (b i) = 1 ∧
      ∀ (T : H →L[ℂ] H), ∀ y ∈ A,
        y * (∑ i, b i * T * star (b i)) = (∑ i, b i * T * star (b i)) * y := by
  classical
  have : FiniteDimensional ℂ A.toSubalgebra.toSubmodule := ‹FiniteDimensional ℂ A›
  obtain ⟨s, hs⟩ := exists_finset_separating A.toSubalgebra.toSubmodule
  -- the form of finitely many separating vectors
  let B₁ : A → A → ℂ := fun a c => ∑ ξ ∈ s, ⟪(a : H →L[ℂ] H) ξ, (c : H →L[ℂ] H) ξ⟫_ℂ
  obtain ⟨n, e, he⟩ := exists_basis_of_posDef B₁
    (fun x y => by simp [B₁, map_sum, inner_conj_symm])
    (fun x y z => by simp [B₁, inner_add_left, Finset.sum_add_distrib])
    (fun x y r => by simp [B₁, inner_smul_left, Finset.mul_sum])
    (fun x => by
      simp only [B₁, Complex.re_sum]
      exact Finset.sum_nonneg fun ξ _ => inner_self_nonneg (𝕜 := ℂ))
    (fun x hx => by
      have h0 : ∑ ξ ∈ s, ‖(x : H →L[ℂ] H) ξ‖ ^ 2 = 0 := by
        have := congrArg Complex.re hx
        simp only [B₁, Complex.re_sum, Complex.zero_re] at this
        rw [← this]
        exact Finset.sum_congr rfl fun ξ _ => (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      refine Subtype.ext (hs _ x.2 fun ξ hξ => ?_)
      simpa using (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ => sq_nonneg _).1 h0 ξ hξ)
  -- the trace of the left multiplication
  let τ : A →ₗ[ℂ] ℂ := (LinearMap.trace ℂ A).comp (LinearMap.mul ℂ A)
  have hτ : ∀ x, τ x = ∑ i, B₁ (e i) (x * e i) := fun x => by
    simp only [τ, LinearMap.comp_apply]
    rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, he]
      rfl
  have hcyc : ∀ x y, τ (x * y) = τ (y * x) := fun x y => by
    have hxy : ∀ u v : A, LinearMap.mul ℂ A (u * v) = LinearMap.mul ℂ A u * LinearMap.mul ℂ A v :=
      fun u v => LinearMap.ext fun z => mul_assoc u v z
    simp only [τ, LinearMap.comp_apply, hxy]
    exact LinearMap.trace_mul_comm ℂ _ _
  have hB₁star : ∀ (a u v : A), B₁ u (a * v) = B₁ (star a * u) v := fun a u v => by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hτstar : ∀ x, conj (τ x) = τ (star x) := fun x => by
    simp only [hτ, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hB₁star (star x), star_star]
      simp [B₁, map_sum, inner_conj_symm]
  have hτpos : ∀ a, τ (star a * a) = (∑ i, ∑ ξ ∈ s, (‖((a * e i : A) : H →L[ℂ] H) ξ‖ : ℂ) ^ 2) := by
    intro a
    rw [hτ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, hB₁star, star_star]
    exact Finset.sum_congr rfl fun ξ _ => inner_self_eq_norm_sq_to_K _
  -- the orthonormal basis for the trace form
  obtain ⟨d, b, hb⟩ := exists_basis_of_posDef (fun a c : A => τ (star a * c))
    (fun x y => by simp [hτstar])
    (fun x y z => by simp [add_mul])
    (fun x y r => by simp)
    (fun a => by
      rw [hτpos, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun ξ _ => by simp [← Complex.ofReal_pow])
    (fun a ha => by
      rw [hτpos] at ha
      have ha' : ∑ i, ∑ ξ ∈ s, ‖((a * e i : A) : H →L[ℂ] H) ξ‖ ^ 2 = 0 := by exact_mod_cast ha
      have hae : ∀ i, a * e i = 0 := fun i => Subtype.ext (hs _ (a * e i).2 fun ξ hξ => by
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          Finset.sum_nonneg fun ξ _ => sq_nonneg _).1 ha' i (Finset.mem_univ _)
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun ξ _ => sq_nonneg _).1 h1 ξ hξ)
      rw [← mul_one a, ← e.sum_repr 1, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [mul_smul_comm, hae, smul_zero])
  have hexp : ∀ x, ∑ i, τ (star (b i) * x) • b i = x := fun x => by
    conv_rhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]
  have hcasimir : ∑ i, b i * star (b i) = 1 := by
    set c := ∑ i, b i * star (b i) with hc
    have hτc : ∀ x, τ (x * c) = τ x := fun x => by
      have htr : τ x = ∑ i, τ (star (b i) * (x * b i)) := by
        show LinearMap.trace ℂ A (LinearMap.mul ℂ A x) = _
        rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb]
          rfl
      rw [htr, hc, Finset.mul_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hcyc]
    refine sub_eq_zero.1 (b.ext_elem fun i => ?_)
    rw [hb, mul_sub, map_sub, hτc, mul_one, sub_self, map_zero]
    rfl
  refine ⟨d, fun i => b i, fun i => (b i).2, ?_, fun T y hy => ?_⟩
  · simpa using congrArg (fun x : A => (x : H →L[ℂ] H)) hcasimir
  · set y' : A := ⟨y, hy⟩
    have hl : ∀ i, y * (b i : H →L[ℂ] H) =
        ∑ j, τ (star (b j) * (y' * b i)) • (b j : H →L[ℂ] H) := fun i => by
      simpa using (congrArg (fun x : A => (x : H →L[ℂ] H)) (hexp (y' * b i))).symm
    have hr : ∀ j, star (b j : H →L[ℂ] H) * y =
        ∑ i, τ (star (b j) * (y' * b i)) • star (b i : H →L[ℂ] H) := fun j => by
      have h := congrArg (fun x : A => ((star x : A) : H →L[ℂ] H)) (hexp (star y' * b j))
      simp only [StarMemClass.coe_star, star_mul, star_star] at h
      have h' : star (b j : H →L[ℂ] H) * y =
          star (∑ i, τ (star (b i) * (star y' * b j)) • (b i : H →L[ℂ] H)) := by
        simpa [y'] using h.symm
      rw [h', star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_smul, Complex.star_def, hτstar]
      simp [star_mul, mul_assoc]
    calc y * ∑ i, (b i : H →L[ℂ] H) * T * star (b i : H →L[ℂ] H)
        = ∑ i, ∑ j, τ (star (b j) * (y' * b i)) •
            ((b j : H →L[ℂ] H) * T * star (b i : H →L[ℂ] H)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← mul_assoc, hl, Finset.sum_mul, Finset.sum_mul]
          simp
      _ = ∑ j, ∑ i, τ (star (b j) * (y' * b i)) •
            ((b j : H →L[ℂ] H) * T * star (b i : H →L[ℂ] H)) := Finset.sum_comm
      _ = (∑ i, (b i : H →L[ℂ] H) * T * star (b i : H →L[ℂ] H)) * y := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_assoc _ (star (b j : H →L[ℂ] H)), hr, Finset.mul_sum]
          simp

end FiniteDimAverage
