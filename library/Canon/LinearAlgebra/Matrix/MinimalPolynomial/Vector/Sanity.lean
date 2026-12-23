import Canon.LinearAlgebra.Matrix.MinimalPolynomial.Vector
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section

open Polynomial Module

/-- The annihilator (`R`-order) of the zero element is the whole ring.
Catalogue: nt-def-annihilator-of-an-element. -/
theorem Ideal.torsionOf_zero_eq_top_sanity (A M : Type*) [Semiring A] [AddCommMonoid M]
    [Module A M] : Ideal.torsionOf A M (0 : M) = ⊤ :=
  Ideal.torsionOf_zero A M

/-- The annihilator of a nonzero element is a proper ideal.
Catalogue: nt-def-annihilator-of-an-element. -/
theorem Ideal.torsionOf_ne_top_of_ne_zero_sanity {A M : Type*} [Semiring A] [AddCommMonoid M]
    [Module A M] {m : M} (hm : m ≠ 0) : Ideal.torsionOf A M m ≠ ⊤ :=
  fun h => hm ((Ideal.torsionOf_eq_top_iff A m).1 h)

/-- A concrete annihilator: in the `ℤ`-module `ℤ/6ℤ`, `Ann(2) = 3ℤ`.
Catalogue: nt-def-annihilator-of-an-element. -/
theorem Ideal.torsionOf_int_zmod_six_two : Ideal.torsionOf ℤ (ZMod 6) 2 = Ideal.span {3} := by
  ext a
  rw [Ideal.mem_torsionOf_iff, Ideal.mem_span_singleton, zsmul_eq_mul]
  have h : (a : ZMod 6) * 2 = ((a * 2 : ℤ) : ZMod 6) := by push_cast; ring
  rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  omega

namespace Module.End

section Field

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- On a vector with `τ(α) = cα`, `α ≠ 0`, the polynomial `g` acts as the scalar `g(c)`.
-/
theorem smul_of_eq_eval_smul_of_apply_eq_smul {τ : End F V} {α : V} {c : F}
    (h : τ α = c • α) (hα : α ≠ 0) (g : F[X]) :
    g • AEval'.of τ α = g.eval c • AEval'.of τ α := by
  rw [AEval'.of, ← AEval.of_aeval_smul, Module.End.smul_def,
    aeval_apply_of_hasEigenvector (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 h, hα⟩), map_smul]

/-- `α ∈ ⟨α⟩_τ`.
Catalogue: nt-def-cyclic-subspace-generated-by-a-vector-under-a-linear-operato. -/
theorem of_mem_cyclicSubspace (τ : End F V) (α : V) : AEval'.of τ α ∈ cyclicSubspace τ α :=
  Submodule.subset_span rfl

/-- `τ(α) ∈ ⟨α⟩_τ` (it is `X ⊙ α`).
Catalogue: nt-def-cyclic-subspace-generated-by-a-vector-under-a-linear-operato. -/
theorem of_apply_mem_cyclicSubspace (τ : End F V) (α : V) :
    AEval'.of τ (τ α) ∈ cyclicSubspace τ α := by
  rw [← AEval'.X_smul_of]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-- Degenerate case: the cyclic subspace of the zero vector is `0`, whatever `τ`.
Catalogue: nt-def-cyclic-subspace-generated-by-a-vector-under-a-linear-operato. -/
theorem cyclicSubspace_zero (τ : End F V) : cyclicSubspace τ 0 = ⊥ := by
  rw [cyclicSubspace, map_zero, Submodule.span_singleton_eq_bot]

/-- If `τ(α) = cα` with `α ≠ 0` (i.e. `φ_{τ,α} = X - c`), then `⟨α⟩_τ = Fα` over `F`.
Catalogue: nt-def-cyclic-subspace-generated-by-a-vector-under-a-linear-operato. -/
theorem cyclicSubspace_restrictScalars_of_apply_eq_smul {τ : End F V} {α : V} {c : F}
    (h : τ α = c • α) (hα : α ≠ 0) :
    (cyclicSubspace τ α).restrictScalars F = F ∙ AEval'.of τ α := by
  ext x
  rw [Submodule.restrictScalars_mem, cyclicSubspace, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.eval c, (smul_of_eq_eval_smul_of_apply_eq_smul h hα g).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨C a, AEval.C_smul τ a _⟩

/-- If `τ(α) = cα` with `α ≠ 0`, then `⟨α⟩_τ` has dimension `1` over `F`.
Catalogue: nt-def-cyclic-subspace-generated-by-a-vector-under-a-linear-operato. -/
theorem finrank_cyclicSubspace_of_apply_eq_smul {τ : End F V} {α : V} {c : F}
    (h : τ α = c • α) (hα : α ≠ 0) :
    finrank F ((cyclicSubspace τ α).restrictScalars F) = 1 := by
  rw [cyclicSubspace_restrictScalars_of_apply_eq_smul h hα]
  exact finrank_span_singleton (by simpa using hα)

/-- If `Ann(α) = (p)` with `p` monic, then `φ_{τ,α} = p`. -/
theorem vecMinpoly_eq_of_torsionOf_eq {τ : End F V} {α : V} {p : F[X]} (hp : p.Monic)
    (h : Ideal.torsionOf F[X] (AEval' τ) (AEval'.of τ α) = Ideal.span {p}) :
    vecMinpoly τ α = p := by
  set I := Ideal.torsionOf F[X] (AEval' τ) (AEval'.of τ α)
  have hg : Ideal.span {Submodule.IsPrincipal.generator I} = Ideal.span {p} :=
    (Submodule.IsPrincipal.span_singleton_generator I).trans h
  rw [Ideal.span_singleton_eq_span_singleton] at hg
  have hg0 : Submodule.IsPrincipal.generator I ≠ 0 := fun h0 => by
    rw [h0] at hg
    exact hp.ne_zero (hg.eq_zero_iff.1 rfl)
  exact eq_of_monic_of_associated (monic_mul_leadingCoeff_inv hg0) hp
    ((associated_mul_unit_left _ _ (isUnit_C.2 (IsUnit.mk0 _
      (inv_ne_zero (leadingCoeff_ne_zero.2 hg0))))).trans hg)

/-- If `τ(α) = cα` with `α ≠ 0`, then `φ_{τ,α} = X - c`.
Catalogue: nt-def-minimal-polynomial-of-a-vector-under-a-linear-operator. -/
theorem vecMinpoly_of_apply_eq_smul {τ : End F V} {α : V} {c : F} (h : τ α = c • α)
    (hα : α ≠ 0) : vecMinpoly τ α = X - C c := by
  refine vecMinpoly_eq_of_torsionOf_eq (monic_X_sub_C c) ?_
  ext g
  rw [Ideal.mem_torsionOf_iff, Ideal.mem_span_singleton, dvd_iff_isRoot,
    smul_of_eq_eval_smul_of_apply_eq_smul h hα g]
  simp [hα]

/-- For `τ = 0` and `α ≠ 0`, `φ_{τ,α} = X` (`X ⊙ α = 0` but `1 ⊙ α = α ≠ 0`).
Catalogue: nt-def-minimal-polynomial-of-a-vector-under-a-linear-operator. -/
theorem vecMinpoly_zero_apply {α : V} (hα : α ≠ 0) : vecMinpoly (0 : End F V) α = X := by
  simpa using vecMinpoly_of_apply_eq_smul (c := (0 : F)) (by simp) hα

/-- Degenerate case: the minimal polynomial of the zero vector is `1`, the monic generator of
`F[X] = Ann(0)`, whatever `τ`.
Catalogue: nt-def-minimal-polynomial-of-a-vector-under-a-linear-operator. -/
theorem vecMinpoly_zero (τ : End F V) : vecMinpoly τ 0 = 1 :=
  vecMinpoly_eq_of_torsionOf_eq monic_one (by
    rw [map_zero, Ideal.torsionOf_zero, Ideal.span_singleton_one])

/-- `φ_{τ,α}` annihilates `α`: `φ_{τ,α}(τ)(α) = 0`.
Catalogue: nt-def-minimal-polynomial-of-a-vector-under-a-linear-operator. -/
theorem aeval_vecMinpoly_apply (τ : End F V) (α : V) : aeval τ (vecMinpoly τ α) α = 0 := by
  have hmem : vecMinpoly τ α ∈ Ideal.torsionOf F[X] (AEval' τ) (AEval'.of τ α) :=
    Ideal.mul_mem_right _ _ (Submodule.IsPrincipal.generator_mem _)
  rw [Ideal.mem_torsionOf_iff, AEval'.of, ← AEval.of_aeval_smul, Module.End.smul_def] at hmem
  simpa using hmem

end Field

end Module.End

namespace ReversedLaurentSeries.FloatingPoint

variable {R : Type*} [CommRing R]

/-- The exponent is a power of `X`, not of `X⁻¹`: `(X, -1)` has value `X · X⁻¹ = 1`.
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
theorem value_X_neg_one : (⟨Polynomial.X, -1⟩ : FloatingPoint R).value = 1 := by
  rw [value, ReversedLaurentSeries.ofPolynomial, aeval_X, ReversedLaurentSeries.X,
    HahnSeries.single_mul_single, one_mul]
  exact HahnSeries.single_zero_one

/-- The precision is the length of the mantissa: `(X³ + 1, 0)` has precision `4`.
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
theorem precision_X_pow_three_add_one :
    (⟨Polynomial.X ^ 3 + C 1, 0⟩ : FloatingPoint ℚ).precision = 4 := by
  rw [precision, Polynomial.len, natDegree_X_pow_add_C]

/-- Non-instance: `(1, 0)` (precision `1`) is not a length `2` approximation of `1`, although it
equals `1` exactly.
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
theorem not_isLengthApprox_one_one_two :
    ¬ IsLengthApprox (⟨1, 0⟩ : FloatingPoint R) 1 2 := by
  rintro ⟨h, -⟩
  simp [precision, Polynomial.len] at h

/-- The error is relative: the only approximations of `0` have value `0`.
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
theorem value_eq_zero_of_isLengthApprox_zero {a : FloatingPoint R} {k : ℕ}
    (h : IsLengthApprox a 0 k) : a.value = 0 := by
  obtain ⟨-, ε, -, h⟩ := h
  rw [h, mul_zero]

/-- The tolerance `deg ε = -k` is allowed (the bound is `≤ -k`, not `< -k`).
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
theorem isLengthApprox_of_degree_eq {a : FloatingPoint R} {z ε : ReversedLaurentSeries R}
    {k : ℕ} (hp : a.precision = k) (hε : ε.degree = ((-(k : ℤ) : ℤ) : WithBot ℤ))
    (h : a.value = (1 + ε) * z) : IsLengthApprox a z k :=
  ⟨hp, ε, hε.le, h⟩

/-- `z = g X^e` written exactly with enough precision, as `(g X^j, e - j)`, is a length
`len g + j` approximation of `z` (with `ε = 0`), over a non-trivial ring (Shoup's standing
assumption).
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
theorem isLengthApprox_pad [Nontrivial R] (a : FloatingPoint R) (ha : a.mantissa ≠ 0) (j : ℕ) :
    IsLengthApprox ⟨a.mantissa * Polynomial.X ^ j, a.exponent - j⟩ a.value
      (a.precision + j) := by
  refine ⟨?_, 0, by simp [ReversedLaurentSeries.degree], ?_⟩
  · simp only [precision, Polynomial.len, natDegree_mul_X_pow j ha]
    omega
  · rw [add_zero, one_mul]
    simp only [value, map_mul, map_pow, mul_assoc]
    congr 1
    rw [ReversedLaurentSeries.ofPolynomial, aeval_X, ReversedLaurentSeries.X,
      HahnSeries.single_pow, HahnSeries.single_mul_single, one_pow, one_mul]
    have he : (j • OrderDual.toDual (1 : ℤ) + OrderDual.toDual (a.exponent - j) : ℤᵒᵈ) =
        OrderDual.toDual a.exponent := by
      show ((j : ℕ) • (1 : ℤ) + (a.exponent - j) : ℤ) = a.exponent
      rw [nsmul_eq_mul, mul_one]
      ring
    rw [he]

/-- Example: the floating-point representation `(X³ + 1, 0)` over `ℚ`, of value `X³ + 1` and
precision `4` (Shoup, Exercise 17.15, p. 497: a pair `(g, e)` with `g ∈ R[X]`, `e ∈ ℤ`).
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
def xCubedAddOneRat : FloatingPoint ℚ :=
  ⟨Polynomial.X ^ 3 + C 1, 0⟩

/-- The inhabitant `(X³ + 1, 0)` is a length `4` approximation of its own value (`ε = 0`).
Catalogue: nt-def-floating-point-reversed-laurent-series-and-length-k-approxim. -/
theorem isLengthApprox_xCubedAddOneRat :
    IsLengthApprox xCubedAddOneRat xCubedAddOneRat.value 4 :=
  ⟨precision_X_pow_three_add_one, 0, by simp [ReversedLaurentSeries.degree], by simp⟩

end ReversedLaurentSeries.FloatingPoint

end
