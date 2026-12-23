import Canon.NumberTheory.FunctionField.EpsilonFactor
import Mathlib.FieldTheory.Finite.GaloisField

universe u

open CategoryTheory Limits FiniteField

noncomputable section

namespace EpsilonFactorWidening

variable {E K Ω : Type u} [Field E] [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

variable (E K Ω) in
/-- `Eⁿ` with the trivial action of `Gal(Ω/K)`. -/
abbrev trivialRep (n : ℕ) : FDRep E Gal(Ω/K) :=
  FDRep.of (Representation.trivial E Gal(Ω/K) (Fin n → E))

variable (E K Ω) in
/-- The complex with `E` in degree `0` and `E²` in every other degree, all with the trivial
action and zero differentials: it is bounded neither below nor above. -/
def unboundedComplex : CochainComplex (FDRep E Gal(Ω/K)) ℤ where
  X i := if i = 0 then trivialRep E K Ω 1 else trivialRep E K Ω 2
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := Limits.zero_comp

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- The term of degree `0` is `E`. -/
lemma unboundedComplex_X_zero : (unboundedComplex E K Ω).X 0 = trivialRep E K Ω 1 :=
  if_pos (c := (0 : ℤ) = 0) (t := trivialRep E K Ω 1) (e := trivialRep E K Ω 2) rfl

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- The terms of nonzero degree are `E²`. -/
lemma unboundedComplex_X_ne {i : ℤ} (hi : i ≠ 0) :
    (unboundedComplex E K Ω).X i = trivialRep E K Ω 2 := if_neg hi

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- `Eⁿ⁺¹` is not a zero object. -/
lemma not_isZero_trivialRep (n : ℕ) : ¬ IsZero (trivialRep E K Ω (n + 1)) := by
  intro h
  have h1 := congrArg
    (fun f : trivialRep E K Ω (n + 1) ⟶ trivialRep E K Ω (n + 1) =>
      f.hom.hom.hom (fun _ => (1 : E)) 0) (h.eq_of_src (𝟙 _) 0)
  simp at h1
  exact one_ne_zero (α := E) h1

/-- `det(-F | Eⁿ) = (-1)ⁿ` on the trivial representation. -/
lemma det_neg_trivialRep (n : ℕ) :
    LinearMap.det (-(trivialRep E K Ω n).ρ (geomFrobenius K Ω)) = (-1) ^ n := by
  have h : -(trivialRep E K Ω n).ρ (geomFrobenius K Ω) = (-1 : E) • LinearMap.id :=
    LinearMap.ext fun x => by simp [trivialRep]
  rw [h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun, mul_one]

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- The source's hypothesis fails here: the complex is not cohomologically bounded, so it is in
no `D^b`, and no `RΓ(X ⊗ F̄, K)` with `K ∈ D^b_c(X, Q̄_ℓ)` on a curve `X` is quasi-isomorphic
to it. -/
theorem not_bounded :
    ¬ ∃ a b : ℤ, (unboundedComplex E K Ω).IsGE a ∧ (unboundedComplex E K Ω).IsLE b := by
  rintro ⟨a, b, ha, -⟩
  have hi : min a 0 - 1 ≠ 0 := by omega
  have hex := (unboundedComplex E K Ω).exactAt_of_isGE a (min a 0 - 1) (by omega)
  have hz : IsZero ((unboundedComplex E K Ω).X (min a 0 - 1)) :=
    hex.isZero_of_both_zeros rfl rfl
  rw [unboundedComplex_X_ne hi] at hz
  exact not_isZero_trivialRep 1 hz

/-- `ε` of the unbounded complex is `det(-F | E)⁻¹ = -1`: every term of nonzero degree has
`det(-F | E²) = 1`, so the product has finite support. -/
theorem epsilonFactor_unboundedComplex : epsilonFactor (unboundedComplex E K Ω) = -1 := by
  rw [epsilonFactor, finprod_eq_single _ 0 fun i hi => ?_]
  · rw [unboundedComplex_X_zero, det_neg_trivialRep]
    simp
  · rw [unboundedComplex_X_ne hi, det_neg_trivialRep]
    simp

omit [Fintype K] [Algebra.IsAlgebraic K Ω] in
/-- The conductor of the unbounded complex is `0`, Mathlib's junk value: every term is
nonzero, so the Euler characteristic is a `finsum` with infinite support. -/
theorem conductor_unboundedComplex : conductor (unboundedComplex E K Ω) = 0 := by
  rw [conductor, FDRep.eulerChar, GradedObject.eulerChar, finsum_of_infinite_support, neg_zero]
  refine Set.infinite_univ.mono fun i _ => ?_
  refine mul_ne_zero (Units.ne_zero _) ?_
  by_cases hi : i = 0
  · subst hi
    rw [unboundedComplex_X_zero]
    simp
  · rw [unboundedComplex_X_ne hi]
    simp

/-- At `K = F₂`, `Ω = F̄₂`, coefficients `ℂ`: the source's Galois group and coefficients, with a
complex outside `D^b`. It is not cohomologically bounded. -/
theorem not_bounded_F2 :
    ¬ ∃ a b : ℤ, (unboundedComplex ℂ (ZMod 2) (AlgebraicClosure (ZMod 2))).IsGE a ∧
      (unboundedComplex ℂ (ZMod 2) (AlgebraicClosure (ZMod 2))).IsLE b :=
  not_bounded

/-- At `K = F₂`, `Ω = F̄₂`, coefficients `ℂ`: `ε = -1` on the complex outside `D^b`. -/
theorem epsilonFactor_unboundedComplex_F2 :
    epsilonFactor (unboundedComplex ℂ (ZMod 2) (AlgebraicClosure (ZMod 2))) = -1 :=
  epsilonFactor_unboundedComplex

/-- At `K = F₂`, `Ω = F̄₂`, coefficients `ℂ`: the conductor is the junk value `0` on the complex
outside `D^b`. -/
theorem conductor_unboundedComplex_F2 :
    conductor (unboundedComplex ℂ (ZMod 2) (AlgebraicClosure (ZMod 2))) = 0 :=
  conductor_unboundedComplex

end EpsilonFactorWidening
