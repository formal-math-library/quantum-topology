/-
The cohomology of degree zero of a one-point space, its square form, and the fundamental cycle of
a point.
-/
import Canon.Manifold.FundamentalCycle
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.SingularSet.Basic
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The intersection form of a point

Lemmas for the signature of a manifold of dimension zero.

* `QuadraticForm.sigPos_sub_sigNeg_of_posDef`: a positive definite real quadratic form has as
  many positive squares as the dimension, and no negative square.
* `AlgebraicTopology.cochainCup_zero_zero_apply`: on a space with at most one point the cup
  product of cochains of degree zero is the product of values.
* `AlgebraicTopology.exists_quadraticForm_mk_eq_mul_self`: the square of the value on a singular
  simplex of dimension zero is a quadratic form on the relative cohomology of degree zero.
* `AlgebraicTopology.sigPos_sub_sigNeg_eq_one_of_subsingleton`: on a one-point space, relative
  to the empty set, this form has one positive square and no negative square.
* `Manifold.isFundamentalCycle_single_of_subsingleton`: on a one-point manifold oriented by its
  empty basis, the point is a fundamental cycle.
-/

open Module CategoryTheory Simplicial Opposite

namespace QuadraticForm

/-- A positive definite quadratic form on a real vector space of finite dimension has as many
positive squares as the dimension, and no negative square. -/
theorem sigPos_sub_sigNeg_of_posDef {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V} (hQ : Q.PosDef) :
    (sigPos Q : ℤ) - (sigNeg Q : ℤ) = finrank ℝ V := by
  have h1 : finrank ℝ V ≤ sigPos Q := by
    have hT : (Q.restrict (⊤ : Submodule ℝ V)).PosDef := fun x hx =>
      hQ x.1 fun h0 => hx (Subtype.ext h0)
    have h := le_sigPos_of_posDef Q hT
    rwa [finrank_top] at h
  have h2 : sigPos Q ≤ finrank ℝ V := sigPos_le_finrank Q
  have h3 : sigNeg Q = 0 := by
    have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q)
      (V := (⊤ : Submodule ℝ V)) fun x _ => by
        rw [neg_apply, neg_nonpos]
        exact hQ.nonneg x
    rw [finrank_top, sigPos_neg] at h
    omega
  rw [h3]
  push_cast
  omega

end QuadraticForm

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X] {S : Set X}

/-- On a space with at most one point, the cup product of two cochains of degree zero takes the
product of their values. -/
theorem cochainCup_zero_zero_apply [Subsingleton X] (φ ψ : singularCochain X ℝ 0)
    (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    cochainCup (LinearMap.mul ℝ ℝ) 0 0 φ ψ p = φ p * ψ p := by
  have hsub := TopCat.subsingleton_toSSet_obj (X := X) (op ⦋0⦌)
  rw [cochainCup_apply,
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 (0 + 0)).op p) p,
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 0 (0 + 0)).op p) p]
  rfl

/-- The value on a singular simplex of dimension zero, as a linear form on the relative
cohomology of degree zero. -/
noncomputable def relativeCohomologyZeroEval (S : Set X)
    (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) : relativeCohomology ℝ X ℝ S 0 →ₗ[ℝ] ℝ :=
  Submodule.liftQ _ ((LinearMap.proj p).comp (relativeCocycles ℝ X ℝ S 0).subtype) (by
    intro φ hφ
    have h0 : φ.1 = 0 := (Submodule.mem_bot ℝ).1 hφ
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, h0]
    rfl)

theorem relativeCohomologyZeroEval_mk (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌)
    (φ : relativeCocycles ℝ X ℝ S 0) :
    relativeCohomologyZeroEval S p (Submodule.Quotient.mk φ) = φ.1 p :=
  rfl

/-- On a one-point space, a class of degree zero is determined by its value at the point. -/
theorem relativeCohomologyZeroEval_injective [Subsingleton X]
    (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    Function.Injective (relativeCohomologyZeroEval S p) := by
  have hsub := TopCat.subsingleton_toSSet_obj (X := X) (op ⦋0⦌)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relativeCohomologyZeroEval_mk] at hx
  have h0 : φ = 0 := Subtype.ext (funext fun σ => by
    rw [Subsingleton.elim σ p]
    exact hx)
  rw [h0, Submodule.Quotient.mk_zero]

/-- The square of the value on a singular simplex of dimension zero is a quadratic form on the
relative cohomology of degree zero. -/
theorem exists_quadraticForm_mk_eq_mul_self (S : Set X)
    (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    ∃ Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S 0),
      ∀ φ : relativeCocycles ℝ X ℝ S 0, Q (Submodule.Quotient.mk φ) = φ.1 p * φ.1 p :=
  ⟨LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul ℝ ℝ).compl₁₂ (relativeCohomologyZeroEval S p)
      (relativeCohomologyZeroEval S p)), fun _ => rfl⟩

/-- On a one-point space, relative to the empty set, the cohomology of degree zero is a line,
and a quadratic form on it whose value on the class of a cochain is the square of the value of
the cochain has one positive square and no negative square. -/
theorem sigPos_sub_sigNeg_eq_one_of_subsingleton [Subsingleton X] (hS : S = ∅)
    (p : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌)
    (Q : QuadraticForm ℝ (relativeCohomology ℝ X ℝ S 0))
    (hQ : ∀ φ : relativeCocycles ℝ X ℝ S 0, Q (Submodule.Quotient.mk φ) = φ.1 p * φ.1 p) :
    (sigPos Q : ℤ) - (sigNeg Q : ℤ) = 1 := by
  have hinj := relativeCohomologyZeroEval_injective (S := S) p
  have hfin : FiniteDimensional ℝ (relativeCohomology ℝ X ℝ S 0) :=
    FiniteDimensional.of_injective _ hinj
  have hle : finrank ℝ (relativeCohomology ℝ X ℝ S 0) ≤ 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [finrank_self] at h
  have hone : (fun _ => (1 : ℝ) : singularCochain X ℝ 0) ∈ relativeCocycles ℝ X ℝ S 0 := by
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_eq_zero_iff]
      intro σ hσ
      have h := hσ (stdSimplex.vertex 0)
      rw [hS] at h
      exact absurd h (Set.notMem_empty _)
    · rw [mem_singularCocycles]
      funext σ
      rw [singularCoboundary_apply_of_subsingleton]
      simp
  have hge : 0 < finrank ℝ (relativeCohomology ℝ X ℝ S 0) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨Submodule.Quotient.mk ⟨_, hone⟩, fun h => ?_⟩
    have h1 := congrArg (relativeCohomologyZeroEval S p) h
    rw [relativeCohomologyZeroEval_mk, map_zero] at h1
    exact one_ne_zero h1
  have hpos : Q.PosDef := by
    intro x hx
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hQ]
    have hne : φ.1 p ≠ 0 := fun h0 =>
      hx (hinj (by rw [relativeCohomologyZeroEval_mk, h0, map_zero]))
    exact mul_self_pos.2 hne
  rw [QuadraticForm.sigPos_sub_sigNeg_of_posDef hpos]
  have h1 : finrank ℝ (relativeCohomology ℝ X ℝ S 0) = 1 := by omega
  rw [h1]
  rfl

end AlgebraicTopology

namespace Manifold

open AlgebraicTopology

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]

/-- On a one-point manifold, oriented by its empty basis, the point with coefficient `1` is a
fundamental cycle. -/
theorem isFundamentalCycle_single_of_subsingleton (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (p : (TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌) :
    IsFundamentalCycle (Orientation.ofModel 𝓘(ℝ, E) b.orientation) (Finsupp.single p 1) := by
  have hfin : finrank ℝ E = 0 := finrank_zero_of_subsingleton
  refine ⟨hfin, Submodule.zero_mem _, fun x _ => ?_⟩
  refine ⟨fun _ => 0, b, ⟨fun _ => 1, by simp [stdSimplex]⟩, p, 0, 0, 1,
    fun i => absurd i.2 (by omega), Or.inl ⟨rfl, rfl⟩, fun _ => zero_lt_one,
    Subsingleton.elim _ _, fun t => ⟨by simp [chartAt_self_eq], Subsingleton.elim _ _⟩,
    Submodule.zero_mem _, by simp⟩

end Manifold
