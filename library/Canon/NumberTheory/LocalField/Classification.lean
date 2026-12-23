import Canon.NumberTheory.GlobalField.Place
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Ideal.Pointwise

open scoped Pointwise NumberField

/-- **Local field.** `K` with its topology is a nondiscrete locally compact Hausdorff topological
field: addition, multiplication and inversion on `K^×` are continuous, the topology is Hausdorff
and locally compact, and it is not discrete. So `ℝ`, `ℂ`, finite extensions of `ℚ_p` and `𝔽_q((t))`
are local fields; `ℚ` is not (not locally compact), and neither is a finite field (discrete).
Original citation: Poonen, Rational Points on Varieties, §1.1.2.
See more: Wikipedia, Local field; Sharifi, Algebraic Number Theory, Definition 5.5.2.
See more: Lenstra, Algorithms in algebraic number theory, Bull. AMS 26 (1992), §2.11, p. 221,
unnumbered.
See more: Lenstra, Algorithms in algebraic number theory, arXiv:math/9204234, §2.11; Li-Huerta, Local
Fields and Their Measures (Math 99r slides, 24 Sep 2020).
Original citation: Milne, Class Field Theory, Chapter I.
See more: Li-Huerta, Local Fields and Their Measures (Math 99r slides, 24 Sep 2020), remark before
'residue field is finite' Proposition; Sharifi, Algebraic Number Theory, Definition 5.5.2.
See more: Milne, Arithmetic Duality Theorems, Notations and Conventions, p. vii, prose.
See more: Sutherland, MIT 18.785 Number theory I, §1.1, unnumbered.
Catalogue: nt-def-local-field-2. -/
class IsLocalField (K : Type*) [Field K] [TopologicalSpace K] : Prop extends
    IsTopologicalDivisionRing K, T2Space K, LocallyCompactSpace K where
  /-- The topology of `K` is not discrete. -/
  not_discreteTopology : ¬ DiscreteTopology K

namespace IsLocalField

variable (K : Type*) [Field K] [TopologicalSpace K]

/-- An **archimedean local field**: a local field that is `ℝ` or `ℂ`, i.e. has a ring
isomorphism onto `ℝ` or onto `ℂ` that is a homeomorphism.
Original citation: Poonen, Rational Points on Varieties, §1.1.2.
See more: Wikipedia, Local field; Sharifi, Algebraic Number Theory, Definition 5.5.2.
Catalogue: nt-def-archimedean-place-nonarchimedean-place. -/
def IsArchimedean : Prop :=
  IsLocalField K ∧ ((∃ e : K ≃+* ℝ, IsHomeomorph e) ∨ ∃ e : K ≃+* ℂ, IsHomeomorph e)

/-- A **nonarchimedean local field**: a local field that is not archimedean (neither `ℝ` nor `ℂ`).
Original citation: Poonen, Rational Points on Varieties, §1.1.2.
See more: Wikipedia, Local field; Sharifi, Algebraic Number Theory, Definition 5.5.2.
Catalogue: nt-def-archimedean-place-nonarchimedean-place. -/
def IsNonarchimedean : Prop :=
  IsLocalField K ∧ ¬ IsArchimedean K

end IsLocalField

namespace AbsoluteValue.Place

variable {K : Type*} [Field K]

/-- The **completion `k_v`** of `k` at the place `v`: the completion of `k` for (the metric of) a
representative absolute value of `v`, with its `v`-adic topology; equivalent representatives give
the same uniform structure, so `k_v` does not depend on the choice up to isometry-after-scaling.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definition 5.3.13, Notation 6.1.2; Definition 13.2.1
(O_v); Sutherland, 18.785 Number theory I, lecture notes, 13.1; Sutherland, 18.785 Number theory I,
Lecture 13 (Fall 2025), 13.1.
See more: Milne, Arithmetic Duality Theorems, Notations and Conventions, p. vii, prose.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 4, prose, unnumbered.
See more: Stein, Algebraic Number Theory, a Computational Approach (2012), §18.1, prose before
Definition 18.1.5; Sutherland, 18.785 Number theory I, Lecture 13 (Fall 2025).
Original citation: Milne, Class Field Theory, Chapter V.
See more: Sharifi, Algebraic Number Theory, Definition 13.2.1; Definition 5.3.13; Sutherland, 18.785
Number theory I, Lecture 13 (Fall 2025); Sutherland, 18.785 Number theory I, lecture notes.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 154.
Catalogue: nt-def-completion-of-a-global-field-at-a-place. -/
abbrev Completion (w : Place K) : Type _ :=
  (Quotient.out (s := placeSetoid K) w).1.Completion

open scoped Classical in
/-- The ring **`O_v`** inside `k_v`: the valuation ring `{x ∈ k_v : ‖x‖ ≤ 1}` of `k_v` if `v`
is nonarchimedean, and `O_v = k_v` if `v` is archimedean.
Original citation: Poonen, Rational Points on Varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definition 5.3.13, Notation 6.1.2; Definition 13.2.1
(O_v); Sutherland, 18.785 Number theory I, lecture notes, 13.1; Sutherland, 18.785 Number theory I,
Lecture 13 (Fall 2025), 13.1.
See more: Milne, Arithmetic Duality Theorems, Notations and Conventions, p. vii, prose.
See more: Getz–Hahn, An Introduction to Automorphic Representations, p. 4, prose, unnumbered.
See more: Stein, Algebraic Number Theory, a Computational Approach (2012), §18.1, prose before
Definition 18.1.5; Sharifi, Algebraic Number Theory, Proposition 5.3.26.
Original citation: Milne, Class Field Theory, Chapter V.
See more: Sharifi, Algebraic Number Theory, Definition 13.2.1; Definition 5.3.13; Sutherland, 18.785
Number theory I, Lecture 13 (Fall 2025); Sutherland, 18.785 Number theory I, lecture notes.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §9, unnumbered, p. 154.
Catalogue: nt-def-completion-of-a-global-field-at-a-place. -/
noncomputable def completionIntegers (w : Place K) : Subring w.Completion :=
  if h : w.IsNonarchimedean then
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {a b} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) => by
        change ‖a * b‖ ≤ 1
        rw [norm_mul]
        exact mul_le_one₀ ha (norm_nonneg b) hb
      one_mem' := by
        change ‖(1 : w.Completion)‖ ≤ 1
        rw [norm_one]
      add_mem' := fun {a b} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) => by
        change ‖a + b‖ ≤ 1
        refine le_trans ?_ (max_le ha hb)
        refine UniformSpace.Completion.induction_on₂ (p := fun a b => ‖a + b‖ ≤ max ‖a‖ ‖b‖) a b
          (isClosed_le (by fun_prop) (by fun_prop)) fun x y => ?_
        rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
          UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
        exact h x.ofAbs y.ofAbs
      zero_mem' := by
        change ‖(0 : w.Completion)‖ ≤ 1
        rw [norm_zero]
        exact zero_le_one
      neg_mem' := fun {a} (ha : ‖a‖ ≤ 1) => by
        change ‖-a‖ ≤ 1
        rwa [norm_neg] }
  else ⊤

end AbsoluteValue.Place

namespace Ideal

variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]

/-- The **decomposition field** `L^{D(P)}` of a prime `P` of `𝓞_L` over `K`: the fixed field of
the decomposition group `D(P) = {σ ∈ Gal(L/K) | σ P = P}` (stabiliser of `P` for the action of
`Gal(L/K)` on the ideals of `𝓞_L`). For `L/K` Galois it satisfies Mathlib's characterising
predicate `IsDecompositionField K L P` (`Mathlib.NumberTheory.RamificationInertia.HilbertTheory`),
which names no intermediate field.
See more: Sutherland, 18.785 Number Theory I, Lecture 7 (Fall 2019), Proposition 7.12 (groups:
Definitions 7.7, 7.10); Sharifi, Algebraic Number Theory, 2.6.
Catalogue: nt-def-decomposition-field. -/
def decompositionField (P : Ideal (𝓞 L)) : IntermediateField K L :=
  IntermediateField.fixedField (MulAction.stabilizer (L ≃ₐ[K] L) P)

/-- The **inertia field** `L^{I(P)}` of a prime `P` of `𝓞_L` over `K`: the fixed field of the
inertia group `I(P) = {σ ∈ Gal(L/K) | σ x - x ∈ P for all x ∈ 𝓞_L}` (Mathlib's `Ideal.inertia`).
For `L/K` Galois it satisfies Mathlib's characterising predicate `IsInertiaField K L P`
(`Mathlib.NumberTheory.RamificationInertia.HilbertTheory`), which names no intermediate field.
See more: Sutherland, 18.785 Number Theory I, Lecture 7 (Fall 2019), Proposition 7.12 (groups:
Definitions 7.7, 7.10); Sharifi, Algebraic Number Theory, 2.6.
Catalogue: nt-def-inertia-field. -/
def inertiaField (P : Ideal (𝓞 L)) : IntermediateField K L :=
  IntermediateField.fixedField (P.inertia (L ≃ₐ[K] L))

end Ideal
