/-
Traces of semilinear endomorphisms of projective modules over a ring with an endomorphism.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Twisted traces

Lemmas only: an endomorphism `φ` of a finite projective module over a ring `A`, semilinear for an
endomorphism `θ` of `A`, has a trace in the quotient of `A` by the elements `θ a * b - b * a`.

## Main definitions

* `StatementNotions.GenusOne.twistedCommutators`: the span of the elements `θ a * b - b * a`.
* `StatementNotions.GenusOne.twistedTrace`: the trace of a semilinear endomorphism.

## Main results

* `StatementNotions.GenusOne.twistedTrace_eq`: the trace by a dual basis.
* `StatementNotions.GenusOne.twistedTrace_comp_comm`: **the trace is cyclic.**
* `StatementNotions.GenusOne.twistedTrace_eq_of_homotopy`: the trace on a complex is the trace on a
  homotopy retract.
-/

namespace StatementNotions.GenusOne

variable (S : Type*) {A : Type*} [CommRing S] [Ring A] [Algebra S A]

/-- The span of the twisted commutators `θ a * b - b * a`. -/
def twistedCommutators (θ : A →+* A) : Submodule S A :=
  Submodule.span S (Set.range fun p : A × A => θ p.1 * p.2 - p.2 * p.1)

theorem mkQ_mul_comm (θ : A →+* A) (a b : A) :
    (twistedCommutators S θ).mkQ (θ a * b) = (twistedCommutators S θ).mkQ (b * a) := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨(a, b), rfl⟩

variable (θ : A →+* A) {P Q : Type*} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]

/-- The sum that gives the trace by a dual basis is cyclic. -/
theorem mkQ_sum_comp_comm {ι κ : Type*} [Fintype ι] [Fintype κ] {x : ι → P}
    {f : ι → P →ₗ[A] A} (hx : ∀ p, ∑ j, f j p • x j = p) {y : κ → Q} {g : κ → Q →ₗ[A] A}
    (hy : ∀ q, ∑ k, g k q • y k = q) (φ : P →ₛₗ[θ] Q) (ψ : Q →ₗ[A] P) :
    (twistedCommutators S θ).mkQ (∑ j, f j (ψ (φ (x j)))) =
      (twistedCommutators S θ).mkQ (∑ k, g k (φ (ψ (y k)))) := by
  have h₁ : ∀ j, f j (ψ (φ (x j))) = ∑ k, g k (φ (x j)) * f j (ψ (y k)) := fun j => by
    conv_lhs => rw [← hy (φ (x j))]
    simp
  have h₂ : ∀ k, g k (φ (ψ (y k))) = ∑ j, θ (f j (ψ (y k))) * g k (φ (x j)) := fun k => by
    conv_lhs => rw [← hx (ψ (y k))]
    simp
  simp_rw [h₁, h₂, map_sum, mkQ_mul_comm]
  exact Finset.sum_comm

/-- A module with a finite dual basis is finite and projective. -/
theorem finite_projective_of_dualBasis {ι : Type*} [Fintype ι] {x : ι → P} {f : ι → P →ₗ[A] A}
    (hx : ∀ p, ∑ j, f j p • x j = p) : Module.Finite A P ∧ Module.Projective A P := by
  have h : (Fintype.linearCombination A x).comp (LinearMap.pi f) = .id :=
    LinearMap.ext fun p => by simpa [Fintype.linearCombination_apply] using hx p
  exact ⟨.of_surjective _ (LinearMap.surjective_of_comp_eq_id _ _ h), .of_split _ _ h⟩

variable [Module.Finite A P] [Module.Projective A P] [Module.Finite A Q] [Module.Projective A Q]

variable (A P) in
/-- A finite projective module has a finite dual basis. -/
theorem exists_dualBasis : ∃ (n : ℕ) (x : Fin n → P) (f : Fin n → P →ₗ[A] A),
    ∀ p, ∑ j, f j p • x j = p := by
  obtain ⟨n, s, i, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective A P
  refine ⟨n, fun j => s (Pi.single j 1), fun j => LinearMap.proj j ∘ₗ i, fun p => ?_⟩
  conv_rhs => rw [← LinearMap.id_apply (R := A) p, ← h, LinearMap.comp_apply,
    ← LinearMap.sum_single_apply _ (i p)]
  simp [← map_smul, ← Pi.single_smul]

variable [Module S P] [IsScalarTower S A P]

/-- The trace of a semilinear endomorphism of a finite projective module. -/
noncomputable def twistedTrace : (P →ₛₗ[θ] P) →ₗ[S] A ⧸ twistedCommutators S θ where
  toFun φ := (twistedCommutators S θ).mkQ (∑ j,
    (exists_dualBasis A P).choose_spec.choose_spec.choose j
      (φ ((exists_dualBasis A P).choose_spec.choose j)))
  map_add' φ ψ := by simp only [LinearMap.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' s φ := by
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.map_smul_of_tower,
      ← Finset.smul_sum]

/-- The trace can be computed by any dual basis. -/
theorem twistedTrace_eq {ι : Type*} [Fintype ι] {x : ι → P} {f : ι → P →ₗ[A] A}
    (hx : ∀ p, ∑ j, f j p • x j = p) (φ : P →ₛₗ[θ] P) :
    twistedTrace S θ φ = (twistedCommutators S θ).mkQ (∑ j, f j (φ (x j))) :=
  mkQ_sum_comp_comm S θ (exists_dualBasis A P).choose_spec.choose_spec.choose_spec hx φ .id

variable [Module S Q] [IsScalarTower S A Q]

/-- **The trace is cyclic.** -/
theorem twistedTrace_comp_comm (φ : P →ₛₗ[θ] Q) (ψ : Q →ₗ[A] P) :
    twistedTrace S θ (ψ.comp φ) = twistedTrace S θ (φ.comp ψ) :=
  mkQ_sum_comp_comm S θ (exists_dualBasis A P).choose_spec.choose_spec.choose_spec
    (exists_dualBasis A Q).choose_spec.choose_spec.choose_spec φ ψ

/-- If `φ` anticommutes with the differential `d` of `P`, and if `h` is a homotopy between the
identity of `P` and a retraction to `Q`, then the trace of `φ` is its trace on `Q`. -/
theorem twistedTrace_eq_of_homotopy (φ : P →ₛₗ[θ] P) (d h : P →ₗ[A] P)
    (hφ : φ.comp d = -(d.comp φ)) (i : Q →ₗ[A] P) (r : P →ₗ[A] Q)
    (hh : ∀ p, p = i (r p) + d (h p) + h (d p)) :
    twistedTrace S θ φ = twistedTrace S θ ((r.comp φ).comp i) := by
  have h₁ : φ = (φ.comp i).comp r + (φ.comp d).comp h + (φ.comp h).comp d :=
    LinearMap.ext fun p => by
      conv_lhs => rw [hh p]
      simp
  have h₂ : twistedTrace S θ ((φ.comp h).comp d) = -twistedTrace S θ ((φ.comp d).comp h) := by
    rw [← twistedTrace_comp_comm, ← map_neg, hφ]
    exact congrArg _ (LinearMap.ext fun p => by simp)
  conv_lhs => rw [h₁]
  rw [map_add, map_add, h₂, add_neg_cancel_right, ← twistedTrace_comp_comm]
  rfl

end StatementNotions.GenusOne
