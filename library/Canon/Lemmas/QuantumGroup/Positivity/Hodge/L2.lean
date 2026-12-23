/-
The Hilbert spaces of global forms for a star operator.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Atlas
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FormBasic
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Stokes
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Square integrable forms

A star operator on the global forms of an atlas sends degree `k` to degree `2 d - k` and makes
`ε_k ∫ a (star b)`, `ε_k = (-1) ^ (k (k + 1) / 2)`, a positive semidefinite symmetric form.  The
completion for this form is the Hilbert space of square integrable forms of degree `k`, to which
bounded operators on global forms extend.

## Main definitions and results

* `HodgeRiemann.ChartAtlas.globalGr`: the global forms of one degree.
* `HodgeRiemann.HodgeStar`, `HodgeRiemann.HodgeStar.L2`: star operators and their Hilbert spaces.
* `HodgeRiemann.HodgeStar.extend`: extension of bounded operators.
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

namespace HodgeRiemann

namespace ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- The global forms of degree `k`. -/
def globalGr (k : ℕ) : Submodule ℝ (ι → (Fin d → ℂ) → Form d) :=
  X.globalForms.toSubmodule ⊓ gr k

variable {X}

theorem mul_mem_globalGr {k l : ℕ} {a b : ι → (Fin d → ℂ) → Form d} (ha : a ∈ X.globalGr k)
    (hb : b ∈ X.globalGr l) : a * b ∈ X.globalGr (k + l) :=
  ⟨X.globalForms.mul_mem ha.1 hb.1, fun σ z => Form.mul_mem_gr (ha.2 σ z) (hb.2 σ z)⟩

end ChartAtlas

/-- The sign `(-1) ^ (k (k + 1) / 2)`. -/
def hodgeSign (k : ℕ) : ℝ := (-1) ^ (k * (k + 1) / 2)

theorem hodgeSign_mul_self (k : ℕ) : hodgeSign k * hodgeSign k = 1 := by
  simp [hodgeSign, ← mul_pow]

/-- A star operator: it makes `ε_k ∫ a (star b)` symmetric and semidefinite. -/
structure HodgeStar {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d) where
  /-- The operator. -/
  star : (ι → (Fin d → ℂ) → Form d) →ₗ[ℝ] (ι → (Fin d → ℂ) → Form d)
  star_mem : ∀ k, ∀ a ∈ X.globalGr k, star a ∈ X.globalGr (2 * d - k)
  pairing_comm : ∀ k, ∀ a ∈ X.globalGr k, ∀ b ∈ X.globalGr k,
    X.integral (a * star b) = X.integral (b * star a)
  pairing_nonneg : ∀ k, ∀ a ∈ X.globalGr k, 0 ≤ hodgeSign k * X.integral (a * star a)

namespace HodgeStar

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (S : HodgeStar X)

/-- The global forms of degree `k` with the seminorm of the star operator. -/
@[nolint unusedArguments]
def Smooth (_ : HodgeStar X) (k : ℕ) : Type := X.globalGr k

instance (k : ℕ) : AddCommGroup (S.Smooth k) := inferInstanceAs (AddCommGroup (X.globalGr k))

instance (k : ℕ) : Module ℝ (S.Smooth k) := inferInstanceAs (Module ℝ (X.globalGr k))

/-- The global form underlying an element. -/
def toForm (k : ℕ) : S.Smooth k →ₗ[ℝ] (ι → (Fin d → ℂ) → Form d) := (X.globalGr k).subtype

theorem toForm_mem {k : ℕ} (a : S.Smooth k) : S.toForm k a ∈ X.globalGr k := Subtype.property a

theorem toForm_injective {k : ℕ} : Function.Injective (S.toForm k) := Subtype.val_injective

theorem mul_star_mem {k : ℕ} (a b : S.Smooth k) :
    S.toForm k a * S.star (S.toForm k b) ∈ X.globalForms :=
  X.globalForms.mul_mem (S.toForm_mem a).1 (S.star_mem k _ (S.toForm_mem b)).1

/-- The scalar product `ε_k ∫ a (star b)`. -/
@[instance_reducible]
def core (k : ℕ) : PreInnerProductSpace.Core ℝ (S.Smooth k) where
  inner a b := hodgeSign k * X.integral (S.toForm k a * S.star (S.toForm k b))
  conj_inner_symm a b := by
    simp [S.pairing_comm k _ (S.toForm_mem b) _ (S.toForm_mem a)]
  re_inner_nonneg a := S.pairing_nonneg k _ (S.toForm_mem a)
  add_left a b c := by
    rw [map_add, add_mul,
      X.integral_add (S.mul_star_mem a c) (S.mul_star_mem b c), mul_add]
  smul_left a b r := by
    rw [map_smul, smul_mul_assoc, X.integral_smul]
    simp [mul_left_comm]

instance (k : ℕ) : SeminormedAddCommGroup (S.Smooth k) :=
  letI := S.core k
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance (k : ℕ) : InnerProductSpace ℝ (S.Smooth k) := InnerProductSpace.ofCore (S.core k)

theorem inner_eq {k : ℕ} (a b : S.Smooth k) :
    ⟪a, b⟫_ℝ = hodgeSign k * X.integral (S.toForm k a * S.star (S.toForm k b)) :=
  rfl

/-- The Hilbert space of square integrable forms of degree `k`. -/
abbrev L2 (k : ℕ) : Type := UniformSpace.Completion (S.Smooth k)

/-- The inclusion of the global forms. -/
def incl (k : ℕ) : S.Smooth k →ₗ[ℝ] S.L2 k :=
  (UniformSpace.Completion.toComplL : S.Smooth k →L[ℝ] S.L2 k).toLinearMap

theorem inner_incl {k : ℕ} (a b : S.Smooth k) :
    ⟪S.incl k a, S.incl k b⟫_ℝ = hodgeSign k * X.integral (S.toForm k a * S.star (S.toForm k b)) :=
  (UniformSpace.Completion.inner_coe a b).trans (S.inner_eq a b)

/-- The extension of a bounded operator on global forms. -/
def extend {k l : ℕ} (F : S.Smooth k →ₗ[ℝ] S.Smooth l) {c : ℝ} (hF : ∀ a, ‖F a‖ ≤ c * ‖a‖) :
    S.L2 k →L[ℝ] S.L2 l :=
  (F.mkContinuous c hF).completion

theorem extend_incl {k l : ℕ} (F : S.Smooth k →ₗ[ℝ] S.Smooth l) {c : ℝ}
    (hF : ∀ a, ‖F a‖ ≤ c * ‖a‖) (a : S.Smooth k) :
    S.extend F hF (S.incl k a) = S.incl l (F a) :=
  ContinuousLinearMap.completion_apply_coe _ a

/-- A property of vectors that is closed and holds on global forms holds everywhere. -/
theorem induction {k : ℕ} {p : S.L2 k → Prop} (hp : IsClosed {h | p h})
    (h : ∀ a, p (S.incl k a)) (x : S.L2 k) : p x :=
  UniformSpace.Completion.induction_on x hp h

end HodgeStar

end HodgeRiemann
