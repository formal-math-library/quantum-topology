import Canon.Lemmas.RingTheory.FreeAlgebraWords
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of the free algebra

The homogeneous parts `FreeAlgebra.gradedPart R X d` of the free algebra, the spans of the words
of length `d`, form a grading of the algebra: every noncommutative polynomial is in a unique way
a sum of homogeneous ones.
-/

namespace FreeAlgebra

variable (R : Type*) [CommSemiring R] (X : Type*)

/-- The product of a combination of variables and a homogeneous polynomial of degree `i` is
homogeneous of degree `i + 1`. -/
theorem mul_mem_gradedPart_succ {m x : FreeAlgebra R X}
    (hm : m ∈ Submodule.span R (Set.range (ι R))) {i : ℕ} (hx : x ∈ gradedPart R X i) :
    m * x ∈ gradedPart R X (i + 1) := by
  rw [gradedPart, pow_succ']
  exact Submodule.mul_mem_mul hm hx

/-- The algebra map from the free algebra to the direct sum of its homogeneous parts that sends
each variable to itself, in degree `1`. -/
noncomputable def toGradedParts :
    FreeAlgebra R X →ₐ[R] DirectSum ℕ fun d => gradedPart R X d :=
  lift R fun x =>
    DirectSum.of (fun d => gradedPart R X d) 1
      ⟨ι R x, by rw [gradedPart, pow_one]; exact Submodule.subset_span ⟨x, rfl⟩⟩

/-- The map `toGradedParts` sends a homogeneous polynomial to itself, in its degree. -/
theorem toGradedParts_apply_of_mem {i : ℕ} {x : FreeAlgebra R X} (hx : x ∈ gradedPart R X i) :
    toGradedParts R X x = DirectSum.of (fun d => gradedPart R X d) i ⟨x, hx⟩ := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgHom.commutes, DirectSum.algebraMap_apply]
    rfl
  | add x y i hx hy ihx ihy =>
    rw [map_add, ihx, ihy, ← map_add]
    rfl
  | mem_mul m hm i x hx ih =>
    have key : ∀ m ∈ Submodule.span R (Set.range (ι R)),
        ∀ h : m * x ∈ gradedPart R X (i + 1),
          toGradedParts R X (m * x) =
            DirectSum.of (fun d => gradedPart R X d) (i + 1) ⟨m * x, h⟩ := by
      intro m hm
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨y, rfl⟩ := hy
        intro h
        rw [map_mul, ih, toGradedParts, lift_ι_apply, DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)
      | zero =>
        intro h
        have e : (⟨0 * x, h⟩ : gradedPart R X (i + 1)) = 0 := Subtype.ext (zero_mul x)
        rw [e, map_zero, zero_mul, map_zero]
      | add m₁ m₂ h₁ h₂ ih₁ ih₂ =>
        intro h
        have e : (⟨(m₁ + m₂) * x, h⟩ : gradedPart R X (i + 1)) =
            ⟨m₁ * x, mul_mem_gradedPart_succ R X h₁ hx⟩ +
              ⟨m₂ * x, mul_mem_gradedPart_succ R X h₂ hx⟩ :=
          Subtype.ext (add_mul m₁ m₂ x)
        rw [e, map_add, ← ih₁, ← ih₂, ← map_add, add_mul]
      | smul r m hm ihm =>
        intro h
        have e : (⟨r • m * x, h⟩ : gradedPart R X (i + 1)) =
            r • ⟨m * x, mul_mem_gradedPart_succ R X hm hx⟩ :=
          Subtype.ext (smul_mul_assoc r m x)
        rw [e, DirectSum.of_smul, ← ihm, ← map_smul, smul_mul_assoc]
    exact key m hm _

/-- The homogeneous parts of the free algebra form a grading. -/
noncomputable instance gradedPart.gradedAlgebra : GradedAlgebra (gradedPart R X) :=
  GradedAlgebra.ofAlgHom (gradedPart R X) (toGradedParts R X)
    (by
      ext x
      simp [toGradedParts, DirectSum.coeAlgHom_of])
    fun _ x => toGradedParts_apply_of_mem R X x.2

end FreeAlgebra
