import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Contravariant functors on filtrations

Let an object of a triangulated category have a finite filtration. A class of objects that is closed
under subobjects and extensions contains the value of a contravariant homological functor on the
object, if it contains all quotients of its values on the graded pieces.

## Main results

* `WebsterWilliamson.IsGradedComplex.prop_obj_op`
-/

open CategoryTheory Limits Opposite Pretriangulated

namespace WebsterWilliamson

variable {A : Type*} [Category* A] [Abelian A] {P : ObjectProperty A} [P.IsClosedUnderSubobjects]
  [P.IsClosedUnderExtensions]

/-- The middle term of an exact sequence, if the class contains the quotients of the first term. -/
theorem prop_of_exact {T : ShortComplex A} (hT : T.Exact)
    (h₁ : ∀ {Y : A} (g : T.X₁ ⟶ Y) [Epi g], P Y) (h₃ : P T.X₃) : P T.X₂ := by
  have := T.exact_iff_epi_kernel_lift.1 hT
  exact P.prop_X₂_of_shortExact (S := .mk _ _ (cokernel.condition (kernel.ι T.g)))
    { exact := ShortComplex.exact_cokernel _ } (h₁ (kernel.lift T.g T.f T.zero))
      (P.prop_of_mono (Abelian.factorThruCoimage T.g) h₃)

/-- The values of a contravariant homological functor on an object with a filtration. -/
theorem IsGradedComplex.prop_obj_op {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {E : C}
    {K : CochainComplex C ℤ} (h : IsGradedComplex E K) (H : Cᵒᵖ ⥤ A) [H.rightOp.IsHomological]
    (hK : ∀ p {Y : A} (g : H.obj (op ((K.X p)⟦-p⟧)) ⟶ Y) [Epi g], P Y) : P (H.obj (op E)) := by
  obtain ⟨T, i, g, δ, hT, -, a, b, -, hb, ⟨e⟩⟩ := h
  have : P.ContainsZero := ⟨_, isZero_zero A, hK 0 0⟩
  have h₀ (p : ℤ) (hp : p ≥ b) : P (H.obj (op (T p))) :=
    P.prop_of_isZero (H.rightOp.map_isZero (hb p hp)).unop
  have key (p : ℤ) : P (H.obj (op (T p))) := by
    obtain h | h := le_total b p
    · exact h₀ p h
    · induction p, h using Int.leInductionDown with
      | base => exact h₀ b le_rfl
      | pred p _ hp =>
        exact prop_of_exact (H.rightOp.map_distinguished_exact _ (hT (p - 1))).unop (hK _)
          (by simpa using hp)
  exact P.prop_of_iso (H.mapIso e.symm.op) (key a)

end WebsterWilliamson
