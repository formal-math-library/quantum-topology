import Canon.Other.Proofs.Skein.GroupSkeinAlgebra
import Canon.Other.Proofs.CharacterVariety.Representation
import Mathlib.Tactic.LinearCombination

/-!
# Relations in the skein algebra of a group and its map to the character ring

The generators satisfy `[g⁻¹] = [g]`, `[gh] = [hg]` and the multilinear Cayley–Hamilton identity
of two-by-two matrices. `toCharacterRing` sends `[g]` to the trace of the universal representation
at `g`.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety.GroupSkein

open GroupSkeinAlgebra MvPolynomial

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

theorem gen_one : gen R (1 : G) = 2 :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (Ideal.subset_span (Set.mem_insert _ _))

theorem gen_mul_gen (g h : G) : gen R g * gen R h = gen R (g * h) + gen R (g * h⁻¹) := by
  show Ideal.Quotient.mk (Ideal.span (groupSkeinRelations R G)) (X g * X h) =
    Ideal.Quotient.mk _ (X (g * h) + X (g * h⁻¹))
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨(g, h), by ring⟩)

theorem gen_inv (g : G) : gen R g⁻¹ = gen R g := by
  have h := gen_mul_gen (R := R) 1 g
  rw [gen_one, one_mul, one_mul] at h
  linear_combination -h

theorem gen_mul_comm (g h : G) : gen R (g * h) = gen R (h * g) := by
  have h₁ := gen_mul_gen (R := R) g h
  have h₂ := gen_mul_gen (R := R) h g
  have h₃ := gen_inv (R := R) (h * g⁻¹)
  simp only [mul_inv_rev, inv_inv] at h₃
  linear_combination h₂ - h₁ - h₃

theorem gen_mul_self (g : G) : gen R g * gen R g - gen R (g * g) = 2 := by
  have h := gen_mul_gen (R := R) g g
  rw [mul_inv_cancel, gen_one] at h
  linear_combination h

/-- The Cayley–Hamilton identity in three variables, read on traces. -/
theorem gen_cayleyHamilton (a b c : G) :
    gen R a * gen R b * gen R c - gen R (a * b) * gen R c - gen R (a * c) * gen R b -
        gen R a * gen R (b * c) + gen R (a * b * c) + gen R (a * c * b) = 0 := by
  have h₁ := gen_mul_gen (R := R) a b
  have h₃ := gen_mul_gen (R := R) a (b * c)
  have h₄ := gen_mul_gen (R := R) (a * c) b
  have h₅ := gen_mul_gen (R := R) (b⁻¹ * a) c
  have h₆ : gen R (b⁻¹ * a * c) = gen R (a * c * b⁻¹) := by
    rw [gen_mul_comm (a * c) b⁻¹, mul_assoc]
  have h₇ : gen R (b⁻¹ * a * c⁻¹) = gen R (a * (b * c)⁻¹) := by
    rw [mul_inv_rev, ← mul_assoc, gen_mul_comm (a * c⁻¹) b⁻¹, mul_assoc]
  have h₈ : gen R (b⁻¹ * a) = gen R (a * b⁻¹) := gen_mul_comm _ _
  rw [← mul_assoc a b c] at h₃
  rw [h₈, h₆, h₇] at h₅
  linear_combination (gen R c) * h₁ + h₅ - h₄ - h₃

/-- The homomorphism from the skein algebra of a group to its universal character ring that sends
`[g]` to the trace of the universal representation at `g`. -/
noncomputable def toCharacterRing (G : Type*) [Group G] :
    GroupSkeinAlgebra ℂ G →ₐ[ℂ] characterRing G :=
  Ideal.Quotient.liftₐ _ (aeval (traceElement G)) fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (aeval (traceElement G) :
      MvPolynomial G ℂ →ₐ[ℂ] characterRing G))).2 ?_ ha
    have htr : ∀ g h,
        (universalRepresentation G g).1.trace * (universalRepresentation G h).1.trace =
        (universalRepresentation G (g * h)).1.trace +
          (universalRepresentation G (g * h⁻¹)).1.trace := fun g h => by
      simp [map_mul, Matrix.SpecialLinearGroup.coe_inv, Matrix.trace_fin_two, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.adjugate_fin_two]
      ring
    rintro _ (rfl | ⟨⟨g, h⟩, rfl⟩)
    · refine Subtype.ext ?_
      have h1 : (universalRepresentation G 1).1.trace = 2 := by simp
      simp only [map_sub, aeval_X, map_ofNat, Subalgebra.coe_sub]
      exact sub_eq_zero.2 h1
    · refine Subtype.ext ?_
      simp only [map_sub, map_mul, aeval_X, Subalgebra.coe_sub, Subalgebra.coe_mul]
      exact (sub_sub _ _ _).trans (sub_eq_zero.2 (htr g h))

@[simp]
theorem toCharacterRing_gen (g : G) : toCharacterRing G (gen ℂ g) = traceElement G g :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X _ g)

end Canon.CharacterVariety.GroupSkein
