import Canon.LieSuper.Metrized
import Canon.Lemmas.ComparisonTheorems.BasicClassical.EvenPart
import Canon.Lemmas.LieSuper.QTwo
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# The queer Lie superalgebra `psq(3)` carries no even invariant form

The even part of the simple Lie superalgebra `psq(3)` is the simple Lie algebra `sl(3)`, and its
odd part is the adjoint representation.  An invariant form on `sl(3)` that is antisymmetric is
zero, so no non-degenerate even supersymmetric form on `psq(3)` is invariant.

## Main results

* `ComparisonTheorems.BasicClassical.psq_not_isMetrized`
* `ComparisonTheorems.BasicClassical.hasCentralRadical_psq`
-/

namespace ComparisonTheorems.BasicClassical

open LieSuperalgebraB Matrix LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type*} [Field F]

/-- The elementary matrix with the entry `1` at the place `(i, j)` off the diagonal, as an element
of `sl(3)`. -/
def elementary (F : Type*) [Field F] (i j : Fin 3) (hij : i ≠ j) : sl (Fin 3) F :=
  ⟨single i j 1, trace_single_eq_of_ne i j (1 : F) hij⟩

/-- The diagonal matrix with entries `1`, `-1`, `0`, as an element of `sl(3)`. -/
def coroot (F : Type*) [Field F] : sl (Fin 3) F :=
  ⟨diagonal ![1, -1, 0], by
    change (diagonal ![(1 : F), -1, 0]).trace = 0
    simp [Matrix.trace, Fin.sum_univ_three]⟩

/-- The diagonal matrix with entries `1`, `-1`, `0` acts on an elementary matrix by the difference
of two of its entries. -/
theorem coroot_lie_elementary (i j : Fin 3) (hij : i ≠ j) :
    ⁅coroot F, elementary F i j hij⁆ =
      ((![1, -1, 0] : Fin 3 → F) i - (![1, -1, 0] : Fin 3 → F) j) • elementary F i j hij := by
  refine Subtype.ext ?_
  rw [sl_bracket]
  ext a b
  simp only [coroot, elementary, Matrix.sub_apply, diagonal_mul, mul_diagonal, SetLike.val_smul,
    Matrix.smul_apply, single_apply, smul_eq_mul]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- The bracket of the elementary matrix at `(0, 1)` with a matrix. -/
theorem elementary_lie (Z : sl (Fin 3) F) :
    ⁅elementary F 0 1 (by decide), Z⁆ = Z.1 1 0 • coroot F +
      (Z.1 1 1 - Z.1 0 0) • elementary F 0 1 (by decide) + Z.1 1 2 • elementary F 0 2 (by decide) -
      Z.1 2 0 • elementary F 2 1 (by decide) := by
  refine Subtype.ext ?_
  rw [sl_bracket]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [coroot, elementary, Matrix.mul_apply, single_apply]

variable [CharZero F]

/-- The even part of `psq(3)` is the Lie algebra `sl(3)`, so it is reductive. -/
theorem hasCentralRadical_psq : LieAlgebra.HasCentralRadical F ((psq F).part 0) := by
  have hs : LieAlgebra.IsSimple F (sl (Fin 3) F) := by
    refine ⟨fun I => ?_, fun hab => ?_⟩
    · rcases eq_bot_or_eq_top_of_lie_mem F (I : Submodule F (sl (Fin 3) F))
        (fun a n hn => I.lie_mem hn) with h | h
      · exact Or.inl ((LieSubmodule.toSubmodule_eq_bot I).1 h)
      · exact Or.inr ((LieSubmodule.toSubmodule_eq_top I).1 h)
    · have h := hab.trivial (coroot F) (elementary F 0 1 (by decide))
      rw [coroot_lie_elementary] at h
      have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
      simp [elementary] at h01
  let e : sl (Fin 3) F ≃ₗ⁅F⁆ (psq F).part 0 :=
    { toFun := fun A => ⟨(A, 0), (mem_psq_part_zero F).2 rfl⟩
      map_add' := fun A A' => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c A => Subtype.ext (Prod.ext rfl (smul_zero c).symm)
      map_lie' := fun {A A'} => Subtype.ext (by
        change _ = (psq F).bracket (A, 0) (A', 0)
        rw [psq_bracket]
        simp)
      invFun := fun x => x.1.1
      left_inv := fun A => rfl
      right_inv := fun x => Subtype.ext (Prod.ext rfl ((mem_psq_part_zero F).1 x.2).symm) }
  exact hasCentralRadical_of_lieEquiv e (LieAlgebra.hasCentralRadical_of_radical_le F _ (by simp))

/-- The Lie superalgebra `psq(3)` carries no non-degenerate even supersymmetric invariant form. -/
theorem psq_not_isMetrized (B : LinearMap.BilinForm F (sl (Fin 3) F × sl (Fin 3) F)) :
    ¬(psq F).IsMetrized B := by
  intro h
  have hodd : ∀ Y : sl (Fin 3) F, ((0 : sl (Fin 3) F), Y) ∈ (psq F).part 1 :=
    fun Y => (mem_psq_part_one F).2 rfl
  let b : LinearMap.BilinForm F (sl (Fin 3) F) :=
    B.compl₁₂ (LinearMap.inr F _ _) (LinearMap.inr F _ _)
  have hb : ∀ Y Z, b Y Z = B (0, Y) (0, Z) := fun Y Z => rfl
  have hanti : ∀ Y Z, b Y Z = -b Z Y := by
    intro Y Z
    have := h.supersymmetric 1 1 _ _ (hodd Y) (hodd Z)
    rw [hb, hb, this]
    simp [ZMod.val_one]
  have hinv : ∀ A Y Z : sl (Fin 3) F, b ⁅A, Y⁆ Z = -b Y ⁅A, Z⁆ := by
    intro A Y Z
    have h1 := h.invariant (0, Y) (A, 0) (0, Z)
    rw [psq_bracket, psq_bracket] at h1
    simp only [map_zero, LinearMap.zero_apply, add_zero, zero_lie, lie_zero, zero_sub,
      sub_zero] at h1
    have h2 : ((0 : sl (Fin 3) F), -⁅A, Y⁆) = -((0 : sl (Fin 3) F), ⁅A, Y⁆) := by simp
    rw [h2, map_neg, LinearMap.neg_apply] at h1
    rw [hb, hb, ← h1, neg_neg]
  -- the coroot is orthogonal to itself and to the elementary matrices
  have h0 : b (coroot F) (coroot F) = 0 := self_eq_neg.1 (hanti _ _)
  have h1 : ∀ (i j : Fin 3) (hij : i ≠ j), (![1, -1, 0] : Fin 3 → F) i -
      (![1, -1, 0] : Fin 3 → F) j ≠ 0 → b (coroot F) (elementary F i j hij) = 0 := by
    intro i j hij hc
    have h2 := hinv (coroot F) (coroot F) (elementary F i j hij)
    rw [lie_self, map_zero, LinearMap.zero_apply, coroot_lie_elementary, map_smul, smul_eq_mul,
      eq_comm, neg_eq_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left hc
  have h01 : (![1, -1, 0] : Fin 3 → F) 0 - (![1, -1, 0] : Fin 3 → F) 1 ≠ 0 := by norm_num
  have h02 : (![1, -1, 0] : Fin 3 → F) 0 - (![1, -1, 0] : Fin 3 → F) 2 ≠ 0 := by simp
  have h21 : (![1, -1, 0] : Fin 3 → F) 2 - (![1, -1, 0] : Fin 3 → F) 1 ≠ 0 := by simp
  -- so the elementary matrix at `(0, 1)` is orthogonal to everything
  have h2 : ∀ Z, b (elementary F 0 1 (by decide)) Z = 0 := by
    intro Z
    have h3 := hinv (elementary F 0 1 (by decide)) (coroot F) Z
    rw [← lie_skew, coroot_lie_elementary, elementary_lie] at h3
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_add, map_sub, h0,
      h1 0 1 _ h01, h1 0 2 _ h02, h1 2 1 _ h21, smul_zero, add_zero, sub_zero, neg_zero,
      neg_eq_zero] at h3
    exact (smul_eq_zero.1 h3).resolve_left h01
  have h3 : ((0 : sl (Fin 3) F), elementary F 0 1 (by decide)) = 0 := by
    refine h.nondegenerate.1 _ fun z => ?_
    have hz : z = (z.1, 0) + (0, z.2) := by simp
    rw [hz, map_add, (h.even (z.1, 0) ((mem_psq_part_zero F).2 rfl) _ (hodd _)).2, zero_add]
    exact h2 z.2
  have h4 := congrFun (congrFun (congrArg (fun x => (x.2 : Matrix (Fin 3) (Fin 3) F)) h3) 0) 1
  simp [elementary] at h4

end ComparisonTheorems.BasicClassical
