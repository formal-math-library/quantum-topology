/-
The mod 2 gradings of a module are the gradings by its involutions.
-/
import Canon.Manifold.SpinCovering
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Projection

/-!
# The mod 2 gradings of a module are the gradings by its involutions

When `2` is invertible, an involution `T` of a module `V` makes `V` the direct sum of its
eigenspaces for `1` and `-1`, and every decomposition of `V` into an even and an odd part comes from
exactly one involution, the grading automorphism.
-/

namespace Module.End

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The even vectors are those fixed by `T`, and the odd ones those that `T` sends to their
opposites. -/
theorem mem_involutionGrading_zero_and_one (T : Module.End K V) (v : V) :
    (v ∈ T.involutionGrading 0 ↔ T v = v) ∧ (v ∈ T.involutionGrading 1 ↔ T v = -v) :=
  ⟨by simp [involutionGrading],
    by simp [involutionGrading, show (1 : ZMod 2).val = 1 from rfl]⟩

/-- Two submodules form a mod 2 grading exactly when they are complementary. -/
theorem isInternal_zmodTwo_iff_isCompl (A : ZMod 2 → Submodule K V) :
    DirectSum.IsInternal A ↔ IsCompl (A 0) (A 1) :=
  DirectSum.isInternal_submodule_iff_isCompl A zero_ne_one
    (Set.eq_univ_of_forall (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide)).symm

/-- The grading by an endomorphism `T` is a grading of the whole module if and only if `T` is an
involution. -/
theorem isInternal_involutionGrading_iff [Invertible (2 : K)] (T : Module.End K V) :
    DirectSum.IsInternal T.involutionGrading ↔ T * T = 1 := by
  have h0 (v : V) := (mem_involutionGrading_zero_and_one T v).1
  have h1 (v : V) := (mem_involutionGrading_zero_and_one T v).2
  rw [isInternal_zmodTwo_iff_isCompl]
  refine ⟨fun h => LinearMap.ext fun v => ?_, fun h => ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.codisjoint v
    simp [(h0 a).1 ha, (h1 b).1 hb]
  · have hT (v : V) : T (T v) = v := LinearMap.congr_fun h v
    have half (v : V) : (⅟2 : K) • (v + v) = v := by
      rw [← two_smul K v, smul_smul, invOf_mul_self, one_smul]
    refine ⟨Submodule.disjoint_def.2 fun v hv hw => ?_,
      Submodule.codisjoint_iff_exists_add_eq.2 fun v =>
        ⟨(⅟2 : K) • (v + T v), (⅟2 : K) • (v - T v), ?_, ?_, ?_⟩⟩
    · rw [← half v, add_eq_zero_iff_eq_neg.2 (((h0 v).1 hv).symm.trans ((h1 v).1 hw)), smul_zero]
    · simp [h0, hT, add_comm]
    · simp [h1, hT, ← smul_neg]
    · rw [← smul_add, add_add_sub_cancel, half]

/-- **The mod 2 gradings of a module are the gradings by its involutions.**  When `2` is invertible,
a pair of submodules is a mod 2 grading of `V` if and only if it is the grading by an involution
`T`, and then `T` is unique. -/
theorem isInternal_iff_existsUnique_involutionGrading_eq [Invertible (2 : K)]
    (A : ZMod 2 → Submodule K V) :
    DirectSum.IsInternal A ↔ ∃! T : Module.End K V, T * T = 1 ∧ T.involutionGrading = A := by
  refine ⟨fun hA => ?_, fun ⟨T, ⟨hT, hTA⟩, _⟩ => hTA ▸ (isInternal_involutionGrading_iff T).2 hT⟩
  have h := (isInternal_zmodTwo_iff_isCompl A).1 hA
  let T : Module.End K V := LinearMap.ofIsCompl h (A 0).subtype (-(A 1).subtype)
  have h0 {a : V} (ha : a ∈ A 0) : T a = a := LinearMap.ofIsCompl_apply_left h ⟨a, ha⟩
  have h1 {b : V} (hb : b ∈ A 1) : T b = -b := LinearMap.ofIsCompl_apply_right h ⟨b, hb⟩
  have hT : T * T = 1 := LinearMap.ext fun v => by
    obtain ⟨a, b, ha, hb, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.codisjoint v
    simp [h0 ha, h1 hb]
  have hc := (isInternal_zmodTwo_iff_isCompl _).1 ((isInternal_involutionGrading_iff T).2 hT)
  have l0 : A 0 ≤ T.involutionGrading 0 := fun v hv =>
    (mem_involutionGrading_zero_and_one T v).1.2 (h0 hv)
  have l1 : A 1 ≤ T.involutionGrading 1 := fun v hv =>
    (mem_involutionGrading_zero_and_one T v).2.2 (h1 hv)
  refine ⟨T, ⟨hT, funext fun i => ?_⟩, fun S ⟨_, hS⟩ => ?_⟩
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
    · refine (eq_of_le_of_inf_le_of_sup_le l0 (z := A 1) ?_ ?_).symm
      · exact (inf_le_inf_left _ l1).trans (hc.inf_eq_bot.trans_le bot_le)
      · exact h.sup_eq_top.symm ▸ le_top
    · refine (eq_of_le_of_inf_le_of_sup_le l1 (z := A 0) ?_ ?_).symm
      · exact (inf_le_inf_left _ l0).trans (hc.symm.inf_eq_bot.trans_le bot_le)
      · exact h.symm.sup_eq_top.symm ▸ le_top
  · subst hS
    refine LinearMap.ext fun v => ?_
    obtain ⟨a, b, ha, hb, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.codisjoint v
    rw [map_add, map_add, h0 ha, h1 hb, (mem_involutionGrading_zero_and_one S a).1.1 ha,
      (mem_involutionGrading_zero_and_one S b).2.1 hb]

end Module.End
