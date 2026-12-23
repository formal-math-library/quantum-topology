/-
Constant families of diffeomorphisms, and families with disjoint supports.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Move

/-!
# Families of diffeomorphisms

A diffeomorphism of a compact manifold is a constant family. Finitely many families of
diffeomorphisms which move disjoint parts of a manifold act together.

## Main definitions and results

* `StatementNotions.OpenModuli.constMove`.
* `StatementNotions.OpenModuli.exists_move_of_disjoint`.
-/

open Set Function
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (P) in
/-- The constant family of a diffeomorphism of a compact manifold. -/
def constMove [CompactSpace M] (φ : M ≃ₘ^∞⟮I, I⟯ M) : Move I P M where
  toFun q := φ q.2
  invFun q := φ.symm q.2
  contMDiff_toFun := φ.contMDiff.comp contMDiff_snd
  contMDiff_invFun := φ.symm.contMDiff.comp contMDiff_snd
  left_inv _ := φ.symm_apply_apply
  right_inv _ := φ.apply_symm_apply
  exists_support := ⟨univ, isCompact_univ, fun _ x hx => (hx (mem_univ x)).elim⟩

/-- Families of diffeomorphisms that move disjoint parts of a manifold act together. -/
theorem exists_move_of_disjoint {ι : Type*} [Finite ι] {R : ι → Set M}
    (hR : Pairwise (Disjoint on R)) (N : ι → Move I P M)
    (hN : ∀ i p, ∀ x ∉ R i, (N i).toFun (p, x) = x) :
    ∃ F : Move I P M, (∀ i p, ∀ x ∈ R i, F.toFun (p, x) = (N i).toFun (p, x)) ∧
      ∀ p x, (∀ i, x ∉ R i) → F.toFun (p, x) = x := by
  classical
  have := Fintype.ofFinite ι
  have hoff : ∀ {i j}, i ≠ j → ∀ {x}, x ∈ R i → x ∉ R j := fun hij x hx =>
    Set.disjoint_left.1 (hR hij) hx
  suffices key : ∀ s : Finset ι, ∃ F : Move I P M,
      (∀ i ∈ s, ∀ p, ∀ x ∈ R i, F.toFun (p, x) = (N i).toFun (p, x)) ∧
      ∀ p x, (∀ i ∈ s, x ∉ R i) → F.toFun (p, x) = x by
    obtain ⟨F, hF, hF'⟩ := key Finset.univ
    exact ⟨F, fun i => hF i (Finset.mem_univ i), fun p x hx => hF' p x fun i _ => hx i⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Move.refl I P M, by simp, fun _ _ _ => rfl⟩
  | insert i s hi ih =>
    obtain ⟨F, hF, hF'⟩ := ih
    have hval : ∀ p x, ((N i).mul F).toFun (p, x) = (N i).toFun (p, F.toFun (p, x)) :=
      fun _ _ => rfl
    refine ⟨(N i).mul F, fun j hj p x hx => ?_, fun p x hx => ?_⟩ <;> rw [hval]
    · rcases Finset.mem_insert.1 hj with rfl | hs
      · rw [hF' p x fun k hk => hoff (ne_of_mem_of_not_mem hk hi).symm hx]
      · rw [hF j hs p x hx]
        exact hN i p _ (hoff (ne_of_mem_of_not_mem hs hi) ((N j).toFun_mem (hN j) hx))
    · rw [hF' p x fun k hk => hx k (Finset.mem_insert_of_mem hk)]
      exact hN i p x (hx i (Finset.mem_insert_self i s))

end StatementNotions.OpenModuli
