/-
An algebra of finite rank that acts on several spaces, told apart by scalars.
-/
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Algebras of the smallest rank

An algebra `B` of finite rank over a domain spans the endomorphisms of several vector spaces over
the field of fractions, and elements of `B` that act by scalars tell these spaces apart.  If the
rank of `B` is at most the sum of the squares of the dimensions, then `B` acts faithfully on their
sum.

## Main results

* `StatementNotions.GenusOne.eq_zero_of_forall_apply_eq_zero`
-/

open Module

namespace StatementNotions.GenusOne

/-- **An algebra of the smallest rank acts faithfully** on the sum of spaces that it tells apart. -/
theorem eq_zero_of_forall_apply_eq_zero {A κ B J : Type*} [CommRing A] [IsDomain A] [Field κ]
    [Algebra A κ] [IsFractionRing A κ] [Ring B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    [Fintype J] {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module κ (V j)]
    [∀ j, FiniteDimensional κ (V j)] (ρ : ∀ j, B →+* End κ (V j))
    (hA : ∀ j a, ρ j (algebraMap A B a) = algebraMap A κ a • 1)
    (hspan : ∀ j, Submodule.span κ (Set.range (ρ j)) = ⊤)
    (hsep : ∀ i j, i ≠ j → ∃ z : B, ∃ s t : κ, s ≠ t ∧ ρ i z = s • 1 ∧ ρ j z = t • 1)
    (hle : finrank A B ≤ ∑ j, finrank κ (V j) ^ 2) {y : B} (hy : ∀ j, ρ j y = 0) : y = 0 := by
  classical
  let Φ : B →+* ∀ j, End κ (V j) := RingHom.pi ρ
  let S : Subalgebra κ (∀ j, End κ (V j)) := Algebra.adjoin κ (Set.range Φ)
  have hS : Subalgebra.toSubmodule S = Submodule.span κ (Set.range Φ) := by
    have h := Submonoid.closure_eq (MonoidHom.mrange (Φ : B →* ∀ j, End κ (V j)))
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun S : Submonoid (∀ j, End κ (V j)) =>
      Submodule.span κ (S : Set (∀ j, End κ (V j)))) h
  have hΦ (b : B) : Φ b ∈ S := Algebra.subset_adjoin ⟨b, rfl⟩
  have hsingle (i : J) : ∃ p ∈ S, (∀ j ≠ i, p j = 0) ∧ ∃ s : κ, s ≠ 0 ∧ p i = s • 1 := by
    suffices h : ∀ T : Finset J, i ∉ T →
        ∃ p ∈ S, (∀ j ∈ T, p j = 0) ∧ ∃ s : κ, s ≠ 0 ∧ p i = s • 1 by
      obtain ⟨p, hp, h0, h1⟩ := h (Finset.univ.erase i) (Finset.notMem_erase _ _)
      exact ⟨p, hp, fun j hj => h0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩), h1⟩
    intro T
    induction T using Finset.induction with
    | empty => exact fun _ => ⟨1, one_mem S, by simp, 1, one_ne_zero, by simp⟩
    | insert j T _ ih =>
      intro hT
      rw [Finset.mem_insert, not_or] at hT
      obtain ⟨p, hp, h0, s, hs, h1⟩ := ih hT.2
      obtain ⟨z, a, t, hat, hz, hz'⟩ := hsep i j hT.1
      refine ⟨p * (Φ z - t • 1), mul_mem hp (sub_mem (hΦ z) (S.smul_mem (one_mem S) t)),
        fun j' hj' => ?_, s * (a - t), mul_ne_zero hs (sub_ne_zero.mpr hat), ?_⟩
      · rcases Finset.mem_insert.mp hj' with rfl | hj'
        · change p j' * (ρ j' z - t • 1) = 0
          rw [hz', sub_self, mul_zero]
        · rw [Pi.mul_apply, h0 j' hj', zero_mul]
      · change p i * (ρ i z - t • 1) = _
        rw [hz, h1, ← sub_smul, smul_mul_smul_comm, mul_one]
  have htop : Submodule.span κ (Set.range Φ) = ⊤ := by
    refine top_le_iff.mp fun g _ => hS ▸ ?_
    rw [← Finset.univ_sum_single g]
    refine sum_mem fun i _ => ?_
    obtain ⟨p, hp, h0, s, hs, h1⟩ := hsingle i
    generalize g i = g
    have hg : g ∈ Submodule.span κ (Set.range (ρ i)) := hspan i ▸ trivial
    induction hg using Submodule.span_induction with
    | mem h hh =>
      obtain ⟨b, rfl⟩ := hh
      have e : Pi.single i (ρ i b) = s⁻¹ • (p * Φ b) := by
        refine funext fun j => ?_
        by_cases hj : j = i
        · subst hj
          change _ = s⁻¹ • (p j * ρ j b)
          rw [Pi.single_eq_same, h1, smul_one_mul, smul_smul, inv_mul_cancel₀ hs, one_smul]
        · rw [Pi.single_eq_of_ne hj, Pi.smul_apply, Pi.mul_apply, h0 j hj, zero_mul, smul_zero]
      rw [e]
      exact S.smul_mem (mul_mem hp (hΦ b)) _
    | zero => rw [Pi.single_zero]; exact zero_mem _
    | add g h _ _ hg hh => rw [Pi.single_add]; exact add_mem hg hh
    | smul t g _ hg => rw [Pi.single_smul]; exact S.smul_mem hg t
  let b := Module.Free.chooseBasis A B
  have hb (y : B) : Φ y = ∑ i, algebraMap A κ (b.repr y i) • Φ (b i) := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => funext fun j => ?_
    rw [Algebra.smul_def, map_mul]
    change ρ j (algebraMap A B _) * ρ j (b i) = algebraMap A κ _ • ρ j (b i)
    rw [hA, smul_one_mul]
  have hli : LinearIndependent κ fun i => Φ (b i) := by
    refine linearIndependent_of_top_le_span_of_card_le_finrank (htop ▸ Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨y, rfl⟩
      rw [hb]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [← finrank_eq_card_chooseBasisIndex, finrank_pi_fintype]
      refine hle.trans (Finset.sum_le_sum fun j _ => ?_)
      rw [finrank_linearMap κ κ, sq]
  have h0 := Fintype.linearIndependent_iff.mp hli (fun i => algebraMap A κ (b.repr y i))
    ((hb y).symm.trans (funext hy))
  exact b.ext_elem fun i => IsFractionRing.injective A κ (by simpa using h0 i)

end StatementNotions.GenusOne
