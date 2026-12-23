/-
The Nullstellensatz for the functions on a character variety.
-/
import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety

/-!
# The Nullstellensatz for a character variety

* `StatementNotions.CentreHigher.mem_radical_of_forall_eval`: a function on the character variety of a
  closed surface that vanishes where an ideal vanishes has a power in the ideal.
-/

open AffineGroup ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus

noncomputable section

namespace StatementNotions.CentreHigher

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] {g : ℕ}

/-- **The Nullstellensatz for a character variety.**  A function that vanishes at all
representations at which an ideal vanishes has a power in the ideal. -/
theorem mem_radical_of_forall_eval {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    {I : Ideal (CoordinateRing H g)} {f : CoordinateRing H g}
    (h : ∀ ρ : Representation H g, (∀ s ∈ I, ρ.eval s = 0) → ρ.eval f = 0) : f ∈ I.radical := by
  have hA : Algebra.FiniteType ℂ (RepRing H g) := finiteType_repRing
  have hJ : IsJacobsonRing (RepRing H g) := isJacobsonRing_of_finiteType (A := ℂ)
  have hP : (repComodule H g).IsAlgebraCoaction := isAlgebraCoaction_repComodule
  have h1 : f.1 ∈ (I.map (CoordinateRing H g).val).radical := by
    rw [← IsJacobsonRing.out hJ (Ideal.radical_isRadical _)]
    refine Ideal.mem_sInf.2 fun {M} hM => ?_
    have := hM.2
    obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) M
    obtain ⟨ρ, rfl⟩ := exists_eval_eq χ
    rw [← hχ]
    exact h ρ fun s hs => RingHom.mem_ker.1 (hχ.symm ▸ hM.1 (Ideal.le_radical
      (Ideal.mem_map_of_mem _ hs)) : _ ∈ RingHom.ker ρ.eval)
  obtain ⟨n, hn⟩ := h1
  have h2 : ∀ a ∈ I.map (CoordinateRing H g).val, ∀ c, ∃ s ∈ I,
      s.1 = (repComodule H g).reynolds μ (c * a) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨s, hs, rfl⟩ := ha
      refine fun c => ⟨s * ⟨_, mem_invariants_iff.1
        ((repComodule H g).reynolds_mem_invariants hμ c)⟩, I.mul_mem_right _ hs, ?_⟩
      rw [mul_comm c]
      exact (hP.reynolds_mul μ (mem_invariants_iff.2 s.2) c).symm
    | zero => exact fun c => ⟨0, zero_mem _, by simp⟩
    | add a b _ _ ha hb =>
      intro c
      obtain ⟨s, hs, hsa⟩ := ha c
      obtain ⟨t, ht, htb⟩ := hb c
      exact ⟨s + t, add_mem hs ht, by rw [mul_add, map_add, ← hsa, ← htb]; rfl⟩
    | smul d a _ ha => exact fun c => by simpa [mul_assoc] using ha (c * d)
  obtain ⟨s, hs, e⟩ := h2 _ hn 1
  rw [one_mul] at e
  exact ⟨n, Subtype.ext (a1 := s) (a2 := f ^ n) (e.trans ((repComodule H g).reynolds_of_mem hμ
    (mem_invariants_iff.2 (f ^ n).2))) ▸ hs⟩

end StatementNotions.CentreHigher
