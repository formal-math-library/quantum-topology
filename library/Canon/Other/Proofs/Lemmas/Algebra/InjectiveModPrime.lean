import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Injectivity from the dimensions of the reductions at all primes

A finitely generated abelian group that maps onto a lattice of rank `d` and whose reduction modulo
every prime has dimension at most `d` maps injectively.
-/

noncomputable section

open Finset

namespace Canon

open Module in
/-- A homomorphism from a finitely generated abelian group to a rational vector space is injective
once its rational rank bounds the dimension of the reductions at every prime. -/
lemma injective_of_finrank_mod_prime {M V : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    [AddCommGroup V] [Module ℚ V] (f : M →ₗ[ℤ] V) (d : ℕ)
    (hd : d ≤ finrank ℚ (Submodule.span ℚ (LinearMap.range f : Set V)))
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ (W : Type _) (_ : AddCommGroup W) (_ : Module (ZMod p) W)
      (_ : Module.Finite (ZMod p) W) (g : M →+ W),
        finrank (ZMod p) W ≤ d ∧ ∀ m, g m = 0 → ∃ m', m = p • m') :
    Function.Injective f := by
  have : IsAddTorsionFree V := IsAddTorsionFree.of_module_rat V
  set r := finrank ℤ (LinearMap.range f)
  let b : Basis (Fin r) ℤ (LinearMap.range f) := finBasis ℤ _
  have hr : d ≤ r := by
    have := Module.Finite.span_of_finite ℚ (Set.finite_range fun l => (b l : V))
    refine hd.trans (le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
      ((finrank_range_le_card fun l => (b l : V)).trans (Fintype.card_fin r).le))
    intro v hv
    have := congrArg Subtype.val (b.sum_repr (⟨v, hv⟩ : LinearMap.range f))
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    rw [← this]
    exact sum_mem fun l _ => zsmul_mem
      (Submodule.subset_span (s := Set.range fun l => (b l : V)) ⟨l, rfl⟩) _
  choose m hm using fun l => (b l).2
  have key : ∀ (p : ℕ) [Fact p.Prime], ∀ k ∈ LinearMap.ker f,
      k ∈ (Ideal.span {(p : ℤ)}) • LinearMap.ker f := by
    intro p _ k hk
    obtain ⟨W, _, _, _, g, hW, hg⟩ := h p
    by_contra hk'
    have ind : LinearIndependent (ZMod p) (Fin.cons (g k) (g ∘ m) : Fin (r + 1) → W) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      choose z hz using fun l => ZMod.intCast_surjective (c l)
      obtain ⟨m', hm'⟩ := hg (z 0 • k + ∑ l, z l.succ • m l) (by
        rw [← hc, Fin.sum_univ_succ]
        simp [← hz, Int.cast_smul_eq_zsmul])
      have hb : ∀ l, z l.succ = p * b.repr ⟨f m', m', rfl⟩ l := fun l => by
        have e : ∑ l, z l.succ • b l = (p : ℤ) • ⟨f m', m', rfl⟩ := by
          apply Subtype.ext
          have := congrArg f hm'
          simp only [map_add, map_zsmul, map_sum, map_nsmul, hm,
            LinearMap.mem_ker.1 hk, smul_zero, zero_add] at this
          simpa [natCast_zsmul] using this
        have := congrArg (fun v => b.repr v l) e
        simpa [Finsupp.single_apply] using this
      set v := m' - ∑ l, b.repr ⟨f m', m', rfl⟩ l • m l
      have hzk : z 0 • k = (p : ℤ) • v := by
        rw [← natCast_zsmul] at hm'
        simp only [v, smul_sub, smul_sum, smul_smul, ← hb, ← hm', add_sub_cancel_right]
      have hv : v ∈ LinearMap.ker f := LinearMap.mem_ker.2 (by
        have := congrArg Subtype.val (b.sum_repr ⟨f m', m', rfl⟩)
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
        simp [v, map_sum, hm, this])
      have h0 : c 0 = 0 := by
        by_contra h0
        obtain ⟨a, ha⟩ := ZMod.intCast_surjective (c 0)⁻¹
        obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (1 - a * z 0) p).1 (by
          push_cast
          rw [ha, hz, inv_mul_cancel₀ h0, sub_self])
        refine hk' ?_
        have e : k = (p : ℤ) • (q • k + a • v) := by
          rw [smul_add, smul_smul, smul_comm (p : ℤ) a, ← hzk, smul_smul, ← add_smul, ← hq,
            sub_add_cancel, one_smul]
        rw [e]
        exact Submodule.smul_mem_smul (Ideal.subset_span rfl)
          (add_mem (Submodule.smul_mem _ _ hk) (Submodule.smul_mem _ _ hv))
      refine Fin.cases h0 fun l => ?_
      rw [← hz, hb]
      simp
    have := ind.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  refine LinearMap.ker_eq_bot.1 ?_
  set J : Ideal ℤ := (LinearMap.ker f).annihilator
  suffices hJ : J = ⊤ by
    rwa [Submodule.annihilator_eq_top_iff] at hJ
  by_contra hJ
  obtain ⟨Q, hQ, hJQ⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal Q
  rw [← Ideal.span] at hz
  have hQ0 : Q ≠ ⊥ := fun e => by
    have h2 : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]; decide
    have e2 := (hQ.eq_of_le h2 (e ▸ bot_le)).symm.trans e
    simp at e2
  have hz0 : z ≠ 0 := fun e => hQ0 (by rw [hz, e]; simp)
  have hp : Prime z := (Ideal.span_singleton_prime hz0).1 (hz ▸ hQ.isPrime)
  have : Fact z.natAbs.Prime := ⟨Int.prime_iff_natAbs_prime.1 hp⟩
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(z.natAbs : ℤ)}) (LinearMap.ker f) (IsNoetherian.noetherian _) fun k hk =>
      key z.natAbs k hk
  have haQ : a ∈ Q := hJQ (Submodule.mem_annihilator.2 ha')
  have ha1 : a - 1 ∈ Q := by rwa [hz, ← Int.span_natAbs]
  exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem haQ ha1))

end Canon

end
