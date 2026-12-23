import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Finite modules with enough connections are free

Let `S` be a Noetherian local ring in which positive integers are units, with derivations `δ i`
and elements `x i` of the maximal ideal such that `a ↦ ∑ i, x i * δ i a` is the identity of the
cotangent space. A finite module on which every `δ i` lifts is then free.
-/

namespace Canon

open IsLocalRing

variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι]

/-- An operator `∑ i, x i * δ i` that is the identity modulo the square of `I` multiplies
`I ^ (n + 1)` by `n + 1` modulo `I ^ (n + 2)`. -/
theorem euler_sub_smul_mem_pow (I : Ideal S) (δ : ι → Derivation ℤ S S) (x : ι → S)
    (hx : ∀ a ∈ I, ∑ i, x i * δ i a - a ∈ I ^ 2) (n : ℕ) :
    ∀ f ∈ I ^ (n + 1), ∑ i, x i * δ i f - (n + 1 : ℕ) * f ∈ I ^ (n + 2) := by
  induction n with
  | zero => intro f hf; simpa using hx f (by simpa using hf)
  | succ n ih =>
    intro f hf
    rw [pow_succ' I (n + 1)] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have h : ∑ i, x i * δ i (a * b) - (n + 1 + 1 : ℕ) * (a * b) =
          a * (∑ i, x i * δ i b - (n + 1 : ℕ) * b) + (∑ i, x i * δ i a - a) * b := by
        have hl : ∑ i, x i * δ i (a * b) = a * ∑ i, x i * δ i b + (∑ i, x i * δ i a) * b := by
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          ring
        rw [hl]
        push_cast
        ring
      rw [h]
      refine add_mem ?_ ?_
      · rw [pow_succ' I (n + 2)]
        exact Ideal.mul_mem_mul ha (ih b hb)
      · rw [show n + 1 + 2 = 2 + (n + 1) by omega, pow_add]
        exact Ideal.mul_mem_mul (hx a ha) hb
    | add a _ b _ ha hb =>
      convert add_mem ha hb using 1
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      ring

variable [IsLocalRing S] [IsNoetherianRing S] {M : Type*} [AddCommGroup M] [Module S M]

/-- A finite module over a Noetherian local ring with positive integers invertible is free when
derivations `δ i` that span the dual of the cotangent space all lift to it. -/
theorem free_of_connection [Module.Finite S M] (δ : ι → Derivation ℤ S S) (D : ι → M →+ M)
    (hD : ∀ i (s : S) (v : M), D i (s • v) = δ i s • v + s • D i v) (x : ι → S)
    (hxm : ∀ i, x i ∈ maximalIdeal S)
    (hx : ∀ a ∈ maximalIdeal S, ∑ i, x i * δ i a - a ∈ maximalIdeal S ^ 2)
    (hchar : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : S)) : Module.Free S M := by
  classical
  have hgen : ∃ n, ∃ v : Fin n → M, Submodule.span S (Set.range v) = ⊤ :=
    Module.Finite.exists_fin
  obtain ⟨v, hv⟩ := Nat.find_spec hgen
  have hmem : ∀ y, ∃ c : Fin (Nat.find hgen) → S, ∑ l, c l • v l = y := fun y =>
    Submodule.mem_span_range_iff_exists_fun S |>.1 (hv.symm ▸ Submodule.mem_top (x := y))
  choose c hc using fun i j => hmem (D i (v j))
  have hall : ∀ (ν : ℕ) (s : Fin (Nat.find hgen) → S), ∑ j, s j • v j = 0 →
      ∀ k, s k ∈ maximalIdeal S ^ (ν + 1) := by
    intro ν
    induction ν with
    | zero =>
      intro s hs k
      rw [zero_add, pow_one, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hlt : Nat.find hgen - 1 < Nat.find hgen := Nat.sub_lt k.pos Nat.one_pos
      refine Nat.find_min hgen hlt ?_
      let e : Fin (Nat.find hgen - 1) ≃ {j // j ≠ k} :=
        (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
      refine ⟨fun j => v (e j), top_le_iff.1 (hv.ge.trans (Submodule.span_le.2 ?_))⟩
      have ho : ∀ j, j ≠ k → v j ∈ Submodule.span S (Set.range fun l => v (e l)) := fun j hj =>
        Submodule.subset_span ⟨e.symm ⟨j, hj⟩, by simp⟩
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = k
      · subst hj
        rw [SetLike.mem_coe, ← Submodule.smul_mem_iff_of_isUnit _ hu]
        rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ j) fun l => s l • v l,
          add_eq_zero_iff_eq_neg] at hs
        rw [hs]
        exact neg_mem <| Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ <| ho l <| by
          simpa using hl
      · exact ho j hj
    | succ ν ih =>
      intro s hs k
      have hδ : ∀ i, δ i (s k) ∈ maximalIdeal S ^ (ν + 1) := fun i => by
        have hrel : ∑ l, (δ i (s l) + ∑ j, s j * c i j l) • v l = 0 := by
          have h := congrArg (D i) hs
          simp only [map_sum, hD, map_zero, Finset.sum_add_distrib, ← hc, Finset.smul_sum,
            smul_smul] at h
          rw [Finset.sum_comm] at h
          simpa [add_smul, Finset.sum_smul, Finset.sum_add_distrib] using h
        have h := ih _ hrel k
        refine (Submodule.add_mem_iff_left _ ?_).1 h
        exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (ih s hs j)
      have hE : ∑ i, x i * δ i (s k) ∈ maximalIdeal S ^ (ν + 2) := Submodule.sum_mem _ fun i _ => by
        rw [pow_succ' _ (ν + 1)]
        exact Ideal.mul_mem_mul (hxm i) (hδ i)
      have h := sub_mem hE (euler_sub_smul_mem_pow _ δ x hx ν (s k) (ih s hs k))
      rw [sub_sub_cancel] at h
      exact (Ideal.unit_mul_mem_iff_mem _ (hchar ν)).1 h
  refine Module.Free.of_basis (Module.Basis.mk (Fintype.linearIndependent_iff.2 fun s hs k => ?_)
    hv.ge)
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal S)
      (maximalIdeal.isMaximal S).ne_top
  have : s k ∈ ⨅ n : ℕ, maximalIdeal S ^ n := by
    simp only [Submodule.mem_iInf]
    intro n
    exact Ideal.pow_le_pow_right n.le_succ (hall n s hs k)
  simpa [hbot] using this

end Canon
