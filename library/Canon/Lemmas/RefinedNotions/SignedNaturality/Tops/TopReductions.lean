/-
The reduction modulo two of the highest class of a complex of free abelian groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.ReducedTops

/-!
# Reductions of highest classes

Let a complex of free abelian groups with graded basis have a graded top, and let its reduction
modulo two have one too.  Then the first one reduces to one of the second ones.

## Main results

* `RefinedNotions.SignedNaturality.IsFreeTop.reduction_notMem_range`: the reduction does not bound.
* `RefinedNotions.SignedNaturality.IsGradedTop.mod_two`: graded tops.
-/

open Finsupp

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {A : Type*} {M : A → ℤ}

open Classical in
/-- Chains of one degree modulo two are reductions of such chains. -/
theorem exists_reduction_eq {k : ℤ} {v : A →₀ ZMod 2} (hv : v ∈ chainsOfDegree (ZMod 2) M k) :
    ∃ s ∈ chainsOfDegree ℤ M k, reduction A s = v := by
  obtain ⟨s, rfl⟩ := reduction_surjective v
  refine ⟨s.filter (M · = k), filter_mem_chainsOfDegree k s, Finsupp.ext fun x => ?_⟩
  by_cases hx : M x = k
  · rw [reduction_apply, filter_apply_pos (M · = k) _ hx, reduction_apply]
  · rw [reduction_apply, filter_apply_neg (M · = k) _ hx, Int.cast_zero,
      (mem_supported' _ _).1 hv x hx]

variable [Finite A] {c : A → A → ℤ} (hM : ShiftsDegree M M (-1) (matrixMap c))
  (hsq : ∀ s, matrixMap c (matrixMap c s) = 0) {e e₂ : ℤ} {t : A →₀ ℤ} {t₂ : A →₀ ZMod 2}
include hM hsq

/-- **Free tops do not bound** modulo two. -/
theorem IsFreeTop.reduction_notMem_range (h : IsFreeTop (matrixMap c) (chainsOfDegree ℤ M e) t) :
    reduction A t ∉ LinearMap.range (matrixMap fun x y => (c x y : ZMod 2)) := fun hr => by
  obtain ⟨s, hs, hs0, hb⟩ := exists_sub_two_smul_mem_range hM hsq h.mem h.map_eq_zero hr
  obtain ⟨q, hq⟩ := h.exists_sub_smul_mem_range s hs hs0
  have := h.eq_zero_of_smul_mem_range (1 - 2 * q) (by
    convert add_mem hb (Submodule.smul_mem _ (2 : ℤ) hq) using 1
    module)
  omega

open Classical in
/-- **Graded tops reduce to graded tops** modulo two, when there are any. -/
theorem IsGradedTop.mod_two (h : IsGradedTop (matrixMap c) M e t)
    (h₂ : IsGradedTop (matrixMap fun x y => (c x y : ZMod 2)) M e₂ t₂) :
    IsGradedTop (matrixMap fun x y => (c x y : ZMod 2)) M e (reduction A t) := by
  have hdeg : reduction A t ∈ chainsOfDegree (ZMod 2) M e := (mem_supported' _ _).2 fun x hx => by
    rw [reduction_apply, (mem_supported' _ _).1 h.isFreeTop.mem x hx, Int.cast_zero]
  have h0 : matrixMap (fun x y => (c x y : ZMod 2)) (reduction A t) = 0 := by
    rw [← reduction_matrixMap, h.isFreeTop.map_eq_zero, map_zero]
  have hno := h.isFreeTop.reduction_notMem_range hM hsq
  -- the cycles of higher degree bound
  have habove : ∀ k > e, ∀ v ∈ chainsOfDegree (ZMod 2) M k,
      matrixMap (fun x y => (c x y : ZMod 2)) v = 0 →
        v ∈ LinearMap.range (matrixMap fun x y => (c x y : ZMod 2)) := fun k hk v hv hv0 => by
    obtain ⟨s, hs, rfl⟩ := exists_reduction_eq hv
    obtain ⟨w, hw⟩ := exists_eq_two_smul (s := matrixMap c s) (by rw [reduction_matrixMap, hv0])
    have hw0 : matrixMap c w = 0 := (smul_eq_zero_iff_right (two_ne_zero (α := ℤ))).1 (by
      rw [← map_smul, ← hw, hsq])
    have hwk : w ∈ chainsOfDegree ℤ M (k + -1) := (mem_supported' _ _).2 fun x hx => by
      have := (mem_supported' _ _).1 (hM.mem hs) x hx
      rw [hw, Finsupp.smul_apply, smul_eq_mul] at this
      omega
    obtain ⟨x, hx⟩ : w ∈ LinearMap.range (matrixMap c) := by
      rcases (show e ≤ k + -1 by omega).eq_or_lt with he | he
      · obtain ⟨r, x, hx⟩ := h.isFreeTop.exists_sub_smul_mem_range w (he ▸ hwk) hw0
        have := h.isFreeTop.eq_zero_of_smul_mem_range (2 * r) ⟨s - (2 : ℤ) • x, by
          rw [map_sub, map_smul, hx, hw]
          module⟩
        obtain rfl : r = 0 := by omega
        exact ⟨x, by rw [hx, zero_smul, sub_zero]⟩
      · exact h.mem_range he hwk hw0
    obtain ⟨y, hy⟩ := h.mem_range hk (s := s - (2 : ℤ) • x.filter (M · = k))
      (sub_mem hs (Submodule.smul_mem _ _ (filter_mem_chainsOfDegree k x))) (by
        rw [map_sub, map_smul, hM.filter, hx, filter_eq_self_of_mem hwk, hw, sub_self])
    exact ⟨reduction A y, by
      rw [← reduction_matrixMap, hy, map_sub, two_smul, map_add, ZModModule.add_self, sub_zero]⟩
  obtain rfl : e₂ = e := by
    rcases lt_trichotomy e₂ e with hlt | rfl | hlt
    · exact absurd (h₂.mem_range hlt hdeg h0) hno
    · rfl
    · refine absurd (h₂.isFreeTop.eq_zero_of_smul_mem_range 1 ?_) one_ne_zero
      rw [one_smul]
      exact habove _ hlt _ h₂.isFreeTop.mem h₂.isFreeTop.map_eq_zero
  have hsmul : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  refine ⟨⟨hdeg, h0, fun r hr => (hsmul r).resolve_right fun h1 => hno ?_, fun v hv hv0 => ?_⟩,
    fun {k} hk v => habove k hk v⟩
  · rwa [h1, one_smul] at hr
  · obtain ⟨r, hr⟩ := h₂.isFreeTop.exists_sub_smul_mem_range v hv hv0
    obtain ⟨r', hr'⟩ := h₂.isFreeTop.exists_sub_smul_mem_range _ hdeg h0
    obtain rfl : r' = 1 := (hsmul r').resolve_left fun h0 => hno (by
      rwa [h0, zero_smul, sub_zero] at hr')
    refine ⟨r, ?_⟩
    convert sub_mem hr (Submodule.smul_mem _ r hr') using 1
    module

end RefinedNotions.SignedNaturality
