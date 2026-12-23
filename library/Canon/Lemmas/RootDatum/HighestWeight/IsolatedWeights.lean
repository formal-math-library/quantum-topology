import Canon.Lemmas.RootDatum.HighestWeight.RootVectors

/-!
# Highest weights that are orthogonal to all simple coroots but one

For each simple root there is a dominant sum of simple roots that contains it and is orthogonal to
the other simple coroots.  In the irreducible representation with such a highest weight, the other
weights differ from it by sums that contain the simple root.

## Main results

* `RootPairing.Base.exists_rootSum_orthogonal`: the weight.
* `RootPairing.Base.WeightRep.IsSimple.wt_eq_bot_of_apply_eq`: the other weights.
-/

noncomputable section

open Finset

namespace RootPairing.Base

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {i₀ : b.support} {l : X →+ ℤ}

/-- **A sum of simple roots** that is orthogonal to all simple coroots but one. -/
theorem exists_rootSum_orthogonal [Fintype ι] (h₀ : 0 < l (P.root i₀))
    (hl : ∀ i : b.support, i ≠ i₀ → l (P.root i) = 0) :
    ∃ w : List b.support, 0 < l (b.rootSum w) ∧
      ∀ i : b.support, i ≠ i₀ → P.coroot' i (b.rootSum w) = 0 := by
  classical
  have hw (w : List b.support) : 0 ≤ l (b.rootSum w) := by
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [rootSum_cons, map_add]
      by_cases hi : i = i₀
      · rw [hi]
        omega
      · rwa [hl i hi, zero_add]
  let S : Finset ι := {j | 0 < l (P.root j)}
  obtain ⟨w, hS⟩ : ∃ w, b.rootSum w = ∑ j ∈ S, P.root j := by
    refine Finset.sum_induction _ (fun x => ∃ w, b.rootSum w = x) ?_ ⟨[], by simp⟩ fun j hj => ?_
    · rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
      exact ⟨w ++ w', b.rootSum_append w w'⟩
    · obtain h | h := IsPos.or_neg b j
      · obtain ⟨i, w, h⟩ := b.exists_rootSum_eq_root h
        exact ⟨_, h⟩
      · obtain ⟨i, w, h⟩ := b.exists_rootSum_eq_root h
        have h' := hw (i :: w)
        rw [h] at h'
        have := (Finset.mem_filter.1 hj).2
        simp at h'
        omega
  refine ⟨w, ?_, fun i hi => ?_⟩
  · rw [hS, map_sum]
    exact Finset.sum_pos (fun j hj => (Finset.mem_filter.1 hj).2)
      ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩⟩
  · have hm (j) (hj : j ∈ S) : P.reflectionPerm i j ∈ S := by
      simpa [S, reflection_apply, hl i hi] using hj
    have h : P.reflection i (b.rootSum w) = b.rootSum w := by
      rw [hS, map_sum]
      simp only [← root_reflectionPerm]
      exact Finset.sum_nbij' (P.reflectionPerm i) (P.reflectionPerm i) hm hm
        (fun j _ => P.reflectionPerm_self i j) (fun j _ => P.reflectionPerm_self i j) fun j _ => rfl
    rw [reflection_apply, sub_eq_self] at h
    have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
    exact (smul_eq_zero.1 h).resolve_right (P.ne_zero i)

namespace WeightRep

variable {k : Type*} [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {ρ : WeightRep k b V}

/-- **The other weights** of an irreducible representation with a highest weight that is orthogonal
to all simple coroots but one. -/
theorem IsSimple.wt_eq_bot_of_apply_eq [Fintype ι] [P.IsReduced] (hρ : ρ.IsSimple) {μ ν : X} {v : V}
    (hv : ρ.IsSingular μ v) (hv0 : v ≠ 0) (hμ : ∀ i : b.support, i ≠ i₀ → P.coroot' i μ = 0)
    (h₀ : l (P.root i₀) ≠ 0) (hl : ∀ i : b.support, i ≠ i₀ → l (P.root i) = 0) (hν : l ν = l μ)
    (hne : ν ≠ μ) : ρ.wt ν = ⊥ := by
  classical
  have hf (i : b.support) (hi : i ≠ i₀) : ρ.f i v = 0 := by
    obtain ⟨p, hp⟩ := ρ.opposite.exists_e_pow_eq_zero i v
    obtain ⟨m, hm, h⟩ := ρ.exists_nat_of_singular i hv.mem hv0 (hv.e_eq_zero i) hp
    obtain rfl : m = 0 := by
      have := hμ i hi
      omega
    simpa using h
  have key (w : List b.support) : ∃ n : ℕ, l (b.rootSum w) = n * l (P.root i₀) ∧
      (n = 0 → w = [] ∨ ρ.lowerVec v w = 0) := by
    induction w with
    | nil => exact ⟨0, by simp, fun _ => .inl rfl⟩
    | cons i w ih =>
      obtain ⟨n, hn, h⟩ := ih
      by_cases hi : i = i₀
      · refine ⟨n + 1, ?_, fun h => by omega⟩
        rw [rootSum_cons, map_add, hn, hi]
        push_cast
        ring
      · refine ⟨n, by rw [rootSum_cons, map_add, hl i hi, zero_add, hn], fun hn => .inr ?_⟩
        obtain rfl | h := h hn
        · exact hf i hi
        · rw [lowerVec, h, map_zero]
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hle : ρ.lowerSpan v ≤ LinearMap.ker (ρ.component ν) := Submodule.span_le.2 (by
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ρ.component_apply_of_mem ν (ρ.lowerVec_mem hv.mem w)]
    split_ifs with h
    · obtain ⟨n, hn, h'⟩ := key w
      have : n = 0 := by
        have h₁ := congrArg l h
        rw [map_sub, hν, hn, sub_eq_self] at h₁
        exact_mod_cast (mul_eq_zero.1 h₁).resolve_right h₀
      obtain rfl | h' := h' this
      · exact absurd (by simpa using h.symm) hne
      · exact h'
    · rfl)
  have h := hle (hρ.lowerSpan_eq_top hv hv0 ▸ Submodule.mem_top : x ∈ _)
  rwa [LinearMap.mem_ker, ρ.component_apply_of_mem ν hx, if_pos rfl] at h

end WeightRep

end RootPairing.Base
