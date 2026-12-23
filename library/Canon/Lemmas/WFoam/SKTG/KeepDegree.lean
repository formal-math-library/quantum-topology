import Canon.Lemmas.WFoam.SKTG.Keep

/-!
# The part of an arrow diagram combination with a given number of arrows

Each relation of arrow diagrams relates diagrams with one number of arrows, so keeping the
diagrams with a given number of arrows is a linear map.

## Main results

* `WFoamB.ArrowSpace.exists_keepDegree`: the projection.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

open Classical in
/-- **The projection on a number of arrows**: a linear map keeps the diagrams with `n` arrows
and drops the others. -/
theorem exists_keepDegree (n : ℕ) :
    ∃ P : Raw K true →ₗ[K] Raw K true, ∀ d : Diagram Unit,
      (d.chords.length = n → P (of K true d) = of K true d) ∧
        (d.chords.length ≠ n → P (of K true d) = 0) := by
  let φ : Diagram Unit → Raw K true := fun d => if d.chords.length = n then of K true d else 0
  let P₀ := Finsupp.linearCombination K φ
  suffices H : ideal K true ≤ LinearMap.ker P₀ by
    refine ⟨(ideal K true).liftQ P₀ H, fun d => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      (show P₀ (Finsupp.single d 1) = _
       simp only [P₀, Finsupp.linearCombination_single, one_smul, φ])
    · rw [if_pos h]
    · rw [if_neg h]
  have zero : ∀ {r : Diagram Unit →₀ K}, r ∈ ArrowRel K true → mk K true r = 0 := fun hr =>
    (Submodule.Quotient.mk_eq_zero _).2 (subset_ideal K true hr)
  have terms : ∀ (d : Diagram Unit) (ts : List (ℤ × Diagram Unit)),
      (∀ t ∈ ts, t.2.chords = d.chords) →
      mk K true (ArrowRel.formalSum K ts) = 0 → ArrowRel.formalSum K ts ∈ LinearMap.ker P₀ := by
    intro d ts hts h0
    rw [LinearMap.mem_ker, linearCombination_formalSum]
    by_cases hg : d.chords.length = n
    · rw [mk_formalSum] at h0
      refine Eq.trans ?_ h0
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      simp only [φ, if_pos ((congrArg List.length (hts t ht)).trans hg)]
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      simp only [φ, if_neg (fun e => hg ((congrArg List.length (hts t ht)).symm.trans e)),
        smul_zero]
  have pair : ∀ d d' : Diagram Unit, d'.chords = d.chords →
      mk K true (Finsupp.single d 1 - Finsupp.single d' 1) = 0 →
      Finsupp.single d 1 - Finsupp.single d' 1 ∈ LinearMap.ker P₀ := by
    intro d d' h h0
    rw [LinearMap.mem_ker, map_sub]
    simp only [P₀, Finsupp.linearCombination_single, one_smul, φ, h]
    split_ifs
    · exact (map_sub (mk K true) _ _).symm.trans h0
    · exact sub_zero 0
  refine (le_of_eq (ideal_eq_span K true)).trans (Submodule.span_le.2 fun r hr => ?_)
  have h0 := zero hr
  revert h0
  refine forall_mem_arrowRel K true
    (P := fun r => mk K true r = 0 → r ∈ LinearMap.ker P₀) ?same ?rename ?tc ?fourT ?ri ?vi ?cp
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) hr
  case same => exact fun d d' _ _ h => pair d d' h.2.2.2.1
  case rename => exact fun d σ _ _ => pair d _ rfl
  case tc =>
    intro d a b _ _ _ _
    refine terms d _ fun t ht => ?_
    simp only [ArrowRel.tcTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  case fourT =>
    intro d a b _ _ _ _
    refine terms d _ fun t ht => ?_
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rfl
  case ri =>
    intro d a _ _
    refine terms d _ fun t ht => ?_
    simp only [ArrowRel.riTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  case vi =>
    intro d v m _ _ _ _
    refine terms d _ fun t ht => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    rfl
  case cp =>
    intro d k a _ _ _ h0
    have e : Finsupp.single (ArrowRel.cpTerm d k a) (1 : K) =
        ArrowRel.formalSum K [(1, ArrowRel.cpTerm d k a)] := by simp [ArrowRel.formalSum]
    rw [e] at h0 ⊢
    refine terms d _ (fun t ht => ?_) h0
    rw [List.mem_singleton] at ht
    subst ht
    rfl

end ArrowSpace

end WFoamB
