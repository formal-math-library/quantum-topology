import Canon.Lemmas.WFoam.SKTG.Cut

/-!
# The part of an arrow diagram combination on some skeleta

The relations of arrow diagrams on orientable skeleta relate diagrams with the same skeleton,
all with a wen or all without. So keeping the diagrams without wens on the skeleta with a given
property is a linear map.

## Main definitions

* `WFoamB.Diagram.SameEdges`: two diagrams have one skeleton.

## Main results

* `WFoamB.ArrowSpace.exists_keep`: the projection.
-/

namespace WFoamB

open Diagram ArrowFlow

namespace Diagram

/-- Two diagrams have the same vertices, caps, ends and number of closed components, and
edges between the same ends. -/
def SameEdges {σ τ : Type} (d : Diagram σ) (d' : Diagram τ) : Prop :=
  d'.ends = d.ends ∧ d'.vertices = d.vertices ∧ d'.caps = d.caps ∧
    (d'.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2)) ∧
    d'.loops.length = d.loops.length

theorem SameEdges.refl {σ : Type} (d : Diagram σ) : SameEdges d d :=
  ⟨rfl, rfl, rfl, List.Perm.refl _, rfl⟩

theorem SameEdges.symm {σ τ : Type} {d : Diagram σ} {d' : Diagram τ} (h : SameEdges d d') :
    SameEdges d' d :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.symm⟩

theorem SameEdges.trans {σ τ υ : Type} {d : Diagram σ} {d' : Diagram τ} {d'' : Diagram υ}
    (h : SameEdges d d') (h' : SameEdges d' d'') : SameEdges d d'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1.trans h.2.2.2.1,
    h'.2.2.2.2.trans h.2.2.2.2⟩

variable {σ : Type}

/-- A change of the marks keeps the skeleton. -/
theorem sameEdges_bindMarks (f : Mark → List Mark) (d : Diagram σ) :
    SameEdges d (d.bindMarks f) :=
  ⟨rfl, rfl, rfl, List.Perm.of_eq (by
    simp [Diagram.bindMarks, setStrands, setLoops, List.map_map]), by
    simp [Diagram.bindMarks, setStrands, setLoops]⟩

/-- A mark put next to an end keeps the skeleton. -/
theorem sameEdges_insertAt (e : End) (m : Mark) (d : Diagram σ) :
    SameEdges d (d.insertAt e m) := by
  refine ⟨rfl, rfl, rfl, List.Perm.of_eq ?_, rfl⟩
  simp only [Diagram.insertAt, setStrands, strands_mk, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> rfl

theorem Same.sameEdges {d d' : Diagram σ} (h : Same d d') : SameEdges d d' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1.map _, by simpa using h.2.2.2.2.2.length_eq⟩

end Diagram

namespace ArrowSpace

variable {K : Type*} [Field K]

open Classical in
/-- **The projection on skeleta.** For a property of skeleta a linear map keeps the diagrams
without wens on such skeleta and drops the others. -/
theorem exists_keep (q : Diagram Unit → Prop)
    (hq : ∀ d d' : Diagram Unit, SameEdges d d' → (q d' ↔ q d)) :
    ∃ P : Raw K true →ₗ[K] Raw K true, ∀ d : Diagram Unit,
      (d.WenFree ∧ q d → P (of K true d) = of K true d) ∧
        (¬(d.WenFree ∧ q d) → P (of K true d) = 0) := by
  let φ : Diagram Unit → Raw K true := fun d => if d.WenFree ∧ q d then of K true d else 0
  let P₀ := Finsupp.linearCombination K φ
  suffices H : ideal K true ≤ LinearMap.ker P₀ by
    refine ⟨(ideal K true).liftQ P₀ H, fun d => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      (show P₀ (Finsupp.single d 1) = _
       simp only [P₀, Finsupp.linearCombination_single, one_smul, φ])
    · rw [if_pos h]
    · rw [if_neg h]
  have terms : ∀ (d : Diagram Unit) (ts : List (ℤ × Diagram Unit)),
      (∀ t ∈ ts, ((t.2.WenFree ∧ q t.2) ↔ (d.WenFree ∧ q d))) →
      mk K true (ArrowRel.formalSum K ts) = 0 → ArrowRel.formalSum K ts ∈ LinearMap.ker P₀ := by
    intro d ts hts h0
    rw [LinearMap.mem_ker, linearCombination_formalSum]
    by_cases hg : d.WenFree ∧ q d
    · rw [mk_formalSum] at h0
      refine Eq.trans ?_ h0
      refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
      simp only [φ, if_pos ((hts t ht).2 hg)]
    · refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      simp only [φ, if_neg (mt (hts t ht).1 hg), smul_zero]
  have bind : ∀ (d : Diagram Unit) (f : Mark → List Mark),
      (∀ z, Mark.wen ∈ f z ↔ z = Mark.wen) →
      (((d.bindMarks f).WenFree ∧ q (d.bindMarks f)) ↔ (d.WenFree ∧ q d)) :=
    fun d f hf => and_congr (wenFree_bindMarks_iff f d hf) (hq _ _ (sameEdges_bindMarks f d))
  have re : ∀ (d : Diagram Unit) (m m' : Mark) (b : Bool), m ≠ Mark.wen → m' ≠ Mark.wen →
      (((ArrowRel.reattach d m m' b).WenFree ∧ q (ArrowRel.reattach d m m' b)) ↔
        (d.WenFree ∧ q d)) :=
    fun d m m' b hm hm' => bind d _ fun z => by
      split_ifs with h1 h2 h3
      · simp [h1, hm]
      · simp [h2, Ne.symm hm, Ne.symm hm', hm']
      · simp [h2, Ne.symm hm, Ne.symm hm', hm']
      · simp [eq_comm]
  have ins : ∀ (d : Diagram Unit) (m : Mark) (e : End), m ≠ Mark.wen →
      (((insertAt e m (d.bindMarks (rmF m))).WenFree ∧ q (insertAt e m (d.bindMarks (rmF m)))) ↔
        (d.WenFree ∧ q d)) := fun d m e hm =>
    (and_congr (wenFree_insertAt_iff hm _) (hq _ _ (sameEdges_insertAt e m _))).trans
      (bind d _ fun z => by
        unfold rmF
        split_ifs with h
        · simp [h, hm]
        · simp [eq_comm])
  have zero : ∀ {r : Diagram Unit →₀ K}, r ∈ ArrowRel K true → mk K true r = 0 := fun hr =>
    (Submodule.Quotient.mk_eq_zero _).2 (subset_ideal K true hr)
  refine (le_of_eq (ideal_eq_span K true)).trans (Submodule.span_le.2 fun r hr => ?_)
  have h0 := zero hr
  revert h0
  refine forall_mem_arrowRel K true
    (P := fun r => mk K true r = 0 → r ∈ LinearMap.ker P₀) ?same ?rename ?tc ?fourT ?ri ?vi ?cp
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    (fun h => absurd h (by decide)) hr
  case same =>
    intro d d' _ _ h h0
    have hiff : (d'.WenFree ∧ q d') ↔ (d.WenFree ∧ q d) :=
      and_congr (not_congr h.marks_perm.mem_iff) (hq _ _ h.sameEdges)
    rw [LinearMap.mem_ker, map_sub]
    simp only [P₀, Finsupp.linearCombination_single, one_smul, φ, hiff]
    split_ifs
    · exact (map_sub (mk K true) _ _).symm.trans h0
    · exact sub_zero 0
  case rename =>
    intro d σ _ _ h0
    have hiff := bind d (fun z => [Mark.map σ z]) fun z => by
      rw [List.mem_singleton, eq_comm]
      exact Mark.map_eq_wen _ _
    rw [← ChordRel.mapMarks_eq_bindMarks] at hiff
    rw [LinearMap.mem_ker, map_sub]
    simp only [P₀, Finsupp.linearCombination_single, one_smul, φ, hiff]
    split_ifs
    · exact (map_sub (mk K true) _ _).symm.trans h0
    · exact sub_zero 0
  case tc =>
    intro d a b _ _ _ _
    refine terms d _ fun t ht => ?_
    unfold ArrowRel.tcTerms at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact re d _ _ _ (over_ne_wen a) (over_ne_wen b)
  case fourT =>
    intro d a b _ _ _ _
    refine terms d _ fun t ht => ?_
    unfold ArrowRel.fourTTerms at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [re d _ _ _ (under_ne_wen a) (over_ne_wen b),
      re d _ _ _ (under_ne_wen a) (over_ne_wen b), re d _ _ _ (under_ne_wen a) (under_ne_wen b),
      re d _ _ _ (under_ne_wen a) (under_ne_wen b)]
  case ri =>
    intro d a _ _
    refine terms d _ fun t ht => ?_
    unfold ArrowRel.riTerms at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact re d _ _ _ (under_ne_wen a) (over_ne_wen a)
  case vi =>
    intro d v m _ _ _ hw
    refine terms d _ fun t ht => ?_
    unfold ArrowRel.viTerms at ht
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    exact ins d m _ hw
  case cp =>
    intro d k a _ _ _ h0
    have e : Finsupp.single (ArrowRel.cpTerm d k a) (1 : K) =
        ArrowRel.formalSum K [(1, ArrowRel.cpTerm d k a)] := by simp [ArrowRel.formalSum]
    rw [e] at h0 ⊢
    refine terms d _ (fun t ht => ?_) h0
    rw [List.mem_singleton] at ht
    subst ht
    exact ins d _ _ (under_ne_wen a)

end ArrowSpace

end WFoamB
