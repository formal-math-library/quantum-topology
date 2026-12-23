/-
Uniqueness of the value of a curve diagram along the relations of the skein algebra.
-/
import Canon.Lemmas.MarkedSurface.StateSum.ValueBasic
import Canon.Lemmas.MarkedSurface.StateSum.ValueResolutions
import Canon.Lemmas.MarkedSurface.StateSum.ValueResolutionLoop
import Canon.Lemmas.MarkedSurface.StateSum.ValueResolutionMonogon
import Canon.Lemmas.MarkedSurface.StateSum.ValueLoops
import Canon.Lemmas.MarkedSurface.ResolutionChartChange

/-!
# A curve diagram has at most one value

A value of a curve diagram is obtained by reading the relations of the skein algebra as
reductions (`MarkedSurface.IsStateValue`).  Different reductions of one diagram lead to the same
value, because any two rules that apply to a diagram commute; the only exception is a loop that
bounds both a disc without marked points and a disc with exactly one marked point, which is
excluded by a hypothesis.  The proof is an induction on `MarkedSurface.reductionSize`.

## Main results

* `MarkedSurface.IsIrreducible.not_isResolution`: an irreducible diagram has no resolution.
* `MarkedSurface.IsStateValue.of_isLoopRemoval`: the rules (U) and (P) in one statement.
* `MarkedSurface.IsStateValue.unique`: a curve diagram has at most one value.
-/

open Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- An irreducible diagram has no resolution: a resolution is made at a crossing, and an
irreducible diagram is a line in a planar chart at each of its points that is not marked. -/
theorem IsIrreducible.not_isResolution {K K₁ K₂ : Set S} {p : S} (h : IsIrreducible M K) :
    ¬ IsResolution M K p K₁ K₂ := fun hr =>
  (h.2.1 p hr.isCrossing_center.1 hr.isCrossing_center.2.1).not_cross hr.isCrossing_center.2.2

/-- The two rules for the removal of a loop in one statement: a value of what is left, times
`-2` if the disc of the loop has no marked point and times `2` if it has exactly one, is a value
of the diagram. -/
theorem IsStateValue.of_isLoopRemoval {K K' P : Set S} {c : ℤ} {v : StateModule M}
    (hK : IsCurveDiagram M K) (hK' : IsCurveDiagram M K') (h : IsLoopRemoval M K K' P)
    (hc : (P = ∅ ∧ c = -2) ∨ ∃ p, P = {p} ∧ c = 2) (h' : IsStateValue M K' v) :
    IsStateValue M K (c • v) := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩
  · exact .loop hK hK' h h'
  · exact .puncture hK hK' h h'

/-- **A curve diagram has at most one value.**  Let `S` be Hausdorff with a closed set of marked
points, and suppose that no loop is removed from a curve diagram both with a disc without marked
points and with a disc with exactly one marked point, with the same rest.  Then two values of a
diagram are equal.

The proof is an induction on the size of the diagram.  The two derivations end in two rules.
Two resolutions at one crossing have ambient isotopic members, possibly in the other order, so
that the two sums of values agree by the induction hypothesis.  Every other pair of rules
commutes: two resolutions at different crossings, a resolution and the removal of a loop, a
resolution and a monogon, two removals of different loops, the removal of a loop and a monogon;
the pair is then closed by the induction hypothesis at the smaller diagrams and by the case of
one crossing.  An irreducible diagram admits no rule but its own. -/
theorem IsStateValue.unique [T2Space S] (hM : IsClosed M)
    (hclash : ∀ (K K' : Set S) (p : S), IsCurveDiagram M K → IsCurveDiagram M K' →
      IsLoopRemoval M K K' ∅ → IsLoopRemoval M K K' {p} → False)
    {K : Set S} {v v' : StateModule M} (h : IsStateValue M K v) (h' : IsStateValue M K v') :
    v = v' := by
  suffices H : ∀ (n : ℕ ×ₗ ℕ) (K : Set S), reductionSize M K = n → ∀ v v' : StateModule M,
      IsStateValue M K v → IsStateValue M K v' → v = v' from H _ K rfl v v' h h'
  clear h h' v v' K
  intro n
  induction n using WellFoundedLT.induction with
  | ind n ih =>
  intro K hn v v' h h'
  have IH : ∀ L : Set S, reductionSize M L < reductionSize M K → ∀ w w' : StateModule M,
      IsStateValue M L w → IsStateValue M L w' → w = w' :=
    fun L hL w w' hw hw' => ih _ (hn ▸ hL) L rfl w w' hw hw'
  have hK := h.isCurveDiagram
  -- two resolutions at one crossing
  have hCC : ∀ (p : S) (K₁ K₂ K₁' K₂' : Set S) (v₁ v₂ v₁' v₂' : StateModule M),
      IsResolution M K p K₁ K₂ → IsResolution M K p K₁' K₂' → IsStateValue M K₁ v₁ →
      IsStateValue M K₂ v₂ → IsStateValue M K₁' v₁' → IsStateValue M K₂' v₂' →
      v₁ + v₂ = v₁' + v₂' := by
    intro p K₁ K₂ K₁' K₂' v₁ v₂ v₁' v₂' hr hr' h₁ h₂ h₁' h₂'
    obtain ⟨lt₁, lt₂⟩ := hr'.reductionSize_lt hK
    rcases hr.ambientIsotopic_or hM hr' with ⟨a₁, a₂⟩ | ⟨a₁, a₂⟩
    · rw [IH K₁' lt₁ v₁ v₁' (h₁.of_ambientIsotopic a₁) h₁',
        IH K₂' lt₂ v₂ v₂' (h₂.of_ambientIsotopic a₂) h₂']
    · rw [IH K₂' lt₂ v₁ v₂' (h₁.of_ambientIsotopic a₁) h₂',
        IH K₁' lt₁ v₂ v₁' (h₂.of_ambientIsotopic a₂) h₁', add_comm]
  -- a resolution and the removal of a loop
  have hCL : ∀ (p : S) (K₁ K₂ K' P : Set S) (c : ℤ) (v₁ v₂ w : StateModule M),
      IsCurveDiagram M K' → IsResolution M K p K₁ K₂ → IsLoopRemoval M K K' P →
      ((P = ∅ ∧ c = -2) ∨ ∃ x, P = {x} ∧ c = 2) → IsStateValue M K₁ v₁ →
      IsStateValue M K₂ v₂ → IsStateValue M K' w → v₁ + v₂ = c • w := by
    intro p K₁ K₂ K' P c v₁ v₂ w hK' hr hl hc h₁ h₂ hw
    obtain ⟨L₁, L₂, K₁', K₂', rp, r', l₁, l₂, hL₁, hL₂, hK₁', hK₂'⟩ :=
      hr.exists_commute_isLoopRemoval hK hK' hl
    obtain ⟨w₁, hw₁⟩ := hK₁'.exists_isStateValue hM
    obtain ⟨w₂, hw₂⟩ := hK₂'.exists_isStateValue hM
    rw [hCC p K₁ K₂ L₁ L₂ v₁ v₂ (c • w₁) (c • w₂) hr rp h₁ h₂
      (.of_isLoopRemoval hL₁ hK₁' l₁ hc hw₁) (.of_isLoopRemoval hL₂ hK₂' l₂ hc hw₂),
      IH K' (hl.reductionSize_lt hK) w (w₁ + w₂) hw (.resolution hK' hK₁' hK₂' r' hw₁ hw₂),
      smul_add]
  -- a resolution and any rule
  have hC : ∀ (p : S) (K₁ K₂ : Set S) (v₁ v₂ : StateModule M), IsCurveDiagram M K₁ →
      IsCurveDiagram M K₂ → IsResolution M K p K₁ K₂ → IsStateValue M K₁ v₁ →
      IsStateValue M K₂ v₂ → ∀ w : StateModule M, IsStateValue M K w → v₁ + v₂ = w := by
    intro p K₁ K₂ v₁ v₂ hK₁ hK₂ hr h₁ h₂ w hw
    cases hw with
    | irreducible hI => exact (hI.not_isResolution hr).elim
    | @resolution _ K₁' K₂' q v₁' v₂' _ hK₁' hK₂' hr' h₁' h₂' =>
      by_cases hpq : p = q
      · subst hpq
        exact hCC p K₁ K₂ K₁' K₂' v₁ v₂ v₁' v₂' hr hr' h₁ h₂ h₁' h₂'
      · obtain ⟨L₁, L₂, K₁₁, K₁₂, K₂₁, K₂₂, rq, r₁, r₂, s₁, s₂, hL₁, hL₂, hK₁₁, hK₁₂, hK₂₁,
          hK₂₂⟩ := hr.exists_commute hK hpq hr'
        obtain ⟨lt₁, lt₂⟩ := hr.reductionSize_lt hK
        obtain ⟨w₁₁, hw₁₁⟩ := hK₁₁.exists_isStateValue hM
        obtain ⟨w₁₂, hw₁₂⟩ := hK₁₂.exists_isStateValue hM
        obtain ⟨w₂₁, hw₂₁⟩ := hK₂₁.exists_isStateValue hM
        obtain ⟨w₂₂, hw₂₂⟩ := hK₂₂.exists_isStateValue hM
        rw [IH K₁ lt₁ v₁ (w₁₁ + w₁₂) h₁ (.resolution hK₁ hK₁₁ hK₁₂ r₁ hw₁₁ hw₁₂),
          IH K₂ lt₂ v₂ (w₂₁ + w₂₂) h₂ (.resolution hK₂ hK₂₁ hK₂₂ r₂ hw₂₁ hw₂₂),
          ← hCC q L₁ L₂ K₁' K₂' (w₁₁ + w₂₁) (w₁₂ + w₂₂) v₁' v₂' rq hr'
            (.resolution hL₁ hK₁₁ hK₂₁ s₁ hw₁₁ hw₂₁) (.resolution hL₂ hK₁₂ hK₂₂ s₂ hw₁₂ hw₂₂)
            h₁' h₂']
        abel
    | @loop _ K' w' _ hK' hl hw' =>
      exact hCL p K₁ K₂ K' ∅ (-2) v₁ v₂ w' hK' hr hl (Or.inl ⟨rfl, rfl⟩) h₁ h₂ hw'
    | @puncture _ K' x w' _ hK' hl hw' =>
      exact hCL p K₁ K₂ K' {x} 2 v₁ v₂ w' hK' hr hl (Or.inr ⟨x, rfl, rfl⟩) h₁ h₂ hw'
    | monogon _ hm =>
      obtain ⟨L₁, L₂, rp, hL₁, hL₂, m₁, m₂⟩ := hr.exists_hasMonogon hK hm
      rw [hCC p K₁ K₂ L₁ L₂ v₁ v₂ 0 0 hr rp h₁ h₂ (.monogon hL₁ m₁) (.monogon hL₂ m₂),
        add_zero]
  -- two removals of loops
  have hLL : ∀ (K₁ K₂ P₁ P₂ : Set S) (c₁ c₂ : ℤ) (w₁ w₂ : StateModule M),
      IsCurveDiagram M K₁ → IsCurveDiagram M K₂ → IsLoopRemoval M K K₁ P₁ →
      IsLoopRemoval M K K₂ P₂ → ((P₁ = ∅ ∧ c₁ = -2) ∨ ∃ x, P₁ = {x} ∧ c₁ = 2) →
      ((P₂ = ∅ ∧ c₂ = -2) ∨ ∃ x, P₂ = {x} ∧ c₂ = 2) → IsStateValue M K₁ w₁ →
      IsStateValue M K₂ w₂ → c₁ • w₁ = c₂ • w₂ := by
    intro K₁ K₂ P₁ P₂ c₁ c₂ w₁ w₂ hK₁ hK₂ hl₁ hl₂ hc₁ hc₂ h₁ h₂
    have lt₁ := hl₁.reductionSize_lt hK
    have lt₂ := hl₂.reductionSize_lt hK
    rcases hl₁.eq_or_exists_commute hK₁ hK₂ hl₂ with rfl | ⟨K₁₂, hK₁₂, l₁₂, l₂₁⟩
    · have ec : c₁ = c₂ := by
        rcases hc₁ with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> rcases hc₂ with ⟨rfl, rfl⟩ | ⟨y, rfl, rfl⟩
        · rfl
        · exact (hclash K K₁ y hK hK₁ hl₁ hl₂).elim
        · exact (hclash K K₁ x hK hK₁ hl₂ hl₁).elim
        · rfl
      rw [IH K₁ lt₁ w₁ w₂ h₁ h₂, ec]
    · obtain ⟨w, hw⟩ := hK₁₂.exists_isStateValue hM
      rw [IH K₁ lt₁ w₁ (c₂ • w) h₁ (.of_isLoopRemoval hK₁ hK₁₂ l₁₂ hc₂ hw),
        IH K₂ lt₂ w₂ (c₁ • w) h₂ (.of_isLoopRemoval hK₂ hK₁₂ l₂₁ hc₁ hw), smul_comm]
  -- the removal of a loop and any rule
  have hL : ∀ (K' P : Set S) (c : ℤ) (w' : StateModule M), IsCurveDiagram M K' →
      IsLoopRemoval M K K' P → ((P = ∅ ∧ c = -2) ∨ ∃ x, P = {x} ∧ c = 2) →
      IsStateValue M K' w' → ∀ w : StateModule M, IsStateValue M K w → c • w' = w := by
    intro K' P c w' hK' hl hc hw' w hw
    cases hw with
    | irreducible hI =>
      rcases hc with ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩
      · exact (hI.2.2.1 K' hl).elim
      · exact (hI.2.2.2.1 K' x hl).elim
    | @resolution _ K₁ K₂ q v₁ v₂ _ hK₁ hK₂ hr h₁ h₂ =>
      exact (hCL q K₁ K₂ K' P c v₁ v₂ w' hK' hr hl hc h₁ h₂ hw').symm
    | @loop _ K'' w'' _ hK'' hl' hw'' =>
      exact hLL K' K'' P ∅ c (-2) w' w'' hK' hK'' hl hl' hc (Or.inl ⟨rfl, rfl⟩) hw' hw''
    | @puncture _ K'' x w'' _ hK'' hl' hw'' =>
      exact hLL K' K'' P {x} c 2 w' w'' hK' hK'' hl hl' hc (Or.inr ⟨x, rfl, rfl⟩) hw' hw''
    | monogon _ hm =>
      rw [IH K' (hl.reductionSize_lt hK) w' 0 hw' (.monogon hK' (hl.hasMonogon hK' hm)),
        smul_zero]
  cases h with
  | irreducible hI =>
    cases h' with
    | irreducible hI' => rfl
    | resolution _ _ _ hr => exact (hI.not_isResolution hr).elim
    | loop _ _ hl => exact (hI.2.2.1 _ hl).elim
    | puncture _ _ hl => exact (hI.2.2.2.1 _ _ hl).elim
    | monogon _ hm => exact (hI.2.2.2.2 hm).elim
  | @resolution _ K₁ K₂ p v₁ v₂ _ hK₁ hK₂ hr h₁ h₂ => exact hC p K₁ K₂ v₁ v₂ hK₁ hK₂ hr h₁ h₂ v' h'
  | @loop _ K' w' _ hK' hl hw' => exact hL K' ∅ (-2) w' hK' hl (Or.inl ⟨rfl, rfl⟩) hw' v' h'
  | @puncture _ K' x w' _ hK' hl hw' =>
    exact hL K' {x} 2 w' hK' hl (Or.inr ⟨x, rfl, rfl⟩) hw' v' h'
  | monogon _ hm =>
    cases h' with
    | irreducible hI => exact (hI.2.2.2.2 hm).elim
    | @resolution _ K₁ K₂ p v₁ v₂ _ hK₁ hK₂ hr h₁ h₂ =>
      exact (hC p K₁ K₂ v₁ v₂ hK₁ hK₂ hr h₁ h₂ 0 (.monogon hK hm)).symm
    | @loop _ K' w' _ hK' hl hw' =>
      exact (hL K' ∅ (-2) w' hK' hl (Or.inl ⟨rfl, rfl⟩) hw' 0 (.monogon hK hm)).symm
    | @puncture _ K' x w' _ hK' hl hw' =>
      exact (hL K' {x} 2 w' hK' hl (Or.inr ⟨x, rfl, rfl⟩) hw' 0 (.monogon hK hm)).symm
    | monogon => rfl

end MarkedSurface
