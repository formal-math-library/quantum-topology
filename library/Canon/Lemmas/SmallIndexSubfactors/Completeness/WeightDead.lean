import Canon.Lemmas.SmallIndexSubfactors.Enumeration.BranchForms
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Refutation
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.WeightForms
import Canon.Lemmas.SmallIndexSubfactors.ReducedIndex.SmallWeights
import Canon.Lemmas.SmallIndexSubfactors.Vines.TranslateSign

/-!
# States refuted by their weights

A table gives for some states refutations of the facts about their weights: one for each of the
first few lengths of the chain of the right parity, and one for all greater lengths. A state
refuted in this way is no truncation of a standard λ-lattice of modulus `√5`: the facts are those
of `weightForms` followed by those of `branchForms`, and a weight below `89 / 50` is one of four
Jones values.

## Main results

* `SmallIndexSubfactors.false_of_weightDead`: soundness of the test.
-/

open Subfactor.Gap GapArithmetic SmallIndexSubfactors.Enumeration SmallIndexSubfactors.Vines

namespace SmallIndexSubfactors

/-- The refutations of one state: of the lengths `r`, `r + 2`, …, and of all greater ones. -/
structure WeightCertificate where
  /-- The refutations of single lengths. -/
  single : List WeightProof
  /-- The refutation of all greater lengths, not needed when the search starts at the base. -/
  tail : Option WeightProof

/-- The test that a certificate refutes a state with `r` chain edges. -/
def weightRefuted (r : ℕ) (s : List LevelUnits) (C : WeightCertificate) : Bool :=
  let fs := weightForms r s ++ branchForms r s
  Nat.ble 1 r &&
    C.single.zipIdx.all (fun p => refutedBy (fun A B D => negAt A B D (r + 2 * p.2)) fs p.1) &&
    match C.tail with
    | none => decide (r < 4) && Nat.ble 1 C.single.length
    | some p =>
      refutedBy (fun A B D => negForTranslates A B D (r + 2 * C.single.length) 24) fs p

/-- The test that the table has a certificate refuting the state. -/
def weightDead (table : List (List LevelUnits × WeightCertificate)) (r : ℕ)
    (s : List LevelUnits) : Bool :=
  table.any fun e => decide (e.1 = s) && weightRefuted r s e.2

/-- When every certificate of the table refutes its state, the test only looks the state up. -/
theorem weightDead_eq_any {table : List (List LevelUnits × WeightCertificate)} {r : ℕ}
    (h : ∀ e ∈ table, weightRefuted r e.1 e.2 = true) (s : List LevelUnits) :
    weightDead table r s = table.any fun e => decide (e.1 = s) := by
  rw [weightDead, Bool.eq_iff_iff]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨e, he, hs, _⟩ => ⟨e, he, hs⟩, fun ⟨e, he, hs⟩ => ⟨e, he, hs, hs ▸ h e he⟩⟩

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- A weight of a standard λ-lattice is `1`, `√2`, the golden ratio, `√3` or at least
`89 / 50`. -/
theorem wt_five_cases {L : LambdaLattice 𝔄} (hst : L.IsStandard) (v : L.PrincipalVertex) :
    L.wgraph.wt v = 1 ∨ L.wgraph.wt v = √2 ∨ L.wgraph.wt v = (1 + √5) / 2 ∨
      L.wgraph.wt v = √3 ∨ 89 / 50 ≤ L.wgraph.wt v := by
  by_cases h : L.wgraph.wt v < 89 / 50
  · rcases wt_cases_of_lt hst v h with h | h | h | h
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]
  · exact .inr (.inr (.inr (.inr (not_lt.1 h))))

/-- **Soundness of the test.** -/
theorem false_of_weightDead {L : LambdaLattice 𝔄} (hst : L.IsStandard) (hd : L.modulus = √5)
    {table : List (List LevelUnits × WeightCertificate)} {m r : ℕ} (hm : Even m)
    (hmr : m = 0 ∨ 4 ≤ r) {c : ℕ → L.PrincipalVertex} {c' : ℕ → L.dual.PrincipalVertex}
    (hc : L.wgraph.IsChainOf (m + r + 1) c) (hc' : L.dual.wgraph.IsChainOf (m + r + 1) c')
    {lv : ℕ → List L.PrincipalVertex} {lv' : ℕ → List L.dual.PrincipalVertex}
    {s : List LevelUnits} (h : IsTruncationFrom (depthMatching L hst) m lv lv' s)
    (hdead : weightDead table r s = true) : False := by
  simp only [weightDead, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hdead
  obtain ⟨⟨_, single, tail⟩, -, -, hC⟩ := hdead
  simp only [weightRefuted, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at hC
  obtain ⟨⟨hr, hsingle⟩, htail⟩ := hC
  have hf : ∀ f ∈ weightForms r s ++ branchForms r s,
      0 ≤ f.eval (stateWeight L.wgraph L.dual.wgraph lv lv') (cheb (√5) (m + r))
        (cheb (√5) (m + r - 1)) := fun f hf =>
    (List.mem_append.1 hf).elim (eval_weightForms_nonneg hst hd hc hc' h)
      (eval_branchForms_nonneg hst hd hr hc hc' h)
  have hw : ∀ x, stateWeight L.wgraph L.dual.wgraph lv lv' x = 1 ∨
      stateWeight L.wgraph L.dual.wgraph lv lv' x = √2 ∨
      stateWeight L.wgraph L.dual.wgraph lv lv' x = (1 + √5) / 2 ∨
      stateWeight L.wgraph L.dual.wgraph lv lv' x = √3 ∨
      89 / 50 ≤ stateWeight L.wgraph L.dual.wgraph lv lv' x
    | (false, _) => wt_five_cases hst _
    | (true, _) => wt_five_cases (L.dual_isStandard hst) _
  obtain ⟨j, rfl⟩ := hm
  by_cases hj : j < single.length
  · refine false_of_refutedBy (fun A B D hn => ?_) hw hf
      (hsingle (single[j], j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hj)))
    rw [show j + j + r = r + 2 * j by ring]
    exact lt_zero_of_negAt (by omega) hn
  · cases tail with
    | none =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at htail
      omega
    | some p =>
      refine false_of_refutedBy (fun A B D hn => ?_) hw hf htail
      have := lt_zero_of_negForTranslates (m := 2 * (j - single.length)) (by omega)
        (even_two_mul _) hn
      rwa [show 2 * (j - single.length) + (r + 2 * single.length) = j + j + r by omega] at this

end SmallIndexSubfactors
