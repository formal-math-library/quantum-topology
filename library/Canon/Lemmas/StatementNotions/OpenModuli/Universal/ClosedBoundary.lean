/-
The boundary of the disc of a closed path.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Contraction

/-!
# The boundary of the disc of a closed path

The pairing is a cycle. So the boundary of the disc of a closed path consists of the summands of the
A∞ relation, closed by the pairing.

## Main results

* `StatementNotions.OpenModuli.Universal.d_closing`
* `StatementNotions.OpenModuli.Universal.Contraction.exists_d_closedDisc`
-/

universe u

noncomputable section

namespace StatementNotions.OpenModuli.Universal

open CategoryTheory ChainDGCategory ChainFactorization OrientedCategory
  ChainFactorization.DerivedExtension

variable {L : Type u} {S : OrientedCategory L} {K : Type u} [CommRing K] {d : ℤ}
  {disc : ∀ g : Disc L, (sequence g.source : ChainCategory S K d) ⟶ sequence g.target}

/-- The pairing is a cycle, so closing commutes with boundaries up to sign. -/
theorem d_closing {a : List (L × L)} {p q : L} {i : ℤ} (hi : pairing disc p q ∈ homDeg _ _ i)
    (h0 : ChainDGCategory.d _ _ (pairing disc p q) = 0)
    (f : (sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]) :
    ChainDGCategory.d _ _ (closing disc f) =
      i.negOnePow • closing disc (ChainDGCategory.d _ _ f) := by
  have h1 : ChainDGCategory.d _ _ (right f [(q, p)]) = right (ChainDGCategory.d _ _ f) [(q, p)] :=
    d_between (c := []) (e := [(q, p)]) f
  rw [closing_eq, closing_eq, d_comp _ hi, h0, Limits.comp_zero, zero_add, h1]

theorem closing_mem_homDeg {a : List (L × L)} {p q : L} {i j : ℤ}
    (hi : pairing disc p q ∈ homDeg _ _ i)
    {f : (sequence a : ChainCategory S K d) ⟶ sequence [(p, q)]} (hf : f ∈ homDeg _ _ j) :
    closing disc f ∈ homDeg _ _ (j + i) := by
  have h1 : right f [(q, p)] ∈ homDeg _ _ j := between_mem (c := []) (e := [(q, p)]) hf
  rw [closing_eq]
  exact comp_mem h1 hi

variable (disc) in
/-- The summands of the relation. -/
theorem map_relationSum_filter {M : Type*} [AddCommGroup M] [Module K M] (P : List L)
    (hP : 3 ≤ P.length) (φ : ((sequence (Disc.mult P hP).source : ChainCategory S K d) ⟶
      sequence (Disc.mult P hP).target) →+ M) : φ (relationSum disc P hP) =
        ∑ i ∈ (Finset.range P.length ×ˢ Finset.range P.length).filter
          fun i => i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length,
            (((((i.1 : ℤ) + i.2 * ((P.length : ℤ) - 1 - i.1 - i.2)).negOnePow : ℤˣ) : ℤ) : K) •
              if h : i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length then
                φ (relationTerm disc P hP i.1 i.2 h.1 h.2.1 h.2.2)
              else 0 := by
  rw [map_relationSum disc P hP φ le_rfl, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  · rfl

theorem unit_smul_neg_sum {M ι : Type*} [AddCommGroup M] [Module K M] (e : ℤˣ) (s : Finset ι)
    (k : ι → K) (m : ι → M) :
    e • -∑ i ∈ s, k i • m i = ∑ i ∈ s, (-(((e : ℤ) : K) * k i)) • m i := by
  rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_smul, mul_smul, Units.smul_def, ← Int.cast_smul_eq_zsmul K]

/-- The boundary of a closed disc consists of the discs of the relation. -/
theorem Contraction.exists_d_closedDisc (C : Contraction S K d) (P : List L) (hP : 3 ≤ P.length)
    (hP' : P ≠ []) : ∃ k : ℕ × ℕ → K, (∀ i, IsUnit (k i)) ∧
      ChainDGCategory.d _ _ (closedDisc C.disc P hP hP') =
        ∑ i ∈ (Finset.range P.length ×ˢ Finset.range P.length).filter
          fun i => i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length, k i •
            if h : i.1 + i.2 < P.length ∧ 2 ≤ i.2 ∧ i.2 + 2 ≤ P.length then
              closing C.disc (p := P.head hP') (q := P.getLast hP')
                (relationTerm C.disc P hP i.1 i.2 h.1 h.2.1 h.2.2)
            else 0 := by
  have h1 := d_closing (C.disc_mem_homDeg (.pairing (P.head hP') (P.getLast hP')))
    (C.d_small (.pairing (P.head hP') (P.getLast hP')) trivial) (C.mult P hP)
  let φ := closingHom C.disc (ChainFactorization.arcs P) (P.head hP') (P.getLast hP')
  have h2 := (congrArg φ (C.d_mult P hP)).trans ((map_neg _ _).trans
    (congrArg Neg.neg (map_relationSum_filter C.disc P hP φ)))
  have h3 (e : ℤˣ) : IsUnit ((e : ℤ) : K) := e.isUnit.map (Int.castRingHom K)
  exact ⟨_, fun i => ((h3 _).mul (h3 _)).neg, h1.trans ((congrArg _ h2).trans
    (unit_smul_neg_sum _ _ _ _))⟩

end StatementNotions.OpenModuli.Universal
