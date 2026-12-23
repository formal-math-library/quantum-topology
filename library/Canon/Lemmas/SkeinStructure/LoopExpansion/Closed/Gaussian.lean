/-
Rationality of the paired loop parts of marked graphs with marked struts.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Marked
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Total

/-!
# Pairing with marked struts and loop graphs with rational marks

Let a marked graph have its legs on vertices, no marks on the legs and marks of a monoid `P` at
their edges, and let `B` solve `B = A + A D B` with entries in a space `S` stable under `P`. Its
legs are eliminated two at a time, each new edge taking an entry of `B`, until a graph without
legs is left: so with two or more loops its values form a sum of series of marked loop graphs
with marks in `S`.

## Main results

* `SkeinStructure.LoopExpansion.totalValue_mem_loopGraphSpan`: the values form such a sum.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

variable {k : Type*} [Field k] [CharZero k] {V : Type} [Fintype V] [DecidableEq V] {ι : Type*}
  [Fintype ι] {ℓ : ℕ} {A : Matrix ι ι k} {D : Matrix ι ι (PowerSeries k)}
  {S : Submodule ℚ (PowerSeries k)}

/-- The values of a marked graph without legs. -/
theorem totalValue_mem_loopGraphSpan_of_isEmpty (hℓ : 2 ≤ ℓ) {L : Type} [Fintype L]
    [DecidableEq L] [IsEmpty L] (G : Diagram V L) (c : L → ι) (f : HalfEdge V L → PowerSeries k)
    (hedge : ∀ h, f h * PowerSeries.rescale (-1) (f (G.pair h)) ∈ S ∨
      f (G.pair h) * PowerSeries.rescale (-1) (f h) ∈ S) :
    (fun n => if Fintype.card V / 2 ≤ n then
      totalValue ℓ A D G c f (n - Fintype.card V / 2) else 0) ∈ loopGraphSpan ℓ S := by
  classical
  let p : LegPairs (L ⊕ Fin 0 × Bool) := ⟨id, fun _ => rfl⟩
  have hT : ∀ d, totalValue ℓ A D G c f d =
      closedValue k ℓ (addStruts G (Fin 0)) p (strutMarks D default f) d := fun d => by
    rw [totalValue, Finset.sum_range_succ', Finset.sum_eq_zero fun N _ => by
      rw [strutValue_succ_eq_zero hℓ, smul_zero]]
    simp only [strutValue, Fintype.sum_unique, pairValue, zero_add]
    have hsing : (Finset.univ : Finset (LegPairs (L ⊕ Fin 0 × Bool))).filter
        (fun m => ∀ l, m.1 l ≠ l) = {p} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subtype.ext (funext isEmptyElim), fun _ => isEmptyElim⟩
    rw [hsing, Finset.sum_singleton, pairWeight, movedPairs]
    simp [strutWeight]
  simp only [hT]
  refine closedValue_mem_loopGraphSpan _ _ _ fun x => ?_
  obtain ⟨h, rfl⟩ | ⟨u, e, rfl⟩ := keptHalf_or_end x
  · rw [addStruts_keptHalf, strutMarks_keptHalf, strutMarks_keptHalf]
    exact hedge h
  · exact u.elim0

variable {B : Matrix ι ι (PowerSeries k)} {P : Submonoid (PowerSeries k)}

/-- **Pairing with marked struts.** With two or more loops the values of a marked graph with its
legs on vertices form a sum of series of marked loop graphs with marks in `S`. -/
theorem totalValue_mem_loopGraphSpan (hℓ : 2 ≤ ℓ) (hA : A.IsSymm)
    (hD : ∀ i j, PowerSeries.rescale (-1) (D i j) = D j i)
    (hD0 : ∀ i j, PowerSeries.X ∣ D i j)
    (hB : ∀ i l, B i l = PowerSeries.C (A i l) + ∑ j, ∑ j', A i j • (D j j' * B j' l))
    (hσ : ∀ p ∈ P, PowerSeries.rescale (-1) p ∈ P) (hPS : ∀ p ∈ P, ∀ s ∈ S, p * s ∈ S)
    (hBS : ∀ i j, B i j ∈ S) {L : Type} [Fintype L] [DecidableEq L] (G : Diagram V L) (c : L → ι)
    (f : HalfEdge V L → PowerSeries k) (hG : G.LegsOnVertices)
    (hleg : ∀ l, f (Sum.inr l) = 1) (hlegP : ∀ l, f (G.pair (Sum.inr l)) ∈ P)
    (hedge : ∀ v w, G.pair (Sum.inl v) = Sum.inl w →
      f (Sum.inl v) * PowerSeries.rescale (-1) (f (Sum.inl w)) ∈ S ∨
        f (Sum.inl w) * PowerSeries.rescale (-1) (f (Sum.inl v)) ∈ S) :
    (fun n => if Fintype.card V / 2 ≤ n then
      totalValue ℓ A D G c f (n - Fintype.card V / 2) else 0) ∈ loopGraphSpan ℓ S := by
  classical
  suffices H : ∀ (N : ℕ) (L : Type) [Fintype L] [DecidableEq L], Fintype.card L = N →
      ∀ (G : Diagram V L) (c : L → ι) (f : HalfEdge V L → PowerSeries k), G.LegsOnVertices →
        (∀ l, f (Sum.inr l) = 1) → (∀ l, f (G.pair (Sum.inr l)) ∈ P) →
        (∀ v w, G.pair (Sum.inl v) = Sum.inl w →
          f (Sum.inl v) * PowerSeries.rescale (-1) (f (Sum.inl w)) ∈ S ∨
            f (Sum.inl w) * PowerSeries.rescale (-1) (f (Sum.inl v)) ∈ S) →
        (fun n => if Fintype.card V / 2 ≤ n then
          totalValue ℓ A D G c f (n - Fintype.card V / 2) else 0) ∈ loopGraphSpan ℓ S from
    H _ L rfl G c f hG hleg hlegP hedge
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro L _ _ hN G c f hG hleg hlegP hedge
    by_cases hL : IsEmpty L
    · refine totalValue_mem_loopGraphSpan_of_isEmpty hℓ G c f fun h => ?_
      rcases h with v | l
      · cases hv : G.pair (Sum.inl v) with
        | inl w => exact hedge v w hv
        | inr l => exact isEmptyElim l
      · exact isEmptyElim l
    obtain ⟨a⟩ := not_isEmpty_iff.1 hL
    obtain ⟨q, hq⟩ := hG a
    have hsum : (fun n => if Fintype.card V / 2 ≤ n then
        totalValue ℓ A D G c f (n - Fintype.card V / 2) else 0) =
        ∑ b ∈ Finset.univ.erase a, fun n => if Fintype.card V / 2 ≤ n then
          totalValue ℓ A D (gluePairGraph G a b) (fun l => c l.1)
            (gluedMarks G (Function.update f (Sum.inl q) (f (Sum.inl q) * B (c a) (c b))) a b)
            (n - Fintype.card V / 2) else 0 := by
      funext n
      rw [Finset.sum_apply]
      by_cases hn : Fintype.card V / 2 ≤ n
      · simp only [if_pos hn]
        exact totalValue_chain hA hD hD0 hB hq (hleg a) _
      · simp only [if_neg hn, Finset.sum_const_zero]
    rw [hsum]
    refine sum_mem fun b hb => ?_
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have hadj : G.pair (Sum.inr a) ≠ Sum.inr b := by rw [hq]; exact Sum.inl_ne_inr
    obtain ⟨r, hr⟩ := hG b
    set f' := Function.update f (Sum.inl q) (f (Sum.inl q) * B (c a) (c b)) with hf'
    -- the edges of the glued graph
    have hpair : ∀ h, glueIncl (Equiv.swap a b) ((gluePairGraph G a b).pair h) =
        if G.pair (glueIncl (Equiv.swap a b) h) = Sum.inr a then G.pair (Sum.inr b)
        else if G.pair (glueIncl (Equiv.swap a b) h) = Sum.inr b then G.pair (Sum.inr a)
        else G.pair (glueIncl (Equiv.swap a b) h) := fun h => by
      rw [glueIncl_glue_pair, Beads.glueEnd_swap G a b hab hadj]
    have hx : ∀ x : {l : L // Equiv.swap a b l = l}, x.1 ≠ a ∧ x.1 ≠ b := fun x => by
      have h := Beads.glueIncl_ne hab (Sum.inr x : HalfEdge V {l : L // Equiv.swap a b l = l})
      exact ⟨fun e => h.1 (congrArg Sum.inr e), fun e => h.2 (congrArg Sum.inr e)⟩
    have hlegpair : ∀ x : {l : L // Equiv.swap a b l = l}, ∃ t,
        G.pair (Sum.inr x.1) = Sum.inl t ∧
          (gluePairGraph G a b).pair (Sum.inr x) = Sum.inl t ∧ t ≠ q ∧ t ≠ r := fun x => by
      obtain ⟨t, ht⟩ := hG x.1
      refine ⟨t, ht, glueIncl_injective (Equiv.swap a b) ((hpair _).trans ?_), ?_, ?_⟩
      · rw [show G.pair (glueIncl (Equiv.swap a b) (Sum.inr x)) = Sum.inl t from ht,
          if_neg Sum.inl_ne_inr, if_neg Sum.inl_ne_inr]
        rfl
      · rintro rfl
        exact (hx x).1 (Sum.inr_injective (G.pair_injective (ht.trans hq.symm)))
      · rintro rfl
        exact (hx x).2 (Sum.inr_injective (G.pair_injective (ht.trans hr.symm)))
    have hinl : ∀ v, glueIncl (Equiv.swap a b)
        (Sum.inl v : HalfEdge V {l : L // Equiv.swap a b l = l}) = Sum.inl v := fun v => rfl
    have hinr : ∀ x : {l : L // Equiv.swap a b l = l}, glueIncl (Equiv.swap a b)
        (Sum.inr x : HalfEdge V {l : L // Equiv.swap a b l = l}) = Sum.inr x.1 := fun x => rfl
    have hmark : ∀ v, v ≠ q → v ≠ r → gluedMarks G f' a b (Sum.inl v) = f (Sum.inl v) :=
      fun v h1 h2 => by
      simp only [gluedMarks, hq, hr, hinl]
      rw [if_neg fun e => h1 (Sum.inl_injective e), if_neg fun e => h2 (Sum.inl_injective e)]
      exact Function.update_of_ne (fun e => h1 (Sum.inl_injective e)) _ _
    refine ih _ (hN ▸ Fintype.card_subtype_lt (x := a) (by simpa using hab.symm)) _ rfl _ _ _
      (fun x => ?_) (fun x => ?_) (fun x => ?_) fun v w hvw => ?_
    · obtain ⟨t, -, ht, -⟩ := hlegpair x
      exact ⟨t, ht⟩
    · simp only [gluedMarks, hq, hr, hinr]
      rw [if_neg Sum.inr_ne_inl, if_neg Sum.inr_ne_inl]
      exact (Function.update_of_ne Sum.inr_ne_inl _ _).trans (hleg x.1)
    · obtain ⟨t, ht, ht', htq, htr⟩ := hlegpair x
      rw [ht', hmark t htq htr, ← ht]
      exact hlegP x.1
    · have hnew : gluedMarks G f' a b (Sum.inl q) ∈ S := by
        have hqr : (Sum.inl q : HalfEdge V L) ≠ Sum.inl r := fun e =>
          hab (Sum.inr_injective (G.pair_injective (hq.trans (e.trans hr.symm))))
        simp only [gluedMarks, hq, hr, hinl]
        rw [if_true, hf', Function.update_self, Function.update_of_ne Sum.inr_ne_inl,
          Function.update_of_ne hqr.symm, hleg b, one_mul, mul_right_comm]
        exact hPS _ (P.mul_mem (hq ▸ hlegP a) (hσ _ (hr ▸ hlegP b))) _ (hBS _ _)
      have hone : gluedMarks G f' a b (Sum.inl r) = 1 := by
        have hrq : r ≠ q := fun e =>
          hab (Sum.inr_injective
              (G.pair_injective (hq.trans ((congrArg Sum.inl e.symm).trans hr.symm))))
        simp only [gluedMarks, hq, hr, hinl]
        rw [if_neg fun e => hrq (Sum.inl_injective e), if_true]
      have h' := (congrArg (glueIncl (Equiv.swap a b)) hvw).symm.trans (hpair (Sum.inl v))
      simp only [hinl] at h'
      split_ifs at h' with h1 h2
      · obtain rfl : v = q := Sum.inl_injective ((by rw [← h1, G.pair_pair] :
          (Sum.inl v : HalfEdge V L) = G.pair (Sum.inr a)).trans hq)
        obtain rfl : w = r := Sum.inl_injective (h'.trans hr)
        left
        rw [hone, map_one, mul_one]
        exact hnew
      · obtain rfl : v = r := Sum.inl_injective ((by rw [← h2, G.pair_pair] :
          (Sum.inl v : HalfEdge V L) = G.pair (Sum.inr b)).trans hr)
        obtain rfl : w = q := Sum.inl_injective (h'.trans hq)
        right
        rw [hone, map_one, mul_one]
        exact hnew
      · have hv1 : v ≠ q := fun e => h1 (by rw [e, ← hq, G.pair_pair])
        have hv2 : v ≠ r := fun e => h2 (by rw [e, ← hr, G.pair_pair])
        have hw1 : w ≠ q := fun e => Sum.inl_ne_inr
          (show Sum.inl v = Sum.inr a by rw [← G.pair_pair (Sum.inl v), ← h', e, ← hq, G.pair_pair])
        have hw2 : w ≠ r := fun e => Sum.inl_ne_inr
          (show Sum.inl v = Sum.inr b by rw [← G.pair_pair (Sum.inl v), ← h', e, ← hr, G.pair_pair])
        rw [hmark v hv1 hv2, hmark w hw1 hw2]
        exact hedge v w h'.symm

end SkeinStructure.LoopExpansion

end
