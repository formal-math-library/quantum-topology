import Canon.Other.Proofs.Knot.Diagram.Cable
import Canon.Other.Proofs.Knot.Diagram.Components
import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix

/-!
# The components of a drawn diagram and the order of its crossings along them

A drawing matches the components of a diagram with those of the link, and along each component
the first return to any set of visits is the next of them in the order of the parameter.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- The matching of the components of a drawn diagram with those of the link. -/
def Drawing.componentEquiv (W : D.Drawing L) : D.Component ≃ Fin L.numComponents :=
  W.toVisits.exists_componentEquiv.choose

/-- The matching sends the component through a visit to that of its strand. -/
lemma Drawing.componentEquiv_componentAt (W : D.Drawing L) (v : Fin D.numCrossings × Bool) :
    W.componentEquiv (D.componentAt v) = (W.strand v).1 :=
  W.toVisits.exists_componentEquiv.choose_spec v

/-- The component through a visit, read off from the link. -/
lemma Drawing.componentAt_eq (W : D.Drawing L) (v : Fin D.numCrossings × Bool) :
    D.componentAt v = W.componentEquiv.symm (W.strand v).1 := by
  rw [← W.componentEquiv_componentAt, Equiv.symm_apply_apply]

/-- A visit stays a double point after whole turns. -/
lemma Visits.isDoublePoint_add_int (V : D.Visits L) (v : Fin D.numCrossings × Bool) (m : ℤ) :
    L.IsDoublePoint ((V.strand v).1, (V.strand v).2 + m) :=
  (L.isDoublePoint_iff_of_eq_add_int _ _ m).2 ((V.mem_range _).1 ⟨v, rfl⟩).2

/-- The next visit is the next double point along the component. -/
lemma Visits.nextVisit_spec (V : D.Visits L) (v : Fin D.numCrossings × Bool) :
    (V.strand (D.nextVisit v)).1 = (V.strand v).1 ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (V.strand v).2 + δ = (V.strand (D.nextVisit v)).2 + k) ∧
      ∀ z (m : ℤ), (V.strand z).1 = (V.strand v).1 →
        (V.strand z).2 + m ∉ Ioo (V.strand v).2 ((V.strand v).2 + δ) := by
  obtain ⟨c', b', he, hc, δ, hδ, hδ1, hk, hgap⟩ := V.next v.1 v.2
  have hn : D.nextVisit v = (c', b') := by
    show D.visitOfSlot (D.edge (v.1, D.outSlot v.1 v.2)) = _
    rw [he, D.visitOfSlot_inSlot]
  rw [hn]
  exact ⟨hc, δ, hδ, hδ1, hk, fun z m hz hmem => hgap _ hmem (hz ▸ V.isDoublePoint_add_int z m)⟩

/-- The first return of the next visit to a set of visits is the next of them along the
component. -/
theorem Visits.firstReturn_spec (V : D.Visits L) (p : Fin D.numCrossings × Bool → Prop)
    [DecidablePred p] (v : {v // p v}) :
    (V.strand (firstReturn D.nextVisit p v).1).1 = (V.strand v.1).1 ∧
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      (∃ k : ℤ, (V.strand v.1).2 + δ = (V.strand (firstReturn D.nextVisit p v).1).2 + k) ∧
      ∀ z (m : ℤ), p z → (V.strand z).1 = (V.strand v.1).1 →
        (V.strand z).2 + m ∉ Ioo (V.strand v.1).2 ((V.strand v.1).2 + δ) := by
  classical
  have hIco : ∀ z, (V.strand z).2 ∈ Ico (0 : ℝ) 1 := fun z => ((V.mem_range _).1 ⟨z, rfl⟩).1
  set i := (V.strand v.1).1
  set s := (V.strand v.1).2
  let S : Finset (Fin D.numCrossings × Bool) :=
    Finset.univ.filter fun z => p z ∧ (V.strand z).1 = i
  let dist : Fin D.numCrossings × Bool → ℝ := fun z =>
    if s < (V.strand z).2 then (V.strand z).2 - s else (V.strand z).2 + 1 - s
  obtain ⟨w, hwS, hwmin⟩ := S.exists_min_image dist ⟨v.1, by simp [S, v.2, i]⟩
  obtain ⟨hwp, hwi⟩ : p w ∧ (V.strand w).1 = i := by simpa [S] using hwS
  have hdist : ∀ z, 0 < dist z ∧ dist z ≤ 1 ∧ ∃ k : ℤ, s + dist z = (V.strand z).2 + k := by
    intro z
    simp only [dist]
    split_ifs with h
    · exact ⟨by linarith, by linarith [(hIco z).2, (hIco v.1).1],
        0, by push_cast; ring⟩
    · exact ⟨by linarith [(hIco z).1, (hIco v.1).2], by linarith, 1, by push_cast; ring⟩
  have hmin : ∀ z (m : ℤ), p z → (V.strand z).1 = i → (V.strand z).2 + m ∉ Ioo s (s + dist w) := by
    intro z m hz hzi hmem
    have h1 := hwmin z (by simp [S, hz, hzi])
    obtain ⟨hz1, hz2, k, hk⟩ := hdist z
    have hwle := (hdist w).2.1
    have hlt : |((m - k : ℤ) : ℝ)| < 1 := by
      rw [abs_lt]; push_cast; constructor <;> linarith [hmem.1, hmem.2]
    have : m = k := by
      have := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt : |m - k| < 1)
      omega
    subst this
    linarith [hmem.2]
  have key : ∀ n, n ≤ returnTime D.nextVisit p v.1 + 1 →
      (∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ dist w ∧ (0 < n → 0 < δ) ∧
        (V.strand (D.nextVisit^[n] v.1)).1 = i ∧
        ∃ k : ℤ, s + δ = (V.strand (D.nextVisit^[n] v.1)).2 + k ∧
          (δ = dist w → n = returnTime D.nextVisit p v.1 + 1)) := by
    intro n hn
    induction n with
    | zero =>
      exact ⟨0, le_rfl, (hdist w).1.le, fun h => absurd h (lt_irrefl 0), rfl, 0,
        by simp [s], fun h => absurd h (hdist w).1.ne⟩
    | succ n ih =>
      obtain ⟨δ, hδ0, hδw, -, hi, k, hk, hlast⟩ := ih (by omega)
      have hδlt : δ < dist w := lt_of_le_of_ne hδw fun h => by have := hlast h; omega
      obtain ⟨hi', δ', hδ', -, ⟨k', hk'⟩, hgap⟩ := V.nextVisit_spec (D.nextVisit^[n] v.1)
      rw [Function.iterate_succ_apply']
      obtain ⟨-, -, kw, hkw⟩ := hdist w
      have hle : δ + δ' ≤ dist w := by
        by_contra hcon
        push Not at hcon
        refine hgap w (kw - k) (hwi.trans hi.symm) ?_
        push_cast
        constructor <;> linarith
      refine ⟨δ + δ', by linarith, hle, fun _ => by linarith, hi'.trans hi, k + k',
        by push_cast; linarith, fun heq => ?_⟩
      have hsame : D.nextVisit (D.nextVisit^[n] v.1) = w := by
        refine V.injective (Prod.ext ((hi'.trans hi).trans hwi.symm) ?_)
        have hm : (V.strand (D.nextVisit (D.nextVisit^[n] v.1))).2 - (V.strand w).2 =
            ((kw - k - k' : ℤ) : ℝ) := by push_cast; linarith
        have hlt : |((kw - k - k' : ℤ) : ℝ)| < 1 := by
          rw [← hm, abs_lt]
          constructor <;> linarith [(hIco w).1, (hIco w).2,
            (hIco (D.nextVisit (D.nextVisit^[n] v.1))).1,
            (hIco (D.nextVisit (D.nextVisit^[n] v.1))).2]
        have h0 : kw - k - k' = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        rw [h0] at hm
        push_cast at hm
        linarith
      by_contra hne
      refine (returnTime_spec D.nextVisit p v.2).2 n (by omega) ?_
      rw [Function.iterate_succ_apply', hsame]
      exact hwp
  obtain ⟨δ, -, hδw, hpos, hi, k, hk, -⟩ := key _ le_rfl
  have hδ : 0 < δ := hpos (Nat.succ_pos _)
  have hge : dist w ≤ δ := by
    by_contra hcon
    push Not at hcon
    refine hmin _ k (returnTime_spec D.nextVisit p v.2).1 hi ?_
    constructor <;> linarith
  exact ⟨hi, dist w, (hdist w).1, (hdist w).2.1, ⟨k, by
    show s + dist w = (V.strand (D.nextVisit^[_] v.1)).2 + k
    linarith⟩, hmin⟩

end Canon.LinkDiagram
