/-
The signed Gauss code of an oriented code is read off every link whose projection the code
presents.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Reidemeister.GaussOfPD
import Canon.Lemmas.Reidemeister.ReadOff

/-!
# From a marking of a plane diagram to Gauss data of the link

Let the oriented code `(P, o)` be read off the plane diagram `D` through a marking `comp`, `par`
of its darts (`Diagram.PD.IsMarking`), and let `D` be the vertical projection of the link `L`.
Then the signed Gauss code `Reidemeister.gaussOfPD P o` of the code is read off `L` in the sense
of `Reidemeister.GaussReadOff`: the passage `(c, b)` sits at the parameter point of the darts of
the upper (`b = true`) or lower strand at `c`.

Together with `Reidemeister.isoCarrying_toPD_gaussOfPD` this shows that every oriented code of a
projection of `L` is, up to relabelling, the diagram code of a Gauss code read off `L`
(`Reidemeister.exists_gaussReadOff_isoCarrying_of_presents`).
-/

open scoped Manifold

namespace Reidemeister

open Diagram

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- Parameter points that are the same point of circles of length `2π`, in the two ways of
writing it. -/
theorem samePoint_iff_sameParam {i j : Fin k} {s t : ℝ} :
    SamePoint (fun _ : Fin k => 2 * Real.pi) (i, s) (j, t) ↔ SameParam i j s t := by
  constructor
  · rintro ⟨h1, m, hm⟩
    exact ⟨h1, -m, by simp only at hm; push_cast; linarith⟩
  · rintro ⟨h1, m, hm⟩
    exact ⟨h1, -m, by simp only; push_cast; linarith⟩

/-- The parameter point of the passage `(c, b)` of the code `P` under a marking of its darts: the
point at which the darts of the upper strand (`b = true`) or of the lower strand at `c` sit. -/
def markPt (P : PD) (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (c : P.Crossing) (b : Bool) :
    Fin k × ℝ :=
  (comp (c, strandSlot (P.oddOver c) b), par (c, strandSlot (P.oddOver c) b))

/-- Every dart sits at the parameter point of its passage. -/
theorem markPt_pdPassage (h : P.IsMarking o D comp par) (d : P.Dart) :
    markPt P comp par (pdPassage P d).1 (pdPassage P d).2 = (comp d, par d) := by
  obtain ⟨c, i⟩ := d
  have key : ∀ (w : Bool) (i : ZMod 4), strandSlot w (decide (i = 1 ∨ i = 3) == w) = i ∨
      strandSlot w (decide (i = 1 ∨ i = 3) == w) + 2 = i := by decide
  unfold markPt pdPassage
  simp only [PD.isOver_eq]
  rcases key (P.oddOver c) i with h1 | h1
  · rw [h1]
  · have h2 := h.1 (c, strandSlot (P.oddOver c) (decide (i = 1 ∨ i = 3) == P.oddOver c))
    simp only [PD.opp, h1] at h2
    rw [← h2.1, ← h2.2]

/-- The two darts `0` and `1` at a crossing carry the two passages. -/
theorem markPt_cases (c : P.Crossing) :
    (P.oddOver c = true ∧ markPt P comp par c true = (comp (c, 1), par (c, 1)) ∧
        markPt P comp par c false = (comp (c, 0), par (c, 0))) ∨
      (P.oddOver c = false ∧ markPt P comp par c true = (comp (c, 0), par (c, 0)) ∧
        markPt P comp par c false = (comp (c, 1), par (c, 1))) := by
  unfold markPt
  cases h : P.oddOver c
  · exact Or.inr ⟨rfl, rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩

/-- **The Gauss code of an oriented code is read off the link.**  If the oriented code `(P, o)`
is read off the plane diagram `D` through the marking `comp`, `par`, and `D` is the vertical
projection of the link `L`, then the signed Gauss code of `(P, o)` is read off `L`, the passages
sitting at the parameter points of the darts. -/
theorem gaussReadOff_of_isMarking (h : P.IsMarking o D comp par) (hD : D.IsProjectionOf L) :
    GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => L i) (markPt P comp par)
      (gaussOfPD P o).sgn (gaussOfPD P o).nxt (gaussOfPD P o).loops := by
  have hcr : ∀ c, D (comp (c, 0)) (par (c, 0)) = D (comp (c, 1)) (par (c, 1)) :=
    fun c => (h.2.1 c).1
  have hne : ∀ c, ¬ SameParam (comp (c, 0)) (comp (c, 1)) (par (c, 0)) (par (c, 1)) :=
    fun c => (h.2.1 c).2
  have hne' : ∀ c, ¬ SameParam (comp (c, 1)) (comp (c, 0)) (par (c, 1)) (par (c, 0)) :=
    fun c hs => hne c hs.symm
  have hshadow_of : ∀ {i j : Fin k} {s t : ℝ}, D i s = D j t →
      SameShadowAt (fun i => L i) (i, s) (j, t) := by
    intro i j s t hst
    rw [hD.1, hD.1] at hst
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst
    simp only [PlaneDiagram.vertProj_apply_zero, PlaneDiagram.vertProj_apply_one] at h0 h1
    exact ⟨h0, h1⟩
  have hD_of_shadow : ∀ {i j : Fin k} {s t : ℝ}, SameShadowAt (fun i => L i) (i, s) (j, t) →
      D i s = D j t := by
    intro i j s t hxy
    rw [hD.1, hD.1]
    ext a
    fin_cases a
    · simpa [vertProj] using hxy.1
    · simpa [vertProj] using hxy.2
  have hturn : ∀ (i j : Fin k) (s t : ℝ), turn (fun i => L i) (i, s) (j, t) =
      planeDet (deriv (D i) s) (deriv (D j) t) := by
    intro i j s t
    unfold turn planeDet
    simp only
    rw [(hD.deriv_apply i s).1, (hD.deriv_apply i s).2, (hD.deriv_apply j t).1,
      (hD.deriv_apply j t).2]
  have hdart : ∀ q : P.Crossing × Bool,
      markPt P comp par q.1 q.2 = (comp (pdOutDart P o q), par (pdOutDart P o q)) := by
    intro q
    have := markPt_pdPassage h (pdOutDart P o q)
    rwa [pdPassage_pdOutDart] at this
  refine ⟨fun c => ?_, fun c => ?_, fun c b c' b' hs => ?_, ?_, fun c => ?_, fun c => ?_,
    fun q => ?_, ?_⟩
  · -- shadow
    rcases markPt_cases (P := P) (comp := comp) (par := par) c with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e1, e2]
      exact hshadow_of (hcr c).symm
    · rw [e1, e2]
      exact hshadow_of (hcr c)
  · -- height
    rcases markPt_cases (P := P) (comp := comp) (par := par) c with ⟨hw, e1, e2⟩ | ⟨hw, e1, e2⟩
    · rw [e1, e2]
      have ho : D.IsOver (comp (c, 1)) (par (c, 1)) := (h.2.2.1 c).1 hw
      exact (hD.2 _ _ _ _ (hcr c).symm (hne' c)).1 ho
    · rw [e1, e2]
      have hno : ¬ D.IsOver (comp (c, 1)) (par (c, 1)) := fun ho => by
        have := (h.2.2.1 c).2 ho
        rw [hw] at this
        exact Bool.false_ne_true this
      have ho : D.IsOver (comp (c, 0)) (par (c, 0)) := (D.isOver_xor (hcr c) (hne c)).2 hno
      exact (hD.2 _ _ _ _ (hcr c) (hne c)).1 ho
  · -- different passages are different points
    have hs' := samePoint_iff_sameParam.1 hs
    have key1 : ∀ w b b' : Bool, strandSlot w b' = strandSlot w b → b = b' := by decide
    have key2 : ∀ w w' b b' : Bool, strandSlot w' b' ≠ strandSlot w b + 2 := by decide
    rcases h.eq_or_eq_opp hs' with e | e
    · have hc : c' = c := congrArg Prod.fst e
      subst hc
      exact ⟨rfl, key1 _ _ _ (congrArg Prod.snd e)⟩
    · exact absurd (congrArg Prod.snd e) (key2 _ _ _ _)
  · -- every double point is a crossing
    rintro ⟨i, s⟩ ⟨j, t⟩ hxy hnxy
    have hDxy : D i s = D j t := hD_of_shadow hxy
    have hnp : ¬ SameParam i j s t := fun hh => hnxy (samePoint_iff_sameParam.2 hh)
    have hmem : D i s ∈ D.crossings := D.mem_crossings hDxy hnp
    obtain ⟨c, -, hc⟩ := h.2.2.2.2.1.surjOn hmem
    have hx := D.sameParam_or_sameParam (hcr c) hc.symm (hne c)
    have hy := D.sameParam_or_sameParam (hcr c) (hDxy.symm.trans hc.symm) (hne c)
    rcases markPt_cases (P := P) (comp := comp) (par := par) c with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩
    · rcases hx with hx0 | hx1
      · rcases hy with hy0 | hy1
        · exact absurd (hx0.trans hy0.symm) hnp
        · refine ⟨c, false, ?_, ?_⟩
          · rw [e2]
            exact samePoint_iff_sameParam.2 hx0.symm
          · rw [Bool.not_false, e1]
            exact samePoint_iff_sameParam.2 hy1.symm
      · rcases hy with hy0 | hy1
        · refine ⟨c, true, ?_, ?_⟩
          · rw [e1]
            exact samePoint_iff_sameParam.2 hx1.symm
          · rw [Bool.not_true, e2]
            exact samePoint_iff_sameParam.2 hy0.symm
        · exact absurd (hx1.trans hy1.symm) hnp
    · rcases hx with hx0 | hx1
      · rcases hy with hy0 | hy1
        · exact absurd (hx0.trans hy0.symm) hnp
        · refine ⟨c, true, ?_, ?_⟩
          · rw [e1]
            exact samePoint_iff_sameParam.2 hx0.symm
          · rw [Bool.not_true, e2]
            exact samePoint_iff_sameParam.2 hy1.symm
      · rcases hy with hy0 | hy1
        · refine ⟨c, false, ?_, ?_⟩
          · rw [e2]
            exact samePoint_iff_sameParam.2 hx1.symm
          · rw [Bool.not_false, e1]
            exact samePoint_iff_sameParam.2 hy0.symm
        · exact absurd (hx1.trans hy1.symm) hnp
  · -- transversality
    rcases markPt_cases (P := P) (comp := comp) (par := par) c with ⟨-, e1, e2⟩ | ⟨-, e1, e2⟩
    · rw [e1, e2, hturn]
      exact D.planeDet_deriv_ne_zero (hcr c).symm (hne' c)
    · rw [e1, e2, hturn]
      exact D.planeDet_deriv_ne_zero (hcr c) (hne c)
  · -- signs
    have h4 := h.2.2.2.1 c
    have hΔ := D.planeDet_deriv_ne_zero (hcr c) (hne c)
    rw [gaussOfPD_sgn]
    rcases markPt_cases (P := P) (comp := comp) (par := par) c with ⟨hw, e1, e2⟩ | ⟨hw, e1, e2⟩
    · rw [e1, e2, hturn, hw, Diagram.planeDet_swap]
      constructor
      · intro hh
        have hx : ¬ o.out (c, 0) = o.out (c, 1) := by
          intro e
          rw [e] at hh
          simp at hh
        have := lt_of_le_of_ne (not_lt.1 (mt h4.2 hx)) hΔ
        linarith
      · intro hh
        have hx : ¬ o.out (c, 0) = o.out (c, 1) := fun e => by
          have := h4.1 e
          linarith
        cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1) <;> simp_all
    · rw [e1, e2, hturn, hw]
      have : ((o.out (c, 0) == o.out (c, 1)) != false) = true ↔ o.out (c, 0) = o.out (c, 1) := by
        cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp
      exact this.trans h4
  · -- successor
    have hout : o.out (pdOutDart P o q) = true := out_pdOutDart P o q
    have hpn : markPt P comp par ((gaussOfPD P o).nxt q).1 ((gaussOfPD P o).nxt q).2 =
        (comp (P.edge (pdOutDart P o q)), par (P.edge (pdOutDart P o q))) := by
      rw [gaussOfPD_nxt]
      exact markPt_pdPassage h (P.edge (pdOutDart P o q))
    obtain ⟨δ, hδ, ⟨hc, m, hm⟩, hfree⟩ := h.2.2.2.2.2.1 (pdOutDart P o q) hout
    have hδ2 : δ ≤ 2 * Real.pi := by
      by_contra hcon
      refine hfree (2 * Real.pi) ⟨by positivity, lt_of_not_ge hcon⟩ ?_
      rw [D.periodic]
      exact h.mem_crossings _
    unfold IsNextPassage
    simp only [hdart q, hpn]
    refine ⟨hc, -m, ?_, ?_, fun q' l hq' hcon => ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
    · rw [hdart q'] at hq' hcon
      simp only at hq' hcon
      refine hfree (par (pdOutDart P o q') + l * (2 * Real.pi) - par (pdOutDart P o q))
        ⟨by linarith [hcon.1], ?_⟩ ?_
      · have := hcon.2
        push_cast at this
        linarith
      · have e : par (pdOutDart P o q) + (par (pdOutDart P o q') + l * (2 * Real.pi) -
            par (pdOutDart P o q)) = par (pdOutDart P o q') + l * (2 * Real.pi) := by ring
        rw [e, ← hq', (D.periodic _).int_mul l]
        exact h.mem_crossings _
  · -- components without crossings
    rw [gaussOfPD_loops, h.2.2.2.2.2.2]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun hi c b hc => ?_, fun hi t ht => ?_⟩)
    · refine hi (par (c, strandSlot (P.oddOver c) b)) ?_
      have := h.mem_crossings (c, strandSlot (P.oddOver c) b)
      rwa [show comp (c, strandSlot (P.oddOver c) b) = i from hc] at this
    · obtain ⟨d, hd⟩ := h.exists_comp_eq ht
      refine hi (pdPassage P d).1 (pdPassage P d).2 ?_
      rw [markPt_pdPassage h d]
      exact hd

end Reidemeister
