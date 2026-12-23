/-
The meetings with a ray of an annular diagram, on the arcs of its Gauss code.
-/
import Canon.Lemmas.Diagram.AnnularWeight
import Canon.Lemmas.Reidemeister.GaussOfPDPlanar
import Canon.Lemmas.Reidemeister.ReadOffPresents
import Canon.Lemmas.Reidemeister.Weighted.Hits

/-!
# Annular diagrams and the weights of their Gauss codes

An annular code that is read off a plane diagram records the meetings of the diagram with a ray.
The signed Gauss code of the code is read off the link, and the alternating sums of the meetings
on its arcs are the weights `Diagram.AnnularPD.arcSign` of the arcs of the annular code.

## Main results

* `Diagram.AnnularPD.Presents.exists_hitWeights`.
-/

open scoped Manifold

namespace Reidemeister

open Diagram

variable {k : ℕ} {D : PD} {o : D.Orientation} {P : PlaneDiagram k} {comp : D.Dart → Fin k}
  {par : D.Dart → ℝ}

/-- A crossing on a curve of a marking is a dart on that curve. -/
theorem exists_dart_of_mem_crossings (h : D.IsMarking o P comp par) {i : Fin k} {t : ℝ}
    (ht : P i t ∈ P.crossings) : ∃ d, SameParam (comp d) i (par d) t := by
  obtain ⟨c, -, hc⟩ := h.2.2.2.2.1.surjOn ht
  rcases P.sameParam_or_sameParam (h.2.1 c).1 hc.symm (h.2.1 c).2 with h1 | h1
  · exact ⟨(c, 0), h1.symm⟩
  · exact ⟨(c, 1), h1.symm⟩

/-- A point on the free arc from a departing dart lies on the arc out of the passage of the dart,
and on no other arc. -/
theorem arcContains_iff_of_arc (h : D.IsMarking o P comp par)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hP : P.IsProjectionOf L) {d : D.Dart} (hd : o.out d = true) {y : Fin k × ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hy : SameParam y.1 (comp d) y.2 (par d + θ))
    (hfree : ∀ τ ∈ Set.Ioc 0 θ, P (comp d) (par d + τ) ∉ P.crossings) (q : D.Crossing × Bool) :
    ArcContains (fun _ : Fin k => 2 * Real.pi) (fun q => markPt D comp par q.1 q.2) q y ↔
      q = pdPassage D d := by
  obtain ⟨hi, m, hm⟩ := hy
  have hmark : ∀ e, (fun q => markPt D comp par q.1 q.2) (pdPassage D e) = (comp e, par e) :=
    fun e => markPt_pdPassage h e
  set d' := pdOutDart D o q with hd'
  have hq : (fun q => markPt D comp par q.1 q.2) q = (comp d', par d') := by
    rw [← hmark d', hd', pdPassage_pdOutDart]
  constructor
  · rintro ⟨h1, j, h2, h3⟩
    rw [hq] at h1 h2 h3
    simp only at h1 h2 h3
    -- no crossing lies on the curve between the passage and the point
    have hno : ∀ u, par d' < u → u ≤ y.2 + j * (2 * Real.pi) →
        P (comp d') u ∉ P.crossings := by
      intro u hu1 hu2 hcr
      obtain ⟨e, he1, l, hl⟩ := exists_dart_of_mem_crossings h hcr
      refine h3 (pdPassage D e) (-l) ?_ ?_
      · exact (congrArg Prod.fst (hmark e)).trans he1
      · rw [show (markPt D comp par (pdPassage D e).1 (pdPassage D e).2).2 = par e from
          congrArg Prod.snd (hmark e)]
        push_cast
        exact ⟨by linarith, by linarith⟩
    have hcd : comp d = comp d' := hi.symm.trans h1
    have hper : ∀ (e : D.Dart) (n : ℤ),
        P (comp e) (par e + n * (2 * Real.pi)) ∈ P.crossings := fun e n => by
      rw [show P (comp e) (par e + n * (2 * Real.pi)) = P (comp e) (par e) from
        (P.periodic (comp e)).int_mul n (par e)]
      exact h.mem_crossings e
    rcases lt_trichotomy (par d + (m + j : ℤ) * (2 * Real.pi)) (par d') with hlt | heq | hgt
    · exfalso
      refine hfree (par d' - (par d + (m + j : ℤ) * (2 * Real.pi)))
        ⟨by linarith, by push_cast at hlt ⊢; linarith⟩ ?_
      have := hper d' (-(m + j))
      rw [← hcd] at this
      convert this using 2
      push_cast
      ring
    · have hs : SamePoint (fun _ : Fin k => 2 * Real.pi)
          ((fun q => markPt D comp par q.1 q.2) q)
          ((fun q => markPt D comp par q.1 q.2) (pdPassage D d)) := by
        rw [hq, hmark, samePoint_iff_sameParam]
        exact ⟨hcd.symm, m + j, by rw [← heq]; ring⟩
      obtain ⟨e1, e2⟩ := (gaussReadOff_of_isMarking h hP).inj _ _ _ _ hs
      exact Prod.ext e1 e2
    · exfalso
      refine hno (par d + (m + j : ℤ) * (2 * Real.pi)) hgt
        (by push_cast; linarith) ?_
      rw [← hcd]
      exact hper d _
  · rintro rfl
    rw [show d' = d from pdOutDart_pdPassage D o d hd] at hq
    refine ⟨by rw [hq]; exact hi, -m, by rw [hq]; push_cast; linarith, fun c l hc => ?_⟩
    rw [hq] at hc ⊢
    simp only at hc ⊢
    rintro ⟨h2, h3⟩
    push_cast at h3
    refine hfree ((markPt D comp par c.1 c.2).2 + l * (2 * Real.pi) - par d)
      ⟨by linarith, by linarith⟩ ?_
    rw [add_sub_cancel, ← hc, show P (markPt D comp par c.1 c.2).1
        ((markPt D comp par c.1 c.2).2 + l * (2 * Real.pi)) =
      P (markPt D comp par c.1 c.2).1 (markPt D comp par c.1 c.2).2 from
        (P.periodic _).int_mul l _]
    rw [show markPt D comp par c.1 c.2 = (comp (pdOutDart D o c), par (pdOutDart D o c)) by
      rw [← markPt_pdPassage h, pdPassage_pdOutDart]]
    exact h.mem_crossings _

/-- Two departing darts of one arc are equal. -/
theorem eq_of_edgeOf_eq {d d' : D.Dart} (hd : o.out d = true) (hd' : o.out d' = true)
    (h : D.edgeOf d = D.edgeOf d') : d = d' := by
  rcases (D.edgeSetoid_iff d d').1 (Quotient.exact (Sum.inl_injective h)) with e | e
  · exact e.symm
  · rw [e, o.out_edge, hd] at hd'
    simp at hd'

end Reidemeister

namespace Diagram.AnnularPD

open Reidemeister

variable {k : ℕ} {A : AnnularPD} {o : A.toPD.Orientation} {P : PlaneDiagram k}

/-- **The weights of the arcs as alternating sums of meetings.**  If `(A, o)` is read off the
projection `P` of a link `K`, then the Gauss code of `(A.toPD, o)` is read off `K` and, for the
list of the meetings of `P` with the ray, the alternating sum on the arc out of a passage is the
weight of that arc of `A`, and the sums on the curves without crossings are the weights of the
loops. -/
theorem Presents.exists_hitWeights (hA : A.Presents o P)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hP : P.IsProjectionOf K) :
    ∃ (α : ℝ) (x : Fin A.gamma.length → Fin k × ℝ)
      (pt : A.toPD.Crossing → Bool → Fin k × ℝ),
      IsRayHits P α x ∧
      GaussReadOff (fun _ : Fin k => 2 * Real.pi) (fun i => K i) pt (gaussOfPD A.toPD o).sgn
        (gaussOfPD A.toPD o).nxt (gaussOfPD A.toPD o).loops ∧
      (∀ q, arcHitWeight (fun _ : Fin k => 2 * Real.pi) (fun q => pt q.1 q.2) x q =
        A.arcSign (A.toPD.edgeOf (pdOutDart A.toPD o q))) ∧
      loopHitWeights (fun q : A.toPD.Crossing × Bool => pt q.1 q.2) x =
        Finset.univ.val.map fun l : Fin A.toPD.loops => A.arcSign (Sum.inr l) := by
  classical
  obtain ⟨-, comp, par, loop, hm, ⟨hinj, hfree⟩, α, hitComp, hitPar, hmono, hray, hall, htr,
    hmeet⟩ := hA
  set x : Fin A.gamma.length → Fin k × ℝ := fun m => (hitComp m, hitPar m) with hx
  refine ⟨α, x, markPt A.toPD comp par, ⟨hmono, hray, hall, htr⟩,
    gaussReadOff_of_isMarking hm hP, fun q => ?_, ?_⟩
  · unfold arcHitWeight arcSign
    refine Finset.sum_congr rfl fun m _ => if_congr ?_ rfl rfl
    have hmm := hmeet m
    rcases hσ : A.gamma.get m with e | ⟨l, b⟩
    · rw [hσ] at hmm
      simp only [IsMeeting] at hmm
      set d := if 0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m))
        then e else A.toPD.edge e with hd
      obtain ⟨hout, -, θ, hθ, hs, hfree'⟩ := hmm
      rw [arcContains_iff_of_arc hm hP hout (y := x m) hθ hs hfree']
      have hed : A.toPD.edgeOf e = A.toPD.edgeOf d := by
        rw [hd]
        split_ifs
        · rfl
        · exact congrArg Sum.inl (Quotient.sound ((A.toPD.edgeSetoid_iff _ _).2 (Or.inr rfl)))
      change q = pdPassage A.toPD d ↔ A.toPD.edgeOf e = A.toPD.edgeOf (pdOutDart A.toPD o q)
      rw [hed]
      constructor
      · rintro rfl
        rw [pdOutDart_pdPassage A.toPD o d hout]
      · intro he
        rw [eq_of_edgeOf_eq hout (out_pdOutDart A.toPD o q) he, pdPassage_pdOutDart]
    · rw [hσ] at hmm
      refine iff_of_false (fun hc => ?_) Sum.inr_ne_inl
      have h1 : (x m).1 = (markPt A.toPD comp par q.1 q.2).1 := hc.1
      refine hfree l (markPt A.toPD comp par q.1 q.2).2 ?_
      rw [show loop l = (x m).1 from hmm.1, h1,
        show markPt A.toPD comp par q.1 q.2 =
            (comp (pdOutDart A.toPD o q), par (pdOutDart A.toPD o q)) by
          rw [← markPt_pdPassage hm, pdPassage_pdOutDart]]
      exact hm.mem_crossings _
  · -- the curves without passages are the loops
    have hfree_iff : ∀ i, (∀ q : A.toPD.Crossing × Bool, (markPt A.toPD comp par q.1 q.2).1 ≠ i) ↔
        ∀ t, P i t ∉ P.crossings := by
      intro i
      constructor
      · intro hi t ht
        obtain ⟨d, hd, -⟩ := exists_dart_of_mem_crossings hm ht
        exact hi (pdPassage A.toPD d) ((congrArg Prod.fst (markPt_pdPassage hm d)).trans hd)
      · intro hi q hq
        refine hi (markPt A.toPD comp par q.1 q.2).2 ?_
        rw [← hq, show markPt A.toPD comp par q.1 q.2 =
            (comp (pdOutDart A.toPD o q), par (pdOutDart A.toPD o q)) by
          rw [← markPt_pdPassage hm, pdPassage_pdOutDart]]
        exact hm.mem_crossings _
    have hset : ({i | ∀ q : A.toPD.Crossing × Bool, (markPt A.toPD comp par q.1 q.2).1 ≠ i} :
        Finset (Fin k)) = Finset.univ.map ⟨loop, hinj⟩ := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro i hi
        obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hi
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfree_iff _).2 (hfree l)⟩
      · rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hm.2.2.2.2.2.2,
          Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_le_card fun i hi => ?_
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfree_iff i).1 (Finset.mem_filter.1 hi).2⟩
    unfold loopHitWeights
    refine (congrArg (fun s : Finset (Fin k) => s.val.map (circleHitWeight x))
      (?_ : _ = Finset.univ.map ⟨loop, hinj⟩)).trans ?_
    · rw [← hset]
      congr
    rw [Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun l _ => ?_
    unfold circleHitWeight arcSign
    refine Finset.sum_congr rfl fun m _ => ?_
    suffices hiff : hitComp m = loop l ↔ A.toPD.sideEdge (A.gamma.get m) = Sum.inr l by
      by_cases hc : hitComp m = loop l
      · exact (if_pos hc).trans (if_pos (hiff.1 hc)).symm
      · exact (if_neg hc).trans (if_neg fun h => hc (hiff.2 h)).symm
    have hmm := hmeet m
    change hitComp m = loop l ↔ _
    rcases hσ : A.gamma.get m with e | ⟨l', b⟩
    · rw [hσ] at hmm
      simp only [IsMeeting] at hmm
      refine iff_of_false (fun hc => ?_) Sum.inl_ne_inr
      obtain ⟨-, hcd, -⟩ := hmm
      have := hm.mem_crossings
        (if 0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m))
          then e else A.toPD.edge e)
      rw [hcd, hc] at this
      exact hfree l _ this
    · rw [hσ] at hmm
      rw [← hmm.1, hinj.eq_iff]
      exact (Sum.inr.injEq _ _).to_iff.symm

end Diagram.AnnularPD
