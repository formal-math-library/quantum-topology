/-
The excess of the children of one prism.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PieceChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Strict.PieceRank

/-!
# The excess of the children of a piece

Outside the prisms with a new lake as an end, the children of a prism have together no more excess
than it, counting a bridge twice.  Outside the parallel cells, one of them without excess, in a
prism that is cut, has one glued side at most, so of two children with two glued sides each has an
excess.

## Main results

* `IsPrism.exists_mem_of_glued`, `Pattern.IsNormal.sum_chordExcess_le`.
* `Pattern.IsNormal.not_hasTwoGluedRegions_of_chordExcess_eq_zero`,
  `Pattern.IsNormal.chordExcess_pos`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

open scoped Classical

/-- The region of a glued dart of a prism is the side at one of its verticals. -/
theorem IsPrism.exists_mem_of_glued {C : PatternedComplex} {d x : Fin C.size}
    {V : Finset (Fin C.size)} (hd : IsPrism d V) (hx : x ∈ cellDarts d) (hk : C.kind x = .glued) :
    ∃ v ∈ V, v ∈ cellDarts d ∧ C.kind v = .glued ∧ C.SameRegion x v := by
  obtain ⟨v, hv, hxv⟩ : ∃ v ∈ V, C.SameRegion x v := by
    rcases hd.cases_of_mem hx with hv | hv | hv
    exacts [by simp [hd.kind_end_dart hv] at hk, ⟨x, hv, Perm.SameCycle.refl _ _⟩,
      ⟨_, hv, sameRegion_iterate_next 1 x⟩]
  exact ⟨v, hv, PatternedComplex.mem_cellDarts.2 (Setoid.trans' _
    (PatternedComplex.mem_cellDarts.1 hx) (cellSetoid_of_sameRegion hxv)),
    (C.kind_eq_of_sameRegion hxv).trans hk, hxv⟩

namespace Pattern.IsNormal

variable {C : PatternedComplex} {P : C.Pattern} {d : Fin C.size} (hP : P.IsNormal)
  (hC : C.IsSpherical) (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
include hP hC hV hB

/-- **The children of a prism have no more excess than it**, outside the prisms with a new lake as
an end. -/
theorem sum_chordExcess_le (hd : ¬ C.IsCore d) {s : Finset (Fin (C.cut P).size)}
    (hinj : Set.InjOn (cellDarts (C := C.cut P)) ↑s)
    (horigin : ∀ e ∈ s, C.cellSetoid d (P.origin ((cutEquiv P).symm e)))
    (hbeside : ∀ e ∈ s, ¬ P.IsBesidePrism ((cutEquiv P).symm e)) :
    ∑ e ∈ s, chordExcess e ≤ chordExcess d := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  obtain ⟨V, hd⟩ := not_not.1 hd
  have hcr : ∀ q : Point P.count, q.1 ∈ cellDarts d → ∀ e, C.rot e ∈ V →
      C.Crosses (P.curveDarts q) e := fun q hq x hx => by_contra fun hmiss =>
    hbeside a ha (hP.isBesidePrism_of_not_crosses hC hV hB hd hq ⟨x, hx, hmiss⟩ (horigin a ha))
  by_cases hne : ∃ q : Point P.count, q.1 ∈ cellDarts d
  · -- all children weigh at least twenty-four, and twenty-four comes with each curve
    have hlow : ∀ c ∈ P.childCells d, 24 ≤ c.card + 6 * (bridgeDarts c).card := fun c hc => by
      obtain ⟨u, hu, rfl⟩ := exists_eq_cellDarts hc
      have := hP.le_weight_child hC hV hB hd hcr hu hne
      simp only [weight] at this
      omega
    obtain ⟨h₁, h₂⟩ := hP.sum_card_le_and hC hd hcr
    have h₃ : ∑ c ∈ P.childCells d, (c.card + 6 * (bridgeDarts c).card - 24) +
        24 * (P.childCells d).card =
        ∑ c ∈ P.childCells d, c.card + 6 * ∑ c ∈ P.childCells d, (bridgeDarts c).card := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Nat.mul_comm 24, ← smul_eq_mul,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c hc => Nat.sub_add_cancel (hlow c hc)
    have h₄ := hP.card_curves_succ_le hC (d := d)
    have h₅ : ∀ {D : PatternedComplex} (x : Fin D.size), chordExcess x =
        (cellDarts x).card + 6 * (bridgeDarts (cellDarts x)).card - 24 := fun x => by
      simp only [chordExcess, weight]
      omega
    simp only [h₅]
    refine le_trans ?_ (le_trans (Finset.sum_le_sum_of_subset
      (f := fun c => c.card + 6 * (bridgeDarts c).card - 24) (s := s.image cellDarts)
      (t := P.childCells d) fun c hc => ?_) (by omega))
    · rw [Finset.sum_image hinj]
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hc
      have := cellDarts_mem_childCells (horigin e he)
      rwa [Equiv.apply_symm_apply] at this
  · -- without a point there is one child, no larger
    have h0 := not_exists.1 hne
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun e he => hinj he ha
      (cellDarts_eq_of_cellSetoid ?_)⟩, Finset.sum_singleton]
    · obtain ⟨u, rfl⟩ := (cutEquiv P).surjective a
      have hu := horigin _ ha
      rw [Equiv.symm_apply_apply] at hu
      have h₁ := card_filter_le_of_forall_count_eq hu h0 (fun _ => True) (fun _ => True)
        fun _ _ => trivial
      have h₂ := card_filter_le_of_forall_count_eq hu h0 (C.cut P).IsBridge C.IsBridge
        fun x hx => by simpa [IsBridge, cutFlip, cutKind] using hx
      simp only [Finset.filter_true] at h₁
      simp only [chordExcess, weight, bridgeDarts] at *
      omega
    · simpa only [SameCutCell, Equiv.apply_symm_apply] using
        hP.sameCutCell_of_forall_count_eq hC h0 (horigin e he) (horigin a ha)

/-- **A child without excess of a prism that is cut has one glued side at most**, outside the
parallel cells and the prisms with a new lake as an end. -/
theorem not_hasTwoGluedRegions_of_chordExcess_eq_zero (hsep : C.HasSeparateCaps)
    (hd : ¬ C.IsCore d) {u : P.CutDart} (hu : C.cellSetoid d (P.origin u))
    (hne : ∃ q : Point P.count, q.1 ∈ cellDarts d)
    (hprod : cutEquiv P u ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hbeside : ¬ P.IsBesidePrism u) (h0 : chordExcess (cutEquiv P u) = 0) :
    ¬ (C.cut P).HasTwoGluedRegions (cutEquiv P u) := by
  have hcore : ¬ (C.cut P).IsCore (cutEquiv P u) := fun h =>
    hd ((hP.isCore_origin hC hV hB h).congr (Setoid.symm' _ hu))
  obtain ⟨V, hd⟩ := not_not.1 hd
  have hcr : ∀ q : Point P.count, q.1 ∈ cellDarts d → ∀ e, C.rot e ∈ V →
      C.Crosses (P.curveDarts q) e := fun q hq x hx => by_contra fun hmiss =>
    hbeside (hP.isBesidePrism_of_not_crosses hC hV hB hd hq ⟨x, hx, hmiss⟩ hu)
  have h24 := hP.le_weight_child hC hV hB hd hcr hu hne
  simp only [chordExcess] at h0
  obtain ⟨q, hq, hall, -, -, hbr, h12, hleg⟩ :=
    hP.exists_side_of_weight_le hC hV hB hd hcr hu hne (by omega) hprod
  have hg := ((hP.isBesidePrism_or_card_glued_le hC hB hd hcr hsep hu hq hall (by omega) (by omega)
    hleg).resolve_left hbeside).1
  rintro ⟨x, y, hx, hy, hxk, hyk, hxy⟩
  obtain ⟨W, hW⟩ := not_not.1 hcore
  obtain ⟨a, ha, had, hak, hxa⟩ := hW.exists_mem_of_glued (PatternedComplex.mem_cellDarts.2 hx) hxk
  obtain ⟨b, hb, hbd, hbk, hyb⟩ := hW.exists_mem_of_glued (PatternedComplex.mem_cellDarts.2 hy) hyk
  have := hW.eight_le_card_glued ha hb had hbd hak hbk (Finset.disjoint_left.2 fun z hz hz' =>
      hxy (hxa.trans (((sameRegion_of_mem_sideDarts hz).trans
        (sameRegion_of_mem_sideDarts hz').symm).trans hyb.symm)))
  omega

/-- **Of two children with two glued sides each has an excess.** -/
theorem chordExcess_pos (hsep : C.HasSeparateCaps) (hd : ¬ C.IsCore d)
    {s : Finset (Fin (C.cut P).size)} (hinj : Set.InjOn (cellDarts (C := C.cut P)) ↑s)
    (horigin : ∀ e ∈ s, C.cellSetoid d (P.origin ((cutEquiv P).symm e)))
    (hprod : ∀ e ∈ s, e ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (hbeside : ∀ e ∈ s, ¬ P.IsBesidePrism ((cutEquiv P).symm e))
    (htwo : ∀ e ∈ s, (C.cut P).HasTwoGluedRegions e) {e e' : Fin (C.cut P).size} (he : e ∈ s)
    (he' : e' ∈ s) (hne : e ≠ e') : 0 < chordExcess e := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hcut : ∃ q : Point P.count, q.1 ∈ cellDarts d := by
    by_contra hn
    refine hne (hinj he he' (cellDarts_eq_of_cellSetoid ?_))
    simpa only [SameCutCell, Equiv.apply_symm_apply] using
      hP.sameCutCell_of_forall_count_eq hC (not_exists.1 hn) (horigin e he) (horigin e' he')
  have := htwo e he
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
  exact hP.not_hasTwoGluedRegions_of_chordExcess_eq_zero hC hV hB hsep hd
    (by simpa using horigin _ he) hcut (hprod _ he) (by simpa using hbeside _ he) h0 this

end Pattern.IsNormal

end NormalSurfaces.Knottedness.PatternedComplex
