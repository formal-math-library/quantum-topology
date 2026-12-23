import Canon.Other.Proofs.Lemmas.Knot.GridCable.Transport
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.DoubleCode
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Closure
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.ClaspTangle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.SplicedPicture

/-!
# The cable of a double as a spliced picture

A grid of grids is a grid, so the cable with `j` parallels of a doubled diagram is the cable with
`j + j` parallels of the cut diagram with two grids and nested turns at the cut. Its bracket is
the state sum of the spliced picture with nested cups in the box.

## Main results

* `Canon.CutDiagram.boxEval_splicedEdge`
-/

noncomputable section

namespace Canon.WhiteheadDouble

open Function Sum PlanarMatching

variable {j : ℕ}

/-- The place of an end of the box. -/
theorem boxEnd_val (A : Fin 2) (p : Fin j) : (boxEnd (A, p) : ℕ) = ![0, j] A + p := by
  match A with
  | 0 => exact (Nat.zero_add _).symm
  | 1 => rfl

/-- Reading both coordinates from the other end turns a point round. -/
theorem boxEnd_rev (A : Fin 2) (p : Fin j) : boxEnd (A.rev, p.rev) = (boxEnd (A, p)).rev := by
  refine Fin.ext ?_
  rw [Fin.val_rev, boxEnd_val, boxEnd_val]
  fin_cases A <;> simp [Fin.val_rev] <;> omega

/-- The lower ends of the box continue into the outer lines. -/
theorem middleCup_partner (u : Fin (j + 0 + j)) :
    (middleCup j).partner (inl u) = inr (outerLine u) := by
  obtain ⟨⟨A, p⟩, rfl⟩ := boxEnd.surjective u
  rw [outerLine, Equiv.symm_apply_apply]
  match A with
  | 0 =>
    rw [show (inl (boxEnd (0, p)) : Fin (j + 0 + j) ⊕ Fin (j + (j + j) + j)) =
      tensorEquiv (j + 0) (j + (j + j)) j j (inl (tensorEquiv j j 0 (j + j) (inl (inl p)))) from
        congrArg inl (Fin.ext (by simp [boxEnd_val]; rfl)), middleCup, tensor_partner,
      map_inl,
      tensor_partner]
    exact congrArg inr (Fin.ext (by simp [clusterLine_val, clusterOffset]))
  | 1 =>
    rw [show (inl (boxEnd (1, p)) : Fin (j + 0 + j) ⊕ Fin (j + (j + j) + j)) =
      tensorEquiv (j + 0) (j + (j + j)) j j (inr (inl p)) from
        congrArg inl (Fin.ext (by simp [boxEnd_val]; omega)), middleCup, tensor_partner]
    exact congrArg inr (Fin.ext (by simp [clusterLine_val, clusterOffset]; omega))

/-- The lower turns join the middle clusters. -/
theorem middleCup_partner_turn (g : Fin 2) (p : Fin j) :
    (middleCup j).partner (inr (clusterLine ((g, g.rev), p))) =
      inr (clusterLine ((g.rev, g), p.rev)) := by
  obtain ⟨k, hk⟩ : ∃ k : Fin (j + j), (k : ℕ) + j = clusterOffset j g g.rev + p :=
    ⟨⟨clusterOffset j g g.rev + p - j, by fin_cases g <;> simp [clusterOffset] <;> omega⟩, by
      fin_cases g <;> simp [clusterOffset] <;> omega⟩
  rw [show (inr (clusterLine ((g, g.rev), p)) : Fin (j + 0 + j) ⊕ Fin (j + (j + j) + j)) =
    tensorEquiv (j + 0) (j + (j + j)) j j (inl (tensorEquiv j j 0 (j + j) (inr (inr k)))) from
      congrArg inr (Fin.ext (by simp [clusterLine_val]; omega)), middleCup, tensor_partner, map_inl,
    tensor_partner]
  refine congrArg inr (Fin.ext ?_)
  fin_cases g <;> simp [clusterLine_val, clusterOffset, Fin.val_rev] at hk ⊢ <;> omega

/-- A grid of grids is a grid. -/
theorem boxEnd_gridPos (s : Fin 4) (A B : Fin 2) (p e : Fin j) :
    (boxEnd ((CutDiagram.gridPos s (A, B)).1, (CutDiagram.gridPos s (p, e)).1),
      boxEnd ((CutDiagram.gridPos s (A, B)).2, (CutDiagram.gridPos s (p, e)).2)) =
      CutDiagram.gridPos s (boxEnd (A, p), boxEnd (B, e)) := by
  fin_cases s <;> simp [CutDiagram.gridPos_eq, boxEnd_rev]

end Canon.WhiteheadDouble

namespace Canon.CutDiagram

open Finset CategoryTheory UnorientedDiagram WhiteheadDouble

variable (K : CutDiagram) {σ : Bool} {j : ℕ}

/-- The point of the big cable at the parallel `p` of a point of the twofold one. -/
def finePoint : K.CablePoint 2 → Fin j → K.CablePoint (j + 0 + j)
  | .inl (.inl ((c, ab), s)), p => .inl (.inl ((c, gridPos s
      (boxEnd (((gridPos s).symm ab).1, p), boxEnd (((gridPos s).symm ab).2, ⟨0, p.pos⟩))), s))
  | .inl (.inr e), _ => e.elim
  | .inr (.inl u), p => .inr (.inl (boxEnd (u, p)))
  | .inr (.inr u), p => .inr (.inr (boxEnd (u, p.rev)))

/-- The parallels of a port are the ports of the parallels. -/
theorem finePoint_port (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (A : Fin 2) (p : Fin j) :
    K.finePoint (K.port x A) p = K.port x (boxEnd (A, p)) := by
  rcases x with ⟨c, s⟩ | e
  · have h0 : boxEnd ((0 : Fin 2), (⟨0, p.pos⟩ : Fin j)) =
        (⟨0, (boxEnd (A, p)).pos⟩ : Fin (j + 0 + j)) := Fin.ext (by simp [boxEnd_val])
    simp [finePoint, port, h0]
  · match e with
    | 0 => simp [finePoint, port]
    | 1 => simp [finePoint, port, boxEnd_rev]

/-- The edges of the big cable follow those of the twofold one. -/
theorem cableStep_finePoint (z : K.CablePoint 2) (p : Fin j) :
    K.cableStep _ (K.finePoint z p) = K.finePoint (K.cableStep 2 z) p.rev := by
  rcases K.cases_cablePoint z with ⟨x, A, rfl⟩ | ⟨c, s, A, e, e', he, rfl⟩
  · rw [cableStep_port, finePoint_port, finePoint_port, cableStep_port, boxEnd_rev]
  · obtain ⟨rfl, rfl⟩ : e = 0 ∧ e' = 1 := by
      constructor <;> exact Fin.ext (by simp only [Fin.val_zero, Fin.val_one]; omega)
    rw [K.cableStep_inner c s A 0 1 rfl]
    have h2 : gridPos s (A, (0 : Fin 2)) = gridPos (s + 2) (A.rev, 1) := by
      rw [gridPos_add_two]; simp
    simp only [finePoint, Equiv.symm_apply_apply, h2]
    rw [K.cableStep_inner c s (boxEnd (A, p)) (boxEnd (0, (⟨0, p.pos⟩ : Fin j).rev))
      (boxEnd (1, ⟨0, p.pos⟩)) (by simp [boxEnd_val, Fin.val_rev]; have := p.pos; omega)]
    rw [gridPos_add_two, ← boxEnd_rev, ← boxEnd_rev, Fin.rev_rev, Fin.rev_rev]
    rfl

variable {R : Type*} [CommRing R] {a b d : R} [NeZero j] {E : UnorientedDiagram}

/-- The state sum of the spliced picture is the bracket of a grid cable of the double. -/
theorem boxEval_splicedEdge (hE : IsGridCable (K.whiteheadDouble σ) E j) :
    BoxSum.boxEval a b d (⇑(K.splicedEdge (if σ then 0 else 1) j)) ∅ id
        (TL.diagram d (middleCup j)) =
      ∑ B : Finset (Fin E.numCrossings),
        a ^ (E.numCrossings - B.card) * b ^ B.card * d ^ E.stateCircles B := by
  obtain ⟨hfE, φ, hport, hgrid⟩ := (isGridCable_iff _ E).1 hE
  rw [numFreeCircles_whiteheadDouble, mul_zero] at hfE
  set r : Fin 4 := if σ then 0 else 1 with hr
  let Φ : K.DoubleCrossing j ≃ Fin E.numCrossings :=
    Equiv.trans
      { toFun := Sum.elim
          (fun x => (K.doubleIndex (.inl (x.1, (boxEnd.symm x.2.1).1, (boxEnd.symm x.2.2).1)),
            (boxEnd.symm x.2.1).2, (boxEnd.symm x.2.2).2))
          fun x => (K.doubleIndex (.inr x.1), x.2)
        invFun := fun y => Sum.elim
          (fun g => .inl (g.1, boxEnd (g.2.1, y.2.1), boxEnd (g.2.2, y.2.2)))
          (fun g => .inr (g, y.2)) (K.doubleIndex.symm y.1)
        left_inv := by rintro (x | x) <;> simp
        right_inv := fun ⟨u, ab⟩ => by
          obtain ⟨g, rfl⟩ := K.doubleIndex.surjective u
          rcases g with g | g <;> simp } φ.symm
  let pt : Fin (K.whiteheadDouble σ).numCrossings × Fin 4 → Fin j → K.DoublePoint j :=
    fun x p => .inl (.inl (Φ.symm (φ.symm (gridPort x p).1), x.2))
  have hΦ : ∀ (g : (Fin K.numCrossings × Fin 2 × Fin 2) ⊕ Fin 2) (ab : Fin j × Fin j),
      Φ.symm (φ.symm (K.doubleIndex g, ab)) =
        Sum.elim (fun g => .inl (g.1, boxEnd (g.2.1, ab.1), boxEnd (g.2.2, ab.2)))
          (fun g => .inr (g, ab)) g := fun g ab => by
    show Sum.elim (fun g => Sum.inl (g.1, boxEnd (g.2.1, (φ (φ.symm _)).2.1),
        boxEnd (g.2.2, (φ (φ.symm _)).2.2)))
      (fun g => Sum.inr (g, (φ (φ.symm _)).2)) (K.doubleIndex.symm (φ (φ.symm _)).1) = _
    rw [Equiv.apply_symm_apply]
    erw [Equiv.symm_apply_apply]
  have hcirc : ∀ B : Finset (Fin E.numCrossings), BoxSum.circles (⇑(K.splicedEdge r j))
      (BoxSum.stateMark ∅ (B.map Φ.symm.toEmbedding)) id (middleCup j).partner =
      E.stateCircles B := by
    intro B
    set m := BoxSum.stateMark ∅ (B.map Φ.symm.toEmbedding)
    set π := (middleCup j).partner
    let ι : Fin E.numCrossings × Fin 4 → K.DoublePoint j := fun y => .inl (.inl (Φ.symm y.1, y.2))
    have hι : Function.Injective ι := fun y z h => by
      simpa [ι, Prod.ext_iff] using h
    have hp : ∀ (k : Fin 3) q,
        UnorientedDiagram.pairing k (UnorientedDiagram.pairing k q) = q := by decide
    set g := BoxSum.pairs m (id : Empty → Empty) π
    have hg : Function.Involutive g := by
      rintro ((⟨x, q⟩ | e) | x) <;> simp [g, BoxSum.slotPairing, hp, π]
    have hg₀ : ∀ x, g x ≠ x := by
      rintro ((⟨x, q⟩ | e) | x)
      · simp [g, BoxSum.slotPairing, UnorientedDiagram.pairing_ne]
      · exact e.elim
      · simpa [g, π] using (middleCup j).partner_ne x
    set h : K.DoublePoint j → K.DoublePoint j := Sum.map id π
    set g' := E.resolve fun c => if c ∈ B then 1 else 0
    have hg' : ∀ y, ι (g' y) = g (ι y) := fun ⟨c, q⟩ => by
      have : m (Φ.symm c) = if c ∈ B then 1 else 0 := by
        simp [m, BoxSum.stateMark, -Equiv.coe_trans]
      simp [ι, g, g', UnorientedDiagram.resolve, BoxSum.slotPairing, this]
    have H : IsStopAt g h ι :=
      { kept := fun y => rfl
        other := by
          rintro ((⟨x, q⟩ | e) | v) hx
          · exact absurd ⟨(Φ x, q), by simp [ι]⟩ hx
          · exact e.elim
          · rfl
        map_kept := fun y => ⟨g' y, hg' y⟩ }
    set T := generatedSetoid (⇑(K.splicedEdge r j)) h
    have hstep : ∀ z, T z (K.splicedStep r z) := fun z => .rel _ _ (.inl rfl)
    have hbox : ∀ v, T (.inr v) (.inr (π v)) := fun v => .rel _ _ (.inr rfl)
    have hentry : ∀ g h p, T (K.entrySlot r g h p) (.inr (.inr (clusterLine ((g, h), p)))) :=
      fun g h p => K.splicedStep_entrySlot r g h p ▸ hstep _
    have hpt : ∀ x p, pt x p = ι (Prod.map φ.symm id (gridPort x p)) := fun x p => rfl
    -- a slot of the doubled diagram among the points of the cables
    have hfine : ∀ z p, T (pt (K.doubleSlot σ z) p) (K.splicedPoint r (K.finePoint z p)) := by
      intro z p
      rcases z with (⟨⟨c, ab⟩, s⟩ | e) | (u | u)
      · obtain ⟨⟨A, A'⟩, rfl⟩ := (gridPos s).surjective ab
        rw [doubleSlot_grid]
        simp only [pt, gridPort_eq_gridPos, hΦ, finePoint, Equiv.symm_apply_apply,
          Sum.elim_inl, ← boxEnd_gridPos]
        exact .refl _
      · exact e.elim
      · have : pt (K.doubleSlot σ (.inr (.inl u))) p = K.entrySlot r u u p := by
          rw [doubleSlot_box]
          simp only [pt, gridPort_eq_gridPos, hΦ]
          fin_cases u <;> simp [claspSlot, entrySlot, entrySide, ← hr]
        rw [this]
        refine .trans _ _ _ (hentry u u p) (.symm _ _ ?_)
        have hb := hbox (.inl (boxEnd (u, p)))
        rw [show π (.inl (boxEnd (u, p))) = _ from middleCup_partner _] at hb
        simp only [outerLine, Equiv.symm_apply_apply] at hb
        exact hb
      · have : pt (K.doubleSlot σ (.inr (.inr u))) p = K.exitSlot r u u p.rev := by
          rw [doubleSlot_box]
          simp only [pt, gridPort_eq_gridPos, hΦ]
          fin_cases u <;> simp [claspSlot, exitSlot, exitSide, ← hr]
        rw [this]
        simp [finePoint, splicedPoint]
    -- the edges of the doubled diagram
    have hedgeW : ∀ x p, T (pt x p) (pt ((K.whiteheadDouble σ).edge x) p.rev) := by
      intro x p
      obtain ⟨w, rfl⟩ := (K.numberedPoint σ).symm.surjective x
      rcases w with z | ⟨i, k⟩
      · show T (pt (K.doubleSlot σ z) p) (pt ((K.whiteheadDouble σ).edge (K.doubleSlot σ z)) p.rev)
        rw [edge_doubleSlot]
        refine .trans _ _ _ (hfine z p) (.trans _ _ _ ?_ (.symm _ _ (hfine _ p.rev)))
        rw [cableEdge_apply, ← cableStep_finePoint]
        exact K.splicedStep_splicedPoint r _ ▸ hstep _
      · rw [edge_numberedPoint_symm]
        have hslot : ∀ i k p, pt ((K.numberedPoint σ).symm (.inr (i, k))) p =
            ![K.entrySlot r k k.rev p, K.exitSlot r k k.rev p.rev] i := by
          intro i k p
          show pt (K.doubleIndex (.inr (claspSlot σ (.inr (i, k))).1),
            (claspSlot σ (.inr (i, k))).2) p = _
          simp only [pt, gridPort_eq_gridPos, hΦ]
          fin_cases i <;> fin_cases k <;>
            simp [claspSlot, entrySlot, entrySide, exitSlot, exitSide, ← hr]
        simp only [Sum.map_inr, Prod.map_apply, id_eq, hslot]
        fin_cases i
        · simp only [Fin.rev_rev]
          refine .trans _ _ _ (hentry k k.rev p) (.trans _ _ _ ?_ (.symm _ _ (hentry _ _ _)))
          have hb := hbox (.inr (clusterLine ((k, k.rev), p)))
          rwa [show π _ = _ from middleCup_partner_turn k p] at hb
        · simp only [Fin.rev_rev]
          have ht := hstep (K.exitSlot r k k.rev p.rev)
          rwa [splicedStep_turn, Fin.rev_rev] at ht
    have hE' : ∀ y, T (ι y) (ι (E.edge y)) := by
      rintro ⟨u, s⟩
      obtain ⟨⟨c, ab⟩, rfl⟩ := φ.symm.surjective u
      obtain ⟨⟨p, e⟩, rfl⟩ := (gridPos s).surjective ab
      by_cases he : (e : ℕ) = 0
      · obtain rfl : e = ⟨0, p.pos⟩ := Fin.ext he
        have h1 := hport (c, s) p (φ.symm (c, gridPos s (p, ⟨0, p.pos⟩)), s)
          (by simp [gridPort_eq_gridPos])
        have h2 : E.edge (φ.symm (c, gridPos s (p, ⟨0, p.pos⟩)), s) =
            Prod.map φ.symm id (gridPort ((K.whiteheadDouble σ).edge (c, s)) p.rev) :=
          (φ.prodCongr (Equiv.refl (Fin 4))).injective (h1.trans (by simp [Prod.map]))
        rw [h2, ← hpt, show ι (φ.symm (c, gridPos s (p, ⟨0, p.pos⟩)), s) = pt (c, s) p by
          simp [ι, pt, gridPort_eq_gridPos]]
        exact hedgeW _ _
      · have hj := edge_gridPos hgrid c s p ⟨(e : ℕ) - 1, by omega⟩ e (by simp; omega)
        rw [hj]
        obtain ⟨⟨c', AB⟩ | g₀, rfl⟩ := K.doubleIndex.surjective c
        · obtain ⟨⟨A, A'⟩, rfl⟩ := (gridPos s).surjective AB
          simp only [ι, hΦ, Sum.elim_inl, boxEnd_gridPos]
          have := K.cableStep_inner c' s (boxEnd (A, p)) (boxEnd (A', ⟨(e : ℕ) - 1, by omega⟩))
            (boxEnd (A', e)) (by simp [boxEnd_val]; omega)
          have h3 := hstep (K.splicedPoint r
            (.inl (.inl ((c', gridPos s (boxEnd (A, p), boxEnd (A', e))), s))))
          rw [splicedStep_splicedPoint, this] at h3
          exact h3
        · simp only [ι, hΦ, Sum.elim_inr]
          have h3 := hstep (.inl (.inl (.inr (g₀, gridPos s (p, e)), s)))
          rwa [K.splicedStep_inner r g₀ s p ⟨(e : ℕ) - 1, by omega⟩ e (by simp; omega)] at h3
    have hlost : H.numLost (⇑(K.splicedEdge r j)) = 0 := by
      unfold IsStopAt.numLost
      have : IsEmpty {q : Quotient T // ∀ y, q ≠ Quotient.mk _ (ι y)} := ⟨fun q => by
        obtain ⟨q, hq⟩ := q
        induction q using Quotient.inductionOn with | _ x => ?_
        have hline : ∀ g h p, T (.inr (.inr (clusterLine ((g, h), p))))
            (ι (Φ (.inr (g, gridPos (entrySide r h) (p, ⟨0, p.pos⟩))), entrySide r h)) :=
          fun g h p => by
            refine .symm _ _ ?_
            have := hentry g h p
            simp only [entrySlot] at this
            simp only [ι, Equiv.symm_apply_apply]
            exact this
        rcases x with (⟨x, s⟩ | e) | (u | i)
        · exact hq (Φ x, s) (by simp [ι])
        · exact e.elim
        · have h1 := hbox (.inl u)
          rw [show π (.inl u) = _ from middleCup_partner u] at h1
          exact hq _ (Quotient.sound (.trans _ _ _ h1 (hline _ _ _)))
        · obtain ⟨⟨⟨g, h⟩, p⟩, rfl⟩ := clusterLine.surjective i
          exact hq _ (Quotient.sound (hline g h p))⟩
      exact Nat.card_of_isEmpty
    rw [BoxSum.circles, H.card_quotient_eq hι
      (show Function.Involutive (⇑(K.splicedEdge r j)) from K.splicedStep_involutive r)
      (K.splicedStep_ne r) hg hg₀ hE' E.edge_ne hg', hlost, stateCircles_eq_resolveCircles,
      resolveCircles, hfE]
  rw [BoxSum.boxEval_diagram, BoxSum.boxSum, compl_empty, powerset_univ,
    ← Equiv.sum_comp (Equiv.finsetCongr Φ.symm)]
  refine sum_congr rfl fun B _ => ?_
  rw [Equiv.finsetCongr_apply, hcirc, card_map, card_univ, Fintype.card_congr Φ, Fintype.card_fin]

end Canon.CutDiagram

end
