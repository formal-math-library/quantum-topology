import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceCrossings

/-!
# Crossing numbers of pieces and of labels

A labelled word gives labels to the pieces of strand of its unlabelled shape, and the crossing
numbers of the pieces are pushed forward to those of the labels.

## Main result

* `Canon.SlicedTangle.exists_mapDomain_wordCrossings`
-/

noncomputable section

namespace Canon.SlicedTangle

universe u

variable {κ α : Type u} {s : List (TangleEnd κ)}

open StrandTrace

/-- The label at a point of a line whose labels are given as a list. -/
theorem apply_top_eq_getElem {t : List (TangleEnd κ)} {p : StrandTrace s t}
    {g : Fin p.numPieces → α} {S : List (TangleEnd α)}
    (h : List.ofFn (fun j => g (p.top j)) = S.map Prod.fst) (j : ℕ) (hj : j < t.length)
    (hj' : j < S.length) : g (p.top ⟨j, hj⟩) = S[j].1 :=
  (List.getElem_ofFn (f := fun j => g (p.top j)) (by simpa using hj)).symm.trans
    ((List.getElem_of_eq h (by simpa using hj)).trans
      (List.getElem_map (h := by simpa using hj') _))

/-- Equal traces have equal pieces at their points. -/
theorem cast_top {t : List (TangleEnd κ)} {p q : StrandTrace s t} (e : p = q) :
    (∀ j, p.top j = Fin.cast (congrArg StrandTrace.numPieces e).symm (q.top j)) ∧
      ∀ i, p.bottom i = Fin.cast (congrArg StrandTrace.numPieces e).symm (q.bottom i) := by
  subst e
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The pieces above a maximum are those below it with the two joined ones identified. -/
theorem exists_comp_capPiece (l r : List (TangleEnd κ)) (a : TangleEnd κ) :
    ∀ p : StrandTrace s (l ++ ([a, a.flip] ++ r)),
      (∀ j, (p.addCap l r a).top j = capPiece l r a p
          (p.top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega)))) ∧
      (∀ i, (p.addCap l r a).bottom i = capPiece l r a p (p.bottom i)) ∧
      ∀ g : Fin p.numPieces → α, g (p.top (middle l [a, a.flip] r ⟨0, by simp⟩)) =
        g (p.top (middle l [a, a.flip] r ⟨1, by simp⟩)) →
        ∃ g' : Fin (p.addCap l r a).numPieces → α, ∀ z, g' (capPiece l r a p z) = g z
  | ⟨0, top, _⟩ => (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  | ⟨n + 1, top, bottom⟩ => by
    by_cases h : top (middle l [a, a.flip] r ⟨0, by simp⟩) =
        top (middle l [a, a.flip] r ⟨1, by simp⟩)
    · have e : addCap l r a ⟨n + 1, top, bottom⟩ = ⟨n + 1,
          fun j => top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega)), bottom⟩ :=
        dif_pos h
      have hc : capPiece l r a ⟨n + 1, top, bottom⟩ =
          Fin.cast (congrArg StrandTrace.numPieces e).symm := dif_pos h
      rw [hc]
      exact ⟨(cast_top e).1, (cast_top e).2, fun g _ =>
        ⟨g ∘ Fin.cast (congrArg StrandTrace.numPieces e), fun z =>
          congrArg g (Fin.ext rfl)⟩⟩
    · have e : addCap l r a ⟨n + 1, top, bottom⟩ = ⟨n,
          fun j => absorb _ _ h (top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega))),
          fun i => absorb _ _ h (bottom i)⟩ := dif_neg h
      have hc : capPiece l r a ⟨n + 1, top, bottom⟩ =
          fun z => Fin.cast (congrArg StrandTrace.numPieces e).symm (absorb _ _ h z) := dif_neg h
      rw [hc]
      refine ⟨(cast_top e).1, (cast_top e).2, fun g hg =>
        ⟨fun z => g ((top (middle l [a, a.flip] r ⟨1, by simp⟩)).succAbove
          (Fin.cast (congrArg StrandTrace.numPieces e) z)), fun z => ?_⟩⟩
      refine (congrArg g (succAbove_absorb _ _ h z)).trans ?_
      split_ifs with hz
      · rw [hz]
        exact hg
      · rfl

/-- A labelled slice carries the labels of the pieces up, and counts their crossing. -/
theorem exists_labels_slice {f : α → κ} {x : Slice κ (NoCoupon κ)} {X : Slice α (NoCoupon α)}
    (hX : X.colourStrands f = x) (p : StrandTrace s x.src) (g : Fin p.numPieces → α)
    (htop : List.ofFn (fun j => g (p.top j)) = X.src.map Prod.fst) :
    ∃ g' : Fin (addSlice x p).numPieces → α,
      List.ofFn (fun j => g' ((addSlice x p).top j)) = X.tgt.map Prod.fst ∧
      (∀ i, g' ((addSlice x p).bottom i) = g (p.bottom i)) ∧
      (∀ z, g' (slicePiece x p z) = g z) ∧
      (sliceCrossing x p).mapDomain (Prod.map g' g') = X.labelCrossing := by
  subst hX
  obtain ⟨L, y, R⟩ := X
  cases y with
  | coupon box => exact nomatch box
  | crossing a b o =>
    dsimp only [Slice.colourStrands, Generator.colourStrands, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt] at p g htop ⊢
    have ha : g (p.top ⟨L.length, by simp⟩) = a.1 :=
      (apply_top_eq_getElem htop L.length _ (by simp)).trans (by simp)
    have hb : g (p.top ⟨L.length + 1, by simp⟩) = b.1 :=
      (apply_top_eq_getElem htop (L.length + 1) _ (by simp)).trans
        (by simp)
    refine ⟨g, List.ext_getElem (by simp [addSlice, addCrossing]; omega) fun j hj hj' => ?_,
      fun _ => rfl, fun _ => rfl, ?_⟩
    · simp only [List.getElem_ofFn, List.getElem_map]
      simp [addSlice, addCrossing, middle, StrandTrace.top]
      simp at hj'
      split_ifs with e e'
      · subst e
        simpa [List.getElem_append] using hb
      · subst e'
        simpa [List.getElem_append] using ha
      · refine (apply_top_eq_getElem htop j _ (by simp; omega)).trans (congrArg Prod.fst ?_)
        simp only [List.getElem_append]
        split_ifs <;>
          first
          | rfl
          | (exfalso; simp at *; omega)
          | (simp only [List.getElem_cons]; split_ifs <;>
              first | (exfalso; simp at *; omega) | congr 1)
    · refine (Finsupp.mapDomain_single).trans ?_
      cases o <;> simp [Slice.labelCrossing, middle, Prod.map, ha, hb, crossingUnit,
        crossingIsPositive, StrandTrace.top]
  | cup a =>
    dsimp only [Slice.colourStrands, Generator.colourStrands, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt] at p g htop ⊢
    refine ⟨(Fin.snoc g a.1 : Fin (p.numPieces + 1) → α),
      List.ext_getElem (by simp [addSlice, addCup]; omega) fun j hj hj' => ?_,
      fun i => Fin.snoc_castSucc .., fun z => Fin.snoc_castSucc .., Finsupp.mapDomain_zero⟩
    simp only [List.getElem_ofFn, List.getElem_map]
    simp [addSlice, addCup, beside, StrandTrace.top]
    simp at hj'
    split_ifs with e e'
    · simp only [Fin.snoc_castSucc]
      refine (apply_top_eq_getElem htop j _ (by simp; omega)).trans ?_
      simp [e']
    · simp only [Fin.snoc_castSucc]
      refine (apply_top_eq_getElem htop (j - 2) _ (by simp; omega)).trans (congrArg Prod.fst ?_)
      simp only [List.getElem_append]
      split_ifs <;>
        first
        | rfl
        | (exfalso; simp at *; omega)
        | (simp only [List.getElem_cons]; split_ifs <;>
            first | (exfalso; simp at *; omega) | (congr 1; simp at *; omega))
    · simp only [Fin.snoc_last, List.getElem_append, List.getElem_cons]
      split_ifs <;> first | rfl | (exfalso; simp at *; omega)
  | cap a =>
    dsimp only [Slice.colourStrands, Generator.colourStrands, Slice.src, Slice.tgt,
      Generator.src, Generator.tgt] at p g htop ⊢
    obtain ⟨htop', hbot', hex⟩ := exists_comp_capPiece (α := α) _ _ _ p
    have hgxy : g (p.top ⟨L.length, by simp⟩) = g (p.top ⟨L.length + 1, by simp⟩) := by
      refine (apply_top_eq_getElem htop L.length _ (by simp)).trans
        (Eq.trans ?_ (apply_top_eq_getElem htop (L.length + 1) _ (by simp)).symm)
      simp [TangleEnd.flip]
    obtain ⟨g', hg'⟩ := hex g (by simpa [middle] using hgxy)
    refine ⟨g', List.ext_getElem (by simp [addSlice]) fun j hj hj' => ?_,
      fun i => (congrArg g' (hbot' i)).trans (hg' _), hg', Finsupp.mapDomain_zero⟩
    simp only [List.getElem_ofFn, List.getElem_map]
    simp at hj'
    refine (congrArg g' (htop' ⟨j, by simp; omega⟩)).trans ((hg' _).trans ?_)
    refine Eq.trans (congrArg g (congrArg p.top (Fin.ext ?_)))
      ((apply_top_eq_getElem htop (if j < L.length then j else j + 2) (by simp; split <;> omega)
        (by simp; split <;> omega)).trans (congrArg Prod.fst ?_))
    · simp [beside]
    simp only [List.getElem_append]
    split_ifs <;>
      first
      | rfl
      | (exfalso; simp at *; omega)
      | (congr 1; simp at *; omega)

open StrandTrace in
/-- A labelled word labels the pieces of its shape: each piece keeps the label that it has below
the word, and the crossing numbers of the pieces become those of the labels. -/
theorem exists_mapDomain_wordCrossings {f : α → κ} :
    ∀ {v : List (Slice α (NoCoupon α))} {w : List (Slice κ (NoCoupon κ))}
      {S U : List (TangleEnd α)} {t u : List (TangleEnd κ)} (h : IsPath t w u)
      (p : StrandTrace s t) (g : Fin p.numPieces → α), IsPath S v U →
      v.map (Slice.colourStrands f) = w →
      List.ofFn (fun j => g (p.top j)) = S.map Prod.fst →
      ∃ g' : Fin (p.addWord w h).numPieces → α,
        (∀ i, g' ((p.addWord w h).bottom i) = g (p.bottom i)) ∧
        ∀ M, (wordCrossings w h p M).mapDomain (Prod.map g' g') =
          M.mapDomain (Prod.map g g) + labelCrossings v
  | [], w, _, _, _, _, h, p, g, _, hw, _ => by
    cases hw
    cases h
    exact ⟨g, fun _ => rfl, fun M => by
      rw [labelCrossings_nil, add_zero]
      exact congrArg _ (wordCrossings_nil _ p M)⟩
  | X :: v, x :: w, S, U, t, u, h, p, g, hv, hw, htop => by
    obtain ⟨hX, hw⟩ := List.cons.inj hw
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨hS, hv⟩ := hv
    subst h₁ hS
    obtain ⟨g₁, htop₁, hbot₁, hpiece, hcross⟩ := exists_labels_slice hX p g htop
    obtain ⟨g', hbot, hM⟩ := exists_mapDomain_wordCrossings h₂ (addSlice x p) g₁ hv hw htop₁
    refine ⟨g', fun i => (hbot i).trans (hbot₁ i), fun M => ?_⟩
    rw [wordCrossings_cons x w ⟨rfl, h₂⟩ p M]
    refine (hM _).trans ?_
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, hcross, labelCrossings_cons, add_assoc]
    refine congrArg (fun φ => M.mapDomain φ + (X.labelCrossing + labelCrossings v)) ?_
    funext z
    simp [Prod.map, hpiece]
  | X :: v, [], _, _, _, _, _, _, _, _, hw, _ => by simp at hw

end Canon.SlicedTangle
