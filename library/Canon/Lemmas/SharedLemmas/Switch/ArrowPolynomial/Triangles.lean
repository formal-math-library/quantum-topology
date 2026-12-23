import Canon.Lemmas.SharedLemmas.Switch.ArrowPolynomial.Erasures

/-!
# The arrow polynomial when a strand moves across a crossing

The third moves keep the writhe and the arrow polynomial. At a triangle of classical crossings two
neighbouring corners lie one on an over strand and one on an under strand, which is what the skein
table for triangles needs.

## Main results

* `curls_of_flipsClassicalTriangle`: the classical third move.
* `curls_of_flipsAt_virtual`: a strand with virtual crossings alone moves across a crossing.
-/

open Diagram Finset LaurentPolynomial Virtual

namespace SharedLemmas.ArrowPolynomial

variable {X Y : OrientedDiagram}

/-- The corners of a triangle. -/
theorem isFace_of_isTriangle {a b c : X.code.Dart} (h : X.IsTriangle a b c) :
    IsFace ![a, b, c] := by
  obtain ⟨hab, hbc, hac, e₁, e₂, e₃⟩ := h
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [rfl, (hab h).elim, (hac h).elim, (hab h.symm).elim, rfl, (hbc h).elim,
      (hac h.symm).elim, (hbc h.symm).elim, rfl]
  · fin_cases i
    · exact e₁
    · exact e₂
    · exact e₃

/-- Diagrams with corresponding crossings and equal sums over the states. -/
theorem curls_of_sum_eq {e : X.code.Crossing ≃ Y.code.Crossing} {r : X.code.Crossing → ZMod 4}
    (hmarks : X.CarriesMarks Y e r) (x : X.code.Crossing)
    (h : ∑ t ∈ partialStates X.isVirtual, stateTerm X.orientation t =
      ∑ t ∈ partialStates Y.isVirtual, stateTerm Y.orientation t) : Curls 0 X Y := by
  have hpos : ∀ {D : PD} (_ : D.Crossing), 0 < D.numComponentsB := fun c =>
    Nat.pos_of_ne_zero fun h₀ => (Fin.pos c).ne' ((PD.numComponents_eq_zero_iff _).1 h₀).1
  refine ⟨?_, iff_of_true (hpos x) (hpos (e x)), fun hX => arrowBracket_eq_C_mul hX (hpos (e x)) ?_⟩
  · exact writhe_eq_add (k := 0) (a := Fin.elim0) e.injective hmarks (fun i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0)
      fun c hc => (hc (e.symm c) (e.apply_symm_apply c)).elim
  · rw [h, zpow_zero, Units.val_one, map_one, one_mul]

/-- A strand with virtual crossings alone moves across a crossing. -/
theorem curls_of_flipsAt_virtual {a b c : X.code.Dart} (h : X.IsTriangle a b c)
    (hb : X.isVirtual b.1 = true) (hc : X.isVirtual c.1 = true) (hY : X.FlipsAt a b c Y) :
    Curls 0 X Y := by
  obtain ⟨hloops, e, r, hedge, hmarks⟩ := hY
  have hface := isFace_of_isTriangle h
  have hπ := hface.flips_trianglePerm
  refine curls_of_sum_eq hmarks a.1 ?_
  have hext : ∀ (s : X.code.Crossing → Option Bool) (x : X.code.Crossing),
      Function.extend e s (fun _ => none) (e x) = s x := fun s => e.injective.extend_apply s _
  rw [sum_partialStates (k := 0) (a := Fin.elim0) (v := Y.isVirtual) (w := X.isVirtual) e.injective
    (fun i => i.elim0) (fun i => i.elim0) (fun x => ?_)
    fun c hc => (hc (e.symm c) (e.apply_symm_apply c)).elim]
  · refine sum_congr rfl fun s hs => ?_
    have hs' := (mem_filter.1 hs).2
    rw [Fintype.sum_subsingleton _ Fin.elim0, show corner (D := Y.code) Fin.elim0 _ _ = _ from
      funext fun c => corner_of_ne _ fun i => i.elim0]
    have hnum : loopNumbers X.orientation s = loopNumbers Y.orientation
        (Function.extend e s fun _ => none) := by
      refine hπ.loopNumbers_eq hloops (fun d => hedge d.1 d.2) (fun x i hx => hmarks.2.1 x i ?_)
        hmarks.2.2 (fun x _ => (hext s x).symm) ?_
      · rw [hext, ← Option.isSome_iff_ne_none] at hx
        rw [← hs', Option.isNone_eq_false_iff.2 hx]
      · have hnone : ∀ x, X.isVirtual x = true → s x = none := fun x hx =>
          Option.isNone_iff_eq_none.1 ((hs' x).trans hx)
        have hκ : (fun i => (s (![a, b, c] i).1).map (X.code.isOver (![a, b, c] i) == ·)) =
            ![(s a.1).map (X.code.isOver a == ·), none, none] := by
          funext i
          fin_cases i
          · rfl
          · exact congrArg (Option.map _) (hnone _ hb)
          · exact congrArg (Option.map _) (hnone _ hc)
        simpa only [hext, hκ] using faceRel_straight _ _
    rw [stateTerm, stateTerm, hnum, ← e.sum_comp]
    simp only [hext]
  · rw [hmarks.1, or_iff_left fun ⟨i, _⟩ => i.elim0]

/-- The third move. -/
theorem curls_of_flipsClassicalTriangle (h : X.FlipsClassicalTriangle Y) : Curls 0 X Y := by
  obtain ⟨a, b, c, h, ha, hb, hc, hq, hloops, e, r, hedge, hmarks⟩ := h
  have hface := isFace_of_isTriangle h
  have hπ := hface.flips_trianglePerm
  refine curls_of_sum_eq hmarks a.1 ?_
  have hv : ∀ i, X.isVirtual (![a, b, c] i).1 = false := fun i => by
    fin_cases i
    exacts [ha, hb, hc]
  obtain ⟨k, hk⟩ : ∃ k,
      X.code.isOver (![a, b, c] (0 + k)) ≠ X.code.isOver (![a, b, c] (1 + k)) := by
    by_cases hab : X.code.isOver a = X.code.isOver b
    · exact ⟨1, fun hbc => hq ⟨hab, hbc⟩⟩
    · exact ⟨0, hab⟩
  have hface' := (hπ.rotate k).isFace fun d => hedge d.1 d.2
  let w : X.code.Crossing → Bool := fun x =>
    X.isVirtual x || decide (∃ i, (![a, b, c] (i + k)).1 = x)
  have hw : ∀ x, w x = true ↔ X.isVirtual x = true ∨ ∃ i, (![a, b, c] (i + k)).1 = x := fun x => by
    rw [Bool.or_eq_true, decide_eq_true_iff]
  rw [sum_partialStates (w := w) Function.injective_id (hface.rotate k).injective (fun i => hv _) hw
      fun c hc => (hc c rfl).elim,
    sum_partialStates (w := w) e.injective hface'.injective (fun i => (hmarks.1 _).trans (hv _))
      (fun x => ?_) fun c hc => (hc (e.symm c) (e.apply_symm_apply c)).elim]
  · refine sum_congr rfl fun s hs => ?_
    have hs' := (mem_filter.1 hs).2
    have h₁ : Function.extend id s (fun _ => none) = s :=
      funext (Function.injective_id.extend_apply s _)
    have h₂ : Function.extend e s (fun _ => none) = fun x => s (e.symm x) := funext fun x => by
      conv_lhs => rw [← e.apply_symm_apply x]
      exact e.injective.extend_apply s _ _
    rw [h₁, h₂]
    refine (hπ.rotate k).sum_eq hloops (fun d => hedge d.1 d.2) hmarks.2.2 (fun i => ?_)
      (fun x i hx => hmarks.2.1 x i ?_) hk
    · exact Option.isNone_iff_eq_none.1 ((hs' _).trans ((hw _).2 (Or.inr ⟨i, rfl⟩)))
    · rcases hx with hx | ⟨j, rfl⟩
      · rw [← Bool.not_eq_true]
        exact fun hx' => hx (Option.isNone_iff_eq_none.1 ((hs' x).trans ((hw x).2 (Or.inl hx'))))
      · exact hv _
  · rw [hw, hmarks.1]
    exact or_congr Iff.rfl (exists_congr fun i => e.injective.eq_iff.symm)

end SharedLemmas.ArrowPolynomial
