/-
Two-bridge links as the links that closed braids on two minima draw.
-/
import Canon.Bridge.Proofs.Montesinos.RowCode
import Canon.Bridge.Proofs.Montesinos.TangleDrawing
import Canon.Other.Proofs.Knot.Families.TwoBridge

/-!
# Closures of rational tangles and closed braids on two minima

The denominator closure of a tangle is the numerator closure of the turned tangle.  So a link is
the denominator closure of a rational tangle exactly when it is drawn by a braid word of four
strands on two minima, closed up by two maxima.

## Main results

* `Published3.Links.TwoBridge.isTwoBridge_iff_exists_draws`
-/

namespace Published3.Links.TwoBridge

open Canon Canon.UnorientedVirtualTangleDiagram Canon.UnorientedWord

/-- The colourings of a closed code with given colours at the slots, counted as labellings. -/
theorem pinCount_toUnorientedDiagram (D : UnorientedVirtualTangleDiagram 0)
    (F : Fin D.numCrossings × Fin 4 → ZMod 2) :
    D.toUnorientedDiagram.pinCount F =
      D.labellingCount 0 (fun c v => v = fun q => F (c, q)) Fin.elim0 := by
  show _ = 2 ^ D.numFreeCircles * _
  have hedge : ∀ x, D.edge (Sum.inl x) = Sum.inl (D.toUnorientedDiagram.edge x) := fun x => by
    show _ = Sum.inl (Equiv.sumEmpty _ _ (D.edge (Sum.inl x)))
    rcases D.edge (Sum.inl x) with y | i
    exacts [rfl, i.elim0]
  by_cases hk : ∀ x, F (D.toUnorientedDiagram.edge x) = F x
  · refine (if_pos hk).trans ((mul_one _).symm.trans (congrArg _ (Eq.symm ?_)))
    refine Set.ncard_eq_one.2 ⟨(Sum.elim F fun i : Fin 0 => i.elim0 : D.Place → ZMod 2),
      Set.eq_singleton_iff_unique_mem.2
      ⟨⟨?_, fun c => rfl, fun i => i.elim0⟩, fun f hf => funext ?_⟩⟩
    · rintro (x | i)
      · exact ((congrArg (Sum.elim F _) (hedge x)).trans (hk x)).trans (add_zero _).symm
      · exact i.elim0
    · rintro (⟨c, q⟩ | i)
      · exact congrFun (hf.2.1 c) q
      · exact i.elim0
  · refine (if_neg hk).trans ?_
    rw [(Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 fun f hf => ?_),
      mul_zero]
    refine hk fun x => ?_
    have hx := (congrArg f (hedge x)).symm.trans ((hf.1 (Sum.inl x)).trans (add_zero _))
    exact (congrFun (hf.2.1 _) _).symm.trans (hx.trans (congrFun (hf.2.1 _) _))

/-- The colourings of a denominator closure with given colours at the slots. -/
theorem pinCount_denominatorClosure (T : UnorientedVirtualTangleDiagram 4)
    (F : Fin T.numCrossings × Fin 4 → ZMod 2) :
    T.denominatorClosure.pinCount F =
      ∑ a, ∑ a', T.labellingCount 0 (fun c v => v = fun q => F (c, q)) ![a, a', a', a] := by
  refine (pinCount_toUnorientedDiagram _ _).trans ?_
  refine (labellingCount_joinLastEnds (δ := 0) (J := UnorientedVirtualTangleDiagram.joinLastEnds
    (b := 2) _) _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (labellingCount_joinLastEnds (δ := 0) _).trans (Finset.sum_congr rfl fun a' _ => ?_)
  refine (labellingCount_renumberEnds (D := T) _ _).trans (congrArg _ (funext fun i => ?_))
  fin_cases i <;> simp [Fin.snoc]

/-- The colourings of the numerator closure of the turned tangle. -/
theorem pinCount_numeratorClosure_quarterTurn (T : UnorientedVirtualTangleDiagram 4)
    (F : Fin T.numCrossings × Fin 4 → ZMod 2) :
    T.quarterTurn.numeratorClosure.pinCount F =
      ∑ a, ∑ a', T.labellingCount 0 (fun c v => v = fun q => F (c, q)) ![a, a', a', a] := by
  refine (pinCount_toUnorientedDiagram _ _).trans ?_
  refine (labellingCount_numeratorClosure (δ := 0) T.quarterTurn _).trans
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_)
  refine (labellingCount_renumberEnds (D := T) _ _).trans (congrArg _ (funext fun i => ?_))
  fin_cases i <;> simp

/-- The denominator closure of a tangle is the numerator closure of the turned tangle. -/
theorem isIso_denominatorClosure (T : UnorientedVirtualTangleDiagram 4) :
    T.denominatorClosure.IsIso T.quarterTurn.numeratorClosure := by
  refine UnorientedDiagram.isIso_of_pinCount (D := T.denominatorClosure)
    (D' := T.quarterTurn.numeratorClosure) (Equiv.refl (Fin T.numCrossings)) (fun _ => false)
    fun F => ?_
  have hF : F ∘ UnorientedDiagram.slotEquiv (D := T.denominatorClosure)
      (D' := T.quarterTurn.numeratorClosure) (Equiv.refl (Fin T.numCrossings))
      (fun _ => false) = F := by
    funext ⟨c, q⟩
    exact congrArg (fun r => F (c, r)) (add_zero q)
  rw [hF]
  exact (pinCount_denominatorClosure T F).trans (pinCount_numeratorClosure_quarterTurn T F).symm

/-- Every braid on two minima is a rational tangle. -/
theorem exists_isRational_platOf : ∀ u : BraidWord 4, ∃ q p, IsRational (q, p) (platOf u)
  | [] => ⟨1, 0, isRational_zero⟩
  | (i, o) :: u => by
    obtain ⟨q, p, h⟩ := exists_isRational_platOf u
    have e : platOf ((i, o) :: u) = platOf u ++ letters [(i, o)] := by
      simp [platOf, letters, List.append_assoc]
    rw [e]
    fin_cases i
    · obtain ⟨w, v, hv, hs, -⟩ := h
      refine ⟨_, _, cond o (FreeGroup.of 0) (FreeGroup.of 0)⁻¹ * w, (0, o) :: v, ?_, ?_,
        Or.inl rfl⟩
      · rw [BraidGroup.ofWord_cons, hv, map_mul]
        cases o <;> simp [braidHom]
      · simpa [platOf, letters, List.append_assoc] using hs.append_letters [(0, o)]
    · exact ⟨_, _, h.append_middle o⟩
    · exact ⟨_, _, h.append_last o⟩

/-- The two entries of the pair of a rational tangle are coprime. -/
theorem isCoprime_of_isRational {q p : ℤ} {A : List UnorientedSlice} (h : IsRational (q, p) A) :
    IsCoprime q p := by
  obtain ⟨w, -, -, -, hv⟩ := h
  have hd := (matrixHom w).2
  rw [Matrix.det_fin_two] at hd
  have hc : IsCoprime (column (matrixHom w)).1 (column (matrixHom w)).2 :=
    ⟨(matrixHom w) 1 1, -(matrixHom w) 0 1, by simp only [column]; linarith⟩
  rcases hv with hv | hv <;> rw [hv] at hc
  · exact hc
  · exact (IsCoprime.neg_neg_iff q p).1 hc

/-- Every reduced fraction is, up to a common sign, the value of a continued fraction. -/
theorem exists_fraction_eq {q p : ℤ} (h : IsCoprime q p) :
    ∃ l, Diagram.fraction l = (q, p) ∨ Diagram.fraction l = -(q, p) := by
  induction hn : p.natAbs using Nat.strong_induction_on generalizing q p with
  | _ n ih =>
    subst hn
    rcases eq_or_ne p 0 with rfl | hp
    · rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 h) with rfl | rfl
      · exact ⟨[], Or.inl rfl⟩
      · exact ⟨[], Or.inr rfl⟩
    · have hq := Int.mul_ediv_add_emod q p
      obtain ⟨l, hl⟩ := ih (q % p).natAbs
        (by zify; rw [abs_of_nonneg (Int.emod_nonneg q hp)]; exact Int.emod_lt_abs q hp) (q := p)
        (by rw [← hq] at h; exact (IsCoprime.mul_add_left_left_iff.1 h).symm) rfl
      refine ⟨q / p :: l, ?_⟩
      rcases hl with hl | hl
      · exact Or.inl (Prod.ext (by simp only [Diagram.fraction, hl]; linarith)
          (by simp [Diagram.fraction, hl]))
      · refine Or.inr (Prod.ext ?_ (by simp [Diagram.fraction, hl]))
        simp only [Diagram.fraction, hl, Prod.fst_neg, Prod.snd_neg]
        linarith

/-- **Two-bridge links as closed braids on two minima.** -/
theorem isTwoBridge_iff_exists_draws {L : Link} :
    L.IsTwoBridge ↔ ∃ u : BraidWord 4, Draws (closeWord (platOf u)) L := by
  have key : ∀ {l : List ℤ} {A : List UnorientedSlice}, DrawsTangle (rationalTangle l) A →
      ((denominatorClosure (rationalTangle l)).Represents L ↔
        Draws (closeWord (turnWord A)) L) := by
    intro l A hA
    have hi := fun d hd => (isIso_denominatorClosure _).trans (hA.turnWord.isIso_linkDiagram d hd)
    constructor
    · intro h
      obtain ⟨d, hd⟩ := exists_lift (isPath_closeWord hA.turnWord.1)
      obtain ⟨E, hE, s, hs⟩ := h.of_isIso (hi d hd)
      obtain ⟨L', hL', hiso⟩ := exists_represents_of_isIso hs hE
      exact ⟨d, L', hd, hL', Link.IsIsotopicUnoriented.trans ⟨s, Link.isIsotopic_refl _⟩ hiso⟩
    · rintro ⟨d, L', hd, ⟨M, hM, hproj⟩, r, hr⟩
      exact ⟨d.linkDiagram, (hi d hd).symm, r, M, hr.trans hM, hproj⟩
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨A, hA, hr⟩ := exists_drawsTangle_rationalTangleAux true l
    obtain ⟨-, u, -, hs, -⟩ := IsRational.turnWord hr
    exact ⟨u, (hs.closeWord.draws L).1 ((key hA).1 hl)⟩
  · rintro ⟨u, hu⟩
    obtain ⟨q, p, h⟩ := exists_isRational_platOf u
    obtain ⟨l, hl⟩ := exists_fraction_eq (isCoprime_of_isRational h).neg_right
    obtain ⟨A, hA, hr⟩ := exists_drawsTangle_rationalTangleAux true l
    refine ⟨l, (key hA).2 ((IsRational.same h ?_).closeWord.draws L |>.1 hu)⟩
    rcases hl with hl | hl <;> rw [hl] at hr
    · simpa using IsRational.turnWord hr
    · simpa using (IsRational.turnWord hr).neg

end Published3.Links.TwoBridge
