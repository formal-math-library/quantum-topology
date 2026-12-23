import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.SwitchedSecondMove
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Sweep.TurningTwin
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.SelfReplacement

/-!
# Switched third moves

If the corners `a` and `b` of a third move are switched and `c` is not, the switched diagrams, with
`a` and `b` in the other order, differ by a third move, and the two moves are twins. The same
holds in the second configuration.

## Main results

* `LinkHomology.Twin.isTwinMap_relabelled`: renumbering after switching gives twin maps;
* `LinkHomology.ReidemeisterThreeData.exists_isThreeStep_exchanged`,
  `LinkHomology.ReidemeisterThreeData.exists_isThreeStep_exchanged_mirror`.
-/

noncomputable section

namespace Canon

namespace LinkDiagram

variable {D D' : LinkDiagram} {T : Finset (Fin D.numCrossings)}
  {T' : Finset (Fin D'.numCrossings)}

/-- A switched crossing turns oddly. -/
theorem neg_switchTurn_parity (c : Fin D.numCrossings) :
    ((-D.switchTurn T c : Fin 4) : ℕ) % 2 = if c ∈ T then 1 else 0 := by
  unfold switchTurn
  split_ifs <;> rfl

/-- Crossings of one sign, switched alike, turn alike. -/
theorem switchTurn_congr {x : Fin D.numCrossings} {y : Fin D'.numCrossings}
    (hmem : y ∈ T' ↔ x ∈ T) (hpos : D'.isPositive y = D.isPositive x) :
    D'.switchTurn T' y = D.switchTurn T x := by
  simp only [switchTurn, hmem, hpos]

end LinkDiagram

namespace LinkHomology

open BarNatan UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

namespace Twin

variable {D E E₂ : LinkDiagram} (τ : Twin D E)

variable {τ}

/-- Relabelling keeps the turns. -/
theorem IsTurning.relabelled {k : Fin D.numCrossings → Fin 4} (h : τ.IsTurning k)
    (R : E.Relabelling E₂) (hn : E.numFreeCircles = E₂.numFreeCircles)
    (hR : ∀ i, R.circle i = Fin.cast hn i) : (τ.relabelled R).IsTurning k where
  numFreeCircles_eq := h.numFreeCircles_eq.trans hn
  point_inl x := by
    show R.slotMatch.point (τ.point (.inl x)) = _
    rw [h.point_inl, slotMatch_point]
    rfl
  point_inr i := by
    show R.slotMatch.point (τ.point (.inr i)) = _
    rw [h.point_inr, slotMatch_point]
    exact congrArg Sum.inr ((hR _).trans (Fin.ext rfl))
  edge_eq x := by
    have e := R.edge_eq (τ.crossing x.1, x.2 + k x.1)
    rw [h.edge_eq x] at e
    exact e.symm

/-- The twin of a switched diagram turns the slots back at the switched crossings. -/
theorem isTurning_switchSet (D : LinkDiagram) (T : Finset (Fin D.numCrossings))
    (odd : Fin D.numCrossings → Bool) :
    (switchSet D T odd).IsTurning fun c => -D.switchTurn T c where
  numFreeCircles_eq := rfl
  point_inl := fun (x : Fin D.numCrossings × Fin 4) => by
    refine congrArg Sum.inl (Prod.ext rfl ?_)
    exact sub_eq_add_neg x.2 (D.switchTurn T x.1)
  point_inr _ := rfl
  edge_eq := fun (x : Fin D.numCrossings × Fin 4) => by
    show (D.rotateSlots (D.switchTurn T)).symm (D.edge (x.1,
      x.2 + -D.switchTurn T x.1 + D.switchTurn T x.1)) = _
    rw [neg_add_cancel_right]
    exact Prod.ext rfl (sub_eq_add_neg _ _)

theorem isTurning_exchanged (T : Finset (Fin D.numCrossings)) (odd : Fin D.numCrossings → Bool)
    (a b : Fin D.numCrossings) :
    (exchanged D T odd a b).IsTurning fun c => -D.switchTurn T c :=
  (isTurning_switchSet D T odd).relabelled _ rfl fun _ => rfl

open CategoryTheory in
/-- Relabelling the twin alone gives twin maps. -/
theorem isTwinMap_relabelled (τ : Twin D E) (R : E.Relabelling E₂) {k : Type*} [CommRing k]
    {hD : (ofLinkDiagram D).IsPlanar} {hE : (ofLinkDiagram E).IsPlanar}
    {hE₂ : (ofLinkDiagram E₂).IsPlanar} :
    IsTwinMap τ (τ.relabelled R) k
      (MovieStep.relabelEntry k hD hD D.identityRelabelling : allStates k hD ⟶ allStates k hD)
      (MovieStep.relabelEntry k hE hE₂ R) :=
  isTwinMap_relabel τ (τ.relabelled R) D.identityRelabelling R (fun _ => rfl)
    (Finset.map_refl (s := τ.arc)).symm (fun _ _ => rfl) fun p => by
      show R.slotMatch.point (τ.point (D.identityRelabelling.point p)) = _
      rw [slotMatch_point]
      rcases p with x | i <;> rfl

end Twin

namespace ReidemeisterThreeData

open Twin

variable {D D' : LinkDiagram} {T : Finset (Fin D.numCrossings)}
  {T' : Finset (Fin D'.numCrossings)} {odd : Fin D.numCrossings → Bool}
  {odd' : Fin D'.numCrossings → Bool}

/-- **A third move with `a` and `b` switched and `c` not gives a twin third move** between the
switched diagrams with `a` and `b` in the other order. -/
theorem exists_isThreeStep_exchanged (M : ReidemeisterThreeData D D')
    (ha : M.crossingA ∈ T) (hb : M.crossingB ∈ T) (hc : M.crossingC ∉ T)
    (harc : ∀ x, M.samePlace x ∈ T' ↔ x ∈ T)
    (hodd : ∀ x ∈ T, odd' (M.samePlace x) = odd x)
    (hne : odd M.crossingA ≠ odd M.crossingB) :
    ∃ M₂ : ReidemeisterThreeData
        ((D.switchSet T).renumber (m := D.numCrossings) (Equiv.swap M.crossingA M.crossingB))
        ((D'.switchSet T').renumber (m := D'.numCrossings)
          (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))),
      IsThreeStep (exchanged D T odd M.crossingA M.crossingB)
        (exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)) M M₂ := by
  refine (isTurning_exchanged T odd _ _).exists_isThreeStep (isTurning_exchanged T' odd' _ _) M
    (fun x => congrArg (- ·) ?_) ?_ ?_ ?_ M.three_le (Equiv.swap_apply_left _ _)
    (Equiv.swap_apply_right _ _)
    (Equiv.swap_apply_of_ne_of_ne M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm)
    (fun x => ?_) ha hb hc harc hodd hne
  · have h := M.isPositive_eq (Equiv.swap M.crossingA M.crossingB x)
    rw [show Equiv.swap (lastThreeCrossing M.three_le 0) (lastThreeCrossing M.three_le 1)
      (Equiv.swap M.crossingA M.crossingB x) = x from Equiv.swap_apply_self _ _ x] at h
    refine LinkDiagram.switchTurn_congr ((harc x).trans ?_) h
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂ <;> simp [*]
  · exact (LinkDiagram.neg_switchTurn_parity _).trans (if_pos ha)
  · exact (LinkDiagram.neg_switchTurn_parity _).trans (if_pos hb)
  · exact (LinkDiagram.neg_switchTurn_parity _).trans (if_neg hc)
  · exact congrArg Fin.val (M.samePlace_injective.swap_apply _ _ x)

/-- The same in the second configuration, between the mirror images. -/
theorem exists_isThreeStep_exchanged_mirror (M : ReidemeisterThreeData D.mirror D'.mirror)
    (ha : M.crossingA ∈ T) (hb : M.crossingB ∈ T) (hc : M.crossingC ∉ T)
    (harc : ∀ x, M.samePlace x ∈ T' ↔ x ∈ T)
    (hodd : ∀ x ∈ T, odd' (M.samePlace x) = odd x)
    (hne : odd M.crossingA ≠ odd M.crossingB) :
    ∃ M₂ : ReidemeisterThreeData
        ((D.switchSet T).renumber (m := D.numCrossings)
          (Equiv.swap M.crossingA M.crossingB)).mirror
        ((D'.switchSet T').renumber (m := D'.numCrossings)
          (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))).mirror,
      IsThreeStep (exchanged D T odd M.crossingA M.crossingB).mirror
        (exchanged D' T' odd' (M.samePlace M.crossingA) (M.samePlace M.crossingB)).mirror M M₂ := by
  have hτ := (isTurning_exchanged T odd M.crossingA M.crossingB).mirror
  have hτ' := (isTurning_exchanged T' odd' (M.samePlace M.crossingA)
    (M.samePlace M.crossingB)).mirror
  have par : ∀ (c : Fin D.numCrossings) (p : Bool),
      ((mirrorShift D c + -D.switchTurn T c - (if p then 3 else 1) : Fin 4) : ℕ) % 2 =
        if c ∈ T then 1 else 0 := by
    intro c p
    have key : ∀ (q q' : Bool) (t : Fin 4), (((if q then 3 else 1) + t - (if q' then 3 else 1) :
        Fin 4) : ℕ) % 2 = (t : ℕ) % 2 := by decide
    exact (key (D.isPositive c) p _).trans (LinkDiagram.neg_switchTurn_parity c)
  refine hτ.exists_isThreeStep hτ' M (fun x => ?_) ((par _ _).trans (if_pos ha))
    ((par _ _).trans (if_pos hb)) ((par _ _).trans (if_neg hc)) M.three_le
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
    (Equiv.swap_apply_of_ne_of_ne M.crossing_ne.2.1.symm M.crossing_ne.2.2.symm)
    (fun x => congrArg Fin.val (M.samePlace_injective.swap_apply _ _ x)) ha hb hc harc hodd hne
  have h := M.isPositive_eq (Equiv.swap M.crossingA M.crossingB x)
  rw [show Equiv.swap (lastThreeCrossing M.three_le 0) (lastThreeCrossing M.three_le 1)
    (Equiv.swap M.crossingA M.crossingB x) = x from Equiv.swap_apply_self _ _ x] at h
  have hpos : D'.isPositive (M.samePlace x) =
      D.isPositive (Equiv.swap M.crossingA M.crossingB x) := Bool.not_inj h
  have hmem : M.samePlace x ∈ T' ↔ Equiv.swap M.crossingA M.crossingB x ∈ T := by
    refine (harc x).trans ?_
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂ <;> simp [*]
  have hτpos : ((D'.switchSet T').renumber (m := D'.numCrossings)
        (Equiv.swap (M.samePlace M.crossingA) (M.samePlace M.crossingB))).isPositive
        ((exchanged D' T' odd' _ _).crossing (M.samePlace x)) =
      ((D.switchSet T).renumber (m := D.numCrossings)
        (Equiv.swap M.crossingA M.crossingB)).isPositive
        ((exchanged D T odd _ _).crossing (Equiv.swap M.crossingA M.crossingB x)) := by
    refine ((D'.switchSet T').renumberRelabelling (m := D'.numCrossings) _ |>.isPositive_eq
      (M.samePlace x)).trans (Eq.trans ?_ ((D.switchSet T).renumberRelabelling
      (m := D.numCrossings) _ |>.isPositive_eq (Equiv.swap M.crossingA M.crossingB x)).symm)
    refine (LinkDiagram.isPositive_switchSet (T := T') (M.samePlace x)).trans (Eq.trans ?_
      (LinkDiagram.isPositive_switchSet (T := T) (Equiv.swap M.crossingA M.crossingB x)).symm)
    by_cases hx : Equiv.swap M.crossingA M.crossingB x ∈ T
    · exact (if_pos (hmem.2 hx)).trans ((congrArg (!·) hpos).trans (if_pos hx).symm)
    · exact (if_neg (mt hmem.1 hx)).trans (hpos.trans (if_neg hx).symm)
  let f : Bool → Fin 4 := fun p => if p then 3 else 1
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg f hpos)
    (congrArg (- ·) (LinkDiagram.switchTurn_congr hmem hpos))) (congrArg f hτpos)

end ReidemeisterThreeData

end LinkHomology

end Canon
