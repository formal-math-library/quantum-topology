import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.EdgeUnits
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MirrorThirdColumns

/-!
# The columns of a cyclic third move in the second configuration

Let the layer of the isotopy of such a move be disoriented and the strands point round the
triangle. Above a state disoriented at the first and last corners lie the straight state `S`, its
bigon `O`, which is oriented, the normal state `N` and, above all three, a state `T`. The columns
at `S` and `N`, the square below `S` and the chain rule at the image of `S` into `T` give three
equations for the component between the oriented states, free of the signs of the edges at the
triangle.

## Main definitions

* `ClarkMorrisonWalker.MirrorThird.IsCyclicStates`.

## Main results

* `ClarkMorrisonWalker.MirrorThird.IsCyclicStates.column_eq`,
  `ClarkMorrisonWalker.MirrorThird.IsCyclicStates.bigon_eq`,
  `ClarkMorrisonWalker.MirrorThird.IsCyclicStates.chain_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker.MirrorThird

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open Triangle (ofMirrorThree)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram} {h : IsSquareZero R ω D}
  {h' : IsSquareZero R ω D'}

/-- The states about the triangle of a cyclic move in the second configuration: `K` is disoriented
at the first and last corners alone, and corners are added to it. -/
structure IsCyclicStates (M : ReidemeisterThreeData D.mirror D'.mirror)
    (K W C N S O T : Finset (Fin D.numCrossings)) : Prop where
  /-- The last corner is negative. -/
  negC : D.isPositive (ofMirrorThree M).c = false
  /-- So is the first. -/
  negA : D.isPositive (ofMirrorThree M).a = false
  /-- The lowest state is disoriented at these two alone. -/
  dis : ∀ x, IsDisorientedAt D K x ↔ x = (ofMirrorThree M).a ∨ x = (ofMirrorThree M).c
  /-- The second corner is added. -/
  eqW : W = insert (ofMirrorThree M).b K
  /-- The last corner is added. -/
  eqC : C = insert (ofMirrorThree M).c K
  /-- The normal state. -/
  eqN : N = insert (ofMirrorThree M).a W
  /-- The straight state. -/
  eqS : S = insert (ofMirrorThree M).c W
  /-- The oriented state. -/
  eqO : O = insert (ofMirrorThree M).a C
  /-- The state with all three corners. -/
  eqT : T = insert (ofMirrorThree M).a S

/-- The corners are different. -/
theorem corners_ne (M : ReidemeisterThreeData D.mirror D'.mirror) :
    (ofMirrorThree M).a ≠ (ofMirrorThree M).b ∧
    (ofMirrorThree M).a ≠ (ofMirrorThree M).c ∧ (ofMirrorThree M).b ≠ (ofMirrorThree M).c :=
  M.crossing_ne

/-- The corners come in order. -/
theorem corners_lt (M : ReidemeisterThreeData D.mirror D'.mirror) :
    (ofMirrorThree M).a < (ofMirrorThree M).b ∧
    (ofMirrorThree M).a < (ofMirrorThree M).c ∧ (ofMirrorThree M).b < (ofMirrorThree M).c :=
  ⟨by show (⟨_, _⟩ : Fin D.numCrossings) < ⟨_, _⟩; simp, M.lt_crossingC M.crossing_ne.2.1,
    M.lt_crossingC M.crossing_ne.2.2⟩

namespace IsCyclicStates

variable {M : ReidemeisterThreeData D.mirror D'.mirror}
  {K W C N S O T : Finset (Fin D.numCrossings)} (hs : IsCyclicStates M K W C N S O T)

include hs

/-- The second corner is positive. -/
theorem posB : D.isPositive (ofMirrorThree M).b = true := by
  have hc : D.mirror.isPositive M.crossingC = true := by
    show (!D.isPositive M.crossingC) = true
    simp [show D.isPositive M.crossingC = false from hs.negC]
  have h := M.isPositive_crossingB hc
  change (!D.isPositive M.crossingB) = !!D.isPositive M.crossingA at h
  rw [show D.isPositive M.crossingA = false from hs.negA] at h
  show D.isPositive M.crossingB = true
  simpa using h

/-- The three corners are outside the lowest state. -/
theorem notMem : (ofMirrorThree M).a ∉ K ∧ (ofMirrorThree M).b ∉ K ∧
    (ofMirrorThree M).c ∉ K := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simpa [IsDisorientedAt, e, hs.negA] using (hs.dis _).2 (.inl rfl)
  · exact ((hs.dis _).1 (by simp [IsDisorientedAt, e, hs.posB])).elim hab.symm hbc
  · simpa [IsDisorientedAt, e, hs.negC] using (hs.dis _).2 (.inr rfl)

/-- Where the states are disoriented. -/
theorem disoriented :
    (∀ x, IsDisorientedAt D W x ↔
      x = (ofMirrorThree M).a ∨ x = (ofMirrorThree M).b ∨ x = (ofMirrorThree M).c) ∧
    (∀ x, IsDisorientedAt D C x ↔ x = (ofMirrorThree M).a) ∧
    (∀ x, IsDisorientedAt D N x ↔ x = (ofMirrorThree M).b ∨ x = (ofMirrorThree M).c) ∧
    (∀ x, IsDisorientedAt D S x ↔ x = (ofMirrorThree M).a ∨ x = (ofMirrorThree M).b) ∧
    (∀ x, ¬IsDisorientedAt D O x) ∧
    ∀ x, IsDisorientedAt D T x ↔ x = (ofMirrorThree M).b := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  have hA := hs.negA
  have hB := hs.posB
  have hC := hs.negC
  rw [hs.eqT, hs.eqO, hs.eqS, hs.eqN, hs.eqC, hs.eqW]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x
  all_goals
    rcases eq_or_ne x (ofMirrorThree M).a with rfl | h₁
    · simp [IsDisorientedAt, hA, hAK, hab, hac]
    rcases eq_or_ne x (ofMirrorThree M).b with rfl | h₂
    · simp [IsDisorientedAt, hB, hBK, hab.symm, hbc]
    rcases eq_or_ne x (ofMirrorThree M).c with rfl | h₃
    · simp [IsDisorientedAt, hC, hCK, hac.symm, hbc.symm]
    have := hs.dis x
    simp_all [IsDisorientedAt]

/-- After the slide the straight state is oriented, that below it is disoriented at the position
of the last corner alone, and the normal one also at that of the first. -/
theorem disoriented_image :
    (∀ x, IsDisorientedAt D' (W.image (ofMirrorThree M).position)
      ((ofMirrorThree M).position x) ↔ x = (ofMirrorThree M).c) ∧
    (∀ x, IsDisorientedAt D' (N.image (ofMirrorThree M).position)
      ((ofMirrorThree M).position x) ↔ x = (ofMirrorThree M).a ∨ x = (ofMirrorThree M).c) ∧
    ∀ x, ¬IsDisorientedAt D' (S.image (ofMirrorThree M).position) x := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  obtain ⟨dW, -, dN, dS, -, -⟩ := hs.disoriented
  set p := (ofMirrorThree M).position
  have hmem : ∀ {X : Finset (Fin D.numCrossings)} x, p x ∈ X.image p ↔ x ∈ X := fun x =>
    p.injective.mem_finset_image
  have hA' : D'.isPositive (p (ofMirrorThree M).a) = true :=
    (Bool.not_inj (M.isPositive_position 0)).trans hs.posB
  have hB' : D'.isPositive (p (ofMirrorThree M).b) = false :=
    (Bool.not_inj (M.isPositive_position 1)).trans hs.negA
  have hC' : D'.isPositive (p (ofMirrorThree M).c) = false :=
    (Bool.not_inj (M.isPositive_position 2)).trans hs.negC
  have hrest : ∀ x, x ≠ (ofMirrorThree M).a → x ≠ (ofMirrorThree M).b → x ≠ (ofMirrorThree M).c →
      D'.isPositive (p x) = D.isPositive x := fun x h₁ h₂ h₃ =>
    Bool.not_inj (M.isPositive_of_forall_ne fun k e => by
      fin_cases k
      exacts [h₁ e.symm, h₂ e.symm, h₃ e.symm])
  rw [hs.eqS, hs.eqN, hs.eqW] at *
  refine ⟨fun x => ?_, fun x => ?_, fun y => ?_⟩
  rotate_left 2
  · obtain ⟨x, rfl⟩ := p.surjective y
    rcases eq_or_ne x (ofMirrorThree M).a with rfl | h₁
    · simp [IsDisorientedAt, hmem, hA', hab, hac, hAK]
    rcases eq_or_ne x (ofMirrorThree M).b with rfl | h₂
    · simp [IsDisorientedAt, hmem, hB', hbc]
    rcases eq_or_ne x (ofMirrorThree M).c with rfl | h₃
    · simp [IsDisorientedAt, hmem, hC']
    have := dS x
    simp_all [IsDisorientedAt]
  all_goals
    rcases eq_or_ne x (ofMirrorThree M).a with rfl | h₁
    · simp [IsDisorientedAt, hmem, hA', hab, hac, hAK]
    rcases eq_or_ne x (ofMirrorThree M).b with rfl | h₂
    · simp [IsDisorientedAt, hmem, hB', hab.symm, hbc]
    rcases eq_or_ne x (ofMirrorThree M).c with rfl | h₃
    · simp [IsDisorientedAt, hmem, hC', hac.symm, hbc.symm, hCK]
    have := dW x
    have := dN x
    simp_all [IsDisorientedAt]

/-- The straight state has the oriented one as bigon. -/
theorem isStraight : (ofMirrorThree M).IsStraight S ∧ (ofMirrorThree M).toggle S = O := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  have hst : (ofMirrorThree M).IsStraight S := by
    rw [hs.eqS, hs.eqW]
    exact ⟨decide_eq_true (by simp), decide_eq_false (by simp [hab, hac, hAK]),
      decide_eq_true (by simp)⟩
  refine ⟨hst, (toggle_eq hst).trans ?_⟩
  rw [hs.eqO, hs.eqS, hs.eqC, hs.eqW]
  exact congrArg _ (by
    ext x
    rcases eq_or_ne x (ofMirrorThree M).b with rfl | h₂
    · simp [hbc, hBK]
    · simp [h₂])

/-- The normal state. -/
theorem isNormalState : (ofMirrorThree M).IsNormalState N := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  rw [hs.eqN, hs.eqW]
  refine ⟨decide_eq_false (by simp [hac.symm, hbc.symm, hs.notMem.2.2]), ?_⟩
  rw [if_pos (show D.isPositive (ofMirrorThree M).c = (ofMirrorThree M).isotopyAt from hs.negC)]
  exact ⟨decide_eq_true (by simp), decide_eq_true (by simp)⟩

/-- The edges among the states. -/
theorem isEdge : IsEdge W N ∧ IsEdge W S ∧ IsEdge C S ∧ IsEdge C O ∧ IsEdge N T ∧ IsEdge S T ∧
    IsEdge O T := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  have hedge : ∀ {X Y : Finset (Fin D.numCrossings)} (x), x ∉ X → Y = insert x X → IsEdge X Y :=
    fun x hx e => e ▸ ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩
  rw [hs.eqT, hs.eqO, hs.eqS, hs.eqN, hs.eqC, hs.eqW]
  refine ⟨hedge _ ?_ rfl, hedge _ ?_ rfl, hedge (ofMirrorThree M).b ?_ (Finset.insert_comm _ _ _),
    hedge _ ?_ rfl, hedge (ofMirrorThree M).c ?_ (Finset.insert_comm _ _ _), hedge _ ?_ rfl,
    hedge (ofMirrorThree M).b ?_ ?_⟩
  all_goals first
    | simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm, hAK, hBK, hCK]
    | ext x; simp only [Finset.mem_insert]; tauto

/-- The signs of the edges at the triangle. -/
theorem edgeSigns :
    edgeSign D C S = 1 ∧ edgeSign D C O = 1 ∧ edgeSign D O T = 1 ∧ edgeSign D S T = -1 ∧
      edgeSign D N T = 1 ∧
      edgeSign D' (W.image (ofMirrorThree M).position) (S.image (ofMirrorThree M).position) = 1 ∧
      edgeSign D' (W.image (ofMirrorThree M).position) (N.image (ofMirrorThree M).position) =
        -1 := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hlab, hlac, hlbc⟩ := corners_lt M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  obtain ⟨dW, dC, dN, dS, dO, dT⟩ := hs.disoriented
  have sign : ∀ {E : LinkDiagram} {X Y : Finset (Fin E.numCrossings)} (x), x ∉ X →
      Y = insert x X → ∀ F : Finset (Fin E.numCrossings),
      (∀ y, x < y ∧ IsDisorientedAt E X y ↔ y ∈ F) → edgeSign E X Y = (-1) ^ F.card :=
    fun x hx e F hF => by
      subst e
      rw [edgeSign_insert_eq hx]
      exact congrArg (fun F : Finset _ => (-1 : ℤ) ^ F.card) (Finset.ext fun y => by simp [hF])
  set p := (ofMirrorThree M).position
  have dW' : ∀ x, IsDisorientedAt D' (W.image p) (p x) ↔ x = (ofMirrorThree M).c :=
    hs.disoriented_image.1
  have plt : ∀ {x y}, p x < p y ↔ x < y := fun {x y} => Iff.rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sign (ofMirrorThree M).b (by simp [hs.eqC, hbc, hBK]) (by
      rw [hs.eqS, hs.eqW, hs.eqC, Finset.insert_comm]) ∅ fun y => by
        simpa [dC] using fun e₁ e₂ => (e₂ ▸ e₁).not_gt hlab]
    rfl
  · rw [sign _ (by simp [hs.eqC, hac, hAK]) hs.eqO ∅ fun y => by
      simpa [dC] using fun e₁ e₂ => lt_irrefl _ (e₂ ▸ e₁)]
    rfl
  · rw [sign (ofMirrorThree M).b (by simp [hs.eqO, hs.eqC, hab.symm, hbc, hBK]) (by
      rw [hs.eqT, hs.eqS, hs.eqO, hs.eqW, hs.eqC]
      ext x
      simp only [Finset.mem_insert]
      tauto) ∅ fun y => by simp [dO]]
    rfl
  · rw [sign _ (by simp [hs.eqS, hs.eqW, hab, hac, hAK]) hs.eqT {(ofMirrorThree M).b}
      fun y => by
        simp only [dS, Finset.mem_singleton]
        exact ⟨fun e => e.2.resolve_left e.1.ne', fun e => by subst e; exact ⟨hlab, .inr rfl⟩⟩]
    rfl
  · rw [sign (ofMirrorThree M).c (by simp [hs.eqN, hs.eqW, hac.symm, hbc.symm, hCK]) (by
      rw [hs.eqT, hs.eqS, hs.eqN, Finset.insert_comm]) ∅ fun y => by
        simp only [dN, Finset.notMem_empty, iff_false, not_and]
        rintro e₁ (rfl | rfl)
        exacts [e₁.not_gt hlbc, lt_irrefl _ e₁]]
    rfl
  · rw [sign (p (ofMirrorThree M).c) (by
        simp [p.injective.mem_finset_image, hs.eqW, hbc.symm, hCK])
      (by rw [hs.eqS, Finset.image_insert]) ∅ fun y => by
        obtain ⟨y, rfl⟩ := p.surjective y
        simpa [dW', plt] using fun e₁ e₂ => lt_irrefl _ (e₂ ▸ e₁)]
    rfl
  · rw [sign (p (ofMirrorThree M).a) (by
        simp [p.injective.mem_finset_image, hs.eqW, hab, hAK])
      (by rw [hs.eqN, Finset.image_insert]) {p (ofMirrorThree M).c} fun y => by
        obtain ⟨y, rfl⟩ := p.surjective y
        simp only [dW', plt, Finset.mem_singleton, p.injective.eq_iff]
        exact ⟨And.right, fun e => by subst e; exact ⟨hlac, rfl⟩⟩]
    rfl

variable {g : ∀ A J, StateHom (D := D) (D' := D) R ω A J}
  {g' : ∀ B' J, StateHom (D := D') (D' := D) R ω B' J}
  (hg : ∀ A J, (ofMirrorThree M).InSummand J →
    Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsRetractEntry R J A) (g A J))
  (hg' : ∀ B' J, (ofMirrorThree M).InSummand J →
    Triangle.IsReverseEntryOf R ω ((ofMirrorThree M).IsSlideEntry R J B') (g' B' J))

include hg

/-- **The bigon at the straight state.** Its correction cancels the edge into it from below. -/
theorem bigon_eq
    (hgd : ∀ A J, (ofMirrorThree M).InSummand J → ∑ X, edgeMap ω D A X ≫ g X J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g A J₁ ≫ ∑ X, edgeMap ω D J₁ X ≫ g X J)
    {r : R} {f : DisorientedSurface (disorientedSmoothing D O) (disorientedSmoothing D S)}
    {hf : f.IsUndotted} (hr : g O S = r • UndottedDisorientedCob.ofSurface f hf) :
    r • (stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) C O) (samePoint D) ≫
        UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
          (Y := ⟨disorientedSmoothing D S, stateShift D S⟩) f hf ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) S T) (samePoint D)) =
      -(stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) C O) (samePoint D) ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) O T) (samePoint D)) := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  obtain ⟨hst, htog⟩ := hs.isStraight
  obtain ⟨-, -, hCS, hCO, -, hST, hOT⟩ := hs.isEdge
  obtain ⟨sCS, sCO, sOT, sST, -⟩ := hs.edgeSigns
  have hC : C = S.erase (ofMirrorThree M).b := by
    rw [hs.eqS, hs.eqW, hs.eqC, Finset.insert_comm, Finset.erase_insert]
    simp [hbc, hBK]
  have hb := eq_neg_of_add_eq_zero_right (FormalComparison.edgeMap_add_correction_eq_zero M
    (fun J hJ => retractEntry_self hg hJ) (fun A J hJ hA hno =>
      retractEntry_eq_zero hg hJ hA fun hs' e => hno ⟨hs', e⟩) hgd hst)
  rw [htog, ← hC, hr] at hb
  have sq := edgeMap_square (R := R) (ω := ω) (B := C) (a := (ofMirrorThree M).a)
    (c := (ofMirrorThree M).b) (by simp [hs.eqC, hac, hAK]) (by simp [hs.eqC, hbc, hBK]) hab
  rw [show insert (ofMirrorThree M).b C = S by
      rw [hs.eqS, hs.eqC, hs.eqW, Finset.insert_comm],
    ← hs.eqO, show insert (ofMirrorThree M).b O = T by
      rw [hs.eqT, hs.eqS, hs.eqO, hs.eqC, hs.eqW]
      ext x
      simp only [Finset.mem_insert]
      tauto] at sq
  have key := congrArg (· ≫ edgeMap ω D S T) hb
  simp only [Preadditive.neg_comp, Category.assoc] at key
  rw [sq, neg_neg, edgeMap_eq_smul hCO, edgeMap_eq_smul hST, edgeMap_eq_smul hOT, sCO, sST, sOT]
    at key
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Preadditive.comp_neg,
    Linear.smul_comp, Linear.comp_smul] at key
  exact neg_eq_iff_eq_neg.1 key

include hg'

/-- **The columns at the straight and at the normal state**, joined by the square below them: the
component from the image of the straight state is tied to the normal one. -/
theorem column_eq
    (hcol : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ X, edgeMap ω D' B' X ≫ g' X J =
      ∑ J₁ ∈ Finset.univ.filter (ofMirrorThree M).InSummand,
        g' B' J₁ ≫ ∑ X, edgeMap ω D J₁ X ≫ g X J)
    {c₀ : R} {f₀ : DisorientedSurface
      (disorientedSmoothing D' (S.image (ofMirrorThree M).position)) (disorientedSmoothing D S)}
    {hf₀ : f₀.IsUndotted}
    (h₀ : g' (S.image (ofMirrorThree M).position) S =
      c₀ • UndottedDisorientedCob.ofSurface f₀ hf₀) :
    c₀ • (stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _)
          (W.image (ofMirrorThree M).position) (S.image (ofMirrorThree M).position))
          (samePoint D') ≫
        UndottedDisorientedCob.ofSurface
          (X := ⟨disorientedSmoothing D' (S.image (ofMirrorThree M).position),
            stateShift D' (S.image (ofMirrorThree M).position)⟩)
          (Y := ⟨disorientedSmoothing D S, stateShift D S⟩) f₀ hf₀ ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) S T) (samePoint D)) =
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _)
          (W.image (ofMirrorThree M).position) (N.image (ofMirrorThree M).position))
          (samePoint D') ≫
        stateHom R ω ((ofMirrorThree M).isSeamPairing_normalMate N
          (N.image (ofMirrorThree M).position)).swap
          (fun z z' => (ofMirrorThree M).slideOuter z'.swap z.swap) ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) N T) (samePoint D) := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  obtain ⟨hst, htog⟩ := hs.isStraight
  obtain ⟨hWN, hWS, -, -, hNT, hST, -⟩ := hs.isEdge
  obtain ⟨-, -, -, sST, sNT, sWS', sWN'⟩ := hs.edgeSigns
  set p := (ofMirrorThree M).position
  have hcW : (ofMirrorThree M).c ∉ W := by simp [hs.eqW, hbc.symm, hCK]
  have hcN : (ofMirrorThree M).c ∉ N := by simp [hs.eqN, hac.symm, hcW]
  have hbW : (ofMirrorThree M).b ∈ W := by simp [hs.eqW]
  have hbO : (ofMirrorThree M).b ∉ O := by simp [hs.eqO, hs.eqC, hab.symm, hbc, hBK]
  have hSs : (ofMirrorThree M).InSummand S := .inr hst
  -- the column at the straight state
  have colS : edgeMap ω D' (W.image p) (S.image p) ≫ g' (S.image p) S =
      g' (W.image p) W ≫ edgeMap ω D W S := by
    have := hcol (W.image p) S hSs
    rw [Finset.sum_eq_single_of_mem (S.image p) (Finset.mem_univ _) fun X _ hX => ?_,
      Finset.sum_eq_single_of_mem W
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (decide_eq_false hcW)⟩)
        fun J₁ hJ₁ hne => ?_] at this
    · rwa [Finset.sum_eq_single_of_mem S (Finset.mem_univ _) fun X _ hX => ?_,
        retractEntry_self hg hSs, Category.comp_id] at this
      by_cases hXO : X = O
      · subst hXO
        rw [edgeMap, if_neg fun e => hbO (e.1 hbW), Limits.zero_comp]
      · rw [retractEntry_eq_zero hg hSs hX fun _ => by rwa [htog], Limits.comp_zero]
    · rw [slideEntry_eq_zero hg' (Finset.mem_filter.1 hJ₁).2
        (fun _ e => hne (Finset.image_injective p.injective e.symm)) fun hs' => ?_,
        Limits.zero_comp]
      refine ⟨fun e => hne (Finset.image_injective p.injective e.symm), fun e => hcW ?_⟩
      rw [Finset.image_injective p.injective e, toggle_eq hs']
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbc.symm, of_decide_eq_true hs'.1⟩)
    · by_cases h₁ : X = O.image p
      · subst h₁
        rw [edgeMap, if_neg fun e =>
          hbO (p.injective.mem_finset_image.1 (e.1 (Finset.mem_image_of_mem _ hbW))),
          Limits.zero_comp]
      · rw [slideEntry_eq_zero hg' hSs (fun h => absurd (of_decide_eq_true hst.1)
          (of_decide_eq_false h)) fun _ => ⟨hX, by rwa [htog]⟩, Limits.comp_zero]
  have colN := isotopyColumn_eq hg hg' hcol hcW hcN
  have sq := edgeMap_square (R := R) (ω := ω) (B := W) (a := (ofMirrorThree M).a)
    (c := (ofMirrorThree M).c) (by simp [hs.eqW, hab, hAK]) hcW hac
  rw [← hs.eqS, ← hs.eqN, show insert (ofMirrorThree M).c N = T by
    rw [hs.eqT, hs.eqS, hs.eqN, Finset.insert_comm]] at sq
  have key : edgeMap ω D' (W.image p) (S.image p) ≫ g' (S.image p) S ≫ edgeMap ω D S T =
      -(edgeMap ω D' (W.image p) (N.image p) ≫ g' (N.image p) N ≫ edgeMap ω D N T) := by
    rw [← Category.assoc, colS, ← Category.assoc (edgeMap ω D' (W.image p) (N.image p)), colN,
      Category.assoc, Category.assoc, sq, Preadditive.comp_neg]
  have himage : ∀ {X Y : Finset (Fin D.numCrossings)}, IsEdge X Y →
      IsEdge (X.image p) (Y.image p) := fun e =>
    ⟨Finset.image_subset_image e.1, by
      rw [Finset.card_image_of_injective _ p.injective,
        Finset.card_image_of_injective _ p.injective, e.2]⟩
  rw [h₀, slideEntry_normalState hg' hs.negC hs.isNormalState, edgeMap_eq_smul (himage hWS),
    edgeMap_eq_smul hST, edgeMap_eq_smul (himage hWN), edgeMap_eq_smul hNT, sWS', sST, sWN', sNT]
    at key
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg, Linear.smul_comp, Linear.comp_smul, neg_inj] at key
  exact key

/-- **The chain rule at the image of the straight state** into the state above all three, with
the column at the straight state put in. -/
theorem chain_eq (ψ : disorientedComplex D' h' ⟶ disorientedComplex D h)
    (hψ : ∀ B' J, (ofMirrorThree M).InSummand J → ∑ A, mapEntry ψ B' A ≫ g A J = g' B' J)
    {r : R} {f : DisorientedSurface (disorientedSmoothing D O) (disorientedSmoothing D S)}
    {hf : f.IsUndotted} (hr : g O S = r • UndottedDisorientedCob.ofSurface f hf)
    {c₀ : R} {f₀ : DisorientedSurface
      (disorientedSmoothing D' (S.image (ofMirrorThree M).position)) (disorientedSmoothing D S)}
    {hf₀ : f₀.IsUndotted}
    (h₀ : g' (S.image (ofMirrorThree M).position) S =
      c₀ • UndottedDisorientedCob.ofSurface f₀ hf₀) :
    mapEntry ψ (S.image (ofMirrorThree M).position) O ≫
          stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) O T) (samePoint D) +
        r • (mapEntry ψ (S.image (ofMirrorThree M).position) O ≫
          UndottedDisorientedCob.ofSurface (X := ⟨disorientedSmoothing D O, stateShift D O⟩)
            (Y := ⟨disorientedSmoothing D S, stateShift D S⟩) f hf ≫
          stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) S T) (samePoint D)) =
      c₀ • (UndottedDisorientedCob.ofSurface
          (X := ⟨disorientedSmoothing D' (S.image (ofMirrorThree M).position),
            stateShift D' (S.image (ofMirrorThree M).position)⟩)
          (Y := ⟨disorientedSmoothing D S, stateShift D S⟩) f₀ hf₀ ≫
          stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) S T) (samePoint D)) +
        ∑ Y, edgeMap ω D' (S.image (ofMirrorThree M).position) Y ≫ mapEntry ψ Y T -
        ∑ X ∈ Finset.univ.filter (fun X => X ≠ S ∧ X ≠ O ∧ X ≠ N),
          mapEntry ψ (S.image (ofMirrorThree M).position) X ≫ edgeMap ω D X T := by
  obtain ⟨hab, hac, hbc⟩ := corners_ne M
  obtain ⟨hAK, hBK, hCK⟩ := hs.notMem
  obtain ⟨hst, htog⟩ := hs.isStraight
  obtain ⟨-, -, -, -, -, hST, hOT⟩ := hs.isEdge
  obtain ⟨-, -, sOT, sST, -⟩ := hs.edgeSigns
  set p := (ofMirrorThree M).position
  have hSs : (ofMirrorThree M).InSummand S := .inr hst
  have hcN : (ofMirrorThree M).c ∉ N := by
    simp [hs.eqN, hs.eqW, hac.symm, hbc.symm, hCK]
  have hcS : (ofMirrorThree M).c ∈ S := of_decide_eq_true hst.1
  have hcO : (ofMirrorThree M).c ∈ O := by simp [hs.eqO, hs.eqC]
  have hSO : S ≠ O := fun e => by
    rw [← htog] at e
    exact toggle_ne hst e.symm
  have hSN : S ≠ N := fun e => hcN (e ▸ hcS)
  have hON : O ≠ N := fun e => hcN (e ▸ hcO)
  -- the component into the straight state, by its column
  have hψS : mapEntry ψ (S.image p) S + mapEntry ψ (S.image p) O ≫ g O S = g' (S.image p) S := by
    have := hψ (S.image p) S hSs
    rwa [Finset.sum_eq_add_of_mem S O (Finset.mem_univ _) (Finset.mem_univ _) hSO fun X _ hX => by
        rw [retractEntry_eq_zero hg hSs hX.1 fun _ => by rw [htog]; exact hX.2, Limits.comp_zero],
      retractEntry_self hg hSs, Category.comp_id] at this
  -- that into the normal state vanishes
  have hψN : mapEntry ψ (S.image p) N = 0 := by
    have := hψ (S.image p) N (.inl hs.isNormalState.1)
    rw [Finset.sum_eq_single_of_mem N (Finset.mem_univ _) fun X _ hX => by
        rw [retractEntry_eq_zero hg (.inl hs.isNormalState.1) hX fun h =>
          absurd (of_decide_eq_true h.1) hcN, Limits.comp_zero],
      retractEntry_self hg (.inl hs.isNormalState.1), Category.comp_id] at this
    rw [this, slideEntry_eq_zero hg' (.inl hs.isNormalState.1)
      (fun _ e => hSN (Finset.image_injective p.injective e))
      fun h => absurd (of_decide_eq_true h.1) hcN]
  have hchain := sum_mapEntry_comp_edgeMap ψ (S.image p) T
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun X => X ≠ S ∧ X ≠ O ∧ X ≠ N),
    show Finset.univ.filter (fun X => ¬(X ≠ S ∧ X ≠ O ∧ X ≠ N)) = {S, O, N} from ?_,
    Finset.sum_insert (by simp [hSO, hSN]), Finset.sum_pair hON, hψN, Limits.zero_comp,
    add_zero] at hchain
  swap
  · ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rw [edgeMap_eq_smul hST, edgeMap_eq_smul hOT, sST, sOT, eq_sub_of_add_eq hψS, hr, h₀] at hchain
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Preadditive.comp_neg,
    Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp, Category.assoc] at hchain
  rw [← hchain]
  abel

end IsCyclicStates

end Canon.ClarkMorrisonWalker.MirrorThird

end
