import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossGlue
import Canon.Lemmas.BordismPresentation.StringNet.Marked.FoldGlue
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.RefinedNotions.StringNet.CrossingMate
import Canon.Lemmas.TensorCat.PivotalRotation

/-!
# The colour of a crossing with an object of the centre

A strand crosses another one, coloured by an object `X` with a half-braiding, at a vertex coloured
by this half-braiding. Cut open, the crossing is the inverse of the half-braiding. It passes a
vertex at which the strand `X` is joined to a strand coloured by the dual of `X`: behind this vertex
it is the crossing of the dual, which has the half-braiding of the dual in the Drinfeld centre.

## Main results

* `RefinedNotions.StringNet.turn_letterCrossing`: the crossing of `X` and that of its dual.
* `RefinedNotions.StringNet.hasValue_crossing_above`,
  `RefinedNotions.StringNet.hasValue_crossing_below`: a crossing above a vertex that turns the strand
  round, and one below it, have the same value.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Autonomous ExactPairing Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braiding

variable {X X' P Z W : C}

/-- The strand `Z` crosses one of the two strands that a coevaluation creates, or the other one. -/
theorem coevaluation_crossing (κ : 𝟙_ C ⟶ Z ⊗ W) (η : 𝟙_ C ⟶ X ⊗ X') (η' : 𝟙_ C ⟶ P ⊗ X')
    (p : P ⟶ X) (hη : η' ≫ p ▷ X' = η) (n : Z ⊗ X ⟶ X ⊗ Z) (m : X' ⊗ Z ⟶ Z ⊗ X')
    (h : (λ_ Z).inv ≫ η ▷ Z ≫ (α_ X X' Z).hom ≫ X ◁ m =
      (ρ_ Z).inv ≫ Z ◁ η ≫ (α_ Z X X').inv ≫ n ▷ X' ≫ (α_ X Z X').hom) :
    κ ⊗≫ Z ◁ η ▷ W ⊗≫ n ▷ (X' ⊗ W) ⊗≫ 𝟙 (X ⊗ Z ⊗ X' ⊗ W) =
      η' ⊗≫ P ◁ X' ◁ κ ⊗≫ P ◁ m ▷ W ⊗≫ p ▷ (Z ⊗ X' ⊗ W) := by
  calc
    _ = κ ⊗≫ ((ρ_ Z).inv ≫ Z ◁ η ≫ (α_ Z X X').inv ≫ n ▷ X' ≫ (α_ X Z X').hom) ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ κ ≫ η ▷ (Z ⊗ W)) ⊗≫ X ◁ m ▷ W ⊗≫ 𝟙 _ := by
      rw [← h]
      monoidal
    _ = η' ⊗≫ (p ▷ (X' ⊗ 𝟙_ C) ≫ X ◁ (X' ◁ κ ⊗≫ m ▷ W ⊗≫ 𝟙 (Z ⊗ X' ⊗ W))) := by
      rw [whisker_exchange, ← hη]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

end Braiding

variable [RightRigidCategory C]

/-- A morphism applied after the first letter of a word. -/
theorem inWord_singleton_left (x : C × Bool) {L M : List (C × Bool)} (g : lineObj L ⟶ lineObj M)
    (h : x :: L = [x] ++ (L ++ [])) (h' : x :: M = [x] ++ (M ++ [])) :
    inWord (o := lineLetter) [x] [] h h' g = lineLetter x ◁ g := by
  rw [show inWord (o := lineLetter) [x] [] h h' g = onRight [x] g by
    simp [inWord, onLeft_nil, onRight_comp, onRight_castIso]]
  simp [onRight]

variable [PivotalCategoryB C]

/-- The cups of two letters. -/
theorem cup_pair (l m : C × Bool)
    (h : [opposite m, opposite l, l, m] = revFlip opposite [l, m] ++ [l, m]) :
    linePairing.cup [l, m] = (letterCoeval m ≫ _ ◁ (ρ_ (lineLetter m)).inv ≫
      lineLetter (opposite m) ◁ ((λ_ _).inv ≫ letterCoeval l ▷ _ ≫ (α_ _ _ _).hom) :
        𝟙_ C ⟶ lineObj [opposite m, opposite l, l, m]) ≫ castLine h := by
  rw [LetterPairing.cup, LetterPairing.cup, LetterPairing.cup]
  simp only [linePairing, turnOn_opposite, inWord, onRight, onLeft]
  dsimp only [revFlip, List.map, List.reverse, List.reverseAux, List.cons_append, List.nil_append,
    castLine, eqToHom_refl]
  simp only [appIso_nil_hom, appIso_nil_inv, appIso_cons_hom, appIso_cons_inv, castIso_refl,
    Iso.refl_hom, Category.id_comp, Category.comp_id]
  dsimp only [listObj, List.nil_append]
  monoidal

/-- The coevaluation of the dual, with the double dual replaced by the object. -/
theorem letterCoeval_dual_comp (X : C) :
    letterCoeval ((Xᘁ : C), true) ≫ (PivotalCategoryB.pivotalIso X).inv ▷ (Xᘁ : C) =
      η_ X (Xᘁ : C) := by
  have h : (PivotalCategoryB.pivotalIso (Xᘁ : C)).inv = ((PivotalCategoryB.pivotalIso X).hom)ᘁ := by
    rw [← cancel_epi (PivotalCategoryB.pivotalIso (Xᘁ : C)).hom, Iso.hom_inv_id,
      PivotalCategoryB.pivotalIso_rightDual_hom_comp]
  change (η_ _ _ ≫ ((Xᘁ : C)ᘁ : C) ◁ (PivotalCategoryB.pivotalIso (Xᘁ : C)).inv) ≫ _ = _
  rw [h, coevaluation_comp_rightAdjointMate, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
    id_whiskerRight, Category.comp_id]

section Dual

variable {X : C} (b : HalfBraiding X) (b' : HalfBraiding (Xᘁ : C))

/-- **The crossing of the dual**, with the double dual replaced by `X`, is the rectangle of the
inverse of the half-braiding of `X`. -/
theorem letterCrossing_dual (hb : ∀ U, (b'.β U).hom = rotate X (Xᘁ : C) (b.β U).inv) (a : C × Bool)
    (h : [(X, true), a, (X, false), opposite a] =
      ([(X, true)] ++ [a]) ++ oppositeLine ([a] ++ [(X, true)])) :
    letterCrossing (⟨_, b'⟩ : Center C) a ≫
        (PivotalCategoryB.pivotalIso X).inv ▷ lineObj [a, ((Xᘁ : C), true), opposite a] =
      squareVal [a] [(X, true)] [(X, true)] [a] h
        (lineLetter a ◁ (ρ_ X).hom ≫ (b.β (lineLetter a)).inv ≫ X ◁ (ρ_ (lineLetter a)).inv) := by
  obtain ⟨a, rfl⟩ : ∃ m, opposite m = a := ⟨opposite a, opposite_opposite a⟩
  have key := coevaluation_rotate X (Xᘁ : C) (b.β (lineLetter (opposite a))).inv
  rw [← hb] at key
  have core := coevaluation_crossing (letterCoeval a) _ _ _ (letterCoeval_dual_comp X) _ _ key
  have hX := turnOn_opposite ((Xᘁ : C), true) rfl
  have ha := turnOn_opposite a
  have hc := cup_pair (X, false) a
  rcases a with ⟨A, _ | _⟩
  all_goals
    rw [squareVal, LetterPairing.unbendRight,
      show linePairing.cup (oppositeLine _) = _ from hc rfl]
    unfold letterCrossing
    rw [(Category.comp_id _).symm.trans (ha rfl),
      (Category.comp_id (turnOn ((Xᘁ : C), false))).symm.trans hX]
    simp only [insertLine_eq, inWord, onRight, onLeft]
    dsimp only [oppositeLine, opposite, Bool.not_true, Bool.not_false, revFlip, List.map,
      List.reverse, List.reverseAux, List.cons_append, List.nil_append, castLine, eqToHom_refl]
    simp only [appIso_nil_hom, appIso_nil_inv, appIso_cons_hom, appIso_cons_inv, castIso_refl,
      Iso.refl_hom, Category.id_comp, Category.comp_id]
    dsimp only [listObj, List.nil_append]
    refine Eq.trans ?_ ((congrArg (· ≫ X ◁ _ ◁ (Xᘁ : C) ◁ (ρ_ _).inv) core.symm).trans ?_) <;>
      monoidal

/-- **The crossing of `X` and the crossing of its dual** differ by the isomorphism of `X` with its
double dual, when the half-braiding of the dual is that of the centre. -/
theorem turn_letterCrossing (hb : ∀ U, (b'.β U).hom = rotate X (Xᘁ : C) (b.β U).inv) (A : C) :
    linePairing.turn [(X, false), (A, true)] [(X, true), (A, false)] rfl rfl
        (letterCrossing (⟨X, b⟩ : Center C) (A, true)) =
      letterCrossing (⟨_, b'⟩ : Center C) (A, false) ≫ (PivotalCategoryB.pivotalIso X).inv ▷
        lineObj [(A, false), ((Xᘁ : C), true), (A, true)] := by
  refine squareHom_injective (X := [(A, false)]) (V := [(X, true)]) (W := [(X, true)])
    (Y := [(A, false)]) rfl ((squareHom_turn X (A, true) rfl rfl _).trans (Eq.trans ?_
      ((congrArg _ (letterCrossing_dual b b' hb (A, false) rfl)).trans
        (squareHom_squareVal _ _)).symm))
  have key := crossWord_comp_bend (⟨X, b⟩ : Center C) (A, true) rfl
  have e : (lineLetter (A, false) ◁ (ρ_ X).hom ≫ (b.β (lineLetter (A, false))).inv ≫
      X ◁ (ρ_ (lineLetter (A, false))).inv) ≫
        crossWord (o := lineLetter) (l := (X, true)) b [(A, false)] = 𝟙 _ := by
    have n := b.naturality (ρ_ (lineLetter (A, false))).inv
    change (_ ≫ _ ≫ _) ≫ (b.β (lineLetter (A, false) ⊗ 𝟙_ C)).hom ≫ _ ≫ _ = _
    simp only [Category.assoc]
    rw [reassoc_of% n, Iso.inv_hom_id_assoc, appIso_cons_inv, appIso_nil_inv]
    change _ = 𝟙 (lineLetter (A, false) ⊗ X ⊗ 𝟙_ C)
    monoidal
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) e).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.comp_id _))))

end Dual

section Turn

variable {X A : C}

variable (X) in
/-- The vertex at which a strand is turned round, read from its other end. -/
theorem rotateLine_turnOn_dual :
    rotateLine (X, false) [((Xᘁ : C), false)] (turnOn ((Xᘁ : C), true)) =
      turnOn ((Xᘁ : C), false) := by
  have h : linePairing.turn [((Xᘁ : C), true)] [((Xᘁ : C), false)] rfl rfl
      (turnOn ((Xᘁ : C), true)) = turnOn ((Xᘁ : C), false) := by
    rw [turnOn_eq_cup, turnOn_false_eq_cup]
    have e := (linePairing.bend_turn_eq_bendRight linePairing_isCyclic (X := [((Xᘁ : C), true)])
      (X' := [((Xᘁ : C), false)]) (V := [((Xᘁ : C), true)]) rfl rfl rfl rfl rfl
        (linePairing.cup [((Xᘁ : C), false)])).trans
      ((congrArg (linePairing.bendRight _ [((Xᘁ : C), false)] rfl rfl)
        (Category.comp_id _).symm).trans (linePairing.bendRight_cup rfl rfl rfl))
    exact (Category.comp_id _).symm.trans ((linePairing.unbend_bend rfl _).symm.trans
      ((congrArg linePairing.unbend (e.trans (linePairing.bend_cup _ rfl).symm)).trans
        ((linePairing.unbend_bend rfl _).trans (Category.comp_id _))))
  have e : linePairing.turn [((Xᘁ : C), false)] [(X, false)] rfl rfl (turnOn ((Xᘁ : C), false)) =
      turnOn ((Xᘁ : C), true) :=
    (congrArg (linePairing.turn [((Xᘁ : C), false)] [((Xᘁ : C), true)] rfl rfl) h).symm.trans
      (linePairing_isCyclic _ _ _ _ _)
  exact (rotateLine_eq _ _ _ rfl rfl).trans
    ((congrArg (linePairing.turn [(X, false)] [((Xᘁ : C), false)] rfl rfl) e).symm.trans
      (linePairing_isCyclic _ _ _ _ _))

/-- The vertex that turns a strand round, glued to the last leg of a value, changes nothing. -/
theorem rotateLine_glueLines_turnOn
    (c : 𝟙_ C ⟶ lineObj ([(A, true), ((Xᘁ : C), false), (A, false)] ++ [((Xᘁ : C), true)])) :
    rotateLine (A, true) ([((Xᘁ : C), false), (A, false)] ++ [(X, false)])
        (glueLines [(A, true), ((Xᘁ : C), false), (A, false)] [((Xᘁ : C), true)] [(X, false)] c
          (turnOn ((Xᘁ : C), false))) =
      rotateLine (A, true) [((Xᘁ : C), false), (A, false), ((Xᘁ : C), true)] c := by
  have h : turnOn ((Xᘁ : C), false) = letterCoeval ((Xᘁ : C), true) ≫
      lineLetter ((Xᘁ : C), false) ◁ (ρ_ (Xᘁ : C)).inv :=
    (Category.comp_id _).symm.trans (turnOn_opposite ((Xᘁ : C), true) rfl)
  refine (congrArg (fun g => rotateLine (A, true) _ (glueLines _ [((Xᘁ : C), true)] [(X, false)] c
    g)) h).trans ((rotateLine_glueLines_eq (Y := ((Xᘁ : C), true)) (L := [(X, false)])
      (ρ_ (Xᘁ : C)).inv c).trans ?_)
  exact (congrArg (_ ≫ ·) ((congrArg (inWord (o := lineLetter) (X := [(X, false)])
    (Y := [(X, false)]) [((Xᘁ : C), false), (A, false)] [(A, true)] rfl rfl)
      (Iso.hom_inv_id (ρ_ (Xᘁ : C)))).trans (inWord_id_self (o := lineLetter) (X := [(X, false)])
        [((Xᘁ : C), false), (A, false)] [(A, true)] rfl rfl))).trans (Category.comp_id _)

/-- **The vertex that turns a strand round, glued to the crossing of `X`**, gives the crossing of
the dual. -/
theorem glueLines_turnOn_letterCrossing (b : HalfBraiding X) (b' : HalfBraiding (Xᘁ : C))
    (hb : ∀ U, (b'.β U).hom = rotate X (Xᘁ : C) (b.β U).inv) :
    glueLines [((Xᘁ : C), false)] [(X, false)] [(A, false), (X, false), (A, true)]
        (turnOn ((Xᘁ : C), false)) (linePairing.turn [(X, false), (A, true)]
          [(X, true), (A, false)] rfl rfl (letterCrossing (⟨X, b⟩ : Center C) (A, true))) =
      letterCrossing (⟨_, b'⟩ : Center C) (A, false) := by
  have aux : ∀ {P R V : C} (η' : 𝟙_ C ⟶ P ⊗ R) (η : 𝟙_ C ⟶ X ⊗ R) (p : P ⟶ X)
      (_ : η' ≫ p ▷ R = η) (φ : R ⊗ 𝟙_ C ⟶ V),
      ((η' ≫ P ◁ (ρ_ R).inv) ≫ P ◁ φ) ≫ p ▷ V = (η ≫ X ◁ (ρ_ R).inv) ≫ X ◁ φ := by
    rintro P R V η' η p rfl φ
    simp only [Category.assoc, whisker_exchange_assoc, whisker_exchange]
  have hc := turn_letterCrossing b b' hb A
  set c := linePairing.turn [(X, false), (A, true)] [(X, true), (A, false)] rfl rfl
    (letterCrossing (⟨X, b⟩ : Center C) (A, true))
  have hd := linePairing.unbend_bend (X := [(X, false)]) (V := [(A, false), (X, false), (A, true)])
    rfl c
  rw [LetterPairing.unbend, cup_singleton] at hd
  have hT : turnOn ((Xᘁ : C), false) = letterCoeval ((Xᘁ : C), true) ≫
      lineLetter ((Xᘁ : C), false) ◁ (ρ_ (Xᘁ : C)).inv :=
    (Category.comp_id _).symm.trans (turnOn_opposite ((Xᘁ : C), true) rfl)
  refine (cancel_mono ((PivotalCategoryB.pivotalIso X).inv ▷
    lineObj [(A, false), ((Xᘁ : C), true), (A, true)])).1 (Eq.trans ?_ hc)
  refine Eq.trans ?_ (hd.trans (Category.comp_id c))
  refine Eq.trans ?_ ((aux _ _ _ (letterCoeval_dual_comp X) (linePairing.bend [(X, false)] rfl
    c)).trans (congrArg (_ ≫ ·) (inWord_singleton_left (X, true) _ rfl rfl).symm))
  exact congrArg (· ≫ _) ((glueLines_eq _ _ _ _ _ rfl rfl rfl).trans
    (congr (congrArg _ hT) (inWord_singleton_left ((Xᘁ : C), false) _ rfl rfl)))

end Turn

section Value

variable {S : Type s} {G : GraphData C S} {κ : ℂ → S} {c e d t : ℝ} {X A : C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A horizontal cut through a rectangle that a vertical line meets in one leg. -/
theorem isCutLegs_vertical (hce : c < e) (hed : e < d) {U W : List (Leg C)} (a : C × Bool)
    (hU : ∀ x ∈ U, x.point.im < e) (hW : ∀ x ∈ W, e < x.point.im)
    (hU' : (U.map Leg.point).Pairwise fun x y => 0 < cross (x - ⟨1 / 2, e⟩) (y - ⟨1 / 2, e⟩))
    (hW' : (W.map Leg.point).Pairwise fun x y => 0 < cross (x - ⟨1 / 2, e⟩) (y - ⟨1 / 2, e⟩)) :
    IsCutLegs (Icc 0 1 ×ℂ Icc c d) Complex.I e U [⟨⟨1 / 2, e⟩, a⟩] W := by
  have m : (1 / 2 : ℂ) * (⟨0, e⟩ + ⟨1, e⟩) = ⟨1 / 2, e⟩ := by
    apply Complex.ext <;> simp [← two_mul]
  refine isCutLegs_of_midpoint Complex.I_ne_zero (s := ⟨0, e⟩) (t := ⟨1, e⟩) ?_
    (mem_frontier_box ⟨le_rfl, zero_le_one⟩ ⟨hce.le, hed.le⟩ (by simp))
    (mem_frontier_box ⟨zero_le_one, le_rfl⟩ ⟨hce.le, hed.le⟩ (by simp)) (by simp) (by simp)
    (by simp) ?_ ?_ (by simp) ?_ ?_ ?_ ?_
  · rw [m, interior_box]
    exact ⟨⟨by norm_num, by norm_num⟩, hce, hed⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      interior_box]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, hce, hed⟩, by simp⟩
  · simp only [List.mem_append]
    rintro x (hx | hx)
    · simpa using (hU x hx).ne
    · simpa using (hW x hx).ne'
  · simpa [cross] using hU
  · simpa [cross] using hW
  · simpa only [m] using hU'
  · simpa only [m] using hW'

/-- **A crossing above the vertex at which the strand is turned round.** -/
theorem hasValue_crossing_above (b : HalfBraiding X) (b' : HalfBraiding (Xᘁ : C))
    (hb : ∀ U, (b'.β U).hom = rotate X (Xᘁ : C) (b.β U).inv) (hce : c < e) (het : e < t)
    (htd : t < d)
    (h₁ : HasValue G κ (Icc 0 1 ×ℂ Icc c e)
      [⟨⟨1 / 2, e⟩, (X, false)⟩, ⟨⟨1 / 2, c⟩, ((Xᘁ : C), false)⟩] (turnOn ((Xᘁ : C), true)))
    (h₂ : HasValue G κ (Icc 0 1 ×ℂ Icc e d)
      [⟨⟨1 / 2, d⟩, (X, false)⟩, ⟨⟨0, t⟩, (A, true)⟩, ⟨⟨1 / 2, e⟩, (X, true)⟩,
        ⟨⟨1, t⟩, (A, false)⟩] (letterCrossing (⟨X, b⟩ : Center C) (A, true))) :
    HasValue G κ (Icc 0 1 ×ℂ Icc c d)
      [⟨⟨1 / 2, c⟩, ((Xᘁ : C), false)⟩, ⟨⟨1, t⟩, (A, false)⟩, ⟨⟨1 / 2, d⟩, (X, false)⟩,
        ⟨⟨0, t⟩, (A, true)⟩] (letterCrossing (⟨_, b'⟩ : Center C) (A, false)) := by
  have k := isCutLegs_vertical (c := c) (d := d) hce (het.trans htd)
    (U := [⟨⟨1 / 2, c⟩, ((Xᘁ : C), false)⟩])
    (W := [⟨⟨1, t⟩, (A, false)⟩, ⟨⟨1 / 2, d⟩, (X, false)⟩, ⟨⟨0, t⟩, (A, true)⟩]) (X, false)
    (by simpa using hce) (by simpa using ⟨het, het.trans htd, het⟩) (by simp)
    (by simp [cross]; split_ands <;> linarith)
  have e' := box_inter_sides_I (a := 0) (b := 1) hce.le (het.trans htd).le
  refine Eq.mp ?_ (HasValue.cut _ _ rfl rfl k.ne_zero k.interior_line k.off_line k.ascending k.order
    (e'.1 ▸ h₁.rotate) (e'.2 ▸ h₂.rotate.rotate))
  congr 1
  refine (Category.comp_id _).trans (Eq.trans ?_ (glueLines_turnOn_letterCrossing b b' hb))
  refine congr (congrArg _ ?_) ?_
  · exact (Category.comp_id _).trans ((Category.comp_id _).trans (rotateLine_turnOn_dual X))
  · refine Eq.trans ?_ (rotateBy_eq [(X, false), (A, true)] [(X, true), (A, false)] _)
    refine Eq.trans ?_ ((Category.comp_id _).trans ((Category.comp_id _).trans
      (Category.comp_id _))).symm
    exact (Category.comp_id _).trans rfl

/-- **A crossing below the vertex at which the strand is turned round.** -/
theorem hasValue_crossing_below (b' : HalfBraiding (Xᘁ : C)) (hct : c < t) (hte : t < e)
    (hed : e < d)
    (h₁ : HasValue G κ (Icc 0 1 ×ℂ Icc c e)
      [⟨⟨1 / 2, c⟩, ((Xᘁ : C), false)⟩, ⟨⟨1, t⟩, (A, false)⟩, ⟨⟨1 / 2, e⟩, ((Xᘁ : C), true)⟩,
        ⟨⟨0, t⟩, (A, true)⟩] (letterCrossing (⟨_, b'⟩ : Center C) (A, false)))
    (h₂ : HasValue G κ (Icc 0 1 ×ℂ Icc e d)
      [⟨⟨1 / 2, d⟩, (X, false)⟩, ⟨⟨1 / 2, e⟩, ((Xᘁ : C), false)⟩] (turnOn ((Xᘁ : C), true))) :
    HasValue G κ (Icc 0 1 ×ℂ Icc c d)
      [⟨⟨1 / 2, c⟩, ((Xᘁ : C), false)⟩, ⟨⟨1, t⟩, (A, false)⟩, ⟨⟨1 / 2, d⟩, (X, false)⟩,
        ⟨⟨0, t⟩, (A, true)⟩] (letterCrossing (⟨_, b'⟩ : Center C) (A, false)) := by
  have k := isCutLegs_vertical (c := c) (d := d) (hct.trans hte) hed
    (U := [⟨⟨0, t⟩, (A, true)⟩, ⟨⟨1 / 2, c⟩, ((Xᘁ : C), false)⟩, ⟨⟨1, t⟩, (A, false)⟩])
    (W := [⟨⟨1 / 2, d⟩, (X, false)⟩]) ((Xᘁ : C), true) (by simpa using ⟨hte, hct.trans hte, hte⟩)
    (by simpa using hed) (by simp [cross]; split_ands <;> linarith) (by simp)
  have e' := box_inter_sides_I (a := 0) (b := 1) (hct.trans hte).le hed.le
  refine Eq.mp ?_ (HasValue.cut _ _ rfl rfl k.ne_zero k.interior_line k.off_line k.ascending k.order
    (e'.1 ▸ h₁.rotate.rotate.rotate) (e'.2 ▸ h₂.rotate)).rotate
  congr 1
  refine (Category.comp_id _).trans ((congrArg (rotateLine (A, true) _) ?_).trans
    ((rotateLine_glueLines_turnOn (rotateBy [((Xᘁ : C), false), (A, false), ((Xᘁ : C), true)]
      [(A, true)] (letterCrossing (⟨_, b'⟩ : Center C) (A, false)))).trans ?_))
  · refine (Category.comp_id _).trans (congr (congrArg _ ?_) ?_)
    · refine Eq.trans ?_ ((Category.comp_id _).trans ((Category.comp_id _).trans
        ((Category.comp_id _).trans (Category.comp_id _)))).symm
      exact (Category.comp_id _).trans rfl
    · exact (Category.comp_id _).trans ((Category.comp_id _).trans (rotateLine_turnOn_dual X))
  · rw [rotateBy_eq]
    exact (rotateLine_eq _ _ _ rfl rfl).trans (linePairing_isCyclic _ _ _ _ _)

end Value

end RefinedNotions.StringNet
