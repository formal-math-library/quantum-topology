/-
Duals of words of cups and caps: half turns.
-/
import Canon.CategoryTheory.Dagger.Pivotal
import Canon.CategoryTheory.Monoidal.Spherical.Isotopy.PivotUnit
import Canon.Lemmas.Autonomous.WordFree
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.PlaneTangle.Mirror

/-!
# Half turns of plane tangles

The dual of a plane tangle is the tangle turned by half a turn, so the double dual of a tangle is
the tangle.  This makes the category of words of cups and caps a dagger pivotal category.

## Main results

* `PlaneTangle.leftAdjointMate_homMk`: the dual of the morphism of a word is that of the word
  turned by half a turn.
* `PlaneTangle.evaluation_eq`, `PlaneTangle.coevaluation_eq`: the evaluation and the coevaluation of
  an object are nested caps and nested cups.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace PlaneTangle

/-- The strands of a dual object: the opposite strands, read backwards. -/
def turn (l : List strandSig.Label) : List strandSig.Label := (l.map strandSig.dual).reverse

/-- The dual of a concatenation is the concatenation of the duals, in reverse order. -/
theorem turn_append (l m : List strandSig.Label) : turn (l ++ m) = turn m ++ turn l := by
  simp [turn]

/-- The dual of the dual of a list of strands is the list. -/
@[simp] theorem turn_turn (l : List strandSig.Label) : turn (turn l) = l := by
  simp [turn, Function.comp_def]

/-- The dual of a list with a first strand ends in the opposite strand. -/
theorem turn_cons (x : strandSig.Label) (l : List strandSig.Label) :
    turn (x :: l) = turn l ++ [!x] := by simp [turn]

/-- The strands of the chosen dual of an object. -/
theorem leftDual_as (X : Obj strandSig) : (ᘁX : Obj strandSig).as = turn X.as :=
  Autonomous.WordCat.leftDual_as X

section Evaluation

/-- The nested caps between a list of strands and its dual. -/
def caps : List strandSig.Label → List (Slab strandSig)
  | [] => []
  | x :: l => (caps l).map (Slab.addLeft [x] ∘ Slab.addRight [!x]) ++ [⟨[], .cap !x, []⟩]

/-- The nested caps of a concatenation are those of the second list, inside those of the first. -/
theorem caps_append (l m : List strandSig.Label) :
    caps (l ++ m) = (caps m).map (Slab.addLeft l ∘ Slab.addRight (turn l)) ++ caps l := by
  induction l with
  | nil => simp [caps, turn, Slab.addLeft, Slab.addRight, Function.comp_def]
  | cons x l ih => simp [caps, ih, Function.comp_def, Slab.addLeft, Slab.addRight, turn]

/-- The nested caps lead from a list of strands and its dual to no strand. -/
theorem isPath_caps (l : List strandSig.Label) : IsPath (l ++ turn l) (caps l) [] := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h : IsPath ([x] ++ ([] ++ [!x])) [⟨[], .cap !x, []⟩] [] := ⟨by cases x <;> rfl, rfl⟩
    have h' := ((ih.addRight [!x]).addLeft [x]).append h
    rw [List.map_map] at h'
    rw [turn_cons]
    simpa [caps] using h'

/-- The nested cups between the dual of a list of strands and the list. -/
def cups : List strandSig.Label → List (Slab strandSig)
  | [] => []
  | x :: l => cups l ++ [⟨turn l, .cup !x, l⟩]

/-- The mirror image of the nested cups of a list of strands are the nested caps of its dual. -/
theorem mirror_cups (l : List strandSig.Label) : mirror (cups l) = caps (turn l) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [turn_cons, caps_append, ← ih]
    simp [cups, mirror, caps, mirrorGen, Slab.addLeft, Slab.addRight]

/-- The nested cups lead from no strand to the dual of a list of strands and the list. -/
theorem isPath_cups (l : List strandSig.Label) : IsPath [] (cups l) (turn l ++ l) := by
  have h := isPath_mirror (isPath_caps (turn l))
  rwa [turn_turn, ← mirror_cups, mirror_mirror] at h

/-- The nested caps of an object lead from the object and its dual to the unit. -/
theorem isPath_evaluation (X : Obj strandSig) :
    IsPath (X ⊗ (ᘁX : Obj strandSig)).as (caps X.as) [] :=
  (congrArg (fun l => IsPath (X.as ++ l) (caps X.as) []) (leftDual_as X)).mpr (isPath_caps X.as)

/-- The nested cups of an object lead from the unit to the dual of the object and the object. -/
theorem isPath_coevaluation (X : Obj strandSig) :
    IsPath [] (cups X.as) ((ᘁX : Obj strandSig) ⊗ X).as :=
  (congrArg (fun l => IsPath [] (cups X.as) (l ++ X.as)) (leftDual_as X)).mpr (isPath_cups X.as)

/-- The evaluation of an object consists of nested caps. -/
theorem evaluation_eq (X : Obj strandSig) :
    ε_ (ᘁX : Obj strandSig) X = homMk ⟨caps X.as, isPath_evaluation X⟩ := by
  suffices H : ∀ l : List strandSig.Label,
      ∃ h, ε_ (ᘁ(Obj.mk l : Obj strandSig)) (Obj.mk l) = homMk ⟨caps l, h⟩ from (H X.as).2
  intro l
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨h, e⟩ := ih
    let _ := exactPairingOfEq (S := strandSig) _ x (strandSig.dual.apply_symm_apply x)
    have h' : ε_ (ᘁ(Obj.mk (x :: l) : Obj strandSig)) (Obj.mk (x :: l)) =
      ε_ ((ᘁ(Obj.mk l : Obj strandSig)) ⊗ (Obj.mk [strandSig.dual.symm x]))
        ((Obj.mk [x] : Obj strandSig) ⊗ (Obj.mk l : Obj strandSig)) := rfl
    rw [ExactPairing.tensor_evaluation_eq, e] at h'
    exact ⟨isPath_evaluation (Obj.mk (x :: l)), h'.trans (homMk_congr (by
      simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.gen, Word.ofEq, caps]))⟩

/-- The coevaluation of an object consists of nested cups. -/
theorem coevaluation_eq (X : Obj strandSig) :
    η_ (ᘁX : Obj strandSig) X = homMk ⟨cups X.as, isPath_coevaluation X⟩ := by
  suffices H : ∀ l : List strandSig.Label,
      ∃ h, η_ (ᘁ(Obj.mk l : Obj strandSig)) (Obj.mk l) = homMk ⟨cups l, h⟩ from (H X.as).2
  intro l
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨h, e⟩ := ih
    let _ := exactPairingOfEq (S := strandSig) _ x (strandSig.dual.apply_symm_apply x)
    have h' : η_ (ᘁ(Obj.mk (x :: l) : Obj strandSig)) (Obj.mk (x :: l)) =
      η_ ((ᘁ(Obj.mk l : Obj strandSig)) ⊗ (Obj.mk [strandSig.dual.symm x]))
        ((Obj.mk [x] : Obj strandSig) ⊗ (Obj.mk l : Obj strandSig)) := rfl
    rw [ExactPairing.tensor_coevaluation, e] at h'
    exact ⟨isPath_coevaluation (Obj.mk (x :: l)), h'.trans (homMk_congr (by
      simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.gen, Word.ofEq, cups,
        Slab.addLeft, Slab.addRight, leftDual_as]))⟩

end Evaluation

section EmptyWords

/-- Objects with the same list of strands are isomorphic, through the empty word. -/
def isoOfEq {X Y : Obj strandSig} (h : X.as = Y.as) : X ≅ Y where
  hom := homMk (Word.ofEq h)
  inv := homMk (Word.ofEq h.symm)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The dual of an empty word is an empty word. -/
theorem leftAdjointMate_isoOfEq {X Y : Obj strandSig} (h : X.as = Y.as) :
    (ᘁ(isoOfEq h).hom) = (isoOfEq ((leftDual_as Y).trans
      ((congrArg turn h.symm).trans (leftDual_as X).symm))).hom := by
  obtain rfl : X = Y := Obj.ext h
  exact leftAdjointMate_id

/-- The dual of a tensor product has the strands of the tensor product of the duals, in reverse
order. -/
theorem leftDual_tensor_as (X Y : Obj strandSig) :
    (ᘁ(X ⊗ Y) : Obj strandSig).as = ((ᘁY : Obj strandSig) ⊗ (ᘁX : Obj strandSig)).as := by
  rw [leftDual_as, tensor_as, tensor_as, leftDual_as, leftDual_as, turn_append]

/-- The isomorphism between the dual of a tensor product and the tensor product of the duals is an
empty word. -/
theorem leftDualTensorIso_eq (X Y : Obj strandSig) :
    leftDualTensorIso X Y = isoOfEq (leftDual_tensor_as X Y) := by
  refine Iso.ext (PivotalUnit.eq_of_whisker_comp_ev (Y := X ⊗ Y) ?_)
  rw [PivotalUnit.whisker_leftDualTensorIso_hom, ExactPairing.tensor_evaluation_eq, evaluation_eq,
    evaluation_eq, evaluation_eq]
  exact homMk_congr ((caps_append X.as Y.as).trans (by
    simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.ofEq, leftDual_as]))

end EmptyWords

section HalfTurn

/-- A half turn of a word of slabs. -/
def turnWord (w : List (Slab strandSig)) : List (Slab strandSig) :=
  (w.map fun s => ⟨turn s.right, mirrorGen s.gen, turn s.left⟩).reverse

/-- Two half turns of a word give the word. -/
theorem turnWord_turnWord (w : List (Slab strandSig)) : turnWord (turnWord w) = w := by
  simp [turnWord, Function.comp_def]

/-- The source of a generator is its own dual. -/
theorem turn_dom (g : Gen strandSig) : turn g.dom = g.dom := by
  obtain _ | x | x := g
  · contradiction
  all_goals cases x <;> rfl

/-- The target of a generator is its own dual. -/
theorem turn_cod (g : Gen strandSig) : turn g.cod = g.cod := by
  obtain _ | x | x := g
  · contradiction
  all_goals cases x <;> rfl

/-- A half turn of a path from `X` to `Y` is a path from the dual of `Y` to that of `X`. -/
theorem isPath_turnWord {X Y : List strandSig.Label} {w : List (Slab strandSig)}
    (h : IsPath X w Y) : IsPath (turn Y) (turnWord w) (turn X) := by
  induction w generalizing X with
  | nil => exact congrArg turn h.symm
  | cons s w ih =>
    obtain ⟨rfl, h⟩ := h
    have h' : IsPath (turn s.tgt) [⟨turn s.right, mirrorGen s.gen, turn s.left⟩]
        (turn s.src) := by
      rw [Slab.src, Slab.tgt, turn_append, turn_append, turn_append, turn_append, turn_dom,
        turn_cod]
      simp [IsPath, Slab.src, Slab.tgt, mirrorGen_dom, mirrorGen_cod]
    simpa [turnWord] using (ih h).append h'

/-- A half turn of a typed word leads between the chosen duals. -/
theorem isPath_leftAdjointMate {X Y : Obj strandSig} (w : Word X Y) :
    IsPath (ᘁY : Obj strandSig).as (turnWord w.slabs) (ᘁX : Obj strandSig).as := by
  rw [leftDual_as, leftDual_as]
  exact isPath_turnWord w.isPath

/-- The dual of a generator is the generator turned by half a turn. -/
theorem leftAdjointMate_genHom (g : Gen strandSig) :
    (ᘁ(genHom g)) = homMk ⟨turnWord [⟨[], g, []⟩],
      isPath_leftAdjointMate (Word.gen g rfl rfl)⟩ := by
  refine PivotalUnit.eq_of_whisker_comp_ev (Y := (Obj.mk g.dom : Obj strandSig)) ?_
  rw [leftAdjointMate_comp_evaluation, evaluation_eq, evaluation_eq]
  obtain _ | (_ | _) | (_ | _) := g
  · contradiction
  · refine homMk_sound ?_
    exact Step.mk (S := strandSig) [] [⟨[], .cap true, []⟩] (Basic.zig [] [true] false)
  · refine homMk_sound ?_
    exact Step.mk (S := strandSig) [] [⟨[], .cap false, []⟩] (Basic.zig [] [false] true)
  · refine (homMk_sound ?_).symm
    exact Step.mk (S := strandSig) [] [⟨[], .cap false, []⟩] (Basic.zag [true] [] true)
  · refine (homMk_sound ?_).symm
    exact Step.mk (S := strandSig) [] [⟨[], .cap true, []⟩] (Basic.zag [false] [] false)

/-- The dual of a left whiskering is a right whiskering of the dual. -/
theorem leftAdjointMate_whiskerLeft (Z : Obj strandSig) {X Y : Obj strandSig} (f : X ⟶ Y) :
    (ᘁ(Z ◁ f)) = (isoOfEq (leftDual_tensor_as Z Y)).hom ≫ (ᘁf) ▷ (ᘁZ : Obj strandSig) ≫
      (isoOfEq (leftDual_tensor_as Z X)).inv := by
  rw [← leftDualTensorIso_eq, ← leftDualTensorIso_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (leftDualTensorIso_hom_natural_right Z f).symm

/-- The dual of a right whiskering is a left whiskering of the dual. -/
theorem leftAdjointMate_whiskerRight {X Y : Obj strandSig} (f : X ⟶ Y) (Z : Obj strandSig) :
    (ᘁ(f ▷ Z)) = (isoOfEq (leftDual_tensor_as Y Z)).hom ≫ (ᘁZ : Obj strandSig) ◁ (ᘁf) ≫
      (isoOfEq (leftDual_tensor_as X Z)).inv := by
  rw [← leftDualTensorIso_eq, ← leftDualTensorIso_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (leftDualTensorIso_hom_natural_left f Z).symm

/-- The dual of a tangle is the tangle turned by half a turn. -/
theorem leftAdjointMate_homMk {X Y : Obj strandSig} (w : Word X Y) :
    (ᘁ(homMk w)) = homMk ⟨turnWord w.slabs, isPath_leftAdjointMate w⟩ := by
  obtain ⟨w, h⟩ := w
  induction w generalizing X with
  | nil => exact leftAdjointMate_isoOfEq h
  | cons s w ih =>
    obtain rfl : X = Obj.mk s.src := Obj.ext h.1
    have hs : IsPath s.src [s] s.tgt := ⟨rfl, rfl⟩
    have e : (homMk ⟨s :: w, h⟩ : (Obj.mk s.src : Obj strandSig) ⟶ Y) =
        (homMk ⟨[s], hs⟩ : (Obj.mk s.src : Obj strandSig) ⟶ Obj.mk s.tgt) ≫ homMk ⟨w, h.2⟩ := rfl
    have e' : (ᘁ(homMk ⟨[s], hs⟩ : (Obj.mk s.src : Obj strandSig) ⟶ Obj.mk s.tgt)) =
        homMk ⟨turnWord [s], isPath_leftAdjointMate ⟨[s], hs⟩⟩ := by
      have h₁ := leftAdjointMate_whiskerRight (genHom s.gen) (Obj.mk s.right)
      rw [leftAdjointMate_genHom] at h₁
      have h₂ := leftAdjointMate_whiskerLeft (Obj.mk s.left)
        (genHom s.gen ▷ (Obj.mk s.right : Obj strandSig))
      rw [h₁] at h₂
      refine (congrArg leftAdjointMate (homMk_slab s hs)).trans (h₂.trans (homMk_congr ?_))
      simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.ofEq, turnWord, leftDual_as,
        Slab.addLeft, Slab.addRight]
      rfl
    exact (congrArg leftAdjointMate e).trans (comp_leftAdjointMate.trans
      ((congrArg₂ (· ≫ ·) (ih h.2) e').trans (homMk_congr (by simp [Word.comp, turnWord]))))

end HalfTurn

/-- Plane tangles form a pivotal category: turned twice, a tangle is as before. -/
instance : PivotalCategory (Obj strandSig) where
  pivot X := isoOfEq (by rw [leftDual_as, leftDual_as, turn_turn])
  pivot_naturality f := by
    induction f using hom_induction with | _ w =>
    rw [leftAdjointMate_homMk, leftAdjointMate_homMk]
    exact homMk_congr (by simp [Word.comp, Word.ofEq, turnWord_turnWord])
  pivot_tensor X Y := by
    rw [leftDualTensorIso_eq, leftDualTensorIso_eq, leftAdjointMate_isoOfEq]
    rfl

/-- Plane tangles form a dagger pivotal category. -/
instance : IsDaggerPivotal (Obj strandSig) where
  dagger_coevaluation X := by
    rw [coevaluation_eq, evaluation_eq]
    exact homMk_congr (by
      simp [mirrorWord, mirror_cups, leftDual_as, Word.comp, Word.whiskerLeft, Word.ofEq])

end PlaneTangle
