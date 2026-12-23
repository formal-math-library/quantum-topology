/-
The ends of ribbon graphs as letters with cups and caps.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Carry
import Canon.Lemmas.Links3.Tangle.RibbonGraphRibbon
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.PictureUnique
import Canon.Lemmas.PlaneMaps.GraphPairing
import Canon.Lemmas.TensorCat.PivotalTwistSpherical

/-!
# The ends of ribbon graphs as paired letters

In the category of coloured ribbon graphs the cups and the caps are the coevaluations and the
evaluations of the ends of strands.  A full turn changes no ribbon graph, and a strand may be closed
on either side, so the value of a planar picture in this category is unique.

## Main definitions and results

* `HasWord`: the words of simple tangles that present a morphism of ribbon graphs.
* `ribbonPairing`: the ends of strands as paired letters.
* `ribbonPairing_isCyclic`, `ribbonPairing_isSpherical`: its values may be turned and closed.
* `ribbonPicture_unique`: a planar picture has one value in the category of ribbon graphs.
-/

namespace RefinedNotions.TrivalentIsotopy

open CategoryTheory MonoidalCategory Autonomous BordismPresentation.StringNets
open Published3 Diagram.Layered Published3.RibbonGraphCat

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- A single end as an object of the category of ribbon graphs. -/
def strandObj (bot top : K → List (TangleEnd I)) (a : TangleEnd I) : RibbonGraphCat bot top :=
  ⟨[a]⟩

/-- The product of the ends of a row is the row. -/
theorem ends_listObj : ∀ s : List (TangleEnd I), (listObj (strandObj bot top) s).ends = s
  | [] => rfl
  | a :: s => congrArg (a :: ·) (ends_listObj s)

/-- The morphism `f` of ribbon graphs is presented by the word `w` of simple tangles. -/
def HasWord {X Y : RibbonGraphCat bot top} (f : X ⟶ Y) (w : List (SimpleTangle I K)) : Prop :=
  ∃ h : IsPath TangleEnd.flip bot top X.ends w Y.ends, f = homMk ⟨w, h⟩

namespace HasWord

variable {X Y Z : RibbonGraphCat bot top} {f : X ⟶ Y} {g : Y ⟶ Z} {w w' : List (SimpleTangle I K)}

theorem exists_hasWord (f : X ⟶ Y) : ∃ w, HasWord f w := by
  obtain ⟨T, rfl⟩ := homMk_surjective f
  exact ⟨T.1, T.2, rfl⟩

theorem eq {f' : X ⟶ Y} (h : HasWord f w) (h' : HasWord f' w) : f = f' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem copy (h : HasWord f w) (e : w = w') : HasWord f w' :=
  e ▸ h

theorem comp (h : HasWord f w) (h' : HasWord g w') : HasWord (f ≫ g) (w ++ w') := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  exact ⟨SlicedTangle.isPath_append h h', rfl⟩

theorem whiskerLeft (A : RibbonGraphCat bot top) (h : HasWord f w) :
    HasWord (A ◁ f) (w.map (Layer.whisker A.ends [])) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem whiskerRight (A : RibbonGraphCat bot top) (h : HasWord f w) :
    HasWord (f ▷ A) (w.map (Layer.whisker [] A.ends)) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem id (X : RibbonGraphCat bot top) : HasWord (𝟙 X) [] :=
  ⟨rfl, rfl⟩

theorem appIso_hom : ∀ X Y : List (TangleEnd I),
    HasWord (appIso (strandObj bot top) X Y).hom []
  | [], Y => ⟨rfl, rfl⟩
  | x :: X, Y => by
    rw [appIso_cons_hom]
    exact ((appIso_hom X Y).whiskerLeft _).comp ⟨_, rfl⟩

theorem appIso_inv : ∀ X Y : List (TangleEnd I),
    HasWord (appIso (strandObj bot top) X Y).inv []
  | [], Y => ⟨rfl, rfl⟩
  | x :: X, Y => by
    rw [appIso_cons_inv]
    exact HasWord.comp (w := []) (w' := []) ⟨_, rfl⟩ ((appIso_inv X Y).whiskerLeft _)

theorem castIso {X Y : List (TangleEnd I)} (h : X = Y) :
    HasWord (Autonomous.castIso (strandObj bot top) h).hom [] := by
  subst h
  rw [castIso_refl]
  exact .id _

/-- A word beside vertical strands. -/
theorem inWord {L L' X Y : List (TangleEnd I)} (U W : List (TangleEnd I)) (h : L = U ++ (X ++ W))
    (h' : L' = U ++ (Y ++ W)) {f : listObj (strandObj bot top) X ⟶ listObj (strandObj bot top) Y}
    (hf : HasWord f w) : HasWord (inWord U W h h' f) (w.map (Layer.whisker U W)) := by
  have h1 := (castIso h).comp (((appIso_hom U (X ++ W)).comp (((((appIso_hom X W).comp
    ((hf.whiskerRight (listObj (strandObj bot top) W)).comp (appIso_inv Y W)))).whiskerLeft
      (listObj (strandObj bot top) U)).comp (appIso_inv U (Y ++ W)))).comp (castIso h'.symm))
  simp only [List.nil_append, List.append_nil, SlicedWord.map_whisker_map_whisker, ends_listObj]
    at h1
  exact h1

/-- Morphisms that are presented by equivalent words are equal. -/
theorem eq_of_wordEquivalent {f' : X ⟶ Y} (h : HasWord f w) (h' : HasWord f' w')
    {s t : List (TangleEnd I)} (e : WordEquivalent (IsotopyMove bot top) bot top s w w' t)
    (hs : s = X.ends) (ht : t = Y.ends) : f = f' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  exact homMk_eq_of_wordEquivalent e hs ht

end HasWord

/-- A sliced diagram as a morphism between the products of its ends. -/
def wordHom {s t : List (TangleEnd I)} (T : SlicedTangle bot top s t) :
    listObj (strandObj bot top) s ⟶ listObj (strandObj bot top) t :=
  homMk (T.copy (ends_listObj s).symm (ends_listObj t).symm)

theorem hasWord_wordHom {s t : List (TangleEnd I)} (T : SlicedTangle bot top s t) :
    HasWord (wordHom T) T.1 :=
  ⟨_, rfl⟩

variable (bot top) in
/-- The cups and the caps as coevaluations and evaluations of the ends of strands. -/
def ribbonPairing : LetterPairing (strandObj bot top) TangleEnd.flip where
  flip_flip := TangleEnd.flip_flip
  unit a := wordHom ⟨[([], .cup a.flip, [])], by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cup]⟩
  counit a := wordHom ⟨[([], .cap a.flip, [])], by
    simp [IsPath, Layer.dom, Layer.cod, Piece.dom, Piece.cod, Piece.cap]⟩
  zig a := by
    refine (((hasWord_wordHom _).inWord _ _ _ _).comp ((hasWord_wordHom _).inWord _ _ _
      _)).eq_of_wordEquivalent (.id _) (s := [a]) (t := [a]) ?_ rfl rfl
    exact .replace (.inl (.zigzag_left a.flip)) [] [] [] [] (by simp [Layer.whisker]) rfl (by
      simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cap,
        Piece.cup]) rfl
  zag a := by
    refine (((hasWord_wordHom _).inWord _ _ _ _).comp ((hasWord_wordHom _).inWord _ _ _
      _)).eq_of_wordEquivalent (.id _) (s := [a.flip]) (t := [a.flip]) ?_ rfl rfl
    exact .replace (.inl (.zigzag_right a.flip)) [] [] [] [] (by simp [Layer.whisker]) rfl (by
      simp [IsPath, Layer.dom, Layer.cod, Layer.whisker, Piece.dom, Piece.cod, Piece.cap,
        Piece.cup]) rfl

theorem hasWord_unit (a : TangleEnd I) :
    HasWord ((ribbonPairing bot top).unit a) [([], .cup a.flip, [])] :=
  hasWord_wordHom _

theorem hasWord_counit (a : TangleEnd I) :
    HasWord ((ribbonPairing bot top).counit a) [([], .cap a.flip, [])] :=
  hasWord_wordHom _

/-- The nested caps of a row. -/
theorem hasWord_cap : ∀ X : List (TangleEnd I),
    HasWord ((ribbonPairing bot top).cap X) (SlicedTangle.capsWord (dualEnds X))
  | [] => .id _
  | a :: X => by
    have h := ((hasWord_cap X).inWord
      (L := (a :: X) ++ revFlip TangleEnd.flip (a :: X)) (L' := [a, a.flip]) [a] [a.flip]
      (by simp [revFlip_cons]) (by simp)).comp (hasWord_counit a)
    refine h.copy ?_
    rw [dualEnds_cons, capsWord_append]
    simp [SlicedTangle.capsWord, dualEnds]

/-- A closed-off diagram does not change when its strands are carried round. -/
theorem inWord_cap (L : List (TangleEnd I))
    (b : listObj (strandObj bot top) [] ⟶ listObj (strandObj bot top) L)
    (h : revFlip TangleEnd.flip L = revFlip TangleEnd.flip L ++ ([] ++ []))
    (h' : revFlip TangleEnd.flip L ++ revFlip TangleEnd.flip (revFlip TangleEnd.flip L) =
      revFlip TangleEnd.flip L ++ (L ++ []))
    (k : revFlip TangleEnd.flip L = [] ++ ([] ++ revFlip TangleEnd.flip L))
    (k' : L ++ revFlip TangleEnd.flip L = [] ++ (L ++ revFlip TangleEnd.flip L)) :
    inWord (revFlip TangleEnd.flip L) [] h h' b ≫
        (ribbonPairing bot top).cap (revFlip TangleEnd.flip L) =
      inWord [] (revFlip TangleEnd.flip L) k k' b ≫ (ribbonPairing bot top).cap L := by
  obtain ⟨w, hw⟩ := HasWord.exists_hasWord b
  have h1 := ((hw.inWord _ _ h h').comp (hasWord_cap _)).copy
    (congrArg (fun s => _ ++ SlicedTangle.capsWord s) (dualEnds_dualEnds L))
  have h2 := (hw.inWord _ _ k k').comp (hasWord_cap _)
  have hp : IsPath TangleEnd.flip bot top [] w L := by
    obtain ⟨hp, -⟩ := hw
    rwa [ends_listObj, ends_listObj] at hp
  have e1 := wordEquivalent_turn_left hp
  have e2 := wordEquivalent_turn_right hp
  rw [List.append_nil] at e1
  exact h1.eq_of_wordEquivalent h2 (e1.trans e2.symm) (ends_listObj _).symm rfl

/-- **A full turn changes no ribbon graph.** -/
theorem ribbonPairing_isCyclic : (ribbonPairing bot top).IsCyclic := by
  refine LetterPairing.isCyclic_of_turn fun {L} b => ?_
  have h0 : L ++ revFlip TangleEnd.flip L = [] ++ (L ++ revFlip TangleEnd.flip L) := rfl
  have h1 : (ribbonPairing bot top).bend (revFlip TangleEnd.flip L) (V := []) (L := L)
      (by simp [revFlip, Function.comp_def]) b =
      inWord [] (revFlip TangleEnd.flip L) rfl h0 b ≫ (ribbonPairing bot top).cap L := by
    rw [← inWord_cap L b (by simp) (by simp [revFlip, Function.comp_def]), LetterPairing.bend,
      inWord_whole, castIso_refl]
    simp [inWord_comp_castIso_assoc]
  have h2 := inWord_exchange_values (A := L) (B := revFlip TangleEnd.flip L ++ L)
    (L := L ++ (revFlip TangleEnd.flip L ++ L)) (by simp) (by simp) rfl rfl b
    ((ribbonPairing bot top).cup L)
  have h3 := (ribbonPairing bot top).zig_word L (L := L ++ (revFlip TangleEnd.flip L ++ L))
    (by simp) (by simp) (by simp) rfl
  have h4 := congrArg (· ≫ inWord (L' := L) [] L (by simp) rfl ((ribbonPairing bot top).cap L)) h2
  simp only [Category.assoc] at h4
  rw [h3, Category.comp_id] at h4
  rw [LetterPairing.turn, h1, inWord_of_comp, inWord_nest]
  refine Eq.trans (congrArg (_ ≫ ·) (eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)))) h4.symm <;> simp

/-- A part from a row to itself is closed on either side. -/
theorem close_eq {X : RibbonGraphCat bot top} (f : X ⟶ X) :
    η_ X (Xᘁ : RibbonGraphCat bot top) ≫ f ▷ (Xᘁ : RibbonGraphCat bot top) ≫
        (exactPairingDual X).evaluation' =
      (exactPairingDual X).coevaluation' ≫ (Xᘁ : RibbonGraphCat bot top) ◁ f ≫
        ε_ X (Xᘁ : RibbonGraphCat bot top) := by
  let _ : PivotalCategoryB (RibbonGraphCat bot top) := pivotalCategory
  have h : IsSpherical (RibbonGraphCat bot top) :=
    TensorCat.isSpherical_of_isRibbon_pivotalTwist isRibbon_twist
  exact (PivotalCategoryB.rightTrace_ofLeftDualPairings exactPairingDual
    whiskerRight_comp_evaluation evaluation_tensor f).symm.trans
      ((h.leftTrace_eq_rightTrace f).symm.trans
        (PivotalCategoryB.leftTrace_ofLeftDualPairings exactPairingDual
          whiskerRight_comp_evaluation evaluation_tensor f))

/-- A part from a strand to itself is closed on either side. -/
theorem counit_close (a : TangleEnd I) {w : List (SimpleTangle I K)}
    {x y : listObj (strandObj bot top) [] ⟶ listObj (strandObj bot top) []}
    (hw : IsPath TangleEnd.flip bot top [a] w [a])
    (hx : HasWord x ([([], .cup a, [])] ++ (w.map (Layer.whisker [] [a.flip]) ++
      [([], .cap a.flip, [])])))
    (hy : HasWord y ([([], .cup a.flip, [])] ++ (w.map (Layer.whisker [a.flip] []) ++
      [([], .cap a, [])]))) : x = y := by
  have h := close_eq (X := strandObj bot top a) (homMk ⟨w, hw⟩)
  exact (HasWord.eq (X := 𝟙_ (RibbonGraphCat bot top)) (Y := 𝟙_ (RibbonGraphCat bot top)) hx
    ⟨_, rfl⟩).trans (h.trans (HasWord.eq (X := 𝟙_ (RibbonGraphCat bot top))
      (Y := 𝟙_ (RibbonGraphCat bot top)) ⟨_, rfl⟩ hy))

/-- **A strand is closed on either side.** -/
theorem ribbonPairing_isSpherical : (ribbonPairing bot top).IsSpherical id := by
  have key : ∀ (x : I) (b : Bool) (f : listObj (strandObj bot top) [(x, b)] ⟶
      listObj (strandObj bot top) [(x, b)]) {y z : listObj (strandObj bot top) [] ⟶
        listObj (strandObj bot top) []},
      (∀ w, HasWord f w → HasWord y ([([], .cup (x, b), [])] ++
        (w.map (Layer.whisker [] [(x, !b)]) ++ [([], .cap (x, !b), [])]))) →
      (∀ w, HasWord f w → HasWord z ([([], .cup (x, !b), [])] ++
        (w.map (Layer.whisker [(x, !b)] []) ++ [([], .cap (x, b), [])]))) → y = z := by
    intro x b f y z hy hz
    obtain ⟨w, hw⟩ := HasWord.exists_hasWord f
    exact counit_close (x, b) hw.1 (hy w hw) (hz w hw)
  rintro ⟨x, b⟩ p h
  rw [LetterPairing.turn_singleton_comp]
  cases b
  · refine (closeRight_eq (a := (x, false)) (a' := (x, true))
      ((ribbonPairing bot top).unit (x, true)) ((ribbonPairing bot top).counit (x, false))
      ((ribbonPairing bot top).counit (x, true)) ((ribbonPairing bot top).zig (x, true))
        p).symm.trans ?_
    refine (key x false _ (fun w hw => (hasWord_unit (x, true)).comp ((hw.inWord _ _ _ _).comp
      (hasWord_counit (x, false)))) fun w hw => (hasWord_unit (x, false)).comp
        ((hw.inWord _ _ _ _).comp (hasWord_counit (x, true)))).trans
          ((closeLeft_eq (a := (x, false)) (a' := (x, true))
            ((ribbonPairing bot top).unit (x, false)) ((ribbonPairing bot top).counit (x, true))
              p).trans ?_)
    simp only [Category.assoc]
    rfl
  · refine (closeRight_eq (a := (x, true)) (a' := (x, false))
      ((ribbonPairing bot top).unit (x, false)) ((ribbonPairing bot top).counit (x, true))
      ((ribbonPairing bot top).counit (x, false)) ((ribbonPairing bot top).zig (x, false))
        p).symm.trans ?_
    refine (key x true _ (fun w hw => (hasWord_unit (x, false)).comp ((hw.inWord _ _ _ _).comp
      (hasWord_counit (x, true)))) fun w hw => (hasWord_unit (x, true)).comp
        ((hw.inWord _ _ _ _).comp (hasWord_counit (x, false)))).trans
          ((closeLeft_eq (a := (x, true)) (a' := (x, false))
            ((ribbonPairing bot top).unit (x, true)) ((ribbonPairing bot top).counit (x, false))
              p).trans ?_)
    simp only [Category.assoc]
    rfl

/-- **The value of a planar picture in the category of ribbon graphs is unique.** -/
theorem ribbonPicture_unique {κ ν : Type*} {N : ν → List (TangleEnd I × κ)}
    {f : ∀ v, listObj (strandObj bot top) [] ⟶ listObj (strandObj bot top) ((N v).map Prod.fst)}
    {s : Multiset ν} {l : List (TangleEnd I × κ)} {L : List (TangleEnd I)}
    {c c' : listObj (strandObj bot top) [] ⟶ listObj (strandObj bot top) L}
    (hF : (ribbonPairing bot top).IsPicture N f s l L c)
    (hF' : (ribbonPairing bot top).IsPicture N f s l L c') : c = c' :=
  picture_unique ribbonPairing_isCyclic ribbonPairing_isSpherical (isCentral _) hF hF'

end RefinedNotions.TrivalentIsotopy
