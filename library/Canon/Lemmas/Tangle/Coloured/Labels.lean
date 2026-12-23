import Canon.Lemmas.CategoryTheory.MatMonoidal.ListTensor
import Canon.Lemmas.CategoryTheory.MatMonoidal.Rigid
import Canon.Lemmas.Tangle.Ribbon.Valuation

/-!
# The colours of a member of the image of a sign word

Let `U` be a finite family of objects of a monoidal preadditive category `C` with duals,
an object of the additive envelope `Mat_ C`. The presented ribbon category is evaluated in
`Mat_ C` at `U`: a sign word `w` is sent to the list tensor product of the families `U` and `Uᘁ`,
whose members are the choices of a member of `U` for every letter of `w`.

* `TangleB.RibbonCat.memberColours U w i`: the list of the members of `U` chosen by the member
  `i` of the image of the word `w`; it determines `i` (`memberColours_injective`) and every list
  of the length of `w` occurs (`exists_memberColours_eq`).
* `TangleB.RibbonCat.map_letterObj_lab_eq_of_map_X_eq`: two members, for two families, whose
  chosen members are the same objects of `C` have the same objects of letters.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous
attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon

namespace TangleB.RibbonCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] (U : Mat_ C)

/-- The member of `U` of a letter with a chosen member: the chosen member itself, for both
signs. -/
def letterColour : (Σ b : Bool, (valuationObj U b).ι) → U.ι
  | ⟨true, x⟩ => x
  | ⟨false, x⟩ => x

/-- The member of the family of a sign given by a member of `U`. -/
def letterOf : (b : Bool) → U.ι → (valuationObj U b).ι
  | true, x => x
  | false, x => x

/-- The member of `U` of the letter of a member of `U`. -/
theorem letterColour_letterOf (b : Bool) (x : U.ι) : letterColour U ⟨b, letterOf U b x⟩ = x := by
  cases b <;> rfl

/-- A letter is determined by its sign and its member of `U`. -/
theorem letterColour_injective (b : Bool) {x y : (valuationObj U b).ι}
    (h : letterColour U ⟨b, x⟩ = letterColour U ⟨b, y⟩) : x = y := by
  cases b <;> exact h

/-- The object of a letter: the member of `U` or its dual, according to the sign. -/
theorem letterObj_valuationObj (p : Σ b : Bool, (valuationObj U b).ι) :
    Mat_.letterObj (valuationObj U) p = valuationObj (U.X (letterColour U p)) p.1 := by
  obtain ⟨b, x⟩ := p
  cases b <;> rfl

/-- The members of `U` chosen by a member of the image of a sign word. -/
noncomputable def memberColours (w : List Bool) (i : (listObj (valuationObj U) w).ι) : List U.ι :=
  (Mat_.lab (valuationObj U) w i).map (letterColour U)

/-- The members of `U` chosen by a member of the image of a word with a first letter. -/
theorem memberColours_cons (b : Bool) (w : List Bool)
    (i : (listObj (valuationObj U) (b :: w)).ι) :
    memberColours U (b :: w) i = letterColour U ⟨b, i.1⟩ :: memberColours U w i.2 := rfl

/-- A member of the image of a sign word chooses one member of `U` for every letter. -/
theorem length_memberColours (w : List Bool) (i : (listObj (valuationObj U) w).ι) :
    (memberColours U w i).length = w.length := by
  have h := congrArg List.length (Mat_.map_fst_lab (valuationObj U) w i)
  rw [List.length_map] at h
  rw [memberColours, List.length_map, h]

/-- The members of `U` chosen by a joined member. -/
theorem memberColours_join (a r : List Bool)
    (p : (listObj (valuationObj U) a).ι × (listObj (valuationObj U) r).ι) :
    memberColours U (a ++ r) (Mat_.join (valuationObj U) a r p) =
      memberColours U a p.1 ++ memberColours U r p.2 :=
  Mat_.map_lab_join (valuationObj U) (letterColour U) a r p

/-- A member of the image of a sign word is determined by the members of `U` that it chooses. -/
theorem memberColours_injective (w : List Bool) : Function.Injective (memberColours U w) := by
  induction w with
  | nil =>
    intro i j _
    exact Subsingleton.elim (α := PUnit) i j
  | cons b w ih =>
    intro i j h
    rw [memberColours_cons, memberColours_cons, List.cons.injEq] at h
    exact Prod.ext (letterColour_injective U b h.1) (ih h.2)

/-- Every list of members of `U` of the length of a sign word is chosen by a member of the image
of the word. -/
theorem exists_memberColours_eq {w : List Bool} {α : List U.ι} (h : α.length = w.length) :
    ∃ i, memberColours U w i = α := by
  induction w generalizing α with
  | nil =>
    obtain rfl : α = [] := List.length_eq_zero_iff.1 h
    exact ⟨PUnit.unit, rfl⟩
  | cons b w ih =>
    cases α with
    | nil => simp at h
    | cons x α =>
      obtain ⟨i, hi⟩ := ih (α := α) (by simpa using h)
      refine ⟨(letterOf U b x, i), ?_⟩
      rw [memberColours_cons]
      exact congrArg₂ (· :: ·) (letterColour_letterOf U b x) hi

variable {U} {U' : Mat_ C}

/-- Two members of the images of a sign word, for two families, which choose members that are
the same objects of `C`, have the same objects of letters. -/
theorem map_letterObj_lab_eq_of_map_X_eq {w : List Bool} {i : (listObj (valuationObj U) w).ι}
    {i' : (listObj (valuationObj U') w).ι}
    (h : (memberColours U w i).map U.X = (memberColours U' w i').map U'.X) :
    (Mat_.lab (valuationObj U) w i).map (Mat_.letterObj (valuationObj U)) =
      (Mat_.lab (valuationObj U') w i').map (Mat_.letterObj (valuationObj U')) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [memberColours_cons, memberColours_cons, List.map_cons, List.map_cons,
      List.cons.injEq] at h
    rw [Mat_.lab_cons, Mat_.lab_cons, List.map_cons, List.map_cons, letterObj_valuationObj,
      letterObj_valuationObj, h.1, ih h.2]

/-- Two members of the images of a sign word, for two families, which choose members that are
the same objects of `C`, are the same object of `C`. -/
theorem listObj_X_eq_of_map_X_eq {w : List Bool} {i : (listObj (valuationObj U) w).ι}
    {i' : (listObj (valuationObj U') w).ι}
    (h : (memberColours U w i).map U.X = (memberColours U' w i').map U'.X) :
    (listObj (valuationObj U) w).X i = (listObj (valuationObj U') w).X i' :=
  Mat_.listObj_X_eq_of_map_eq _ (map_letterObj_lab_eq_of_map_X_eq h)

end TangleB.RibbonCat
