import Canon.Lemmas.QuiverSeries.RibbonSkein.Rotation

/-!
# Crossings of three strands on cup states

The crossings of three strands and the moves by which a state with the downward strand on the
left is compared with the cup states.
-/

open CategoryTheory MonoidalCategory BraidedCategory

namespace QuiverSeries.RibbonSkein

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A crossing, positive for `true`. -/
def crossing (sgn : Bool) (A B : C) : A ⊗ B ⟶ B ⊗ A :=
  if sgn then (β_ A B).hom else (β_ B A).inv

/-- A crossing of the first two of three strands. -/
def crossLeft (sgn : Bool) (A B D : C) : A ⊗ (B ⊗ D) ⟶ B ⊗ (A ⊗ D) :=
  (α_ A B D).inv ≫ crossing sgn A B ▷ D ≫ (α_ B A D).hom

/-- A crossing and the opposite one cancel. -/
@[reassoc]
theorem crossing_comp_crossing (sgn : Bool) (A B : C) :
    crossing sgn A B ≫ crossing (!sgn) B A = 𝟙 (A ⊗ B) := by
  cases sgn <;> simp [crossing]

/-- A crossing and the opposite one cancel. -/
@[reassoc]
theorem crossLeft_comp_crossLeft (sgn : Bool) (A B D : C) :
    crossLeft sgn A B D ≫ crossLeft (!sgn) B A D = 𝟙 (A ⊗ (B ⊗ D)) := by
  simp [crossLeft, ← comp_whiskerRight_assoc, crossing_comp_crossing]

instance (sgn : Bool) (A B : C) : IsIso (crossing sgn A B) :=
  ⟨crossing (!sgn) B A, crossing_comp_crossing .., by simpa using crossing_comp_crossing (!sgn) B A⟩

instance (sgn : Bool) (A B D : C) : IsIso (crossLeft sgn A B D) :=
  ⟨crossLeft (!sgn) B A D, crossLeft_comp_crossLeft ..,
    by simpa using crossLeft_comp_crossLeft (!sgn) B A D⟩

/-- A crossing and the opposite one cancel on the right. -/
@[reassoc]
theorem whiskerLeft_crossing_comp (sgn : Bool) (A B D : C) :
    A ◁ crossing sgn B D ≫ A ◁ crossing (!sgn) D B = 𝟙 (A ⊗ (B ⊗ D)) := by
  rw [← MonoidalCategory.whiskerLeft_comp, crossing_comp_crossing,
    MonoidalCategory.whiskerLeft_id]

/-- The braid relation. -/
@[reassoc]
theorem crossLeft_yangBaxter (A B D : C) :
    crossLeft true A B D ≫ B ◁ crossing true A D ≫ crossLeft true B D A =
      A ◁ crossing true B D ≫ crossLeft true A D B ≫ D ◁ crossing true A B := by
  simp only [crossLeft, crossing, if_true, Category.assoc]
  exact BraidedCategory.yang_baxter A B D

variable {S S' : C} [ExactPairing S S']

omit [BraidedCategory C] in
/-- A crossing of the upward strands after a cup state. -/
theorem cupState_comp (g h : S ⊗ S ⟶ S ⊗ S) :
    cupState S S' (g ≫ h) = cupState S S' g ≫ (α_ S S S').inv ≫ h ▷ S' ≫ (α_ S S S').hom := by
  simp [cupState]

/-- A crossing of the upward strands is a crossing of the first two strands. -/
theorem cupState_comp_crossing (sgn : Bool) (g : S ⊗ S ⟶ S ⊗ S) :
    cupState S S' (g ≫ crossing sgn S S) = cupState S S' g ≫ crossLeft sgn S S S' :=
  cupState_comp g _

/-- The downward strand in the middle passes to the left against a crossing. -/
theorem cupState_crossLeft_neg {g h : S ⊗ S ⟶ S ⊗ S}
    (e : cupState S S' (g ≫ crossing false S S) ≫ S ◁ crossing false S S' =
      cupState S S' h ≫ S ◁ crossing true S S') :
    cupState S S' g ≫ S ◁ crossing true S S' ≫ crossLeft false S S' S =
      cupState S S' (h ≫ crossing true S S) ≫ S ◁ crossing true S S' ≫
        crossLeft true S S' S := by
  rw [cupState_comp_crossing, Category.assoc, crossLeft_yangBaxter, ← reassoc_of% e,
    cupState_comp_crossing, Category.assoc, ← cancel_mono (crossLeft true S' S S)]
  simp only [Category.assoc]
  rw [show crossLeft false S S' S ≫ crossLeft true S' S S = 𝟙 _ from crossLeft_comp_crossLeft ..,
    Category.comp_id, crossLeft_yangBaxter,
    show S ◁ crossing false S S' ≫ S ◁ crossing true S' S ≫ crossLeft true S S S' ≫
      S ◁ crossing true S S' = crossLeft true S S S' ≫ S ◁ crossing true S S' from
      whiskerLeft_crossing_comp_assoc false S S S' _,
    show crossLeft false S S S' ≫ crossLeft true S S S' ≫ S ◁ crossing true S S' =
      S ◁ crossing true S S' from crossLeft_comp_crossLeft_assoc false S S S' _]

/-- The downward strand on the left passes back with the crossing. -/
theorem cupState_crossLeft_pos {g h : S ⊗ S ⟶ S ⊗ S}
    (e : cupState S S' (g ≫ crossing false S S) ≫ S ◁ crossing true S S' ≫
      S ◁ crossing true S' S = cupState S S' h) :
    cupState S S' g ≫ S ◁ crossing true S S' ≫ crossLeft true S S' S ≫
        crossLeft true S' S S =
      cupState S S' (h ≫ crossing true S S) ≫ S ◁ crossing true S S' := by
  rw [cupState_comp_crossing, ← e, cupState_comp_crossing]
  simp only [Category.assoc]
  rw [← crossLeft_yangBaxter, ← crossLeft_yangBaxter_assoc S S S',
    show crossLeft false S S S' ≫ crossLeft true S S S' ≫ S ◁ crossing true S S' ≫
      crossLeft true S S' S ≫ crossLeft true S' S S =
      S ◁ crossing true S S' ≫ crossLeft true S S' S ≫ crossLeft true S' S S from
      crossLeft_comp_crossLeft_assoc false S S S' _]

/-- The last two strands cross as the upward strands. -/
theorem cupState_crossRight (sgn : Bool) (g : S ⊗ S ⟶ S ⊗ S) :
    cupState S S' g ≫ S ◁ crossing true S S' ≫ crossLeft true S S' S ≫
        S' ◁ crossing sgn S S =
      cupState S S' (g ≫ crossing sgn S S) ≫ S ◁ crossing true S S' ≫
        crossLeft true S S' S := by
  cases sgn
  · rw [← cancel_mono (S' ◁ crossing true S S)]
    simp only [Category.assoc]
    rw [show S' ◁ crossing false S S ≫ S' ◁ crossing true S S = 𝟙 _ from
      whiskerLeft_crossing_comp .., Category.comp_id, ← crossLeft_yangBaxter,
      cupState_comp_crossing, Category.assoc,
      show crossLeft false S S S' ≫ crossLeft true S S S' ≫ S ◁ crossing true S S' ≫
        crossLeft true S S' S = S ◁ crossing true S S' ≫ crossLeft true S S' S from
        crossLeft_comp_crossLeft_assoc false S S S' _]
  · rw [cupState_comp_crossing, Category.assoc, crossLeft_yangBaxter]

end QuiverSeries.RibbonSkein
