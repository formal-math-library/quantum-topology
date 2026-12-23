import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.AlgebraicClosure
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Triangulated subcategories after extension of scalars

Let a functor between triangulated categories be fully faithful after extension of scalars. Then the
direct summands of its values on a triangulated subcategory form a triangulated subcategory, and the
functor is essentially surjective after extension of scalars, if its values contain generators.

## Main results

* `WebsterWilliamson.ScalarExtension.isTriangulated_retractClosure`
* `WebsterWilliamson.ScalarExtension.essSurj_mapKaroubi`
-/

open CategoryTheory Idempotents Limits Pretriangulated

namespace WebsterWilliamson

/-- Let `T` be a functor that is fully faithful after an extension of scalars. Then the direct summands
of the values on a triangulated subcategory form a triangulated subcategory. -/
theorem ScalarExtension.isTriangulated_retractClosure {R A C D : Type*} [CommRing R] [Field A]
    [CharZero A] [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Category* C]
    [Preadditive C] [Linear R C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear R]
    [Pretriangulated C] [Category* D] [Preadditive D] [Linear R D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D n).Linear R]
    [Pretriangulated D] (T : C ⥤ D) [T.Linear R] [T.CommShift ℤ] [T.IsTriangulated]
    [(mapKaroubi R A T).Full] [(mapKaroubi R A T).Faithful] (P : ObjectProperty C)
    [P.IsTriangulated] : (P.map (T ⋙ of R A D ⋙ toKaroubi _)).retractClosure.IsTriangulated := by
  let Φ := mapKaroubi R A P.ι ⋙ mapKaroubi R A T
  let e (Y : P.FullSubcategory) : Φ.obj ((of R A _ ⋙ toKaroubi _).obj Y) ≅
      (T ⋙ of R A D ⋙ toKaroubi _).obj Y.obj :=
    (mapKaroubi R A T).mapIso ((ofKaroubiIso A P.ι).app Y) ≪≫ (ofKaroubiIso A T).app Y.obj
  have h : (P.map (T ⋙ of R A D ⋙ toKaroubi _)).retractClosure = Φ.essImage := by
    refine le_antisymm ((ObjectProperty.retractClosure_le_iff _ _).2 ?_) ?_
    · rintro X ⟨Y, hY, ⟨i⟩⟩
      exact ⟨_, ⟨e ⟨Y, hY⟩ ≪≫ i⟩⟩
    · rintro X ⟨Z, ⟨i⟩⟩
      obtain ⟨Y, ⟨r⟩⟩ := exists_retract Z
      exact ⟨_, P.prop_map_obj _ Y.property,
        ⟨(Retract.ofIso i.symm).trans ((r.map Φ).trans (.ofIso (e Y)))⟩⟩
  rw [h]
  infer_instance

section

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P G : ObjectProperty C}
  [P.IsTriangulated] [P.IsStableUnderRetracts] (hP : P ≤ G.triangEnvelope)

include hP

/-- Let the objects in `G` generate a triangulated subcategory. A property of the objects of this
category holds for all of them, if it holds for those in `G`, and if the objects with the property
form a triangulated category that contains its direct summands. -/
theorem prop_of_le_triangEnvelope {Q : ObjectProperty P.FullSubcategory} [Q.IsTriangulated]
    [Q.IsStableUnderRetracts] (hG : ∀ X, G X → ∃ h : P X, Q ⟨X, h⟩) (L : P.FullSubcategory) :
    Q L := by
  have : (Q.map P.ι).IsStableUnderRetracts := ⟨fun {X Y} r ↦ by
    rintro ⟨M, hM, ⟨e⟩⟩
    let s := r.trans (.ofIso e.symm)
    let Z : P.FullSubcategory := ⟨X, P.prop_of_retract s M.property⟩
    exact ⟨Z, Q.prop_of_retract ⟨ObjectProperty.homMk s.i, ObjectProperty.homMk s.r,
      ObjectProperty.hom_ext _ s.retract⟩ hM, ⟨.refl _⟩⟩⟩
  have h : G ≤ Q.map P.ι := fun X hX ↦ ⟨⟨X, (hG X hX).1⟩, (hG X hX).2, ⟨.refl _⟩⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := (G.triangEnvelope_le_iff (Q := Q.map P.ι)).2 h _ (hP _ L.property)
  exact Q.prop_of_iso (P.isoMk e) hM

/-- A functor that is fully faithful after an extension of scalars is then essentially surjective, if
its values contain generators. -/
theorem ScalarExtension.essSurj_mapKaroubi {R A B : Type*} [CommRing R] [Field A] [CharZero A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Linear R C]
    [∀ n : ℤ, (shiftFunctor C n).Linear R] [Category* B] [Preadditive B] [Linear R B]
    [HasZeroObject B] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [∀ n : ℤ, (shiftFunctor B n).Linear R] [Pretriangulated B] (T : B ⥤ P.FullSubcategory)
    [T.Linear R] [T.CommShift ℤ] [T.IsTriangulated] [(mapKaroubi R A T).Full]
    [(mapKaroubi R A T).Faithful] (hG : ∀ X, G X → ∃ Y, Nonempty ((T.obj Y).obj ≅ X)) : (mapKaroubi R A T).EssSurj := by
  let H := of R A P.FullSubcategory ⋙ toKaroubi _
  let Q := (mapKaroubi R A T).essImage.inverseImage H
  have : Q.IsTriangulated :=
    inferInstanceAs ((mapKaroubi R A T).essImage.inverseImage H).IsTriangulated
  have : Q.IsStableUnderRetracts :=
    ⟨fun r h ↦ (mapKaroubi R A T).essImage.prop_of_retract (r.map H) h⟩
  refine ⟨fun Y ↦ ?_⟩
  obtain ⟨X, ⟨r⟩⟩ := exists_retract Y
  refine (mapKaroubi R A T).essImage.prop_of_retract r
    (prop_of_le_triangEnvelope hP (Q := Q) (fun X hX ↦ ?_) X)
  obtain ⟨Y, ⟨e⟩⟩ := hG X hX
  exact ⟨P.prop_of_iso e (T.obj Y).property, (of R A B ⋙ toKaroubi _).obj Y,
    ⟨(ofKaroubiIso A T).app Y ≪≫ H.mapIso (P.isoMk e)⟩⟩

end

end WebsterWilliamson
