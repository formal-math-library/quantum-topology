import Canon.Lemmas.LanglandsSatake.HolonomicOperations

/-!
# Direct images along composites

For maps of smooth separated schemes of finite type over an algebraically closed field of
characteristic zero, the direct image along a composite is the composite of the direct images, and
that along an identity is the identity, on holonomic complexes.

## Main results

* `SatakeTheory.DModuleFunctors.nonempty_directImage_comp_iso`
* `SatakeTheory.DModuleFunctors.nonempty_directImage_id_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsSatake

namespace SatakeTheory.DModuleFunctors

/-- Functors that lie over others compose as these do. -/
def isoOfComp {H₁ H₂ H₃ D₁ D₂ D₃ : Type*} [Category* H₁] [Category* H₂] [Category* H₃]
    [Category* D₁] [Category* D₂] [Category* D₃] {ι₁ : H₁ ⥤ D₁} {ι₂ : H₂ ⥤ D₂} {ι₃ : H₃ ⥤ D₃}
    {a : H₁ ⥤ H₂} {b : H₂ ⥤ H₃} {c : H₁ ⥤ H₃} {A : D₁ ⥤ D₂} {B : D₂ ⥤ D₃} {C : D₁ ⥤ D₃}
    (ha : a ⋙ ι₂ ≅ ι₁ ⋙ A) (hb : b ⋙ ι₃ ≅ ι₂ ⋙ B) (hc : c ⋙ ι₃ ≅ ι₁ ⋙ C) (e : a ⋙ b ≅ c) :
    ι₁ ⋙ A ⋙ B ≅ ι₁ ⋙ C :=
  Functor.isoWhiskerRight ha.symm B ≪≫ Functor.isoWhiskerLeft a hb.symm ≪≫
    Functor.isoWhiskerRight e ι₃ ≪≫ hc

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] [Smooth Z.hom] [IsSeparated Z.hom]
  [QuasiCompact Z.hom]

/-- **`(g f)_* = g_* f_*` on holonomic complexes.** -/
theorem nonempty_directImage_comp_iso (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty ((holonomicComplexes X).ι ⋙ directImage f ⋙ directImage g ≅
      (holonomicComplexes X).ι ⋙ directImage (f ≫ g)) := by
  let X' : SmoothVariety k := ⟨X, ‹_›, ‹_›, ‹_›⟩
  let Y' : SmoothVariety k := ⟨Y, ‹_›, ‹_›, ‹_›⟩
  let Z' : SmoothVariety k := ⟨Z, ‹_›, ‹_›, ‹_›⟩
  let f' : X' ⟶ Y' := ObjectProperty.homMk f
  let g' : Y' ⟶ Z' := ObjectProperty.homMk g
  let P : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨e⟩ := I.nonempty_pushComp f' g'
  exact ⟨isoOfComp (a := P.holPush f') (b := P.holPush g') (c := P.holPush (f' ≫ g'))
    (ObjectProperty.liftCompιIso _ _ _) (ObjectProperty.liftCompιIso _ _ _)
    (ObjectProperty.liftCompιIso _ _ _) e⟩

/-- **`id_* = id` on holonomic complexes.** -/
theorem nonempty_directImage_id_iso :
    Nonempty ((holonomicComplexes X).ι ⋙ directImage (𝟙 X) ≅ (holonomicComplexes X).ι) := by
  let X' : SmoothVariety k := ⟨X, ‹_›, ‹_›, ‹_›⟩
  let P : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨e⟩ := P.nonempty_holPush_id (fun g hg => ⟨(I.closedAdj g hg).choose⟩) X'
  let c : P.holPush (𝟙 X') ⋙ (holonomicComplexes X).ι ≅
      (holonomicComplexes X).ι ⋙ directImage (𝟙 X) := ObjectProperty.liftCompιIso _ _ _
  exact ⟨c.symm ≪≫ Functor.isoWhiskerRight e (holonomicComplexes X).ι⟩

end SatakeTheory.DModuleFunctors

end
