import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SourceChartConstant

/-!
# The supported part of a holonomic complex is the sections with support

On holonomic complexes the sections with support on a closed set, with their inclusion, have the
universal property of the part supported off its complement, as the points decide.

## Main results

* `LanglandsSatake.nonempty_supportFunctor_iso`
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section FullSubcategory

variable {C : Type*} [Category C] (P : ObjectProperty C) {F : C ⥤ C} (τ : F ⟶ 𝟭 C)
  (h : ∀ N : P.FullSubcategory, P (F.obj N.obj)) {S : P.FullSubcategory ⥤ P.FullSubcategory}

/-- Let `F` preserve a full subcategory and have a map to the identity. If a property of the maps
to the objects of the subcategory determines the values of `S`, naturally, and the maps from the
values of `F` have it, then `S` is `F` on the objects. -/
theorem nonempty_comp_ι_iso {Q : ∀ ⦃A N : P.FullSubcategory⦄, (A ⟶ N) → Prop}
    (iso : ∀ {T : P.FullSubcategory ⥤ P.FullSubcategory} (α : T ⟶ 𝟭 _), (∀ N, Q (α.app N)) →
      (T ≅ 𝟭 _ ⋙ S))
    (hQ : ∀ N, Q (ObjectProperty.homMk (X := ⟨F.obj N.obj, h N⟩) (Y := N) (τ.app N.obj))) :
    Nonempty (S ⋙ P.ι ≅ P.ι ⋙ F) := by
  let α : P.lift (P.ι ⋙ F) h ⟶ 𝟭 P.FullSubcategory :=
    { app := fun N => ObjectProperty.homMk (τ.app N.obj)
      naturality := fun _ _ g => P.hom_ext (τ.naturality g.hom) }
  exact ⟨Functor.isoWhiskerRight (iso α hQ ≪≫ S.leftUnitor).symm P.ι ≪≫ P.liftCompιIso _ h⟩

end FullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

/-- **The part supported off the complement of a closed set is the sections with support on it**,
naturally in holonomic complexes. -/
theorem nonempty_supportFunctor_iso {Z : SmoothVariety k} (E : Closeds Z.obj.left.toTopCat)
    (D : Z.obj.left.Opens) (hD : D = E.compl) :
    Nonempty (supportFunctor I.operations D ⋙ (holonomicComplexes Z.obj).ι ≅
      (holonomicComplexes Z.obj).ι ⋙
        derivedSupportedSections E (differentialOperatorSheaf Z.obj)) :=
  nonempty_comp_ι_iso (holonomicComplexes Z.obj)
    (derivedSupportedSectionsι E (differentialOperatorSheaf Z.obj))
    (fun N => holonomicComplexes_derivedSupportedSections E N.property)
    (Q := fun _ _ a => IsSupportPart I.operations D a)
    (fun α hα => IsSupportPart.natIso (O := I.operations) α hα) fun N =>
      isSupportPart_of_points P I (holSupportedSectionsι E N)
        (vanishesOn_holSupportedSections P I E D hD N) fun x hx =>
        isIso_holPull_map_supportedSectionsι P E N x
          (not_not.1 fun h => hx (by rw [hD]; exact h))

end SatakePackage.LanglandsSatake

end
