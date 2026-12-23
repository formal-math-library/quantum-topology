import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.CompactDeRham.BangEquiv
import Canon.Lemmas.SatakeTheory.CompactDeRham.DualMaps
import Canon.Lemmas.SatakeTheory.CompactDeRham.DualizingSplitting
import Canon.Lemmas.SatakeTheory.CompactDeRham.PointPairing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Hypercohomology

/-!
# Compactly supported de Rham cohomology by the operations on D-modules

Let `i` be the inclusion of a smooth locally closed subset `Z` of a smooth proper variety `X`, and
`p` the map from `Z` to the point. On holonomic modules the compactly supported cohomology of `Z`
is the cohomology of `p_! i^*`: both are dual to the maps from the extension by zero `M_Z` to the
dualising complex of `X`.

## Main results

* `SatakeTheory.nonempty_compactDeRham_iso`
-/

universe w u

open CategoryTheory Limits DerivedCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement Opposite

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Compactly supported cohomology by the operations, for smooth varieties and a scheme `Y` equal to
the point. -/
theorem nonempty_compactDeRham_iso_of_eq {X S : SmoothVariety k} [IsProper X.obj.hom] (i : S ⟶ X)
    [IsImmersion (toSchemeHom i)] {Z : Set X.obj.left} (hZ : IsLocallyClosed Z)
    (hi : Set.range (toSchemeHom i) = Z) {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    (hY : (point (k := k)).obj = Y) (p : S.obj ⟶ Y) (j : ℤ) :
    Nonempty (IsHolonomicDModule.ι ⋙ compactDeRham X.obj hZ j ≅
      IsHolonomicDModule.ι ⋙ singleFunctor _ 0 ⋙ starPullback i.hom ⋙ exceptionalDirectImage p ⋙
        homologyFunctor _ j ⋙ (linearCoyoneda k _).obj (op (structureModule Y))) := by
  subst hY
  obtain rfl : p = (i ≫ toPoint X).hom := Over.mkIdTerminal.hom_ext _ _
  have P := LanglandsSatake.holonomicPreservation.{w} (k := k)
  obtain ⟨I⟩ := LanglandsSatake.nonempty_holonomicInputs P
  obtain ⟨Θ, h₁, h₂⟩ := exists_extendByZero_bangEquiv I hZ i hi (toPoint X)
  have := StatementNotions.WebsterWilliamson.linear_homologyFunctor (R := k)
    (C := SheafOfModules.{u} (differentialOperatorSheaf (point (k := k)).obj)) j
  have : Projective (structureModule (point (k := k)).obj) :=
    inferInstanceAs (Projective (structureModule (Point.point k)))
  obtain ⟨s⟩ := nonempty_finiteSplitting_shift obj_point (toPoint X).hom j
  obtain ⟨e, he⟩ := exists_compactDeRham_dualEquiv (holonomicComplexes X.obj)
    (LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim X.obj)
    (LanglandsSatake.hasNatDuality_structureModuleOfDim X.obj) hZ j
  obtain ⟨π, hπ⟩ := exists_homology_dualEquiv
    (holUnit (k := k)).property hasNatDuality_holUnit j
  let T : Hol.{w} (point (k := k)) := ⟨((singleFunctor _ 0).obj (structureModule _))⟦-j⟧,
    (holonomicComplexes _).le_shift _ _ (holUnit (k := k)).property⟩
  have hT : ∀ c : k, (shriekPullback (toPoint X).hom).map (c • 𝟙 T.obj) = c • 𝟙 _ := fun c =>
    map_smul_id_shift _ _ (shriekPullback_map_smul_id_of_eq obj_point _ c)
  exact s.nonempty_ι_comp_iso e he (fun M => linearEquivOfNatural (Θ M) (h₂ M) T hT)
    (fun M N φ y => congrArg (fun g => g.hom) (h₁ φ T y)) π hπ
    (fun M hM => P.bang (i ≫ toPoint X) _ (P.star i _ (holonomicComplexes_single _ hM)))

/-- **Compactly supported cohomology by the operations.** For the inclusion `i` of a smooth locally
closed subset `Z` it is the cohomology of `p_! i^*` on holonomic modules. -/
theorem nonempty_compactDeRham_iso {X S : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [IsProper X.hom] [Smooth S.hom] [QuasiCompact S.hom] (i : S ⟶ X) [IsImmersion i.left]
    {Z : Set X.left} (hZ : IsLocallyClosed Z) (hi : Set.range i.left = Z) (p : S ⟶ Point.point k)
    (j : ℤ) :
    Nonempty (IsHolonomicDModule.ι ⋙ compactDeRham X hZ j ≅
      IsHolonomicDModule.ι ⋙ singleFunctor _ 0 ⋙ starPullback i ⋙ exceptionalDirectImage p ⋙
        homologyFunctor _ j ⋙ (linearCoyoneda k _).obj (op (structureModule (Point.point k)))) := by
  have : IsSeparated S.hom := by
    rw [← Over.w i]
    infer_instance
  let X' : SmoothVariety k := ⟨X, ‹_›, inferInstance, inferInstance⟩
  let S' : SmoothVariety k := ⟨S, ‹_›, ‹_›, ‹_›⟩
  let i' : S' ⟶ X' := ObjectProperty.homMk i
  have : IsImmersion (toSchemeHom i') := ‹IsImmersion i.left›
  have : IsProper X'.obj.hom := ‹IsProper X.hom›
  exact nonempty_compactDeRham_iso_of_eq i' hZ hi obj_point p j

end SatakeTheory
