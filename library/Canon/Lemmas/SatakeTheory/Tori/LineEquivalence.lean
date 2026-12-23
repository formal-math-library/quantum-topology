import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.IdentityLift

/-!
# Bundles for the multiplicative group are the same as line bundles

The morphism from the stack of bundles for the multiplicative group on a curve to the Picard stack
is fully faithful and reaches every line bundle.

## Main results

* `SatakeTheory.Tori.bunLineMap_faithful`, `SatakeTheory.Tori.bunLineMap_full`.
* `SatakeTheory.Tori.reachesPoints_bunLineMap`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.LineBundleTensor AlgebraicGeometry.SchemeTorsor
open DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory.BunPicard
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  {A C : BunPoint X (multiplicativeGroup k)}

/-- The map of lines under a map of bundles is the comparison of their lines. -/
theorem moduleMap_lineFunctor (m : A ⟶ C) :
    moduleMap ((lineFunctor X).map m) = (lineIso X A C m).hom :=
  rfl

/-- The comparison of the lines of two bundles is adjoint to that of the associated bundles. -/
theorem lineIso_hom (m : A ⟶ C) :
    (lineIso X A C m).hom =
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (X ◁ (algSpec (CommRingCat.of k)).map m.map.op).left).homEquiv _ _).symm
          (bundleComparison m.torsor (FDComod.character k (1 : ℤ))) :=
  lineComparisonIso_hom m.torsor

/-- Maps of bundles over one map of algebras with one map of lines are equal. -/
theorem mapOver_ext_of_lineIso {f : A.algebra ⟶ C.algebra}
    {t t' : MapOver (X ◁ (algSpec (CommRingCat.of k)).map f.op) C.torsor A.torsor}
    (h : HEq (lineIso X A C ⟨f, t⟩).hom (lineIso X A C ⟨f, t'⟩).hom) : t = t' :=
  eq_of_bundleComparison_eq (((Scheme.Modules.pullbackPushforwardAdjunction
    (X ◁ (algSpec (CommRingCat.of k)).map f.op).left).homEquiv _ _).symm.injective
      ((lineIso_hom X (⟨f, t⟩ : A ⟶ C)).symm.trans ((eq_of_heq h).trans
        (lineIso_hom X (⟨f, t'⟩ : A ⟶ C)))))

/-- Maps of bundles with one map of lines have one comparison of lines. -/
theorem lineIso_heq {m n : A ⟶ C} (h : (lineFunctor X).map m = (lineFunctor X).map n) :
    HEq (lineIso X A C m).hom (lineIso X A C n).hom :=
  (heq_of_eq (moduleMap_lineFunctor X m)).symm.trans
    ((moduleMap_heq h).trans (heq_of_eq (moduleMap_lineFunctor X n)))

/-- Maps of bundles with one map of lines are equal. -/
theorem map_lineFunctor_injective {m n : A ⟶ C}
    (h : (lineFunctor X).map m = (lineFunctor X).map n) : m = n := by
  have hb : m.map = n.map := congrArg Pseudofunctor.Grothendieck.Hom.base h
  obtain ⟨f, t⟩ := m
  obtain ⟨f', t'⟩ := n
  dsimp only at hb
  subst hb
  exact congrArg (BunPoint.Hom.mk f) (mapOver_ext_of_lineIso X (lineIso_heq X h))

/-- Maps of bundles are determined by the maps of their lines. -/
theorem bunLineMap_faithful : (bunLineMap X).toFunctor.Faithful :=
  ⟨fun h => map_lineFunctor_injective X h⟩

/-- An isomorphism from the inverse image of the line of a bundle comes from a map of bundles. -/
theorem exists_mapOver_of_iso (f : A.algebra ⟶ C.algebra)
    (φ : (Scheme.Modules.pullback (X ◁ (algSpec (CommRingCat.of k)).map f.op).left).obj
      A.torsor.characterLine ⟶ C.torsor.characterLine) (hφ : IsIso φ) :
    ∃ t : MapOver (X ◁ (algSpec (CommRingCat.of k)).map f.op) C.torsor A.torsor,
      (lineIso X A C ⟨f, t⟩).hom = φ := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction
    (X ◁ (algSpec (CommRingCat.of k)).map f.op).left
  have : IsIso ((adj.homEquiv A.torsor.characterLine C.torsor.characterLine).symm
      (adj.homEquiv A.torsor.characterLine C.torsor.characterLine φ)) := by
    rwa [Equiv.symm_apply_apply]
  obtain ⟨t, ht, -⟩ := existsUnique_mapOver_of_lineHom
    (adj.homEquiv A.torsor.characterLine C.torsor.characterLine φ)
  exact ⟨t, (lineIso_hom X (⟨f, t⟩ : A ⟶ C)).trans
    ((congrArg (adj.homEquiv A.torsor.characterLine C.torsor.characterLine).symm ht).trans
      (Equiv.symm_apply_apply _ _))⟩

/-- Every map of the lines of two bundles comes from a map of the bundles. -/
theorem map_lineFunctor_surjective (x : (lineFunctor X).obj A ⟶ (lineFunctor X).obj C) :
    ∃ m : A ⟶ C, (lineFunctor X).map m = x := by
  obtain ⟨t, ht⟩ := exists_mapOver_of_iso X (A := A) (C := C) x.base (moduleMap x)
    (isIso_moduleMap x)
  exact ⟨⟨x.base, t⟩, hom_ext_of_moduleMap_heq rfl
    (heq_of_eq ((moduleMap_lineFunctor X (⟨x.base, t⟩ : A ⟶ C)).trans ht))⟩

/-- Every map of the lines of two bundles comes from a map of the bundles. -/
theorem bunLineMap_full : (bunLineMap X).toFunctor.Full :=
  ⟨fun x => map_lineFunctor_surjective X x⟩

/-- **Every line bundle is the line of a bundle of the multiplicative group.** -/
theorem reachesPoints_bunLineMap : ReachesPoints (bunLineMap X) := fun y => by
  obtain ⟨R, ⟨⟨N, hN⟩⟩⟩ := y
  obtain ⟨F, ⟨i⟩⟩ := exists_characterLine_iso (k := k)
    (Y := X ⊗ (algSpec (CommRingCat.of k)).obj (op R)) hN
  obtain ⟨x, hx⟩ := exists_lineArrow_id (isInvertible_lineModule X ⟨R, F⟩) hN i
  exact ⟨(⟨R, F⟩ : BunPoint X (multiplicativeGroup k)), x,
    isHomLift_id_of_map_eq (picardPrestack X) x rfl rfl hx⟩

end SatakeTheory.Tori

end
