import Canon.DerivedGeometry.QCoh
import Canon.Lemmas.SatakeTheory.Existence.Scalars.FibreScalars

/-!
# Restriction of sections keeps multiplication by scalars

Restriction of the sections of the family of modules along a map of spaces carries multiplication by
a scalar to multiplication by this scalar.  So does pullback of quasi-coherent sheaves.

## Main results

* `SatakeTheory.map_sectionScalar`: restriction of sections.
* `SatakeTheory.map_underlyingPullback_sectionScalar`: pullback of quasi-coherent sheaves.
* `SatakeTheory.map_eq_sectionScalar_of_restriction`: multiples are seen after faithful restrictions.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry SSet
  LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {K K' : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}
  {a' : K' ⟶ DGAlgebra k} {f : K' ⟶ K} {hf : f ≫ a = a'}
  {φ : (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
      SSet.{u + 1}) ⟶
    (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a' ▷ NFin.{u + 1})) : SSet.{u + 1})}

/-- **Restriction keeps multiplication by scalars.** -/
theorem map_sectionScalar (hφ : φ ≫ (underlying _).ι =
      (underlying _).ι ≫ sectionsPullback (moduleFamilyProj k) f hf)
    (M : ((truncation 2).obj (underlying (coCartesianSectionsProj (moduleFamilyProj k)
      (a ▷ NFin.{u + 1})) : SSet.{u + 1})).HomotopyCategory) (c : k) :
    (mapHomotopyCategory ((truncation 2).map φ)).map (sectionScalar M c) = sectionScalar _ c := by
  have hP : φ ≫ (underlying (coCartesianSectionsProj (moduleFamilyProj k)
      (a' ▷ NFin.{u + 1}))).ι ≫ coCartesianSectionsProj (moduleFamilyProj k) _ =
        (underlying _).ι ≫ coCartesianSectionsProj (moduleFamilyProj k) _ := by
    rw [reassoc_of% hφ, sectionsPullback_proj]
  refine Scaling.map_scalarMap _ ((sectionScaling a').onFibre (NFin.pt 1)) hP
    (fun e G hG hG' => Subtype.ext ?_) M (extendScalars_congr (congrArg (fun f =>
      FinPtd.card (nerveEquiv (f.app (op ⦋0⦌) M.as.as))) hP.symm) c)
  have h (x) : (φ.app (op ⦋1⦌) x).1 =
      (sectionsPullback (moduleFamilyProj k) f hf).app (op ⦋1⦌) x.1 :=
    congrArg (fun g => g.app (op ⦋1⦌) x) hφ
  have key : ∀ (y) (hy), y = (sectionsPullback (moduleFamilyProj k) f hf).app (op ⦋1⦌) e.1 →
      (sectionsPullback (moduleFamilyProj k) f hf).app (op ⦋1⦌)
        ((sectionScaling a).scale e.1 G hG) = (sectionScaling a').scale y G hy := by
    rintro _ hy rfl
    exact sectionsPullback_scale f hf e.1 G hG hy
  exact (h _).trans (key _ hG' (h e))

/-- **Pullback of quasi-coherent sheaves keeps multiplication by scalars.** -/
theorem map_underlyingPullback_sectionScalar [Algebra ℚ k] {X Y : Prestack k} (g : X ⟶ Y)
    (M : SSet.hoFunctor.obj (Prestack.QCoh Y : SSet.{u + 1})) (c : k) :
    (SSet.hoFunctor.map (Prestack.underlyingPullback g)).toFunctor.map (sectionScalar M c) =
      sectionScalar _ c :=
  map_sectionScalar (f := Prestack.dgPointsMap g) (hf := Prestack.dgPointsMap_algebra g) rfl M c

variable {D : Type*} [Category* D]

/-- Isomorphic functors to sections have the same multiples. -/
theorem map_eq_sectionScalar_of_iso {L L' : D ⥤ ((truncation 2).obj (underlying
      (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
        SSet.{u + 1})).HomotopyCategory} (θ : L ≅ L') {x : D} {e : x ⟶ x} {c : k}
    (h : L.map e = sectionScalar _ c) : L'.map e = sectionScalar _ c := by
  rw [← cancel_epi (θ.hom.app x), ← θ.hom.naturality, h, sectionScalar_comp]

/-- **Multiples are seen after a faithful restriction.** -/
theorem map_eq_sectionScalar_of_restriction (hφ : φ ≫ (underlying _).ι =
      (underlying _).ι ≫ sectionsPullback (moduleFamilyProj k) f hf)
    [(mapHomotopyCategory ((truncation 2).map φ)).Faithful] {L : D ⥤ ((truncation 2).obj (underlying
      (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
        SSet.{u + 1})).HomotopyCategory} {x : D} {e : x ⟶ x} {c : k}
    (h : (L ⋙ mapHomotopyCategory ((truncation 2).map φ)).map e = sectionScalar _ c) :
    L.map e = sectionScalar _ c :=
  (mapHomotopyCategory ((truncation 2).map φ)).map_injective
    (h.trans (map_sectionScalar hφ (L.obj x) c).symm)

end SatakeTheory
