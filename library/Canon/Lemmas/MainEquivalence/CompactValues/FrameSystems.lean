import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpotentZeroSection
import Canon.Lemmas.MainEquivalence.CompactValues.FramePullback

/-!
# Local systems with frames as local systems with paths

Let `v : BM ⟶ BL` be a map of prestacks and `σ` a family of local systems with values in `BM`.  A
local system with an isomorphism of its image in `BL` with that of `σ` is a local system with values
in the points of `BM` with a path from their image.

## Main definitions

* `SatakeTheory.MainEquivalence.frameSystems`: local systems with frames, with these values.
* `SatakeTheory.MainEquivalence.constantFrame`: points with the constant path.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_frameSystems`: a base change.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsStatement

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {BM BL S : Prestack k} (v : BM ⟶ BL) (σ : S ⟶ localSystems X BM)

/-- Local systems with frames in a family, as local systems with values in the points of `BM` with a
path from their image. -/
def frameSystems : fibreProduct (localSystemsMap X v) (σ ≫ localSystemsMap X v) ⟶
    localSystems X (fibreProduct v (𝟙 BL)) :=
  fibreProduct.mapRight _ (σ ≫ localSystemsMap X v)
    ((congrArg (_ ≫ ·) (localSystemsMap_id X)).trans (Category.comp_id _)) ≫
      (localSystemsFibreProductIso X v (𝟙 BL)).inv

theorem frameSystems_snd : frameSystems v σ ≫ localSystemsMap X (fibreProduct.snd v (𝟙 BL)) =
    fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v) ≫ σ ≫ localSystemsMap X v := by
  rw [frameSystems, Category.assoc, ← localSystemsFibreProductIso_hom_snd, Iso.inv_hom_id_assoc,
    fibreProduct.mapRight_snd]

/-- **Local systems with frames are a base change** of those of points with a path. -/
theorem isPullback_frameSystems : IsPullback (Hom.points (frameSystems v σ))
    (Hom.points (fibreProduct.snd (localSystemsMap X v) (σ ≫ localSystemsMap X v)))
    (Hom.points (localSystemsMap X (fibreProduct.snd v (𝟙 BL))))
    (Hom.points (σ ≫ localSystemsMap X v)) := by
  have h {A B C D : Prestack k} (f : A ⟶ B) (g : C ⟶ B) (t : D ⟶ C) {t' : D ⟶ B} (e : t ≫ g = t') :
      IsPullback (fibreProduct.mapRight f t e).hom.left (fibreProduct.snd f t').hom.left
        (fibreProduct.snd f g).hom.left t.hom.left := by
    subst e
    exact fibreProduct.isPullback_mapRight_snd f g t
  rw [← localSystemsFibreProductIso_hom_snd]
  let i := (ObjectProperty.ι _ ⋙ Over.forget _).mapIso (localSystemsFibreProductIso X v (𝟙 BL))
  refine (h (localSystemsMap X v) (localSystemsMap X (𝟙 BL)) (σ ≫ localSystemsMap X v)
    ((congrArg (_ ≫ ·) (localSystemsMap_id X)).trans (Category.comp_id _))).of_iso (Iso.refl _)
      i.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (i.inv_hom_id_assoc _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The points of `BM` with the constant path. -/
abbrev constantFrame : BM ⟶ fibreProduct v (𝟙 BL) :=
  fibreProduct.lift (𝟙 BM) v ((Category.id_comp v).trans (Category.comp_id v).symm)

theorem constantFrame_snd : constantFrame v ≫ fibreProduct.snd v (𝟙 BL) = v :=
  fibreProduct.lift_snd _ _ _

end SatakeTheory.MainEquivalence

end
