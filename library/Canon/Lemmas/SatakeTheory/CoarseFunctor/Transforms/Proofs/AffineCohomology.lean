import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointImages

/-!
# Cohomology modules of crystals on smooth affine schemes

A crystal on the affine scheme of a smooth algebra is a complex of modules over the differential
operators.  These complexes are compatible with inverse images and describe the restrictions of
crystals on prestacks to their points.

## Main definitions and results

* `SatakeTheory.Transforms.affineComplex`, `SatakeTheory.Transforms.affineCohomology`.
* `SatakeTheory.Transforms.nonempty_affineComplex_affineMap`: inverse images.
* `SatakeTheory.Transforms.nonempty_affineComplex_pointPrestack`: points of prestacks.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open InfinityCat.Operators (underlyingToColoursIso)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The complex of modules over the operators of a crystal on a smooth affine scheme. -/
def affineComplex (A : CommAlgCat.{u} k) [Algebra.Smooth k A] :
    Crystals (affinePoints A) ⥤ DerivedCategory (ModuleCat.{u} (differentialOperators k A)) :=
  Crystals.toStable (affinePoints A) ⋙ (crystal k A).inv

variable {A A' : CommAlgCat.{u} k} [Algebra.Smooth k A] [Algebra.Smooth k A']

/-- **Complexes of inverse images** are derived inverse images. -/
theorem nonempty_affineComplex_affineMap (φ : A ⟶ A') :
    Nonempty (affineComplex A ⋙ derivedPullback φ.hom ≅
      Crystals.pull (affineMap φ) ⋙ affineComplex A') := by
  obtain ⟨i⟩ := nonempty_pull_toStable (affineMap φ)
  have : (crystal k A).IsEquivalence := isEquivalence_crystal k A
  have : (crystal k A').IsEquivalence := isEquivalence_crystal k A'
  let E (A : CommAlgCat.{u} k) : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
      StableHomotopy (isStableCategory_qcoh (affinePoints A).deRham) := crystal k A
  have (A : CommAlgCat.{u} k) [Algebra.Smooth k A] : (E A).IsEquivalence :=
    isEquivalence_crystal k A
  let d : derivedPullback φ.hom ⋙ E A' ≅ E A ⋙ StableHomotopy.map _ _
      (underlyingPullback (deRhamMap (affineMap φ))) := derivedPullbackCompCrystal φ.hom
  exact nonempty_inv_square i d

/-- **The complex of a crystal at a point** of a prestack is that of its restriction. -/
theorem nonempty_affineComplex_pointPrestack {X : ClassicalPrestack k} (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] : Nonempty (Crystals.toStable X ⋙ chartComplex w ≅
      Crystals.pull (pointPrestack w) ⋙ affineComplex (X.p.obj w)) := by
  obtain ⟨i⟩ := nonempty_pull_toStable (pointPrestack w)
  exact ⟨Functor.isoWhiskerRight i (crystal k (X.p.obj w)).inv⟩

/-- A square of functors in terms of two comparisons. -/
theorem nonempty_comp_square {C C' D D' E E' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] [Category* E] [Category* E'] {a : C ⥤ E} {a' : C' ⥤ E'} {r : C ⥤ D}
    {r' : C' ⥤ D'} {b : D ⥤ E} {b' : D' ⥤ E'} {p : C ⥤ C'} {q : D ⥤ D'} {G : E ⥤ E'}
    (j : a ≅ r ⋙ b) (j' : a' ≅ r' ⋙ b') (d : b ⋙ G ≅ q ⋙ b') (i : p ⋙ r' ≅ r ⋙ q) :
    Nonempty (a ⋙ G ≅ p ⋙ a') :=
  ⟨Functor.isoWhiskerRight j G ≪≫ Functor.isoWhiskerLeft r d ≪≫
    Functor.isoWhiskerRight i.symm b' ≪≫ Functor.isoWhiskerLeft p j'.symm⟩

/-- **Complexes of inverse images on prestacks** are derived inverse images. -/
theorem nonempty_chartComplex_pull {X Y : ClassicalPrestack k}
    (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj}
    [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w) :
    Nonempty ((Crystals.toStable Y ⋙ chartComplex b) ⋙ derivedPullback (imageMap f m).hom ≅
      Crystals.pull f ⋙ Crystals.toStable X ⋙ chartComplex w) := by
  obtain ⟨n, hn⟩ := exists_hom_pointPrestack w (universalPoint (X.p.obj w))
  obtain ⟨i⟩ := Crystals.nonempty_pull_iso_pointPrestack ((pointPrestack w).comp f) (m ≫ f.map n)
    ((imageMap_comp (pointPrestack w) f m n).trans ((congrArg (imageMap f m ≫ ·)
      (hn.trans (universalHom_universalPoint _))).trans (Category.comp_id _)))
  rw [Crystals.pull_comp] at i
  obtain ⟨j⟩ := nonempty_affineComplex_pointPrestack w
  obtain ⟨j'⟩ := nonempty_affineComplex_pointPrestack b
  obtain ⟨d⟩ := nonempty_affineComplex_affineMap (imageMap f m)
  exact nonempty_comp_square j' j d i

end SatakeTheory.Transforms

end
