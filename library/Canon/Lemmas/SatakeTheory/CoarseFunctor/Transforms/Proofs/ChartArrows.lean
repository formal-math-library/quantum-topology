import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.AffineCohomology

/-!
# Arrows to inverse images of crystals on charts

The complex of modules over the operators of the inverse image of a crystal at a point with a smooth
algebra is the derived inverse image of its complex on a chart. So the arrows to it are those of the
restrictions of crystals.

## Main results

* `SatakeTheory.Transforms.nonempty_map_comp_chartComplex`: the complex.
* `SatakeTheory.Transforms.forall_eq_zero_iff_chartRestriction`: arrows.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartComplex chartRestriction derivedPullback toComplex)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X Y : ClassicalPrestack k} (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) {b : Y.obj} {w : X.obj}
  [Algebra.Smooth k (Y.p.obj b)] [Algebra.Smooth k (X.p.obj w)] (m : b ⟶ f.obj w)

/-- **The complexes of inverse images** at a point are derived inverse images. -/
theorem nonempty_map_comp_chartComplex : Nonempty (chartComplex b ⋙
    derivedPullback (imageMap f m).hom ≅ StableHomotopy.map (isStableCategory_qcoh _)
      (isStableCategory_qcoh _) (underlyingPullback (deRhamMap f)) ⋙ chartComplex w) := by
  obtain ⟨i⟩ := nonempty_chartComplex_pull f m
  have e {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)] :
      chartComplex w ≅ Crystals.ofStable X ⋙ Crystals.toStable X ⋙ chartComplex w :=
    (Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight (Crystals.ofStable X).asEquivalence.unitIso _
  exact nonempty_comp_square (e b) (e w) i
    (InfinityCat.Operators.underlyingToColoursIso
      (LanglandsSpectral.isSymmetricMonoidalFunctor_pullback (deRhamMap f))).symm

/-- The complex of the inverse image of a crystal. -/
theorem nonempty_chartComplex_map_iso (K : StableHomotopy (isStableCategory_qcoh Y.deRham)) :
    Nonempty ((derivedPullback (imageMap f m).hom).obj ((chartComplex b).obj K) ≅
      (chartComplex w).obj ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (deRhamMap f))).obj K)) :=
  (nonempty_map_comp_chartComplex f m).map fun d => d.app K

/-- **Arrows to an inverse image** are those of the restrictions to a point. -/
theorem forall_eq_zero_iff_chartRestriction {V : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {K : StableHomotopy (isStableCategory_qcoh Y.deRham)}
    {E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w)))}
    (i : (chartComplex w).obj V ≅ E) (j : ℤ) :
    (∀ φ : (chartRestriction w).obj V ⟶ ((chartRestriction w).obj
      ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (deRhamMap f))).obj K))⟦j⟧, φ = 0) ↔
      ∀ φ : E ⟶ ((derivedPullback (imageMap f m).hom).obj ((chartComplex b).obj K))⟦j⟧, φ = 0 := by
  obtain ⟨d⟩ := nonempty_chartComplex_map_iso f m K
  obtain ⟨s⟩ := Joint.nonempty_toComplex_shift_iso w ((chartRestriction w).obj
    ((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
        (underlyingPullback (deRhamMap f))).obj K)) j
  rw [← subsingleton_iff_forall_eq, ← subsingleton_iff_forall_eq]
  exact (Functor.FullyFaithful.ofFullyFaithful (toComplex w)).homEquiv.subsingleton_congr.trans
    (i.homCongr (s ≪≫ (shiftFunctor _ j).mapIso d.symm)).subsingleton_congr

end SatakeTheory.Transforms

end
