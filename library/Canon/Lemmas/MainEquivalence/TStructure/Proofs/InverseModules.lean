import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ModificationImage

/-!
# Modules of inverse images of crystals

The modules over the operators of the inverse image of a crystal at a point are those of the
crystal at the image of the point.

## Main results

* `SatakeTheory.MainEquivalence.isZero_chartModule_hoPull`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (deRhamMap pointSpec pointFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {W W' : ClassicalPrestack k}

/-- The cohomology of a crystal at a point may be read over an equal algebra. -/
theorem isZero_homology_pointFunctor {c : W.obj} [Algebra.Smooth k (W.p.obj c)]
    {A : CommAlgCat.{u} k} (h : W.p.obj c = A) [Algebra.Smooth k A]
    (M : StableHomotopy (isStableCategory_qcoh W.deRham)) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj ((moduleCrystal k A).inv.obj
      ((hoPull (deRhamMap (pointFunctor W ((algSpec (.of k)).map (eqToHom h.symm).op)))).obj M))) ↔
        IsZero ((chartModule c).obj (M⟦n⟧)) := by
  subst h
  have key : ∀ e : pointSpec c ⟶ pointSpec c, e = 𝟙 _ → ∀ [IsIso e],
      hoPull (deRhamMap (pointFunctor W e)) = chartRestriction c := by
    rintro _ rfl _
    rfl
  rw [key _ ((congrArg (algSpec (.of k)).map (congrArg Quiver.Hom.op (eqToHom_refl _ rfl))).trans
    ((algSpec (.of k)).map_id _))]
  obtain ⟨i⟩ := nonempty_chartModule_shift_iso c M n
  exact ⟨fun h => h.of_iso i, fun h => h.of_iso i.symm⟩

/-- **The modules of the inverse image of a crystal** at a point are zero exactly when those of the
crystal at the image of the point are. -/
theorem isZero_chartModule_hoPull (F : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) (b : W'.obj)
    [Algebra.Smooth k (W'.p.obj b)] [Algebra.Smooth k (W.p.obj (F.obj b))]
    (M : StableHomotopy (isStableCategory_qcoh W.deRham)) (d : ℤ) :
    IsZero ((chartModule b).obj (((hoPull (deRhamMap F)).obj M)⟦d⟧)) ↔
      IsZero ((chartModule (F.obj b)).obj (M⟦d⟧)) := by
  refine Iff.trans ?_ (isZero_homology_pointFunctor (F.w_obj b) M d)
  obtain ⟨i⟩ := nonempty_chartRestriction_iso F b
    ((algSpec (.of k)).map (eqToHom (F.w_obj b).symm).op) (by
      rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl]
      exact (algSpec (.of k)).map_id _)
  obtain ⟨j⟩ := nonempty_chartModule_shift_iso b ((hoPull (deRhamMap F)).obj M) d
  let e := j ≪≫ (DerivedCategory.homologyFunctor _ d).mapIso ((toComplex b).mapIso (i.app M))
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

end SatakeTheory.MainEquivalence

end
