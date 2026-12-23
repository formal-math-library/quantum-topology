import Canon.Lemmas.SatakeTheory.Tori.Fibres.ModuleValue

/-!
# Labels on the spectral side are changed by pullback

Quasi-coherent sheaves on local systems with a tuple of points are the fibre of the spectral family
over the module with as many labels.  Transport along a map of labels is pullback of sheaves along
the map of tuples.

## Main results

* `SatakeTheory.carries_labelPullback`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad LanglandsTheory.ModuleLabels LanglandsTheory.SpectralFibration

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n m : ℕ} (f : HeckeActionOperad.moduleObject.{u + 1} n ⟶ HeckeActionOperad.moduleObject m)

/-- **Transport along a map of labels is pullback of sheaves** along the map of tuples. -/
theorem carries_labelPullback {K : SSet.{u + 1}}
    {M : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1})}
    {N : K ⟶ (Prestack.QCoh (localSystemsWithTuples X W (ULift.{u} (Fin m))) : SSet.{u + 1})}
    (e : AreNaturallyEquivalent
      (M ≫ Prestack.underlyingPullback (tupleChange X W (moduleLabelMap f))) N) :
    Carries (spectralFamily.proj X W) f (M ≫ fromTupleSheaves X W n)
      (N ≫ fromTupleSheaves X W m) := by
  obtain ⟨R, hR, hRv⟩ := exists_moduleSections X W n
  refine carries_forgetting (a := M ≫ R) (M := M) ?_ ?_ rfl (fun a => Fin.elim0 a) e
  · refine (Category.assoc _ _ _).trans (congrArg (M ≫ ·) (hRv.trans ?_))
    rw! [← moduleTuples_labelIdentity X W n]
    rfl
  · rw [← hR]
    exact (Category.assoc _ _ _).trans ((congrArg (M ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (R ≫ ·) (Subcomplex.lift_ι _ _)))).trans (Category.assoc _ _ _).symm)

end SatakeTheory

end
