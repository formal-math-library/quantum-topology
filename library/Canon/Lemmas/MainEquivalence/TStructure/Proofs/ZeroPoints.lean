import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ImageValues
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.UnitFunctions

/-!
# Points at which a map of crystals is zero

The points of a prestack at which a map of crystals is zero are kept by maps of points, and those of
an inverse image are the points whose images are such.  On a prestack with smooth charts over an
algebraically closed field, a function is zero as soon as it is zero at the rational points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.zeroPoints`: the points.
* `SatakeTheory.MainEquivalence.zeroPoints_map_iff`: inverse images.
* `SatakeTheory.MainEquivalence.eq_zero_of_zeroPoints`: functions and rational points.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack LanglandsStatement
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.MainEquivalence

/-- Isomorphic functors are zero at the same maps. -/
theorem map_eq_zero_iff_of_iso {C D : Type*} [Category* C] [Category* D] [Preadditive D]
    {R T : C ⥤ D} (e : R ≅ T) {M N : C} {f : M ⟶ N} : R.map f = 0 ↔ T.map f = 0 := by
  rw [← cancel_epi (e.hom.app M), ← e.hom.naturality, Limits.comp_zero]
  exact ⟨fun h => by rw [h, Limits.zero_comp], fun h => (cancel_mono (e.hom.app N)).1
    (h.trans Limits.zero_comp.symm)⟩

variable {k : Type u} [Field k] [CharZero k] {X Z : ClassicalPrestack k}
  {M N : StableHomotopy (isStableCategory_qcoh X.deRham)}

/-- The points at which a map of crystals is zero. -/
def zeroPoints (f : M ⟶ N) : ObjectProperty X.obj := fun b => (chartRestriction b).map f = 0

variable {f : M ⟶ N}

/-- Maps of points keep them. -/
theorem zeroPoints_of_hom {b c : X.obj} (m : b ⟶ c) (h : zeroPoints f b) : zeroPoints f c := by
  obtain ⟨e⟩ := nonempty_chartRestriction_map_iso m
  exact (map_eq_zero_iff_of_iso e).1 ((congrArg (schemeInverse (pointSpecMap m)).map h).trans
    (Functor.map_zero _ _ _))

/-- They are those of inverse images. -/
theorem zeroPoints_map_iff (F : Z.toBasedCategory ⥤ᵇ X.toBasedCategory) (z : Z.obj) :
    zeroPoints ((hoPull (deRhamMap F)).map f) z ↔ zeroPoints f (F.obj z) := by
  obtain ⟨e⟩ := nonempty_chartRestriction_comp_iso F z
  refine (map_eq_zero_iff_of_iso e).trans ?_
  let r := schemeInverse ((algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj z)).op)
  have : r.IsEquivalence := Joint.isEquivalence_inverse _
  exact r.map_eq_zero_iff

/-- **Functions are determined at rational points.** -/
theorem eq_zero_of_zeroPoints [IsAlgClosed k] (hX : X.HasSmoothCharts)
    {f : End (unitObject X.deRham)}
    (h : ∀ b, Function.Bijective (algebraMap k (X.p.obj b)) → zeroPoints f b) : f = 0 := by
  obtain ⟨Λ, a, ha, hp, hc⟩ := hX.exists_isDomain
  have := fun i => (ha i).1
  have := fun i => (ha i).2
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  refine eq_zero_of_chartModule_map a hp hc
    (fun i _ hd => isZero_chartModule_unitObject (a i) hd.ne')
    (fun i _ hd => isZero_chartModule_unitObject (a i) hd.ne) fun i => ?_
  obtain ⟨χ, hχ⟩ := exists_valuePoints (a i)
  obtain ⟨t⟩ := Algebra.nonempty_algHom_of_finiteType k (X.p.obj (a i))
  obtain ⟨b, m, hm⟩ := X.exists_lift (a i) (S := .of k k) (CommAlgCat.ofHom t)
  have hb : Function.Bijective (algebraMap k (X.p.obj b)) := by
    rw [IsHomLift.codomain_eq X.p (CommAlgCat.ofHom t) m]
    exact Function.bijective_id
  have : Nontrivial (X.p.obj b) := hb.1.nontrivial
  have hf : χ f = 0 := injective_smul_id b
    ((valuePoints_of_hom m hχ f).symm.trans ((h b hb).trans (zero_smul k _).symm))
  change (DerivedCategory.homologyFunctor _ 0).map
    ((toComplex (a i)).map ((chartRestriction (a i)).map f)) = 0
  rw [hχ f, hf, zero_smul, Functor.map_zero, Functor.map_zero]

/-- Constant functions are zero if they are so at a point. -/
theorem _root_.SatakeTheory.HasConstantFunctions.eq_zero_of_zeroPoints
    (h : HasConstantFunctions X.deRham) {E : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hE : E = unitObject X.deRham) {f : End E} {b : X.obj} [Nontrivial (X.p.obj b)]
    (hf : zeroPoints f b) : f = 0 := by
  obtain ⟨c, rfl⟩ := h.exists_eq_smul hE f
  subst hE
  have hc : c = 0 := injective_smul_id b ((((chartRestriction b).map_smul _ _).trans
    (congrArg (c • ·) ((chartRestriction b).map_id _))).symm.trans (hf.trans (zero_smul k _).symm))
  rw [hc, zero_smul]

end SatakeTheory.MainEquivalence

end
