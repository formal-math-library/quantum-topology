import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullback
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.PointValue

/-!
# The complex of the structure sheaf

The complex of the structure sheaf of a prestack at a smooth point is the inverse image of the free
module over the operators of the ground field.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_chartComplex_structureSheaf_iso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)

variable {k : Type u} [Field k] [CharZero k]

/-- Over the ground field the functions are a free module over the operators. -/
theorem DerivedGeometry.nonempty_twistedFunctions_base_iso (ψ : k) :
    Nonempty (twistedFunctions (k := k) ψ ≅
      ModuleCat.of (differentialOperators k k) (differentialOperators k k)) := by
  refine nonempty_twistedFunctions_iso (m := (1 : differentialOperators k k))
    ⟨fun r s h => ?_, fun T => ⟨(T : Module.End k k) 1, Subtype.ext (LinearMap.ext fun r => ?_)⟩⟩
    fun D T h => ?_
  · have := LinearMap.congr_fun (congrArg Subtype.val h) (1 : k)
    simpa using this
  · refine (mul_comm _ _).trans (((T : Module.End k k).map_smul r (1 : k)).symm.trans ?_)
    exact congrArg (T : Module.End k k) (mul_one r)
  · have hD (r : k) : D r = 0 := D.map_algebraMap r
    have hT : T = 0 := Subtype.ext (LinearMap.ext fun r => (h r).trans (hD r))
    rw [hT, hD, map_zero]

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

namespace SatakeTheory.CoarseFunctor.Joint

/-- The structure sheaf of the point is the free module over the operators. -/
theorem nonempty_chartComplex_base_iso :
    haveI : Algebra.Smooth k ((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k)) :=
      inferInstanceAs (Algebra.Smooth k k)
    Nonempty ((chartComplex (X := ClassicalPrestack.base k) (CommAlgCat.of k k)).obj
      (unitObject (ClassicalPrestack.base k).deRham) ≅ (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (differentialOperators k k) (differentialOperators k k))) := by
  have : Algebra.Smooth k ((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k)) :=
    inferInstanceAs (Algebra.Smooth k k)
  obtain ⟨e, he⟩ := exists_isExponentialCrystal (k := k)
  let χ : (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory :=
    ClassicalPrestack.toFunctor (F := forget (CommAlgCat.{u} k))
      (fun R : CommAlgCat.{u} k => (0 : R))
      fun {_ _} f => map_zero ((ClassicalPrestack.base k).p.map f).hom
  have : (ClassicalPrestack.base k).p.IsEquivalence :=
    inferInstanceAs (𝟭 (CommAlgCat.{u} k)).IsEquivalence
  have : Subsingleton Ω[((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k))⁄k] :=
    inferInstanceAs (Subsingleton Ω[k⁄k])
  obtain ⟨a⟩ := he.1.nonempty_iso_structureSheaf
    ((ClassicalPrestack.base k).trivialFibrations_deRham_proj fun R => ⟨R, rfl⟩) χ
  obtain ⟨c⟩ := he.nonempty_chartComplex_iso χ (CommAlgCat.of k k)
    (n := 0) ⟨Fin.elim0, Module.Basis.empty _, fun i => i.elim0⟩
  obtain ⟨d⟩ := nonempty_twistedFunctions_base_iso (k := k) (lineValue χ (CommAlgCat.of k k))
  exact ⟨(chartComplex _).mapIso a.symm ≪≫ c ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso d⟩

/-- **The complex of the structure sheaf** at a point is the inverse image of the free module over
the operators of the ground field. -/
theorem nonempty_chartComplex_structureSheaf_iso {X : ClassicalPrestack k} (w : X.obj)
    [Algebra.Smooth k (X.p.obj w)] :
    Nonempty ((chartComplex w).obj (unitObject X.deRham) ≅
      (derivedPullback (Algebra.ofId k (X.p.obj w))).obj ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (differentialOperators k k) (differentialOperators k k)))) := by
  have : Algebra.Smooth k ((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k)) :=
    inferInstanceAs (Algebra.Smooth k k)
  let g : CommAlgCat.of k k ⟶ X.p.obj w := CommAlgCat.ofHom (Algebra.ofId k (X.p.obj w))
  obtain ⟨i⟩ := nonempty_hoPull_chartComplex_iso (ClassicalPrestack.toFinal X) (x := w)
    (y := CommAlgCat.of k k) g (hφ := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) g)
  obtain ⟨j⟩ := nonempty_chartComplex_base_iso (k := k)
  let f : ((ClassicalPrestack.base k).p.obj (CommAlgCat.of k k)) →ₐ[k] X.p.obj w :=
    Algebra.ofId k (X.p.obj w)
  let b : (chartComplex w).obj (unitObject X.deRham) ≅ (derivedPullback f).obj
      ((chartComplex (X := ClassicalPrestack.base k) (CommAlgCat.of k k)).obj (unitObject _)) :=
    (chartComplex w).mapIso (eqToIso (hoPull_obj_unitObject
      (deRhamMap (ClassicalPrestack.toFinal X))).symm) ≪≫ i.app (unitObject _)
  exact ⟨b ≪≫ (derivedPullback f).mapIso j⟩

end SatakeTheory.CoarseFunctor.Joint

end
