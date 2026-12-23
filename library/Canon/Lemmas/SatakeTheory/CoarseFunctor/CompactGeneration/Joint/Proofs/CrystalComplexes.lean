import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.Restriction
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Crystals

/-!
# The complexes of modules over the operators of a crystal on a prestack

A crystal on a prestack in groupoids gives a complex of modules over the operators at each point
with a smooth algebra, and the complexes at the points are derived inverse images of each other.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_complexes`: the complexes of a crystal.
* `SatakeTheory.CoarseFunctor.Joint.eq_zero_of_subsingleton`: maps between complexes and crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits Simplicial SSet
open ZeroObject
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

/-- Complexes of modules over the zero ring are zero in the derived category. -/
theorem isZero_of_subsingleton {D : Type u} [Ring D] [Subsingleton D]
    [HasDerivedCategory.{u} (ModuleCat.{u} D)] (X : DerivedCategory (ModuleCat.{u} D)) :
    IsZero X := by
  let K := DerivedCategory.Q.objPreimage X
  refine ((DerivedCategory.isZero_Q_obj_iff_exactAt K).2 fun i => ?_).of_iso
    (DerivedCategory.Q.objObjPreimageIso X).symm
  have := Module.subsingleton D (K.X i)
  exact ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton (K.X i))

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Affine

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  {K : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}

/-- Without maps between crystals there are none between the complexes. -/
theorem eq_zero_of_subsingleton {S : DerivedCategory (ModuleCat.{u} (differentialOperators k R))}
    {Y : AlgSheaves (deRhamSpec k) R} (e : (crystal k R).obj K ≅ Y)
    (h : ∀ r : ℤ, Subsingleton ((crystal k R).obj (S⟦r⟧) ⟶ Y)) {r : ℤ} (f : S ⟶ K⟦r⟧) :
    f = 0 := by
  have := h (-r)
  refine (shiftFunctor _ (-r)).map_injective
    ((cancel_mono ((shiftFunctorCompIsoId _ r (-r) (add_neg_cancel r)).hom.app K)).1 ?_)
  exact (crystal k R).map_injective ((cancel_mono e.hom).1 (Subsingleton.elim _ _))

/-- The crystal of a zero complex is zero. -/
theorem isZero_crystal (hK : IsZero K) : IsZero ((crystal k R).obj K) :=
  let i := hK.isInitial.isInitialObj (crystal k R)
  let t := hK.isTerminal.isTerminalObj (crystal k R)
  ⟨fun _ => ⟨⟨⟨i.to _⟩, fun _ => i.hom_ext _ _⟩⟩, fun _ => ⟨⟨⟨t.from _⟩, fun _ => t.hom_ext _ _⟩⟩⟩

end Affine

/-- **The complexes of modules over the operators of a crystal** at the points with smooth
algebras. -/
theorem exists_complexes (X : ClassicalPrestack k) (x : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) :
    ∃ K : ∀ z : X.obj, DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj z))),
      (∀ z [Algebra.Smooth k (X.p.obj z)],
        Nonempty ((crystal k (X.p.obj z)).obj (K z) ≅ hoObj ((pointRestriction X z).app _ x))) ∧
      ∀ {z z' : X.obj} (g : z ⟶ z') [Algebra.Smooth k (X.p.obj z)]
        [Algebra.Smooth k (X.p.obj z')],
        Nonempty ((derivedPullback (X.p.map g).hom).obj (K z) ≅ K z') := by
  have h (z : X.obj) :
      ∃ K : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj z))),
        ∀ [Algebra.Smooth k (X.p.obj z)],
          Nonempty ((crystal k (X.p.obj z)).obj K ≅ hoObj ((pointRestriction X z).app _ x)) := by
    by_cases hz : Algebra.Smooth k (X.p.obj z)
    · exact ⟨(crystal k (X.p.obj z)).objPreimage (hoObj ((pointRestriction X z).app _ x)),
        fun {_} => ⟨(crystal k (X.p.obj z)).objObjPreimageIso _⟩⟩
    · exact ⟨0, fun {h} => (hz h).elim⟩
  choose K hK using h
  refine ⟨K, fun z _ => hK z, fun {z z'} g _ _ => ?_⟩
  obtain ⟨e⟩ := hK z
  obtain ⟨e'⟩ := hK z'
  obtain ⟨i⟩ := nonempty_iso_pointRestriction g x
  exact ⟨(crystal k (X.p.obj z')).preimageIso
    ((derivedPullbackCompCrystal (X.p.map g).hom).app (K z) ≪≫
      (algHomPullback (deRhamSpec k) (X.p.map g).hom).mapIso e ≪≫ i ≪≫ e'.symm)⟩

end SatakeTheory.CoarseFunctor.Joint

end
