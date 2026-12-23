import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.BaseChange.Proofs.BundleComonad
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Comonadic.Proofs.GmUnitSplitting
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.TimesGmFrames

/-!
# The comonad of the atlas `W ⟶ W × B𝔾ₘ` splits

Pullback of D-modules from `W × B𝔾ₘ` to `W`, followed by pushforward back and pullback again, is
naturally the sum of the identity and the desuspension: the counit is pointwise a split
epimorphism with kernel the shift by minus one.  This is the atlas of a trivial bundle whose fibre
is the de Rham prestack of the multiplicative group.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10; Lurie, *Higher algebra*, 4.7.3.

## Main results

* `LanglandsSpectral.exists_splitting_counit_schemeToTimesGm`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry SSet
open Simplicial InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry
  ClassicalLanglands
open InfinityCat.SymmetricMonoidalInfinityCategory DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]

/-- **The comonad of the atlas of `W × B𝔾ₘ` is the identity plus the desuspension**, on homotopy
categories, for every right adjoint of pullback. -/
theorem exists_splitting_counit_schemeToTimesGm (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (W : Over (AlgebraicGeometry.Spec (CommRingCat.of k)))
    {g : hoFunctor.obj (QCoh (schemePrestack W).deRham : SSet.{u + 1}) ⥤
      hoFunctor.obj (QCoh (schemeTimesGm W).deRham : SSet.{u + 1})}
    (adj : (hoFunctor.map (ClassicalPrestack.dmodPullback (schemeToTimesGm W))).toFunctor ⊣ g) :
    letI := hoPreadditive (isStableCategory_qcoh (schemePrestack W).deRham)
    letI := suspensionHasShift (isStableCategory_qcoh (schemePrestack W).deRham)
    ∃ (ι : shiftFunctor (hoFunctor.obj (QCoh (schemePrestack W).deRham : SSet.{u + 1})) (-1 : ℤ) ⟶
        g ⋙ (hoFunctor.map (ClassicalPrestack.dmodPullback (schemeToTimesGm W))).toFunctor)
      (w : ∀ x, ι.app x ≫ adj.counit.app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  let Y := (schemePrestack W).deRham
  have hY : IsStableCategory (underlyingSSet (qcohMonoidal hq Y)) := isStableCategory_qcoh Y
  have h₀ : IsStableCategory (underlyingSSet (qcohMonoidal hq (Prestack.point k))) :=
    isStableCategory_qcoh (Prestack.point k)
  have := hY.quasicategory
  have := h₀.quasicategory
  let _ : Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) := hoPreadditive hY
  let _ : HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) ℤ := suspensionHasShift hY
  have := hasZeroObject_hoFunctor hY.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hY n
  let φ := suspensionShiftIso hY
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hq Y))) :=
    cofiberPretriangulated hY φ
  let _ : Preadditive (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))) :=
    hoPreadditive h₀
  let _ : HasShift (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))) ℤ :=
    suspensionHasShift h₀
  have := hasZeroObject_hoFunctor h₀.exists_zero
  have : ∀ n : ℤ,
      (shiftFunctor (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k))))
        n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor h₀ n
  let φ₀ := suspensionShiftIso h₀
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet (qcohMonoidal hq (Prestack.point k)))) :=
    cofiberPretriangulated h₀ φ₀
  obtain ⟨B, P, Z, π, hπ, pr, i, vB, r, a, c, hpr, hu, hvB, hsq, hA, hC, hloc, hi, hr⟩ :=
    exists_timesGmFrames W
  obtain ⟨Gq, ⟨adjq⟩, hGq⟩ := exists_pushforward_deRhamGm k hq
  obtain ⟨adjq'⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨adjq⟩
  exact exists_splitting_counit_of_bundle hq hπ hpr hu hvB hsq hA hC hloc hi hr adjq hGq φ₀
    (fun _ => Iff.rfl) φ (fun _ => Iff.rfl) (nonempty_iso_unit_structureSheaf k hq) rfl
    (TwoCells.homotopyAdjunction adjq')
    (exists_splitting_unit_deRhamGm k hq φ₀ (fun _ => Iff.rfl) rfl
      (TwoCells.homotopyAdjunction adjq'))
    rfl adj

end SatakeTheory.RankOne.LanglandsSpectral

end
