import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.TensorAdjunction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorProducts

/-!
# Colimits and the action of a colour on the spectral side

A Hecke colour acts on quasi-coherent sheaves on local systems with a tuple of points by the tensor
product with the pullback of its sheaf, which preserves colimits in both sheaves.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.preservesColimitsInEachVariable_spectralFamily`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.SpectralFibration (isCoCartesianFibration_spectralFamily)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- **On the spectral side a colour acts by a functor of its sheaf and the module** that preserves
small colimits in both. -/
theorem preservesColimitsInEachVariable_spectralFamily
    {g : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (localSystemsWithTuples X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (spectralFamily.proj X W)
        (nerveEquiv.symm (ModuleFibre.withModule (wholeObj.{u} n) (n + 1)))}
    (hg : IsPair (spectralFamily.keepColours_proj X W)
      (ModuleFibre.forgetColours (wholeObj n) (n + 1)) (fst _ _ ≫ fromSpreadSheaves X W n)
        (snd _ _ ≫ fromTupleSheaves X W (n + 1)) g)
    {b} (hb : Carries (spectralFamily.proj X W) (ModuleFibre.colourAction n id) g b) :
    PreservesColimitsInEachVariable.{u} b := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  let Y := localSystemsWithTuples X W (Labels.{u} n)
  let φ := underlyingPullback (restrictToPoints X W (id : Fin (n + 1) → Fin (n + 1)))
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) Y)
  have hE := isEquivalence_fromTupleSheaves X W (n + 1)
  have := hE.1
  have := hE.2.1
  have e {A B C : SSet.{u + 1}} (φ : A ⟶ B) : φ ▷ C = lift (fst A C ≫ φ) (snd A C) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have hφ := ((preservesColimitsInEachVariable_qcoh_of_field _ Y hT).whiskerRight_comp
    (preservesSmallColimits_underlyingPullback_field _ : SSet.PreservesSmallColimits.{u} φ)).comp
      hE.preservesSmallColimits
  rw [e φ] at hφ
  obtain ⟨x, pr, t, h⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_refl (lift (fst _ _ ≫ φ) (snd _ _) ≫ T))
  have key := (carries_colourAction hg h).unique (isCoCartesianFibration_spectralFamily X W) hb
  exact ⟨fun y => (preservesSmallColimits_iff_of_areNaturallyEquivalent
      (key.comp_left _)).1 (hφ.1 y),
    fun x => (preservesSmallColimits_iff_of_areNaturallyEquivalent (key.comp_left _)).1 (hφ.2 x)⟩

end SatakeTheory

end
