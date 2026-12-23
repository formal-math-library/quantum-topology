import Canon.Lemmas.Supplements.TheorySpaces.CoconnectiveLevel
import Canon.Lemmas.Supplements.TheorySpaces.FamilyComponents
import Canon.Lemmas.Supplements.TheorySpaces.InfiniteLoopSpace
import Canon.Lemmas.Supplements.TheorySpaces.PeriodsMap
import Canon.Lemmas.Supplements.TheorySpaces.SignCohomology

/-!
# Families of theories over the classifying space of `ℤ/2`

The classifying space of `ℤ/2` has no integral cohomology in degree one. So all maps from it to the
space of maps from a sphere spectrum to `ΣIℤ(1)` are homotopic: the homotopy groups of `ΣIℤ(1)` in
degrees at least zero are those of the Eilenberg–MacLane spectrum of `ℤ` in degree one.

## Main definitions

* `Supplements.TheorySpaces.cocyclesFromOne A`: the Eilenberg–MacLane spectrum of `A` in degree
  one, made of cocycles.

## Main results

* `Supplements.TheorySpaces.subsingleton_classes_suspension_andersonDual`: spectra without maps to
  `ΣIℤ(1)`.
* `Supplements.TheorySpaces.subsingleton_families_sphere`: families over the classifying space.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HigherCat SSet
open CobordismProgram FurtherNotions.TheorySpaces FurtherNotions.CharacterDual
open SequentialSpectrum FurtherTheory.FreeSuspension
open FoundationalLemmas.EilenbergMacLaneSpectrum (spectrumOf)

noncomputable section

namespace Supplements.TheorySpaces

section Cocycles

variable (A : Type) [AddCommGroup A]

/-- The spectrum of the spaces of cocycles from degree one on. -/
def cocyclesFromOne : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (fun n => cocycleSpace A (n + 1)) (fun n => cocycleSpace.base A (n + 1))
    (fun n => cocycleSpace.σ A (n + 1)) (fun _ => cocycleSpace.base_whiskerRight_σ)
    (fun _ => cocycleSpace.whiskerLeft_boundary_σ)

/-- It is an Ω-spectrum. -/
theorem isOmegaSpectrum_cocyclesFromOne : SSet.Spectrum.IsOmegaSpectrum (cocyclesFromOne A) :=
  fun n => ⟨cocycleSpace.kanComplex A _, cocycleSpace.isWeakEquivalence_adjoint A (n + 1)⟩

/-- Its only homotopy group is `A`, in degree one. -/
theorem isConcentrated_cocyclesFromOne :
    IsConcentrated A 1 (spectrumRealisation.obj (cocyclesFromOne A)) where
  nonempty_equiv := by
    let e : (spectrumRealisation.obj (cocyclesFromOne A)).homotopyGroup 1 ≃*
        (spectrumOf A).homotopyGroup 0 :=
      SequentialSpectrum.stageShift 1 0 1
        (fun j => (spectrumOf A).castLevel (k := (-(1 : ℤ)).toNat + 2 + j + 1)
          (k' := (-(0 : ℤ)).toNat + 2 + (1 + j)) (by omega) (by omega))
        (fun j x => ((spectrumOf A).suspensionHom_castLevel (k := (-(1 : ℤ)).toNat + 2 + j + 1)
          (k' := (-(0 : ℤ)).toNat + 2 + (1 + j)) (m' := (0 : ℤ).toNat + 2 + (1 + j))
          (by omega) (by omega) x).symm)
    exact ⟨e.trans (classEquiv A).symm⟩
  subsingleton k hk := by
    have key (z : (spectrumRealisation.obj (cocyclesFromOne A)).homotopyGroup k) : z = 1 := by
      obtain ⟨j, x, rfl⟩ := SequentialSpectrum.exists_homotopyGroupOf k z
      have := FoundationalLemmas.EilenbergMacLaneSpectrum.subsingleton_level A
        (p := k.toNat + 2 + j) (q := (-k).toNat + 2 + j + 1) (by omega) (by omega)
      rw [Subsingleton.elim (α := HomotopyGroup (Fin (k.toNat + 2 + j)) ((spectrumOf A).space
        ((-k).toNat + 2 + j + 1)) ((spectrumOf A).base _)) x 1]
      exact map_one _
    exact ⟨fun x y => (key x).trans (key y).symm⟩

end Cocycles

/-- Maps from a suspension spectrum to a coconnective spectrum are zero. -/
theorem subsingleton_classes_of_coconnective (K : SSet.{0}) {W : SequentialSpectrum.{0}}
    (hW : ∀ k : ℕ, Subsingleton (W.homotopyGroup k)) :
    Subsingleton (HomotopyClasses (suspensionSpectrum (Plus K) (.inr .unit)) W) := by
  have hL := coherentMapsSpace.kanComplex_simplicialStabilisation W
  have : SSet.KanComplex (infiniteLoop W) := coherentMapsSpace.kanComplex hL _
  have hw : HigherCat.IsWeakEquivalence (toUnit (infiniteLoop W)) :=
    (congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mp
      ((isWeakEquivalence_evalLevel hL 0).comp (isWeakEquivalence_toUnit_level hW))
  have : Subsingleton (HomotopyClass K (𝟙_ SSet.{0})) := ⟨fun c d => by
    obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective d
    exact congrArg HomotopyClass.mk (toUnit_unique f g)⟩
  have := (bijective_postcomp_of_isWeakEquivalence (K := K) hw).1.subsingleton
  exact (classesEquiv K W).symm.subsingleton

/-- **Spectra without maps to `ΣIℤ(1)`**: those without maps to the coconnective spectra and to the
Eilenberg–MacLane spectrum of `ℤ` in degree one. -/
theorem subsingleton_classes_suspension_andersonDual {Z X : SequentialSpectrum.{0}}
    (hX : IsConcentrated ℤ 1 X) (h : Subsingleton (HomotopyClasses Z X))
    (h' : ∀ W : SequentialSpectrum.{0}, (∀ k : ℕ, Subsingleton (W.homotopyGroup k)) →
      Subsingleton (HomotopyClasses Z W)) :
    Subsingleton (HomotopyClasses Z andersonDual.suspension) := by
  have hC : IsConcentrated ℤ 0 X.loop := IsConcentrated.loop (a := 0) hX
  obtain ⟨B, b, t, hb, ht⟩ := exists_periodsMap hC
  let s := suspensionMap (suspensionMap t)
  have hF := h' (fiber s) fun k => ht.suspension.suspension.subsingleton_fiber k.cast_nonneg
  let g : B.suspension ⟶ X := suspensionMap b ≫ X.loopCounit
  have : IsIso (toHomotopyCategory.map g) := (weakEquivalences_iff_isIso g).1
    (weakEquivalences.comp_mem _ _ (weakEquivalences_suspensionMap b hb)
      X.weakEquivalences_loopCounit)
  have h₀ (v : HomotopyClasses Z B.suspension.suspension.loop) : v = 0 :=
    (cancel_mono (inv (toHomotopyCategory.map B.suspension.loopUnit) ≫
      toHomotopyCategory.map g)).1 (Subsingleton.elim (α := HomotopyClasses Z X) _ _)
  have key (u : HomotopyClasses Z andersonDual.suspension) : u = 0 := by
    obtain ⟨v, hv⟩ := exists_comp_map_loopMap_eq (f := s)
      (u ≫ toHomotopyCategory.map andersonDual.suspension.loopUnit) (Subsingleton.elim _ _)
    refine (cancel_mono (toHomotopyCategory.map andersonDual.suspension.loopUnit)).1 ?_
    rw [← hv, h₀ v]
    exact Limits.zero_comp.trans Limits.zero_comp.symm
  exact ⟨fun u v => (key u).trans (key v).symm⟩

/-- **Families over the classifying space of `ℤ/2`** of maps from a sphere spectrum to `ΣIℤ(1)` are
homotopic. -/
theorem subsingleton_families_sphere {P : SequentialSpectrum.{0}}
    (hP : Nonempty (toHomotopyCategory.obj P ≅ toHomotopyCategory.obj sphereSpectrum)) :
    Subsingleton (SSet.π₀ ((ihom (nerve (SingleObj ℤˣ))).obj
      (spectrumMaps P (SequentialSpectrum.suspension^[1] andersonDual)))) := by
  let K := nerve (SingleObj ℤˣ)
  obtain ⟨e⟩ := nonempty_equiv_homotopyClass (isOmegaSpectrum_cocyclesFromOne ℤ) K
  have h₁ : Subsingleton (HomotopyClass K ((cocyclesFromOne ℤ).X 0)) := ⟨fun c d => by
    obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective d
    exact congrArg HomotopyClass.mk (subsingleton_hom_cocycleSpace_one.elim f g)⟩
  have h₂ := subsingleton_classes_suspension_andersonDual (isConcentrated_cocyclesFromOne ℤ)
    e.subsingleton fun W hW => subsingleton_classes_of_coconnective K hW
  have h₃ := (classesEquiv K andersonDual.suspension).subsingleton
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_infiniteLoop hP andersonDual.suspension
  have hL := coherentMapsSpace.kanComplex_simplicialStabilisation andersonDual.suspension
  have : SSet.KanComplex (infiniteLoop andersonDual.suspension) := coherentMapsSpace.kanComplex hL _
  have : SSet.KanComplex (spectrumMaps P andersonDual.suspension) :=
    coherentMapsSpace.kanComplex hL _
  have : Subsingleton (HomotopyClass K (spectrumMaps P (suspension^[1] andersonDual))) :=
    (bijective_postcomp_of_isWeakEquivalence (K := K) hf).1.subsingleton
  exact bijective_toComponent.2.subsingleton

end Supplements.TheorySpaces
