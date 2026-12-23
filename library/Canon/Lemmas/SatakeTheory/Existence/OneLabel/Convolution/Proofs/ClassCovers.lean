import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.CoveredSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Classes of supported crystals on covers of their support

Crystals that are supported in a locus are isomorphic as soon as their pullbacks to a smooth cover
of the locus have one class.

## Main results

* `SatakeTheory.OneLabel.nonempty_crystalPullback_iso_iff`: isomorphisms and classes.
* `SatakeTheory.CoversLocus.nonempty_iso_of_class`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass sheafClass)
open LanglandsTheory.Kashiwara (CutOut)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {S T U : ClassicalPrestack k}

namespace OneLabel

/-- Classes of crystals pull back along composites. -/
theorem pullbackClass_deRhamMap_comp (F : S.toBasedCategory ⥤ᵇ T.toBasedCategory)
    (G : T.toBasedCategory ⥤ᵇ U.toBasedCategory) (c : SheafClasses U.deRham) :
    pullbackClass (deRhamMap (F.comp G)) c =
      pullbackClass (deRhamMap F) (pullbackClass (deRhamMap G) c) := by
  rw [LanglandsTheory.Hecke.deRhamMap_comp, Prestack.pullbackClass_pullbackClass]

/-- Pullbacks of crystals are isomorphic when their classes agree. -/
theorem nonempty_crystalPullback_iso_iff {F : S.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {G : S.toBasedCategory ⥤ᵇ U.toBasedCategory} {M : Crystals T} {N : Crystals U} :
    Nonempty ((crystalPullback F).obj M ≅ (crystalPullback G).obj N) ↔
      pullbackClass (deRhamMap F) (sheafClass M.as.as) =
        pullbackClass (deRhamMap G) (sheafClass N.as.as) := by
  have h₁ := Prestack.pullbackClass_sheafClass (deRhamMap F) M.as.as
  have h₂ := Prestack.pullbackClass_sheafClass (deRhamMap G) N.as.as
  refine Iff.trans ?_ (iff_of_eq (congrArg₂ (· = ·) h₁.symm h₂.symm))
  exact Prestack.sheafClass_eq_iff.symm

/-- Pullbacks of crystals vanish over points with images where these do. -/
theorem zeroOver_crystalPullback {F : S.toBasedCategory ⥤ᵇ T.toBasedCategory} {O : Set T.obj}
    {O' : Set S.obj} (hO : ∀ x ∈ O', F.obj x ∈ O) {M : Crystals T} (hM : ZeroOver O M) :
    ZeroOver O' ((crystalPullback F).obj M) := fun y hy n =>
  (homologyVanishes_crystalPullback_iff F M y n).2 (hM _ (by
    rw [LanglandsTheory.classicalPointAt_dgPointsMap]
    exact hO _ hy) n)

end OneLabel

open OneLabel

/-- **Supported crystals with one class on a smooth cover of the locus** are isomorphic. -/
theorem CoversLocus.nonempty_iso_of_class {Φ : S.toBasedCategory ⥤ᵇ T.toBasedCategory}
    {Z O : Set T.obj} (hΦ : CoversLocus Φ Z)
    (hff : ∀ a b, Function.Bijective (Φ.map : (a ⟶ b) → _)) (hcut : CutOut T Z O)
    {M N : Crystals T} (hM : ZeroOver O M) (hN : ZeroOver O N)
    (h : pullbackClass (deRhamMap Φ) (sheafClass M.as.as) =
      pullbackClass (deRhamMap Φ) (sheafClass N.as.as)) : Nonempty (M ≅ N) := by
  obtain ⟨e⟩ := nonempty_crystalPullback_iso_iff.2 h
  exact LanglandsTheory.Kashiwara.nonempty_iso_of_bijective_map (crystalPullback Φ)
    (fun X => hΦ.bijective_hoPullback_map (fun a b _ => hff a b) hcut (mem_zeroCrystals_iff.2 hM))
    (fun X => hΦ.bijective_hoPullback_map (fun a b _ => hff a b) hcut (mem_zeroCrystals_iff.2 hN)) e

end SatakeTheory

end
