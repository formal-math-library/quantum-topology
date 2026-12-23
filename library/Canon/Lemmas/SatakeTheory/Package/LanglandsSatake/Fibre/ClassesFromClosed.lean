import Canon.Lemmas.SatakeTheory.ExtensionByZero.InverseImage
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.CompactDeRham.SupportedPart
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Classes supported on a closed subset

For a closed subset `T` let `O_T` be the extension by zero of the restriction of a sheaf of modules
`O` to `T`. A class in `Ext^m(O, M)` comes from `Ext^m(O_T, M)`, the extensions with support in `T`,
exactly if its map in the derived category factors through a complex that vanishes on the complement
of `T`.

## Main results

* `LanglandsSatake.mem_classesOutside_compl_iff`
-/

noncomputable section

universe u

open CategoryTheory Abelian TopologicalSpace SheafOfModules ClassicalLanglands LanglandsStatement
  DerivedCategory

namespace SatakePackage.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

/-- **The classes supported outside the complement of a closed subset `T` are those that come from
extensions of `O_T`.** -/
theorem mem_classesOutside_compl_iff {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {O M : SheafOfModules.{u} R} {m : ℕ}
    {T : Set X} (hT : IsClosed T) (a : Ext O M m) :
    a ∈ classesOutside ⟨Tᶜ, hT.isOpen_compl⟩ O M m ↔
      ∃ b : Ext ((extendByZero hT.isLocallyClosed).obj O) M m,
        (Ext.mk₀ (restrictToClosed O hT)).comp b (zero_add m) = a := by
  have hU : (⟨Tᶜ, hT.isOpen_compl⟩ : Opens X) = exteriorOpens T :=
    Opens.ext (congrArg (·ᶜ) hT.closure_eq.symm)
  constructor
  · rw [hU]
    rintro ⟨N, u, v, hN, huv⟩
    refine Ext.contravariant_sequence_exact₂ (shortExact_restrictToClosed hT O) M a ?_
    ext
    have : IsIso (sectionsSupportedInι (sectionsSupportedIn O (exteriorOpens T)) (exteriorOpens T)) :=
      isIso_sectionsSupportedInι_self _ O le_rfl
    have h := SatakeTheory.leftOrthogonal_supportOutside (R := R) (exteriorOpens T)
      (N := sectionsSupportedIn O (exteriorOpens T)) 0
      ((singleFunctor _ 0).map (sectionsSupportedInι O (exteriorOpens T)) ≫ u) hN
    rw [Ext.comp_hom, Ext.mk₀_hom, Ext.zero_hom, ShiftedHom.mk₀_comp, ← huv, ← Category.assoc]
    exact (congrArg (· ≫ v) h).trans Limits.zero_comp
  · rintro ⟨b, rfl⟩
    refine ⟨(singleFunctor _ 0).obj ((extendByZero hT.isLocallyClosed).obj O),
      (singleFunctor _ 0).map (restrictToClosed O hT), b.hom, ?_, ?_⟩
    · exact supportOutside_single_of_isZero_stalkAb (R := R) (U := ⟨Tᶜ, hT.isOpen_compl⟩)
        (M := (extendByZero hT.isLocallyClosed).obj O)
        fun x hx => isZero_stalkAb_extendByZero hT.isLocallyClosed O hx
    · rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]

end SatakePackage.LanglandsSatake

end
