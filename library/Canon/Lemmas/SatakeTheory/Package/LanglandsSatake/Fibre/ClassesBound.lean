import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.StructureModuleGeneration

/-!
# De Rham classes live in bounded degrees

On a smooth quasi-compact separated scheme over a field of characteristic zero the classes
`Ext^n(O_X, A)` of a quasi-coherent D-module `A` vanish in large degrees: the free sheaves on
affine charts have none in positive degrees, and bounds pass to quotients and extensions.

## Main results

* `LanglandsSatake.exists_bound_ext_structureModule`
-/

universe w u

open CategoryTheory Limits ZeroObject CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands SheafOfModules LanglandsStatement

noncomputable section

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {A : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **The classes of a quasi-coherent module vanish in large degrees.** -/
theorem exists_bound_ext_structureModule (hA : isQuasicoherentDModule X A) :
    ∃ N, ∀ n, N ≤ n → ∀ x : Ext.{w} (structureModule X) A n, x = 0 := by
  let P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)) := fun F =>
    ∃ N, ∀ n, N ≤ n → ∀ x : Ext.{w} F A n, x = 0
  have : P.IsClosedUnderIsomorphisms := ⟨fun {F G} e ⟨N, hN⟩ => ⟨N, fun n hn x => by
    have h := hN n hn ((Ext.mk₀ e.hom).comp x (zero_add n))
    have h' := congrArg (fun z => (Ext.mk₀ e.inv).comp z (zero_add n)) h
    simpa [Ext.mk₀_comp_mk₀_assoc] using h'⟩⟩
  have : P.ContainsZero := ⟨⟨_, isZero_zero _, 0, fun n _ x => by
    rw [← Ext.mk₀_id_comp x, (isZero_zero _).eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]⟩⟩
  refine prop_structureModule_of_free P (fun S hS ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ => ?_)
    (fun {U} hU {m} _ => ⟨1, fun n hn x => ?_⟩) (fun S hS ⟨N₁, h₁⟩ ⟨N₃, h₃⟩ => ?_)
  · refine ⟨max N₁ N₂ + 1, fun n hn x => ?_⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = 1 + l := ⟨n - 1, by omega⟩
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS A x (h₂ _ (by omega) _) rfl
    rw [h₁ l (by omega) y, Ext.comp_zero]
  · obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    have := Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
      (structureToDifferentialOperatorSheaf X) hU A hA l
    exact Subsingleton.elim _ _
  · refine ⟨max N₁ N₃, fun n hn x => ?_⟩
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₂ hS A x (h₁ n (by omega) _)
    rw [h₃ n (by omega) y, Ext.comp_zero]

end SatakePackage.LanglandsSatake

end
