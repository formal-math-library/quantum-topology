/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.InverseImage
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction
import Canon.Lemmas.LanglandsSatake.Convolution.StepLifts
import Canon.Lemmas.LanglandsSatake.Pinning.TransferPullbackStalk
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.Excision
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportComparison
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportKunneth
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.Classes

/-!
# Classes with supports in an open

For an open immersion `u : U ⟶ X` and a part `C` of its image the classes with supports in `C` are
those with supports in `u⁻¹ C` of the restrictions. So vanishing and reaching pass to `U`, where the
functions of dimension `e` restrict to those of `U` when `U` has dimension `e` everywhere.

## Main results

* `SatakeTheory.nonempty_restrict_structureModuleOfDim_iso_of_top`
* `SatakeTheory.subsingleton_ext_restrict`, `SatakeTheory.reaches_restrict`
* `SatakeTheory.surjective_restrictedClass_comp_restrict`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake SheafOfModules

namespace SatakeTheory

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Square

variable {C D : Type*} [Category* C] [Abelian C] [HasExt.{u} C] [Category* D] [Abelian D]
  [HasExt.{u} D] {E : C ⥤ C} (R : C ⥤ D) [R.Additive] [PreservesFiniteLimits R]
  [PreservesFiniteColimits R] {E' : D ⥤ D} (ε : E ⋙ R ≅ R ⋙ E') {O M Y : C} {O' Y' : D}
  (ω : R.obj O ≅ O') (ωY : R.obj Y ≅ Y')

include ωY ε in
/-- Without classes out of the image of `M` under `E` there are none out of that of its image under
`E'`, when all classes are images under `R`. -/
theorem subsingleton_ext_of_square {q : ℕ} [Subsingleton (Ext.{u} (E.obj M) Y q)]
    (hR : Function.Surjective fun c : Ext.{u} (E.obj M) Y q => c.mapExactFunctor R) :
    Subsingleton (Ext.{u} (E'.obj (R.obj M)) Y' q) := by
  refine (Function.Surjective.subsingleton (f := fun c : Ext.{u} (E.obj M) Y q =>
    ((Ext.mk₀ (ε.inv.app M)).comp (c.mapExactFunctor R) (zero_add q)).comp (Ext.mk₀ ωY.hom)
      (add_zero q)) fun x => ?_)
  obtain ⟨c, hc⟩ := hR (((Ext.mk₀ (ε.hom.app M)).comp x (zero_add q)).comp (Ext.mk₀ ωY.inv)
    (add_zero q))
  exact ⟨c, by dsimp only at hc ⊢; rw [hc]; simp⟩

variable [EnoughInjectives C] [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [E'.Additive] [PreservesFiniteLimits E'] [PreservesFiniteColimits E']

include ωY ε in
/-- Composites with the image of a class under `E'` give every class when those with its image
under `E` do and all classes are images under `R`. -/
theorem surjective_comp_of_square {p q r : ℕ} (v : Ext.{u} O M p) (hqr : p + q = r)
    (hR : Function.Surjective fun c : Ext.{u} (E.obj O) Y r => c.mapExactFunctor R)
    (h : Function.Surjective fun b : Ext.{u} (E.obj M) Y q => (v.mapExactFunctor E).comp b hqr) :
    Function.Surjective fun b : Ext.{u} (E'.obj (R.obj M)) Y' q =>
      (((Ext.mk₀ ω.inv).comp (v.mapExactFunctor R) (zero_add p)).mapExactFunctor E').comp b
        hqr := by
  intro x
  obtain ⟨c, hc⟩ := hR (((Ext.mk₀ (ε.hom.app O ≫ E'.map ω.hom)).comp x (zero_add r)).comp
    (Ext.mk₀ ωY.inv) (add_zero r))
  obtain ⟨b, rfl⟩ := h c
  refine ⟨((Ext.mk₀ (ε.inv.app M)).comp (b.mapExactFunctor R) (zero_add q)).comp
    (Ext.mk₀ ωY.hom) (add_zero q), ?_⟩
  have hsq := LanglandsSatake.ExtAction.mapExactFunctor_square R E' E R ε.inv v
  dsimp only at hc ⊢
  rw [Ext.mapExactFunctor_comp] at hc
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc _ _ _ hqr (add_zero q) (by omega),
    ← Ext.comp_assoc _ _ _ (add_zero p) (zero_add q) (by omega),
    Ext.comp_assoc _ _ _ (zero_add p) (add_zero p) (by omega), hsq, Ext.mk₀_comp_mk₀_assoc,
    Ext.comp_assoc _ _ _ (zero_add p) hqr (by omega), hc]
  simp

end Square
variable {k : Type u} [Field k] {U X : Over (Spec (CommRingCat.of k))} (u : U ⟶ X)
  [IsOpenImmersion u.left]

section Dimension

variable [Smooth U.hom] [Smooth X.hom] {n : ℕ}

/-- An open of dimension `n` everywhere lies in the part of dimension `n`. -/
theorem preimage_dimensionLocus_eq_top (hU : dimensionLocus U n = ⊤) :
    u.left ⁻¹ᵁ dimensionLocus X n = ⊤ := top_le_iff.1 fun x _ => by
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X) (u.left x)
  obtain rfl : m = n := dimensionLocus_unique (preimage_dimensionLocus_le u m hm) (hU ▸ trivial)
  exact hm

/-- **The functions of one dimension on an open of that dimension.** -/
theorem nonempty_restrict_structureModuleOfDim_iso_of_top [CharZero k]
    (hU : dimensionLocus U n = ⊤) :
    Nonempty ((restrictDModules u).obj (structureModuleOfDim X n) ≅ structureModuleOfDim U n) :=
  ⟨(restrictDModules u).mapIso (extendByZeroOpenIso _ (structureModule X)) ≪≫
    (restrictExtendByZeroIso u (dimensionLocus X n).isOpen.isLocallyClosed
      (dimensionLocus U n).isOpen.isLocallyClosed (by
        rw [hU]
        exact (congrArg SetLike.coe (preimage_dimensionLocus_eq_top u hU)).symm)).app _ ≪≫
    (extendByZero (dimensionLocus U n).isOpen.isLocallyClosed).mapIso
      (((sheafTensorTransferIso u).app _).symm ≪≫ transferPullbackEvalIso u) ≪≫
    (extendByZeroOpenIso _ (structureModule U)).symm⟩

end Dimension

section Classes

variable {C : Set X.left} (hC : IsLocallyClosed C) (hCu : C ⊆ Set.range u.left)
  {M O Y : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {O' Y' : SheafOfModules.{u} (differentialOperatorSheaf U)}
  (ω : (restrictDModules u).obj O ≅ O') (ωY : (restrictDModules u).obj Y ≅ Y')

include hCu ωY in
/-- **Vanishing with supports passes to an open.** -/
theorem subsingleton_ext_restrict {q : ℕ}
    (h : Subsingleton (Ext.{u} ((extendByZero hC).obj M) Y q)) :
    Subsingleton (Ext.{u}
      ((extendByZero (hC.preimage u.left.continuous)).obj ((restrictDModules u).obj M)) Y' q) :=
  subsingleton_ext_of_square (restrictDModules u)
    (restrictExtendByZeroIso u hC (hC.preimage u.left.continuous) rfl) ωY
    (bijective_mapExtAddHom_restrictDModules u ((extendByZero hC).obj M)
      (fun _ hy => isZero_stalkAb_extendByZero hC M fun h => hy (hCu h)) Y q).2

include hCu ωY ω in
/-- **Vanishing with supports of the functions passes to an open.** -/
theorem subsingleton_ext_restrict_of_iso {q : ℕ}
    (h : Subsingleton (Ext.{u} ((extendByZero hC).obj O) Y q)) :
    Subsingleton (Ext.{u} ((extendByZero (hC.preimage u.left.continuous)).obj O') Y' q) := by
  have := subsingleton_ext_restrict u hC hCu ωY h
  exact subsingleton_ext_source_of_iso
    ((extendByZero (hC.preimage u.left.continuous)).mapIso ω) q

include hCu ωY in
/-- **Composites with a restricted class give every class on an open** when they do so outside. -/
theorem surjective_restrictedClass_comp_restrict {p q r : ℕ} (v : Ext.{u} O M p) (hqr : p + q = r)
    (h : Function.Surjective fun b : Ext.{u} ((extendByZero hC).obj M) Y q =>
      (Strata.restrictedClass hC v).comp b hqr) :
    Function.Surjective fun b : Ext.{u} ((extendByZero (hC.preimage u.left.continuous)).obj
        ((restrictDModules u).obj M)) Y' q =>
      (Strata.restrictedClass (hC.preimage u.left.continuous)
        ((Ext.mk₀ ω.inv).comp (v.mapExactFunctor (restrictDModules u)) (zero_add p))).comp b
          hqr := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf X) hC
  obtain ⟨_, _⟩ := preservesFiniteLimits_and_colimits_extendByZero
    (R := differentialOperatorSheaf U) (hC.preimage u.left.continuous)
  exact surjective_comp_of_square (restrictDModules u)
    (restrictExtendByZeroIso u hC (hC.preimage u.left.continuous) rfl) ω ωY v hqr
    (bijective_mapExtAddHom_restrictDModules u ((extendByZero hC).obj O)
      (fun _ hy => isZero_stalkAb_extendByZero hC O fun h => hy (hCu h)) Y r).2 h

include hCu ωY in
/-- **Reaching passes to an open.** -/
theorem reaches_restrict {p : ℕ} {v : Ext.{u} O M p} (h : Reaches hC v Y) :
    Reaches (hC.preimage u.left.continuous)
      ((Ext.mk₀ ω.inv).comp (v.mapExactFunctor (restrictDModules u)) (zero_add p))
      Y' := fun q r hqr =>
  surjective_restrictedClass_comp_restrict u hC hCu ω ωY v hqr (h q r hqr)

end Classes

end SatakeTheory

end
