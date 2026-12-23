import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSectionsAdjoint
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.DerivedCoproducts

/-!
# Extension of D-modules from an affine open keeps coproducts

On a smooth separated scheme sections over an affine open commute with coproducts of quasi-coherent
D-modules, and a module extended from an affine open `W` has over each open the sections over its
intersection with `W`.  So extension from `W` keeps coproducts, and so it does on derived
categories.

## Main results

* `DerivedGeometry.SmoothCrystals.preservesColimitsOfShape_extendSections`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
  DerivedCategory

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}

/-- Restriction of sections from an affine open to a smaller one. -/
def restrictOpenSections {V U : X.left.Opens} (hV : IsAffineOpen V) (hU : IsAffineOpen U)
    (h : U ≤ V) :
    openSections hV ⋙ forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u} ⟶
      openSections hU ⋙ forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u} where
  app M := M.obj.val.presheaf.map (homOfLE h).op
  naturality _ _ φ := (((PresheafOfModules.toPresheaf _).map φ.hom.val).naturality _).symm

/-- A map that is invertible on the sections over an affine open is so over those inside it. -/
theorem isIso_openSections_map_of_le (hW : IsAffineOpen W) {M M' : DModule X} (φ : M ⟶ M')
    [IsIso ((openSections hW).map φ)] {U : X.left.Opens} (hUW : U ≤ W) (hU : IsAffineOpen U) :
    IsIso ((openSections hU).map φ) := by
  have key : ∀ K : DModule X, IsZero ((openSections hW).obj K) → IsZero ((openSections hU).obj K) :=
    fun K hK => by
      have : Subsingleton ((openSections hU).obj K) :=
        subsingleton_of_forall_eq 0 fun s => sections_eq_zero_of_le hW hK hUW s
      exact ModuleCat.isZero_of_subsingleton _
  have : Mono ((openSections hU).map φ) := Preadditive.mono_of_isZero_kernel _
    ((key _ ((isZero_kernel_of_mono ((openSections hW).map φ)).of_iso
      (PreservesKernel.iso (openSections hW) φ))).of_iso
        (PreservesKernel.iso (openSections hU) φ).symm)
  have : Epi ((openSections hU).map φ) := Preadditive.epi_of_isZero_cokernel _
    ((key _ ((isZero_cokernel_of_epi ((openSections hW).map φ)).of_iso
      (PreservesCokernel.iso (openSections hW) φ))).of_iso
        (PreservesCokernel.iso (openSections hU) φ).symm)
  exact isIso_of_mono_of_epi _

variable [CharZero k] [Smooth X.hom] [X.left.IsSeparated] (hW : IsAffineOpen W)

/-- **Extension from an affine open keeps coproducts.** -/
theorem preservesColimitsOfShape_extendSections (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (extendSections hW) := by
  let R := extendSections hW
  suffices ∀ N : J → ModuleCat.{u} (differentialOperators k Γ(X.left, W)),
      IsIso (sigmaComparison R N) from
    ⟨fun {F} => @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ R
      (Discrete.natIsoFunctor (F := F)).symm (PreservesCoproduct.of_iso_comparison R _)⟩
  intro N
  have hL {V : X.left.Opens} (hV : IsAffineOpen V) :
      PreservesColimitsOfSize.{u, u} (openSections hV) :=
    (openSectionsAdjunction hV).leftAdjoint_preservesColimits
  have hc : IsIso ((openSections hW).map (sigmaComparison R N)) := by
    have := preservesColimitsOfShape_of_natIso (J := Discrete J)
      (asIso (openSectionsAdjunction hW).counit).symm
    have e : sigmaComparison (openSections hW) (fun j => R.obj (N j)) ≫
        (openSections hW).map (sigmaComparison R N) = sigmaComparison (R ⋙ openSections hW) N :=
      Sigma.hom_ext _ _ fun j => by simp [sigmaComparison, ← Functor.map_comp]
    exact IsIso.of_isIso_fac_left e
  refine isIso_of_openSections (ι := X.left.affineOpens) (W := fun V => V.1) (fun V => V.2)
    (fun x => ?_) _ fun V => ?_
  · obtain ⟨V, hV, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨⟨V, hV⟩, hx⟩
  have hU := V.2.inf hW
  let α := restrictOpenSections V.2 hU inf_le_left
  have hα (B : DModule X) (hB : HasSectionsOn W B.obj) : IsIso (α.app B) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hB V.1)
  have h₁ : IsIso (α.app (∐ fun j => R.obj (N j))) :=
    isIso_app_of_isColimit α (coproductIsCoproduct fun j => R.obj (N j)) fun j =>
      hα _ (hasSectionsOn_extendObj hW (N j.as))
  have h₂ : IsIso (α.app (R.obj (∐ N))) := hα _ (hasSectionsOn_extendObj hW _)
  have h₃ := isIso_openSections_map_of_le hW (sigmaComparison R N) inf_le_right hU
  have h₄ : IsIso ((openSections hU ⋙ forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u}).map
      (sigmaComparison R N)) :=
    Functor.map_isIso (forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u})
      ((openSections hU).map (sigmaComparison R N))
  have h₅ : IsIso ((forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u}).map
      ((openSections V.2).map (sigmaComparison R N))) :=
    IsIso.of_isIso_fac_right (α.naturality (sigmaComparison R N))
  exact isIso_of_reflects_iso _ (forget₂ (ModuleCat.{u} _) AddCommGrpCat.{u})

end DerivedGeometry.SmoothCrystals

end
