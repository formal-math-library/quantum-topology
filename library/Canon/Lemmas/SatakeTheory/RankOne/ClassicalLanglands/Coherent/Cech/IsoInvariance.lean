import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.PerfectCech
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Invariance of the Čech complex under isomorphisms over the base

An isomorphism of schemes over `Spec A` carries the Čech complex of a quasi-coherent module for a
cover by affines to that of the pulled back module for the preimages.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_cechModuleComplex_iso_of_iso`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {A : CommRingCat.{u}} {X X' : Scheme.{u}} [X.IsSeparated] {f : X ⟶ Spec A}
  {f' : X' ⟶ Spec A} {ι : Type} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens} {U' : ι → X'.Opens}

/-- An isomorphism over the base identifies Čech complexes. -/
theorem nonempty_cechModuleComplex_iso_of_iso (e : X' ≅ X) (he : e.hom ≫ f = f') {M : X.Modules}
    [M.IsQuasicoherent] (haff : ∀ i, IsAffineOpen (U i)) (hU' : ∀ i, U' i = e.hom ⁻¹ᵁ U i)
    {M' : X'.Modules} (t : (Modules.pullback e.hom).obj M ≅ M') :
    Nonempty (cechModuleComplex f U M ≅ cechModuleComplex f' U' M') := by
  obtain rfl : U' = fun i ↦ e.hom ⁻¹ᵁ U i := funext hU'
  have h : IsPullback e.hom f' f (Spec.map (𝟙 A)) := by
    rw [Spec.map_id]
    exact IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
  exact ⟨(((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsId (R := A)) _).app
    (cechModuleComplex f U M)).symm ≪≫ extendScalarsCechIso f h M haff) ≪≫
      cechModuleComplexMapIso f' _ t⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
