import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.Proper
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.PullbackComplex
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.DimensionVanishing
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Resolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.PerfectComplex.Packaging
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Approximation.ModuleModel
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Perfect complexes computing coherent cohomology

For a proper finitely presented morphism to an affine scheme and a finitely presented module flat
over the base, the Čech complex of an affine cover has a model by finitely generated projective
modules in the degrees up to the dimension of the fibres, and it commutes with base change.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w₁ w₂ w₃ w₄ u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
  _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] ModuleCat.extendScalars_additive_of_adj

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

variable {ι : Type} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens}

/-- The maps of Čech complexes induced by an isomorphism and its inverse cancel. -/
lemma cechModuleSystem_map_comp_map (U : ι → X.Opens) {M N : X.Modules} (e : M ≅ N) :
    FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.hom) (sectionsFunctor f)) ≫
      FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.inv) (sectionsFunctor f)) =
        𝟙 _ := by
  ext k : 1
  refine Pi.hom_ext _ _ fun s ↦ ?_
  have h : (cechSystemMap U e.hom).app s.1 ≫ (cechSystemMap U e.inv).app s.1 = 𝟙 _ := by
    simp [cechSystemMap, extendOpenMap, ← Functor.map_comp]
    rfl
  simp [FinsetComplex.map_f, FinsetComplex.mapObj, ← Functor.map_comp, h]

/-- Isomorphic modules have isomorphic Čech complexes. -/
def cechModuleComplexMapIso (U : ι → X.Opens) {M N : X.Modules} (e : M ≅ N) :
    cechModuleComplex f U M ≅ cechModuleComplex f U N :=
  (ComplexShape.embeddingUpNat.extendFunctor _).mapIso
    { hom := FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.hom) (sectionsFunctor f))
      inv := FinsetComplex.map (Functor.whiskerRight (cechSystemMap U e.inv) (sectionsFunctor f))
      hom_inv_id := cechModuleSystem_map_comp_map f U e
      inv_hom_id := cechModuleSystem_map_comp_map f U e.symm }

variable [X.IsSeparated]

/-- The Čech complex commutes with base change along a cartesian square. -/
def extendScalarsCechIso {A' : CommRingCat.{u}} {φ : A ⟶ A'} {X' : Scheme.{u}}
    {f' : X' ⟶ Spec A'} {g : X' ⟶ X} (h : IsPullback g f' f (Spec.map φ)) (F : X.Modules)
    [F.IsQuasicoherent] (haff : ∀ i, IsAffineOpen (U i)) :
    ((ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex _).obj
        (cechModuleComplex f U F) ≅
      cechModuleComplex f' (fun i ↦ g ⁻¹ᵁ U i) ((Modules.pullback g).obj F) :=
  have := isIso_transposeComplexHom_cechPullbackComplex F h haff
  asIso ((ModuleCat.extendRestrictScalarsAdj φ.hom).transposeComplexHom
    (cechModuleComplexMap f f' g h.w (cechPullbackComplex g F U)))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
