import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CodimensionComposite
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CodimensionUniversal

/-!
# Composites with the image of a universal family along a square

Let `θ : a ⋙ g^* ⟶ μ^* ⋙ b` be a square over smooth maps whose derived mate is invertible at the
parts of a module `K`, as for the products of `μ` with an identity, and let `f` be a smooth map
out of the target of `g`. Following the image of a family universal along `μ` among those graded
by codimension is a bijection from the families along `f` graded by codimension to those along
`g ≫ f`, once `f_*` keeps the cohomology of `g_* (b K)` in degrees at least the bound of `f`.

## Main results

* `LanglandsSatake.bijOn_gradedComp_codimensionClasses_of_square`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance 10000] RelativeBimodule.instAdditiveSheafOfModulesOpensCarrierSheafHom

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {P U P' U' Z : Over (Spec (CommRingCat.of k))}
  [Smooth P.hom] [Smooth U.hom] [Smooth P'.hom] [Smooth U'.hom] [Smooth Z.hom]
  [CompactSpace P.left] [CompactSpace P'.left] [CompactSpace U'.left]
  (μ : P ⟶ U) [Smooth μ.left] (g : P' ⟶ U') [Smooth g.left] (f : U' ⟶ Z) [Smooth f.left]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf P'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf U'))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  {a : SheafOfModules.{u} (differentialOperatorSheaf U) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf U')}
  [a.Additive] [PreservesFiniteLimits a] [PreservesFiniteColimits a]
  {b : SheafOfModules.{u} (differentialOperatorSheaf P) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf P')}
  [b.Additive] [PreservesFiniteLimits b] [PreservesFiniteColimits b]
  (θ : a ⋙ (transferBimodule g).sheafTensorOnSheaves ⟶
    (transferBimodule μ).sheafTensorOnSheaves ⋙ b)
  {K : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {V : SheafOfModules.{u} (differentialOperatorSheaf U)}

/-- **Following the image of a universal family is a bijection of families graded by
codimension**: `y ↦ (θ · b ψ) ∘ g^* y` carries those along `f` bijectively to those along
`g ≫ f`. -/
theorem bijOn_gradedComp_codimensionClasses_of_square (δ δ' : ℕ)
    (hp : ∀ r : ℤ, b.map ((clopenProjection (differentialOperatorSheaf P)
        (isClosed_relativeDimensionPart μ r)).app K) =
      (clopenProjection (differentialOperatorSheaf P')
        (isClosed_relativeDimensionPart g r)).app (b.obj K))
    (hne : ∀ r, relativeDimensionPart g r ≠ ⊥ → relativeDimensionPart μ r ≠ ⊥)
    (hθ : ∀ r : PartIndex μ, IsIso ((derivedMate (transferBimodule μ).sheafTensorHomAdjunction
      (transferBimodule g).sheafTensorHomAdjunction θ).app (((singleFunctor _ 0).obj
        ((extendFromOpen (relativeDimensionPart μ r.1) (differentialOperatorSheaf P)).obj
          K))⟦r.1 - (δ' : ℤ)⟧)))
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsGE (-(δ' : ℤ))] {bd : ℤ}
    [((directImage μ).obj ((singleFunctor _ 0).obj K)).IsLE bd]
    {ψ : ∀ n, Abelian.Ext ((modulePullback μ).obj V) K n}
    (hψ : ψ ∈ codimensionClasses μ δ' V K)
    (huniv : ∀ W, Set.BijOn (fun h : W ⟶ V => gradedPre ((modulePullback μ).map h) ψ) Set.univ
      (codimensionClasses μ δ' W K : Set _))
    (hq : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g).obj ((singleFunctor _ 0).obj (b.obj K)))))).IsGE (-(δ : ℤ)))
    (W : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (γ : (modulePullback (g ≫ f)).obj W ⟶ (modulePullback g).obj ((modulePullback f).obj W))
    [IsIso γ] :
    Set.BijOn (fun y => gradedPre γ (gradedComp (LanglandsSatake.gradedMap (modulePullback g) y)
        (gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ))))
      (codimensionClasses f δ W (a.obj V) : Set _)
      (codimensionClasses (g ≫ f) (δ' + δ) W (b.obj K) : Set _) := by
  have hu := bijOn_gradedPre_codimensionClasses_of_square θ δ' hp hθ (bd := bd) (V := V) hψ huniv
  have hz : gradedPre (θ.app V) (LanglandsSatake.gradedMap b ψ) ∈ codimensionClasses g δ' (a.obj
      V) (b.obj K) := by
    have h := (hu (a.obj V)).mapsTo (Set.mem_univ (𝟙 (a.obj V)))
    simp only [CategoryTheory.Functor.map_id, gradedPre_id] at h
    exact h
  have := isGE_directImage_of_square θ δ' hp hθ hne (-(δ' : ℤ))
  have := isLE_directImage_of_square θ δ' hp hθ hne bd
  exact bijOn_gradedComp_codimensionClasses g f δ δ' (V := a.obj V) _ hz hu (b := bd) hq W γ

end SatakePackage.LanglandsSatake

end
