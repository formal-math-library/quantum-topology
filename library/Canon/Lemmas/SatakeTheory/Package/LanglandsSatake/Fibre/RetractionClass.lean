import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.LanglandsSatake.PullbackComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDirectImage
import Canon.Lemmas.LanglandsSatake.DerivedCategory.SingleIsoOfMinus
import Canon.Lemmas.LanglandsSatake.DirectImageComposition
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.AdjointExtClass

/-!
# The class of a closed subscheme inside a smooth map

Let `g : Z ⟶ V` be a closed immersion and `p : V ⟶ W` smooth of relative dimension `d` with
`g ≫ p` a closed immersion. As `(g ≫ p)_* = p_* g_*` and `p_*` is the derived right adjoint of `p^*`
shifted by `d`, there are natural classes `τ_M ∈ Ext^d(p^* (g ≫ p)_* M, g_* M)`, universal among
classes out of inverse images.

## Main results

* `LanglandsSatake.exists_retractionClass`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.SixOperations CategoryTheory.Abelian

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {Z V W : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth V.hom] [Smooth W.hom]

/-- On modules the direct image along a closed immersion is the pushforward of modules. -/
theorem nonempty_directImage_single_iso {k : Type u} [Field k] [CharZero k]
    {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
    [IsClosedImmersion f.left]
    [HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))] :
    Nonempty (singleFunctor _ 0 ⋙ directImage f ≅ pushforwardDModule f ⋙
      singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Y)) 0) := by
  have hf : Topology.IsClosedEmbedding f.left.base := f.left.isClosedEmbedding
  have hflat := isStalkFlat_transferBimoduleLeft_of_isClosedImmersion f
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  exact ⟨singleIsoOfMinus 0 (directImageIsoEmbeddingImage f hf hflat) ≪≫
    (transferBimoduleLeft f).embeddingImage.mapDerivedCategorySingleFunctor 0⟩

variable (g : Z ⟶ V) [IsClosedImmersion g.left] (p : V ⟶ W) (h : Z ⟶ W)
  [IsClosedImmersion h.left] (d : ℕ) [SmoothOfRelativeDimension d p.left]
  [PreservesFiniteLimits (transferBimodule p).sheafTensorOnSheaves]
  [PreservesFiniteColimits (transferBimodule p).sheafTensorOnSheaves]
  [PreservesFiniteLimits (pushforwardDModule g)] [PreservesFiniteColimits (pushforwardDModule g)]
  [PreservesFiniteLimits (pushforwardDModule h)] [PreservesFiniteColimits (pushforwardDModule h)]

/-- Natural classes `τ_M ∈ Ext^d(p^* h_* M, g_* M)` for `h = g ≫ p`, commuting with classes of short
exact sequences up to `(-1)^d`, through which every class into `g_* M` out of an inverse image
factors uniquely. -/
theorem exists_retractionClass (hh : g ≫ p = h) :
    ∃ τ : ∀ M, Ext ((modulePullback p).obj ((pushforwardDModule h).obj M))
        ((pushforwardDModule g).obj M) d,
      (∀ {M N} (f : M ⟶ N), (Ext.mk₀ ((modulePullback p).map
          ((pushforwardDModule h).map f))).comp (τ N) (zero_add d) =
        (τ M).comp (Ext.mk₀ ((pushforwardDModule g).map f)) (add_zero d)) ∧
      (∀ {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf Z))} (hS : S.ShortExact),
        ((hS.extClass.mapExactFunctor (pushforwardDModule h)).mapExactFunctor
            (modulePullback p)).comp (τ S.X₁) (add_comm 1 d) =
          ((-1 : ℤ) ^ d) • (τ S.X₃).comp (hS.extClass.mapExactFunctor (pushforwardDModule g)) rfl) ∧
      ∀ (O : SheafOfModules.{u} (differentialOperatorSheaf W))
        (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) (m l : ℕ) (hl : m + d = l),
        Function.Bijective fun y : Ext O ((pushforwardDModule h).obj M) m =>
          (y.mapExactFunctor (modulePullback p)).comp (τ M) hl := by
  subst hh
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Z))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf V))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf W))
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf V)
  have := isLeftAdjoint_Qh_sheafOfModules (differentialOperatorSheaf V)
  obtain ⟨ep⟩ := nonempty_minus_derivedSheafHom_iso_directImage p d
  obtain ⟨eg⟩ := nonempty_directImage_single_iso g
  obtain ⟨eh⟩ := nonempty_directImage_single_iso (g ≫ p)
  let ec : singleFunctor _ 0 ⋙ directImage g ⋙ directImage p ≅
      singleFunctor _ 0 ⋙ directImage (g ≫ p) :=
    singleIsoOfMinus 0 (nonempty_directImage_comp_iso g p).some
  let ep' : singleFunctor _ 0 ⋙ kInjectiveDerived (transferBimodule p).sheafHom ⋙
      shiftFunctor _ (d : ℤ) ≅ singleFunctor _ 0 ⋙ directImage p :=
    singleIsoOfMinus 0 ep
  let e : pushforwardDModule (g ≫ p) ⋙ singleFunctor _ 0 ≅
      pushforwardDModule g ⋙ singleFunctor _ 0 ⋙
        kInjectiveDerived (transferBimodule p).sheafHom ⋙ shiftFunctor _ (d : ℤ) :=
    eh.symm ≪≫ ec.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eg (directImage p) ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ ep'.symm
  let adj : modulePullback p ⊣ (transferBimodule p).sheafHom :=
    (transferBimodule p).sheafTensorAdjunction
  exact exists_adjointClass (G := modulePullback p) adj.mapDerivedCategory _ _ e

end SatakePackage.LanglandsSatake

end
