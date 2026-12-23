import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelAdditive
import Canon.Lemmas.SatakeTheory.Existence.TrivialBundles

/-!
# Pullback of sheaves along the trivial bundles keeps sums

The trivial bundles are a section of the middle spaces over the local Hecke spaces.  Pullback along
it undoes pullback from the local Hecke spaces, and it keeps small sums of sheaves over one tuple.

## Main definitions and results

* `SatakeTheory.toChainsHo`: the pullback, on homotopy categories.
* `SatakeTheory.fromChainsHo_toChainsHo`: it undoes pullback from the local Hecke spaces.
* `SatakeTheory.toChainsHo_middleFunctor`: the values of functors pulled back to the middle spaces.
* `SatakeTheory.isFiberSum_toChainsHo`: it keeps sums.
-/

universe w v₁ u₁ u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry AlgebraicGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  (π : Prestack.point k ⟶ W)

variable (k H X) in
/-- Pullback to the local Hecke spaces along the trivial bundles, on homotopy categories. -/
@[reducible]
def toChainsHo : ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory ⥤
    ((truncation 2).obj (localHeckeSheaves k H X)).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map
    (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π)))

theorem toChainsHo_comp : mapHomotopyCategory ((truncation 2).map
      (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π))) ⋙
    indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) =
        indexFunctor (middleSheaves.proj k H (spectralSpace X W)) :=
  (mapHomotopyCategory_comp_indexFunctor _ _).trans
    (congrArg indexFunctor (middleSheaves.toChains_proj k H _))

/-- Pullback along the trivial bundles keeps arrows over an operator. -/
theorem isHomLift_toChainsHo {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    {x y : ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory}
    {φ : x ⟶ y} (h : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift f φ) :
    (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift f ((toChainsHo k H X π).map φ) := by
  have : (toChainsHo k H X π ⋙ indexFunctor (sheafFamily.proj _ _)).IsHomLift f φ := by
    rw [toChainsHo_comp]
    exact h
  exact isHomLift_map_of_comp (toChainsHo k H X π) (indexFunctor (sheafFamily.proj _ _)) f φ

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Pullback to the middle spaces and along the trivial bundles** is the identity. -/
theorem fromChainsHo_toChainsHo : fromChainsHo k H X W ⋙ toChainsHo k H X π = 𝟭 _ :=
  (mapHomotopyCategory_comp _ _).symm.trans ((congrArg
    (fun g => mapHomotopyCategory ((truncation 2).map g))
      (middleSheaves.fromChains_toChains k H (spectralSpace.ofPoint_hom X π))).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))

/-- The pullback of a functor to the middle spaces has its values on the trivial bundles. -/
theorem toChainsHo_middleFunctor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (S : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)))) (V : C) :
    (toChainsHo k H X π).obj ((middleFunctor hH W S).toFunctor.obj V) = S.toFunctor.obj V :=
  Functor.congr_obj (fromChainsHo_toChainsHo (k := k) (H := H) (X := X) π) (S.toFunctor.obj V)

include hH in
/-- **Pullback along the trivial bundles keeps sums** over one tuple. -/
theorem isFiberSum_toChainsHo {Y : FactorisationOperad.{u + 1}} {Λ : Type w} [Small.{u} Λ]
    {z : Λ → ((truncation 2).obj (middleSheaves k H (spectralSpace X W))).HomotopyCategory} {z'}
    {u : ∀ l, z l ⟶ z'}
    (hz : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).obj z' = Y)
    (hu : ∀ l, (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 Y) (u l))
    (hs : IsFiberSum (indexFunctor (middleSheaves.proj k H (spectralSpace X W))) Y u) :
    IsFiberSum (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))) Y fun l => (toChainsHo k H X π).map (u l) := by
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_middleSheaves (X := X) hH W
  have hp : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) := (isCoCartesianFibration_localHeckeSheaves hH).1
  have hm : InnerFibration (middleSheaves.proj k H (spectralSpace X W)) :=
    (isCoCartesianFibration_middleSheaves (X := X) hH W).1
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  let G := fibreMap (middleSheaves.toChains k H (spectralSpace.ofPoint_hom X π))
    (middleSheaves.toChains_proj k H (spectralSpace.ofPoint_hom X π)) s
  have hG : SSet.PreservesSmallColimits.{u} G :=
    @preservesSmallColimits_fibreMap_pullback _ _ _ _ _ _ _ _ _ _ _ _ hm hp _ _
      (pullback.lift_snd _ _ _) s
  have : PreservesColimitsOfShape (Discrete (Shrink.{u} Λ))
      (mapHomotopyCategory ((truncation 2).map G)) :=
    DiscreteDiagram.preservesCoproducts _ (isCocomplete_fibre_sheafFamily
      (leftFibrations_middleSpace W (leftFibrations_chains (X := X) hH).1) s)
      (fun J hJ D d hD => (preservesSmallColimits_iff.{u} _).1 hG _ (fun _ => hJ) D d hD) _
  have : PreservesColimitsOfShape (Discrete Λ) (mapHomotopyCategory ((truncation 2).map G)) :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink Λ).symm) _
  exact isFiberSum_map_of_fibre (middleSheaves.toChains_proj k H (spectralSpace.ofPoint_hom X π))
    (s := s) (G := G) (Subcomplex.lift_ι _ _) hz hu hs

end SatakeTheory

end
