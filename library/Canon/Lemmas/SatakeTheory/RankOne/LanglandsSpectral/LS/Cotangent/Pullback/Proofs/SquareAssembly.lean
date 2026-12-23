import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Proofs.GluedLinearDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.ExtensionLocality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Pullback.Proofs.SquareLocality

/-!
# Deformations of local systems take squares of modules to pullbacks

Over a field `K` of characteristic zero the deformations of a `K`-point of the local systems on a
separated scheme locally of finite type, valued in the classifying stack of a group, are local
along pullback squares of simplicial `K`-modules with a levelwise surjective leg.

## Main results

* `LanglandsSpectral.isLocalAlong_deformationsOver_square_localSystems`
* `LanglandsSpectral.isLocalOverModules_deformationsOver_localSystems`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry AlgebraicTopology InfinityCat
open CommDGAlgCat DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {K : CommAlgCat.{u} k}

/-- **Deformations of a local system take pullback squares along surjections to pullbacks.** -/
theorem isLocalAlong_deformationsOver_square_localSystems (hK : IsField (K : Type u))
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {σ : (LanglandsStatement.localSystems X Z).points _⦋0⦌}
    (hσ : (LanglandsStatement.localSystems X Z).proj.app _ σ = CotangentSpacePoint.pointVertex K)
    (S : WithInitial WalkingCospan ⥤ SimplicialObject (ModuleCat.{u} K))
    (hpb : IsPullback (S.map (WithInitial.homTo WalkingCospan.left))
      (S.map (WithInitial.homTo WalkingCospan.right))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inl))
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)))
    (hsurj : ∀ n, Function.Surjective
      ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).app n)) :
    SSet.IsLocalAlong (Over.homMk cospanShape rfl :
      Over.mk (cospanShape ≫ moduleDiagram S) ⟶ Over.mk (moduleDiagram S))
        (deformationsOver K (LanglandsStatement.localSystems X Z) σ) := by
  let := hK.toField
  let S₀ : StrictSemifree k := ⟨(resolvedObj k K).1, (resolvedObj k K).2⟩
  let e : S₀.obj.zeroHomology ≃ₐ[k] K :=
    AlgEquiv.ofBijective (resolvedZeroProj K) (bijective_resolvedZeroProj K)
  let D := S ⋙ normalizedMooreComplex (ModuleCat.{u} K)
  have hD : ∀ n, IsPullback ((D.map (WithInitial.homTo WalkingCospan.left)).f n)
      ((D.map (WithInitial.homTo WalkingCospan.right)).f n)
      ((D.map (WithInitial.incl.map WalkingCospan.Hom.inl)).f n)
      ((D.map (WithInitial.incl.map WalkingCospan.Hom.inr)).f n) :=
    isPullback_normalizedMooreComplex hpb
  have hs : ∀ n, Function.Surjective ((D.map (WithInitial.incl.map WalkingCospan.Hom.inl)).f n) :=
    surjective_normalizedMooreComplex hsurj
  have hD' : ∀ n x y, squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inl) n x =
        squareMapAt D (WithInitial.incl.map WalkingCospan.Hom.inr) n y →
      ∃! z, squareMapAt D (WithInitial.homTo WalkingCospan.left) n z = x ∧
        squareMapAt D (WithInitial.homTo WalkingCospan.right) n z = y := fun n x y h => by
    obtain ⟨-, hinj, hex⟩ := (Limits.Types.isPullback_iff _ _ _ _).1 ((hD n).map (forget _))
    obtain ⟨z, hz⟩ := hex x y h
    exact ⟨z, hz, fun z' hz' => hinj _ _ ⟨hz'.1.trans hz.1.symm, hz'.2.trans hz.2.symm⟩⟩
  obtain ⟨α, hα⟩ := exists_extensionFamily_comparison e D
  exact isLocalAlong_deformationsOver_localSystems_of_family X hσ S (extensionFamily e D)
    (extensionUnit e D) (extensionFamily_connective e D)
    (fun l {c c'} f _ => isPushout_extensionUnit e f D l)
    (fun l {c c'} f hf => isFlatMap_extensionFamily e f D l hf)
    (fun T => isLocalAlong_extensionFamily_classifyingStack e hη D hD' hs T) α hα

/-- **Deformations of a local system are local over modules.** -/
theorem isLocalOverModules_deformationsOver_localSystems (hK : IsField (K : Type u))
    {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    {σ : (LanglandsStatement.localSystems X Z).points _⦋0⦌}
    (hσ : (LanglandsStatement.localSystems X Z).proj.app _ σ = CotangentSpacePoint.pointVertex K) :
    IsLocalOverModules (deformationsOver K (LanglandsStatement.localSystems X Z) σ) :=
  isLocalOverModules_deformationsOver hσ
    (isLocalAlong_deformationsOver_square_localSystems hK hη X hσ)

end SatakeTheory.RankOne.LanglandsSpectral
