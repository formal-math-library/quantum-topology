import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.BaseChange
import Canon.Lemmas.SatakeTheory.DisjointAction.PulledValues

/-!
# Universal values of a section restricted to a base change

Let the points over the parts of one chain of operators lie over those of another and let, for a map
of parts with one output position, the map of their spaces be a strict base change of that of the
images, on prestacks whose dg points are these spaces.  If a section has a universal value at the
image then its pullback has one at the map of parts.

## Main results

* `SatakeTheory.DisjointAction.isUniversalValue_of_isPullback`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.DisjointAction

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {O O' : Type (u + 1)} [Category.{0} O]
  [Category.{0} O'] {π : O ⥤ FinPtd.{u + 1}} {π' : O' ⥤ FinPtd.{u + 1}} {n m : ℕ}
  {σ : ComposableArrows O n} {σ' : ComposableArrows O' m} {W W' : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k} {ω' : W' ⟶ nerve (Operation π')}
  {β' : W' ⟶ DGAlgebra k} (Φ : partPoints ω σ ⟶ partPoints ω' σ')
  (F : SubOperation π σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ β)
  (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints ω σ ⟶ moduleFamily k} {s' : partPoints ω' σ' ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)
  (hs' : IsCorrespondenceSection ω' β' (moduleFamilyProj k) σ' s') (hss : Φ ≫ s' = s)
  {x y : SubOperation π σ} {f : x ⟶ y} (hy : (SubOperation.toFinPtd σ).obj y = FinPtd.of 1)
  (h : PartTransport ω β f) (h' : PartTransport ω' β' (F.map f))
  (hp : partsPoints (partEdge f) h.path h.path_toOperation ≫ Φ ≫ pullback.snd _ _ =
    partChange Φ F hΦ x ▷ Δ[1] ≫ h'.path)
  {X V X' V' : Prestack k} {φ : X ⟶ V} {v : V' ⟶ V} {ξ : X' ⟶ X} {φ' : X' ⟶ V'}
  (hφ : IsUniversallyLeftAdjointable φ) (hv : SSet.leftFibrations v.hom.left)
  (sq : IsPullback ξ.hom.left φ'.hom.left φ.hom.left v.hom.left)
  (i : (dgPoints X : SSet.{u + 1}) ≅ partSpace ω' (F.obj x))
  (hi : i.hom ≫ partSpace.base ω' β' (F.obj x) = dgPoints.algebra X)
  (j : (dgPoints V : SSet.{u + 1}) ≅ partSpace ω' (F.obj y))
  (hj : j.hom ≫ partSpace.base ω' β' (F.obj y) = dgPoints.algebra V)
  (i' : (dgPoints X' : SSet.{u + 1}) ≅ partSpace ω x)
  (hi' : i'.hom ≫ partSpace.base ω β x = dgPoints.algebra X')
  (j' : (dgPoints V' : SSet.{u + 1}) ≅ partSpace ω y)
  (hj' : j'.hom ≫ partSpace.base ω β y = dgPoints.algebra V')
  (hT : i.hom ≫ h'.target = dgPointsMap φ ≫ j.hom)
  (hT' : i'.hom ≫ h.target = dgPointsMap φ' ≫ j'.hom)
  (hξ : i'.hom ≫ partChange Φ F hΦ x = dgPointsMap ξ ≫ i.hom)
  (hv' : j'.hom ≫ partChange Φ F hΦ y = dgPointsMap v ≫ j.hom)

include hΦβ hF hss hy hp hφ hv sq hi hj hi' hj' hT hT' hξ hv' in
/-- **A universal value stays universal on a strict base change.** -/
theorem isUniversalValue_of_isPullback
    (hu : IsUniversalOver (PartSections.index ω' β' (moduleFamilyProj k) (F.obj x))
      (PartSections.index ω' β' (moduleFamilyProj k) (F.obj y)) (h'.pullFunctor _)
      ((SubOperation.toFinPtd σ').map (F.map f)) (𝟙 _) (h'.valueHom hs')) :
    IsUniversalValue hs f (𝟙 _) := by
  have hmk := fun z => congrArg
    (HomotopyCategory.mk : _ → PartSections ω β (moduleFamilyProj k) z)
    (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss z)
  have key : ∀ T : SubOperation π σ ⥤ FinPtd.{u + 1}, T = SubOperation.toFinPtd σ →
      (PartSections.index ω' β' (moduleFamilyProj k) (F.obj x)).IsHomLift (T.map f)
        (h'.valueHom hs') →
      IsUniversalOver (PartSections.index ω' β' (moduleFamilyProj k) (F.obj x))
        (PartSections.index ω' β' (moduleFamilyProj k) (F.obj y)) (h'.pullFunctor _) (T.map f)
        (𝟙 _) (h'.valueHom hs') → IsUniversalValue hs f (𝟙 _) := by
    rintro _ rfl h₁ h₂
    exact ⟨h, isUniversalOver_of_isPullback hφ hv sq hy hi hj hi' hj' h'.target_base hT
      h.target_base hT' (partChange_base Φ F hΦ hΦβ x) hξ (partChange_base Φ F hΦ hΦβ y) hv' h₁ h₂
      (hmk x).symm (hmk y).symm (valueHom_partChange Φ F hΦ hΦβ hF hs hs' hss h h' hp) (𝟙 _)
      fun i => ⟨i, rfl⟩⟩
  exact key _ hF (h'.isHomLift_valueHom hs') hu

end SatakeTheory.DisjointAction

end
