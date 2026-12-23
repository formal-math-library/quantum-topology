import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres

/-!
# Equivalences of prestacks

A fully faithful morphism of classical prestacks is an equivalence onto the sub-prestack of the
points that it reaches, and a pointwise equivalence of prestacks gives an equivalence of their
points over dg algebras.

## Main results

* `SatakeTheory.DisjointAction.isEquivalence_restrictPointsLift`
* `SatakeTheory.DisjointAction.isEquivalenceOver_dgPointsMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq restrictPoints restrictPointsι
  restrictPointsLift)

namespace SatakeTheory.DisjointAction

variable {k : Type u} [CommRing k]

section Classical

variable {X Y : ClassicalPrestack k} (G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
  {Q : ObjectProperty Y.obj} {hQ : ∀ {a b : Y.obj}, (a ⟶ b) → Q a → Q b} (hG : ∀ x, Q (G.obj x))
  (R : CommAlgCat.{u} k)

/-- **A fully faithful morphism is an equivalence onto the sub-prestack of the points that it
reaches.** -/
theorem isEquivalence_restrictPointsLift
    [(Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq G R)).Full]
    [(Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq G R)).Faithful]
    (hs : ∀ y : Y.p.Fiber R, Q y.1 →
      ∃ x, Nonempty ((Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq G R)).obj x ≅ y)) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (restrictPointsLift (hP := hQ) G hG) R)).IsEquivalence := by
  let T := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq G R)
  let T' := Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (restrictPointsLift (hP := hQ) G hG) R)
  let I := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (restrictPointsι Y Q hQ) R)
  have hI : ∀ {a b : (restrictPoints Y Q hQ).p.Fiber R} (φ : I.obj a ⟶ I.obj b),
      ∃ ψ : a ⟶ b, I.map ψ = φ := by
    intro a b φ
    have := φ.2
    exact ⟨⟨Q.homMk φ.1, IsHomLift.of_fac' _ _ _ a.2 b.2 (IsHomLift.fac' Y.p (𝟙 R) φ.1)⟩, rfl⟩
  have : I.Full := ⟨fun φ => hI φ⟩
  have : I.Faithful := ⟨fun {a b φ ψ} h => Subtype.ext (Q.hom_ext (congrArg Subtype.val h))⟩
  have e : T' ⋙ I = T := rfl
  have : (T' ⋙ I).Full := e ▸ inferInstanceAs T.Full
  have : (T' ⋙ I).Faithful := e ▸ inferInstanceAs T.Faithful
  have : T'.Full := Functor.Full.of_comp_faithful T' I
  have : T'.Faithful := Functor.Faithful.of_comp T' I
  have : T'.EssSurj := ⟨fun y => by
    obtain ⟨x, ⟨i⟩⟩ := hs (I.obj y) y.1.property
    exact ⟨x, ⟨I.preimageIso i⟩⟩⟩
  exact { }

end Classical

/-- **The dg points of a pointwise equivalence of prestacks** are equivalent over the dg
algebras. -/
theorem isEquivalenceOver_dgPointsMap [SSet.Quasicategory (DGAlgebra k)] {Y Z : Prestack k}
    (f : Y ⟶ Z) (hf : ∀ A : (animatedAlgebras k) _⦋0⦌, HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap (Hom.points f) (Hom.points_proj f) (SSet.const (X := Δ[0]) A))) :
    IsEquivalenceOver (dgPoints.algebra Y) (dgPoints.algebra Z) (dgPointsMap f) := by
  have hv : ∀ Y : Prestack k, leftFibrations (dgPoints.algebra Y) := fun Y =>
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
    SSet.leftFibrations.exists_inverse_over Y.property Z.property (Hom.points f)
      (Hom.points_proj f) hf
  let g' : Z ⟶ Y := ObjectProperty.homMk (Over.homMk g hg)
  have key : ∀ {Y : Prestack k} {a b : Y ⟶ Y} (H : Y.points ⊗ Δ[1] ⟶ Y.points)
      (hH : H ≫ Y.proj = fst _ _ ≫ Y.proj) (_ : ι₀ ≫ H = Hom.points a) (_ : ι₁ ≫ H = Hom.points b),
      AreNaturallyEquivalentOver (dgPoints.algebra Y) (dgPointsMap a) (dgPointsMap b) :=
    fun {Y a b} H hH h₀ h₁ => areNaturallyEquivalentOver_of_overHomotopy
      (T := Over.mk (dgPoints.algebra Y)) (Q := Over.mk (dgPoints.algebra Y)) (hv Y)
      (dgPointsHomotopy H hH) (ι₀_dgPointsHomotopy H hH h₀) (ι₁_dgPointsHomotopy H hH h₁)
      (dgPointsHomotopy_algebra _ _)
  refine ⟨dgPointsMap_algebra f, dgPointsMap g', dgPointsMap_algebra g', ?_, ?_⟩
  · rw [← dgPointsMap_comp, ← dgPointsMap_id]
    exact CatTransfer.areNaturallyEquivalentOver_symm
      (leftFibrations.isCoCartesianFibration (hv Y)) (key (a := f ≫ g') (b := 𝟙 Y) Φ hΦ hΦ₀ hΦ₁)
  · rw [← dgPointsMap_comp, ← dgPointsMap_id]
    exact CatTransfer.areNaturallyEquivalentOver_symm
      (leftFibrations.isCoCartesianFibration (hv Z)) (key (a := 𝟙 Z) (b := g' ≫ f) Ψ hΨ hΨ₀ hΨ₁)

end SatakeTheory.DisjointAction
