import Canon.Lemmas.MainEquivalence.Irregular.Proofs.BundleFamily
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.CrystalValues
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced

/-!
# Values of a family of crystals at bundles

The crystals on the affine Grassmannian that crystals on bundles make have, at a loop over a smooth
algebra, the complexes of the crystals at a root over the bundle that the loop makes.

## Main results

* `SatakeTheory.MainEquivalence.IsBundleFamily.exists_chartComplex_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement LanglandsTheory ClassicalLanglands HopfAlgebra SatakeTheory.CoarseFunctor
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)}
  {Θ : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham) ⥤
    StableHomotopy (isStableCategory_qcoh (framedLoops H P.algebra).deRham)}

/-- **The complexes at the loops** are those at square roots over the bundles that loops make. -/
theorem IsBundleFamily.exists_chartComplex_iso (hΘ : IsBundleFamily P Θ) (S : CommAlgCat.{u} k)
    [Algebra.Smooth k S] (φ : P.algebra ⟶ S) (g : LoopGroup k H S) :
    ∃ (c : RegluedRoot L P φ (loopSection k H S g))
      (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)),
        Nonempty ((LoopValues.ofCrystals Θ).obj φ.hom g ⋙ Joint.derivedPullback c.hom.map.hom ≅
          Joint.chartComplex c.point) := by
  have : IsReduced S := isReduced_of_smooth k S
  obtain ⟨c, ⟨e⟩⟩ := hΘ.exists_iso S φ g
  let f : S ⟶ (squareRootGerbe L).p.obj c.point := c.hom.map
  have : IsIso f := c.isIso
  have h : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point) :=
    .of_equiv (CommAlgCat.algEquivOfIso (asIso f))
  let g' := pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) g
  have h₀ : Algebra.Smooth k ((framedLoops H P.algebra).p.obj (framedLoop φ g)) := ‹_›
  have h₁ : Algebra.Smooth k ((framedLoops H P.algebra).p.obj (framedLoop (φ ≫ f) g')) := h
  obtain ⟨i⟩ := nonempty_chartComplex_framedLoop φ f (g := g) (g' := g')
    (by rw [inv_mul_cancel]; exact one_mem _)
  have q : (LoopValues.ofCrystals Θ).obj φ.hom g = Θ ⋙ Joint.chartComplex (framedLoop φ g) := by
    obtain ⟨S⟩ := S
    rfl
  let a : Θ ⋙ Joint.chartComplex (framedLoop (φ ≫ f) g') ≅ Joint.chartComplex c.point :=
    Functor.isoWhiskerRight e (Joint.toComplex c.point)
  exact ⟨c, h, by rw [q]; exact ⟨Functor.isoWhiskerLeft Θ i ≪≫ a⟩⟩

end SatakeTheory.MainEquivalence

end
