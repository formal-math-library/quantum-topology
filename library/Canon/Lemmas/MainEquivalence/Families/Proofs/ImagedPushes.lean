import Canon.Lemmas.MainEquivalence.Families.Proofs.ImagedLifts
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues

/-!
# Direct images along transport of objects with their images

Transport of objects with chosen images is universally left adjointable where transport of the
objects is.  For the chains of a connected reductive group this is transport to the output of any
operation.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_imagedAlong`: objects with chosen images.
* `MainEquivalence.isUniversallyLeftAdjointable_imagedAlong_toOutput`: the chains of a connected
  reductive group.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)

noncomputable section

namespace MainEquivalence

/-- **Transport of objects with chosen images is universally left adjointable** if transport of the
objects is. -/
theorem isUniversallyLeftAdjointable_imagedAlong {k : Type u} [Field k] [CharZero k]
    {B : Type (u + 1)} [Category.{0} B] {C : Type (u + 1)} [Category.{u} C]
    {p : C ⥤ B × CommAlgCat.{u} k}
    {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
    {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g} {ρ σ : B} (u : ρ ⟶ σ)
    (h : Prestack.IsUniversallyLeftAdjointable (deRhamMap (operationTransport p hlift hfac u))) :
    Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (imagedAlong (p := p) (hlift := hlift) (hfac := hfac) u)) :=
  isUniversallyLeftAdjointable_of_isPointEquivalence (b := operationTransport p hlift hfac u)
    (c := forgetImages p hlift hfac ρ) (y := forgetImages p hlift hfac σ)
    (θ := (imagedArrows u).toTransport)
    ((IsPointEquivalence.fiberProductFst _ (isPointEquivalence_forgetImages _ _ _ _)).of_comp_hom
      (isPointEquivalence_forgetImages _ _ _ _) (𝟙 _)) h

/-- **The chains of a connected reductive group**: transport to the output of an operation. -/
theorem isUniversallyLeftAdjointable_imagedAlong_toOutput {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : HopfAlgebra.IsReductive k H)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (hG : SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (ρ : Operation HeckeActionOperad.toFinPtd.{u + 1}) :
    Prestack.IsUniversallyLeftAdjointable (deRhamMap (imagedAlong (p := HeckeChain.toBase χ hχ)
      (hlift := exists_isHomLift_of_leftFibrations hG)
      (hfac := existsUnique_factor_of_leftFibrations hG) (toOutput ρ.hom ρ.root))) :=
  isUniversallyLeftAdjointable_imagedAlong _
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG (ComposableArrows.mk₁ ρ.hom) ρ.root)

end MainEquivalence

end
