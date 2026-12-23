import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.PointFormRules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Residue
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction

/-!
# Residue forms over larger fields

The residue form of a covector at a point of the curve is a Higgs field on the punctured disc, and
the residue form of an extension of the covector extends it.

## Main results

* `SatakeTheory.CoarseFunctor.isHiggsForm_pointForm`
* `SatakeTheory.CoarseFunctor.pointForm_of_isExtension`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open ClassicalLanglands.CurveBridge DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped PowerSeries LaurentSeries TensorProduct

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)} (hV : IsAffineOpen V)
  (hs : IsCoordinate X.hom s)

variable {R R' : CommAlgCat.{u} k} {x : testScheme R ⟶ X} (hx : ⊤ ≤ x.left ⁻¹ᵁ V)
  {x' : testScheme R' ⟶ X} (hx' : ⊤ ≤ x'.left ⁻¹ᵁ V) {φ : R ⟶ R'}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  {E' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R')} (e : MapOver (X ◁ testHom φ) E' E)
  {σ : discOver k R ⟶ E.tot} (hσ : σ ≫ E.proj = (pointCover hx hV hs).discι)
  {η : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R E)}
  {η' : Covector (X := bunStack X (hopfGroup k H)) (bunPoint R' E')}

variable (η) in
/-- **Residue forms are Higgs fields** on the punctured disc. -/
theorem isHiggsForm_pointForm : IsHiggsForm (pointForm hV hs hx hσ η) :=
  ⟨fun a v ↦ by
    have h1 := pointForm_smul hV hs hx hσ η a v
    rwa [show (laurentConst R).hom a = HahnSeries.C a from HahnSeries.ofPowerSeries_C a] at h1,
    pointForm_integral hV hs hx hσ η⟩

/-- **The residue form of an extension** of a covector extends the residue form. -/
theorem pointForm_of_isExtension (h : testHom φ ≫ x = x') {σ' : discOver k R' ⟶ E'.tot}
    (hσ' : σ' ≫ E'.proj = (pointCover hx' hV hs).discι) (he : σ' ≫ e.hom = discOverMap φ ≫ σ)
    (hη : η.IsExtension (bunHom φ e) η') (v : tangentSpace k H (R : Type u)⸨X⸩) :
    pointForm hV hs hx' hσ' η' (tangentBaseChange (LaurentSeries.mapCoeffAlgHom φ.hom) v) =
      φ.hom (pointForm hV hs hx hσ η v) :=
  pointForm_map hV hs hx hσ η hx' φ (J := ⊥) ⟨1, by simp⟩
    (fun a ↦ by rw [Ideal.mem_bot, sub_eq_zero]; exact (map_curveValue h hx hx' a).symm)
    (PowerSeries.mapAlgHom φ.hom) _ (ofPowerSeriesAlgHom_mapAlgHom k φ)
    (PowerSeries.map_C φ.hom.toRingHom)
    (by rw [map_curveValue h hx hx' s]; exact congrArg (_ + ·) (PowerSeries.map_X φ.hom.toRingHom))
    e hσ' he hη v

end SatakeTheory.CoarseFunctor

end
