import Canon.Lemmas.SatakeTheory.Tori.Modification.DegreeShift
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.Unique
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Degrees
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.HeckeTwist

/-!
# Modifications for a torus at a moving point are twists

Over a reduced algebra a point of the Hecke stack of a split torus at one moving point is the twist
of its first bundle as soon as it shifts the degrees along the coordinates as the twist does.

## Main results

* `SatakeTheory.Tori.isTwist_of_hasDegrees`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.TrivialisedTorsor ClassicalLanglands
open AlgebraicGeometry.Autoduality HopfAlgebra LanglandsStatement
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : OffDiagonal X (multiplicativeGroup k)}
  (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine = (graphIdealClass (𝟙 X))⁻¹)
  {H : Type u} [CommRing H] [HopfAlgebra k H] {r : ℕ}
  (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
  {ρ : hopfGroup k H ⊗ multiplicativeGroup k ⟶ hopfGroup k H} [IsMonHom ρ]
  (hρ : lift (𝟙 (hopfGroup k H)) 1 ≫ ρ = 𝟙 (hopfGroup k H)) {n : Fin r → ℤ}
  (hn : ∀ i, lift 1 (𝟙 _) ≫ ρ ≫ algHomEquivSpec (coordinate e i : AddMonoidAlgebra k ℤ →ₐ[k] H) =
    power k (n i))
  [IsAffineHom (hopfGroup k H).hom] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]

include hD hn

/-- **A modification for a torus at one point over a reduced algebra is a twist** when it shifts
the degrees as the twist does. -/
theorem isTwist_of_hasDegrees {A : HeckePoint X (hopfGroup k H) PUnit.{u + 1}}
    (hA : _root_.IsReduced A.algebra) {d : Fin r → ℤ}
    (hs : HasDegrees (coordinate e) d ⟨A.algebra, A.source⟩)
    (ht : HasDegrees (coordinate e) (d + n) ⟨A.algebra, A.target⟩) : IsTwist D hρ A := by
  let S := (algSpec (CommRingCat.of k)).obj (op A.algebra)
  have : AlgebraicGeometry.IsReduced S.left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of A.algebra)))
  let j := graphsComplementι A.points
  let m : MapOver j (A.source.pullback j) A.target :=
    (MapOver.ofIso A.modification).compOver (.ofPullback A.target j) (Category.id_comp _)
  obtain ⟨t, ht⟩ := exists_mapOver_of_degrees (A.points ⟨⟩)
    (range_graphsComplementι_of_unique A.points) e m (offTwist D hρ A) fun i => by
      have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e i)
      exact ⟨d i + n i, ht i, hasFibreDegree_twist hD hρ (hn i) (hs i) (A.points ⟨⟩)⟩
  refine ⟨(MapOver.idMap A.target (by simp)).compOver t (Category.comp_id _), ?_⟩
  change _ ≫ _ ≫ 𝟙 _ ≫ t.hom = _
  rw [Category.id_comp, ← Category.assoc]
  exact ht

end SatakeTheory.Tori

end
