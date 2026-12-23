import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.CoherentSheaves
import Canon.InfinityFoundations.LeftFibrationCategory
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.InfinityCat.UnitObjects
import Mathlib.RingTheory.DualNumber

/-!
# Affine open points
-/

namespace SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints

open _root_.DerivedGeometry

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

variable {k : Type u} [CommRing k]

section

variable {B X : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : X ⟶ B)

/-- Pushing forward along a triangle is composition. -/
theorem pointMap_comp {x y z : X _⦋0⦌} {e : Edge x y} {e' : Edge y z} {e'' : Edge x z}
    (s : Edge.CompStruct e e' e'') : pointMap π p e ≫ pointMap π p e' = pointMap π p e'' :=
  nerve.homEquiv_comp (s.map (p ≫ π))

end

/-- The identity point is strongly initial among the points of an affine prestack. -/
theorem isStronglyInitial_identityPoint (A : (animatedAlgebras k) _⦋0⦌) :
    InfinityCat.IsStronglyInitial (Prestack.Spec.identityPoint A) :=
  have := animatedAlgebras.quasicategory k
  InfinityCat.HomInitial.isStronglyInitial_identity A

/-- A point that is strongly initial among all points is an affine open. -/
theorem isAffineOpenPoint_of_isStronglyInitial {Y : Prestack k} {y : Y.points _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y) : Y.IsAffineOpenPoint y := by
  refine ⟨Set.univ, fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
    fun _ => trivial, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hy n (σ ≫ (InfinityCat.fullSubcomplex Y.points Set.univ).ι)
    (congrArg Subtype.val hσ)
  refine ⟨Subcomplex.lift τ (fun _ x _ _ => trivial), ?_⟩
  rw [← cancel_mono (InfinityCat.fullSubcomplex Y.points Set.univ).ι, Category.assoc]
  exact hτ

end

end SatakeTheory.RankOne.DerivedGeometry.AffineOpenPoints
