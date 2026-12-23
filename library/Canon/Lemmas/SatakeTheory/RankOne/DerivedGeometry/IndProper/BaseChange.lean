import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Base change for left adjointable maps of prestacks

If `f : X ⟶ V` is left adjointable at the identity of `V`, then for every `g : U ⟶ V` an arrow
universal to pullback along `f` gives, pulled back to the fibre product and followed by the
transformation of its paths, one universal to pullback along the projection to `U`.  So left
adjoints of the two pullbacks satisfy base change.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [SSet.Quasicategory (moduleFamily k)]
  {X U V : Prestack k}

omit [SSet.Quasicategory (moduleFamily k)] in
/-- Pullback of sheaves along the identity. -/
theorem sheafPullback_id (S : Prestack k) : sheafPullback (𝟙 S) = 𝟭 _ := by
  rw [sheafPullback, op_id, qcohHo.map_id]
  rfl

omit [SSet.Quasicategory (moduleFamily k)] in
/-- The transformation of a fibre product starts at pullback along `f`, then the first
projection. -/
theorem ι₀_pullbackTransformation_eq (f : X ⟶ V) (g : U ⟶ V) :
    ι₀ ≫ fibreProduct.pullbackTransformation f g =
      underlyingPullback f ≫ underlyingPullback (fibreProduct.fst f g) :=
  (lift_const_pullbackHomotopy (fibreProduct.fst f g ≫ f) _ _ _
    (InfinityCat.pathFibreProduct.ι₀_homotopy f.hom g.hom)).trans (underlyingPullback_comp _ _)

omit [SSet.Quasicategory (moduleFamily k)] in
/-- The transformation of a fibre product ends at pullback along `g`, then the second
projection. -/
theorem ι₁_pullbackTransformation_eq (f : X ⟶ V) (g : U ⟶ V) :
    ι₁ ≫ fibreProduct.pullbackTransformation f g =
      underlyingPullback g ≫ underlyingPullback (fibreProduct.snd f g) :=
  (lift_const_pullbackHomotopy (fibreProduct.snd f g ≫ g) _ _ _
    (InfinityCat.pathFibreProduct.ι₁_homotopy f.hom g.hom)).trans (underlyingPullback_comp _ _)

end SatakeTheory.RankOne.DerivedGeometry.Prestack
