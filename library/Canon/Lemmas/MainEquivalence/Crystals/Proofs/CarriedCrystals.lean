import Canon.Lemmas.MainEquivalence.TStructure.Proofs.HalfTwisted
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.MainEquivalence.BorelDegree

/-!
# Crystals carried by points with a property

A half-twisted crystal is carried by a set of points if it has no maps to the half-twisted crystals
that vanish at these points.

## Main definitions

* `MainEquivalence.IsCarriedOver`: this property.
* `MainEquivalence.ofBorelDegree`: the bundles with a reduction to the Borel subgroup of one of
  given degrees.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra
  LanglandsStatement SatakeTheory
open SatakeTheory.OneLabel (ZeroOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Carried

variable {B : ClassicalPrestack k} {L : StackLine B} {U U' : ObjectProperty B.obj}
  {A A' : StableHomotopy (isStableCategory_halfTwisted L)}

/-- A half-twisted crystal is *carried* by the points with a property if it has no maps to
half-twisted crystals that vanish at these points. -/
def IsCarriedOver (U : ObjectProperty B.obj)
    (A : StableHomotopy (isStableCategory_halfTwisted L)) : Prop :=
  ∀ Z, ZeroOver {y | U (SquareRootPoint.point y)}
    ((SatakeTheory.MainEquivalence.ofHalfTwisted L).obj Z) → ∀ f : A ⟶ Z, f = 0

/-- Isomorphic crystals are carried by the same points. -/
theorem IsCarriedOver.of_iso (h : IsCarriedOver U A) (i : A ≅ A') : IsCarriedOver U A' :=
  fun Z hZ f => by rw [← cancel_epi i.hom, h Z hZ (i.hom ≫ f), comp_zero]

/-- Crystals are carried by larger sets of points. -/
theorem IsCarriedOver.mono (h : IsCarriedOver U A) (hU : U ≤ U') : IsCarriedOver U' A :=
  fun Z hZ f => h Z (fun y hy => hZ y (hU _ hy)) f

end Carried

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} {H Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}

/-- The bundles that come from families of finite type with a reduction to the Borel subgroup of one
of the degrees `D`. -/
def ofBorelDegree (P : BorelTorus k H Λ) (D : Set (Module.Dual ℤ Λ)) :
    ObjectProperty (bunStack X (hopfGroup k H)).obj := fun E =>
  ∃ (E₀ : BunPoint X (hopfGroup k H)) (d : Module.Dual ℤ Λ), d ∈ D ∧
    Algebra.FiniteType k E₀.algebra ∧ HasBorelDegree P E₀ d.toAddMonoidHom ∧ Nonempty (E₀ ⟶ E)

/-- More degrees, more bundles. -/
theorem ofBorelDegree_mono {D D' : Set (Module.Dual ℤ Λ)} (h : D ⊆ D') :
    ofBorelDegree (X := X) P D ≤ ofBorelDegree P D' :=
  fun _ ⟨E₀, d, hd, h'⟩ => ⟨E₀, d, h hd, h'⟩

end MainEquivalence

end
