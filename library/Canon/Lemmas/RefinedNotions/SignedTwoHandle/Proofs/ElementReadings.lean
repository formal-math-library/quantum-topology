/-
Elements of the Floer groups over the integers up to sign, read in a theory of bends.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SurfaceGroups

/-!
# Elements up to sign

An element of an abelian group, up to sign, is a morphism from the integers in the category of
groups with signs.  So the elements of the Floer groups over the integers of a based manifold, up to
sign, are morphisms to the objects of the pairs of handlebodies in which these groups are read.

## Main definitions

* `RefinedNotions.SignedNaturality.SignedGroup.point`: the morphism of an element.
* `RefinedNotions.SignedNaturality.PlainReading.point`: the reading of an element.

## Main results

* `RefinedNotions.SignedNaturality.PlainReading.point_eq_iff`: equal readings.
-/

noncomputable section

open CategoryTheory Canon FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality BasedSurface
open StatementNotions
open scoped Manifold ContDiff Polynomial

namespace RefinedNotions.SignedNaturality

namespace SignedGroup

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {x y : A}

/-- The morphism from the integers that takes one to the element `x`, up to sign. -/
def point (x : A) : ofGroup ℤ ⟶ ofGroup A := map (zmultiplesHom A x)

/-- Elements with one morphism are equal up to sign. -/
theorem point_eq_iff : point x = point y ↔ y = x ∨ y = -x := by
  refine map_eq_iff.trans (or_congr ⟨fun h => ?_, ?_⟩ ⟨fun h => ?_, ?_⟩)
  · simpa using h 1
  · rintro rfl _
    rfl
  · simpa using h 1
  · rintro rfl k
    simp

/-- Homomorphisms carry morphisms of elements along. -/
theorem point_comp_map (f : A →+ B) (x : A) : point x ≫ map f = point (f x) :=
  map_eq_iff.2 (.inl fun k => (map_zsmul f k x).symm)

end SignedGroup

variable {X : BasedThreeManifold} {s : X.SpinClass} {M : ModelTheory signedPairs SignedGroup.{0}}
  {F F' : BasedSurface} {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
  {o' : n'.diagram.Orientations} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {P : SignedPair F} {P' : SignedPair F'}

namespace PlainReading

variable (G : PlainReading s M)

/-- An element of the Floer group of a vertex, up to sign, in the object of its pair. -/
def point (ho : IsAbsoluteFor s o) (h : IsUnsignedPair s n.diagram d P) (x : integralGroup n o) :
    SignedGroup.ofGroup ℤ ⟶ M.toBendTheory.obj P :=
  SignedGroup.point x ≫ G.homAll ho h

variable {G} {ho : IsAbsoluteFor s o} {ho' : IsAbsoluteFor s o'}
  {h : IsUnsignedPair s n.diagram d P} {h' : IsUnsignedPair s n'.diagram d' P'}

/-- **Elements with one reading** are equal up to sign. -/
theorem point_eq_iff {x y : integralGroup n o} :
    G.point ho h x = G.point ho h y ↔ y = x ∨ y = -x :=
  have := G.mono_homAll ho h
  (cancel_mono (G.homAll ho h)).trans SignedGroup.point_eq_iff

/-- Isomorphisms of Floer groups that are read as `c` carry readings along by `c`. -/
theorem point_apply {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    {c : M.toBendTheory.obj P ⟶ M.toBendTheory.obj P'}
    (H : officialHom e ≫ G.homAll ho' h' = G.homAll ho h ≫ c) (x : integralGroup n o) :
    G.point ho' h' (e x) = G.point ho h x ≫ c := by
  have h1 : SignedGroup.point (e x) = SignedGroup.point x ≫ officialHom e :=
    (SignedGroup.point_comp_map e.toLinearMap.toAddMonoidHom x).symm
  rw [point, point, h1, Category.assoc, H, Category.assoc]

end PlainReading

end RefinedNotions.SignedNaturality

end
