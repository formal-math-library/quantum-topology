import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.LanglandsSpectral.ICN.CoveredPart
import Canon.MainEquivalence.OpenOrbit

/-!
# The part of a quotient stack under an orbit

Let an affine group act on an affine scheme and let `Z` be a stack under the quotient.  A point `v`
of the scheme gives a part of `Z`: the points that lie in the orbit of `v` after étale coverings.
For an open orbit this part is the classifying stack of the stabiliser.

## Main definitions

* `MainEquivalence.quotientPoint c B κ`: the point of the quotient of a point `κ` of the scheme.
* `MainEquivalence.orbitPart ζ v`: the part of `Z` under the orbit, with the inclusion `orbitPartι`.
* `MainEquivalence.stabiliserMap v h`: from the classifying prestack of a subgroup that fixes `v`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral Opposite SatakeTheory.DerivedFoundations
  Simplicial

namespace MainEquivalence

variable {k H R : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {c : AffineCoaction k H R} {Z : Prestack k}

variable (c) in
/-- A point of the quotient of an affine scheme by an affine group. -/
abbrev quotientPoint (B : CommAlgCat.{u} k) (κ : R →ₐ[k] B) :
    (ClassicalPrestack.quotient (affineAction c)).obj :=
  (⟨B, CommAlgCat.ofHom κ⟩ : (affineAction c).QuotientPoint)

variable (ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj) (v : R →ₐ[k] k)

/-- The part of a stack under the quotient that is covered by the orbit of the point `v`. -/
abbrev orbitPart : Prestack k :=
  coveredPart (D := Z) (𝟙 Z.obj) fun _ : PUnit.{u + 2} =>
    ζ.left.app (op ⦋0⦌) (nerveEquiv.symm (quotientPoint c (.of k k) v))

/-- Its inclusion. -/
abbrev orbitPartι : orbitPart ζ v ⟶ Z :=
  ObjectProperty.homMk (coveredPartι (D := Z) (𝟙 Z.obj) _)

section Stabiliser

variable {P : Type u} [CommRing P] [HopfAlgebra k P] {v : R →ₐ[k] k} {π : H →ₐc[k] P}

/-- The translates of a point over the ground ring are its values under the orbit map. -/
theorem translate_ofId_comp {A : Type u} [CommRing A] [Algebra k A] (g : H →ₐ[k] A) :
    translate c.coact g ((Algebra.ofId k A).comp v) = g.comp (orbitMap c v) := by
  refine Eq.trans ?_ (comp_translate c.coact g (AlgHom.id k H) _).symm
  rw [AlgHom.comp_id, ← AlgHom.comp_assoc, Subsingleton.elim (g.comp (Algebra.ofId k H))]

/-- The points of a subgroup that fixes a point act on it trivially. -/
theorem act_quotientPoint (h : (π : H →ₐ[k] P).comp (orbitMap c v) = (Algebra.ofId k P).comp v)
    {A B : CommAlgCat.{u} k} (m : A ⟶ B) (p : HopfAlgebra.Points k P B) :
    (affineAction c).act B (pointsPrecomp π B p) ((affineAction c).space.map m
      (quotientPoint c A ((Algebra.ofId k A).comp v)).point) =
        (quotientPoint c B ((Algebra.ofId k B).comp v)).point := by
  refine CommAlgCat.hom_ext ?_
  have h₁ : m.hom.comp ((Algebra.ofId k A).comp v) = (Algebra.ofId k B).comp v := by
    rw [← AlgHom.comp_assoc, Subsingleton.elim (m.hom.comp (Algebra.ofId k A))]
  refine (congrArg (translate c.coact _) h₁).trans ((translate_ofId_comp _).trans ?_)
  let q : P →ₐ[k] B := (p : WithConv (P →ₐ[k] B)).ofConv
  exact (congrArg q.comp h).trans
    (congrArg (AlgHom.comp · v) (Subsingleton.elim (q.comp (Algebra.ofId k P)) (Algebra.ofId k B)))

variable (v) in
/-- The map from the classifying prestack of a subgroup that fixes a point to the quotient. -/
def stabiliserMap (h : (π : H →ₐ[k] P).comp (orbitMap c v) = (Algebra.ofId k P).comp v) :
    (ClassicalPrestack.classifying (affineGroupFunctor k P)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient (affineAction c)).toBasedCategory where
  obj a := quotientPoint c a.base ((Algebra.ofId k a.base).comp v)
  map {_ b} m := ActedFunctor.QuotientPoint.Hom.mk (A := affineAction c) m.base
    (pointsPrecomp π b.base m.elem) (act_quotientPoint h m.base m.elem)
  map_id a := ActedFunctor.QuotientPoint.Hom.ext (A := affineAction c) rfl
    (map_one (pointsPrecomp π a.base))
  map_comp {_ _ d} _ g := ActedFunctor.QuotientPoint.Hom.ext (A := affineAction c) rfl
    (map_mul (pointsPrecomp π d.base) g.elem _)
  w := rfl

end Stabiliser

end MainEquivalence

end
