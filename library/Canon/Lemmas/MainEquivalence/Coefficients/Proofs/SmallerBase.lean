import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus

/-!
# Coefficients over a smaller base

The coefficient of a crystal over an algebra is obtained from its coefficient over an algebra above
it, by another twisted direct image. So a crystal without coefficient over the second has none over
the first.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_coefficient_comp`.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {R S : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing S] [Algebra k S]
  [Algebra.Smooth k S] {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)]

/-- A crystal without coefficient over an algebra has none over the algebras below it. -/
theorem isZero_coefficient_comp {f : S →ₐ[k] X.p.obj w} {ψ : X.p.obj w}
    {F : StableHomotopy (Prestack.isStableCategory_qcoh X.deRham)}
    (h : IsZero ((coefficient w f ψ).obj F)) (g : R →ₐ[k] S) (φ : S) :
    IsZero ((coefficient w (f.comp g) (ψ + f φ)).obj F) := by
  obtain ⟨e⟩ := nonempty_exponentialTwist_directImage f φ
  let M := (exponentialTwist ψ).obj ((chartComplex w).obj F)
  let i : (exponentialTwist (ψ + f φ)).obj ((chartComplex w).obj F) ≅
      (exponentialTwist (f φ)).obj M :=
    (exponentialTwistAdd ψ (f φ)).symm.app _
  have h' : IsZero ((exponentialTwist φ).obj ((directImage f).obj M)) :=
    (exponentialTwist φ).map_isZero h
  have h'' := (directImage g).map_isZero (h'.of_iso (e.app M))
  exact (h''.of_iso ((directImageComp g f).app _)).of_iso ((directImage (f.comp g)).mapIso i)

end SatakeTheory.CoarseFunctor.Joint

end
