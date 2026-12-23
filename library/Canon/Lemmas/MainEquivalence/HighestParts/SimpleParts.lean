import Canon.Lemmas.MainEquivalence.HighestParts.DualParts
import Canon.Lemmas.MainEquivalence.HighestParts.IrreducibleLabels

/-!
# Highest parts of irreducible labels

The highest part of an irreducible representation, in any degree, is irreducible or zero.

## Main results

* `MainEquivalence.HighestPart.simple_or_isZero`
* `MainEquivalence.HighestPart.exists_simple_or_isZero`: the same for irreducible labels.
-/

universe u

open CategoryTheory HopfAlgebra FDComod Limits

namespace MainEquivalence.HighestPart

variable {k H X A L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [CommRing A]
  [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L] [IsAlgClosed k] [CharZero k]
  [Module.Free ℤ X] [Module.Finite ℤ X] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {l : X →+ ℤ} {T : BorelTorus k H X} {T' : BorelTorus k L X} {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
  {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ} (hH : IsReductive k H)
  (hl : T.IsDominant l) (hD : IsLeviDatum T.torus l π ι ρ ζ)
  (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π))
  (hT : T'.torus.comp (ι.comp π) = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0})

include hH hl hD hT hpos

/-- **Highest parts of irreducible representations** are irreducible or zero. -/
theorem simple_or_isZero (V : FDComod.{u, u} k H) [Simple V] {w : ℤ} (hw : levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (corestrictObj (ofDegree k H w) V)) :
    Simple (D.functor.obj ⟨_, hw⟩) ∨ IsZero (D.functor.obj ⟨_, hw⟩) := by
  obtain ⟨μ, hμ⟩ := exists_isHighestWeight hH T V
  obtain ⟨h, h₁, h₂⟩ := D.isHighestWeight_functor_obj hH hl hD hT hpos hμ hw
  refine h.eq_or_lt.imp (fun h => (h₁ h).1) fun h => (IsZero.iff_id_eq_zero _).2 ?_
  exact hom_ext (LinearMap.ext fun v => (h₂ h).elim _ _)

/-- **Highest parts of irreducible labels** are irreducible or zero. -/
theorem exists_simple_or_isZero {d : ℕ} {V : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus)).FullSubcategory}
    (hV : IsIrreducibleLabel d V) : ∃ (q : _) (_ : (ofBounded _).obj q ≅ V),
      Nonempty (⟨d⟩ ⟶ (representationDegree _).obj q) ∧
        (Simple ((ofBounded _ ⋙ D.functor).obj q) ∨ IsZero ((ofBounded _ ⋙ D.functor).obj q)) := by
  obtain ⟨U, _, ⟨i⟩⟩ := hV
  exact ⟨(degreeInclusion _ d).obj U, i, ⟨𝟙 _⟩, D.simple_or_isZero hH hl hD hT hpos U.obj _⟩

end MainEquivalence.HighestPart
