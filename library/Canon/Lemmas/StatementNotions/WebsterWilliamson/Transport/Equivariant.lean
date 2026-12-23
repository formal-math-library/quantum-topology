import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived
import Canon.StatementNotions.WebsterWilliamson.Charts.ConstructibleSheaf

/-!
# Equivariant complexes of projective systems

The equivariant complexes of sheaves on the charts of a quotient stack correspond to the equivariant
complexes of projective systems of sheaves on its lisse-étale site.
-/

open CategoryTheory Limits

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

/-- The equivariant complexes of sheaves on the charts are those that give equivariant complexes of
projective systems. -/
theorem inverseImage_latticeComplex :
    (latticeComplex S F E).inverseImage (toSystem S F (IntegerRing E)).mapDerivedPlus =
      Charts.constructibleComplex S F (IntegerRing E) ℓ := by
  let P : ObjectProperty (WeilSystem S F (IntegerRing E)) := fun V ↦ IsConstructible ℓ V.obj.a
  have : P.IsClosedUnderIsomorphisms := ⟨fun {V W} e h ↦
    (IsConstructible ℓ).prop_of_iso (X := V.obj.a) (Y := W.obj.a) ⟨e.hom.hom.f, e.inv.hom.f,
      congr(($(e.hom_inv_id)).hom.f), congr(($(e.inv_hom_id)).hom.f)⟩ h⟩
  have : P.Nonempty := ⟨_, isConstructible_of_isZero ((IsZero.iff_id_eq_zero _).2
    congr(($((isZero_zero (WeilSystem S F (IntegerRing E))).eq_of_src (𝟙 _) 0)).hom.f))⟩
  exact inverseImage_triangEnvelope_singleFunctor (toSystem S F (IntegerRing E)) P

end WebsterWilliamson.Weil
