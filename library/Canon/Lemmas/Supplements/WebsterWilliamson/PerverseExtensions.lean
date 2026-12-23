import Canon.Lemmas.Supplements.WebsterWilliamson.SummandExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerverseDegrees
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationUnique

/-!
# Extensions of perverse complexes

The middle term of a distinguished triangle is perverse, if the other two terms are. So the steps of
a finite filtration and their quotients are perverse, if the graded pieces are.

## Main results

* `IsPerverse` is closed under extensions: an instance of `ObjectProperty.IsTriangulatedClosed₂`.
* `Supplements.WebsterWilliamson.isPerverse_shift_quotient`: the quotients of the steps of a
  filtration.
-/

open CategoryTheory DerivedCategory Limits Pretriangulated WebsterWilliamson QuotientStack Adic
open FurtherNotions.WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

section Shift

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
  (d : ℤ)

instance [P.ContainsZero] : (P.shift d).ContainsZero :=
  ⟨_, isZero_zero _, P.prop_of_isZero ((shiftFunctor C d).map_isZero (isZero_zero _))⟩

instance [Pretriangulated C] [P.IsTriangulatedClosed₂] : (P.shift d).IsTriangulatedClosed₂ :=
  .mk' fun T hT ↦ P.ext_of_isTriangulatedClosed₂ _ (T.shift_distinguished hT d)

end Shift

section InverseImage

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [Preadditive C] [Preadditive D]
  (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] (G : C ⥤ D)

instance [G.Additive] [P.ContainsZero] : (P.inverseImage G).ContainsZero :=
  ⟨_, isZero_zero _, P.prop_of_isZero (G.map_isZero (isZero_zero _))⟩

instance [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D] [G.CommShift ℤ]
    [G.IsTriangulated] [P.IsTriangulatedClosed₂] : (P.inverseImage G).IsTriangulatedClosed₂ :=
  .mk' fun T hT ↦ P.ext_of_isTriangulatedClosed₂ _ (G.map_distinguished T hT)

end InverseImage

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

section Lattices

variable (P : ObjectProperty (Plus (ModuleSystem S F E))) [P.IsClosedUnderIsomorphisms]

instance [P.ContainsZero] : (HasLattice P).ContainsZero :=
  ⟨_, (ofLattice S F E).map_isZero (isZero_zero _), ObjectProperty.le_retractClosure _ _
    (ObjectProperty.prop_map_obj _ _ (ObjectProperty.prop_zero
      (P.inverseImage (constructibleComplex S F E).ι)))⟩

instance [P.ContainsZero] [P.IsTriangulatedClosed₂] : (HasLattice P).IsTriangulatedClosed₂ :=
  isTriangulatedClosed₂_retractClosure (P.inverseImage (constructibleComplex S F E).ι)

end Lattices

instance : (IsPerverse (S := S) (F := F) (E := E)).ContainsZero :=
  isPerverse_eq S F E ▸ inferInstance

/-- **Extensions of perverse complexes** are perverse. -/
instance : (IsPerverse (S := S) (F := F) (E := E)).IsTriangulatedClosed₂ :=
  isPerverse_eq S F E ▸ inferInstance

/-- If a shift makes the graded pieces of a finite filtration perverse, then it makes all quotients
of two steps perverse. -/
theorem isPerverse_shift_quotient {W : Triangulated.SpectralObject (RationalComplex S F E) EInt}
    (hW : ∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
      ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤)))
    {d : ℤ} (h : ∀ i, IsPerverse ((W.graded i)⟦d⟧)) {i j : EInt} (hij : i ≤ j) :
    IsPerverse ((W.quotient hij)⟦d⟧) :=
  have ⟨_, _, ha, hb⟩ := hW
  SpectralObject.prop_quotient W ha hb (fun _ ↦ (IsPerverse.shift d).prop_of_isZero)
    (IsPerverse.shift d).ext_of_isTriangulatedClosed₂ hij fun q _ _ ↦ h q

end Supplements.WebsterWilliamson
