import Canon.Lemmas.SatakeTheory.VacuumChart.Slice

/-!
# Atlases with a coordinate for each class of a positive root

## Main definition

* `SatakeTheory.CoarseFunctor.IsRootAtlas`: an affine space is an atlas of `Bun_{N,F}`, and its
  coordinates belong to positive roots.
-/

open CategoryTheory AlgebraicGeometry HopfAlgebra BunUnipotent LanglandsStatement
open ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (D : TwoChartCover X.hom)
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))

/-- An affine space with coordinates `x` is an atlas of `Bun_{N,F}` with free fibres, and the
coordinate `x j` belongs to the positive root `α j`. -/
structure IsRootAtlas {r : ℕ} (N : ℕ) {a₀ : BunUnipotentPoint P.toBorelTorus X F}
    (x : Fin r → a₀.borel.algebra) (α : Fin r → Λ) : Prop where
  bijective_aeval : Function.Bijective (MvPolynomial.aeval (R := k) x)
  exists_coproduct (a : BunUnipotentPoint P.toBorelTorus X F) :
    ∃ (b : BunUnipotentPoint P.toBorelTorus X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
      (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
        ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
          ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀
  mem_positiveRoots (j : Fin r) : α j ∈ P.positiveRoots
  card_eq_finrank : ∀ β ∈ P.positiveRoots, Nat.card {j // α j = β} = Module.finrank k
    (D.toTwoChartCurve.A ⧸ LinearMap.range (lineDifference
      (CommAlgCat.ofHom D.toTwoChartCurve.i₀) (CommAlgCat.ofHom D.toTwoChartCurve.i₁)
        (overlapPoint D c (Multiplicative.ofAdd β))))
  lineValue_eq {ψ} {l : P.simpleRoots → _} : HasRootFunctionals c ψ l → ∃ v : Fin r → k,
    (∀ j, v j ≠ 0 → ∃ h : α j ∈ P.simpleRoots, l ⟨α j, h⟩ ≠ 0) ∧
      (∀ β, l β ≠ 0 → ∃ j, α j = β ∧ v j ≠ 0) ∧ lineValue ψ a₀ = ∑ j, v j • x j

end SatakeTheory.CoarseFunctor
