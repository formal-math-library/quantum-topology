import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.Lemmas.Comodule.CoeffSpan
import Canon.Lemmas.LanglandsTheory.ChainMoves.Loops
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions

/-!
# Modifications with small poles

The poles of a modification are seen in the representations of the group: a modification of position
at most `κ` has poles of order at most `κ χ` in the irreducible representation of highest weight
`χ`.

## Main definitions

* `MainEquivalence.HasSmallPoles`: the last bundle of a chain has small poles in the first one.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral PositiveGradedBialgebra
open LanglandsTheory.ChainMoves (Disc IsMove pointMap)
open LanglandsStatement.FactorisationOperation (heckeInputs)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)

/-- The moves from the last bundle of a chain to the first **have poles of order at most `κ χ`** in
irreducible representations of highest weight `χ`: the powers `κ χ` of an equation of the labels
make their coefficients regular. -/
def HasSmallPoles (κ : Λ →+ ℤ) (C : ChainPoint.{u, v} X (hopfGroup k H)) : Prop :=
  ∀ ⦃n₀ n₁ N : ChainNode C.operation⦄ (h₀ : n₀ ≤ N) (h₁ : n₁ ≤ N),
    n₀.support = Set.univ ∧ n₀.punctured = ∅ ∧ n₀.inputs = ∅ →
    n₁.support = Set.univ ∧ n₁.punctured = ∅ ∧ n₁.inputs = heckeInputs C.operation →
    N.support = Set.univ ∧ N.punctured = Set.univ →
    ∀ {s₀ : Disc C n₀ ⟶ (C.torsor n₀).tot} {hs₀ : s₀ ≫ (C.torsor n₀).proj = 𝟙 _}
      {s₁ : Disc C n₁ ⟶ (C.torsor n₁).tot} {hs₁ : s₁ ≫ (C.torsor n₁).proj = 𝟙 _}
      {b : Disc C N ⟶ hopfGroup k H}, IsMove h₁ h₀ hs₁ hs₀ b →
    ∀ {f : functionsFunctor.obj (n₀.disc C.points)}
      {u : (functionsFunctor.obj (N.disc C.points) : Type u)ˣ},
      graphsFunctionsIdeal (n₀.disc C.points) = Ideal.span {f} →
      (functionsFunctor.map (ChainNode.discHom C.disjoint h₀)).hom f = u →
    ∀ {V : FDComod.{u, u} k H} {χ : Λ}, Simple V → T.IsHighestWeight V χ →
      ∀ (η : V →ₗ[k] k) (v : V), ∃ a,
        (u ^ κ χ : (functionsFunctor.obj (N.disc C.points) : Type u)ˣ) *
            pointHom (pointMap (AlgHom.id k _) b) (FDComod.coeffMap V η v) =
          (functionsFunctor.map (ChainNode.discHom C.disjoint h₀)).hom a

end MainEquivalence

end
