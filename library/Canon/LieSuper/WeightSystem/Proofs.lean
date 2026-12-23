import Canon.LieSuper.WeightSystem.Statements
import Canon.Lemmas.LieSuper.Kac.Classification
import Canon.Lemmas.Vassiliev.NonLie.Assembly

/-!
# Vassiliev invariants that do not come from Lie superalgebras: proof

Let `y` be the closed diagram obtained by inserting Vogel's element `Jacobi.Lambda.vogelU` in
the Mercedes-Benz diagram; it is not zero. A rational functional that does not vanish on `y`
gives, by the fundamental theorem of Vassiliev invariants, a Vassiliev invariant of knots of
order at most `35` whose symbol takes a value that is not zero on a combination of chord
diagrams equal to `y`. On a direct sum of simple Lie superalgebras the universal weight system
of `y` is a sum over the summands of the character of the summand at `vogelU` times a multiple
of the constant of its Killing form; a summand with Killing form zero contributes nothing, and a
simple Lie superalgebra with a Killing form that is not zero is, by Kac's classification, a Lie
algebra, `sl(m|n)` with `m ≠ n`, `osp(m|2n)`, `G(3)` or `F(4)`, on which the character of
`vogelU` vanishes.
-/

open scoped Manifold

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the space
-- `ℝ³` gets its structure of a manifold over itself by another path.
attribute [local instance 2000] chartedSpaceSelf

universe u

namespace LieSuper

open Knot

/-- **Vassiliev invariants that do not come from Lie superalgebras**, proved. There are a natural
number `n` and a complex Vassiliev invariant of knots in `ℝ³` of order at most `n` whose symbol
in order `n` is not a complex linear combination of the functions `D ↦ ξ (φ_g D)` on the chord
diagrams with `n` chords, where `g` is a finite-dimensional complex Lie superalgebra that is
simple or a direct sum of simple ones, metrized by a form, `φ_g` is its universal weight system
and `ξ` is a linear functional on the supercentre of `U(g)`.

Route: the source states the result in prose and refers to Vogel and to Lieberum; its §7.6.5
sketches Vogel's construction, an element of `Λ` inserted in the Mercedes-Benz diagram. Here
`n = 35` and the element is `Jacobi.Lambda.vogelU`. (1) The closed diagram `y` of the element
is not zero (`Jacobi.mercedesAct_vogelU_ne_zero`): a `D(2,1;α)` detects the element, as in the
source (`Jacobi.Lambda.vogelU_ne_zero`), and the source's Lemma 7.4.4 is
`Jacobi.mercedesAct_injective`. So a rational functional does not vanish on it; composed with the
deframing it is the symbol of a Vassiliev invariant by the fundamental theorem
(`Vassiliev.exists_isSymbol_closedDeframe`), and `y` is a combination of chord diagrams with
`35` chords fixed by the deframing:
`LieSuper.exists_isSymbol_notMem_span_universalWeightSystem_of_vogelCharacter`. (2) A functional
on `U(g)` composed with the universal weight system of a direct sum of simple Lie superalgebras
is a sum over the summands of the character at `vogelU` times the constant of the Killing form
times a Casimir term, so it vanishes on `y` once the character of `vogelU` vanishes on every
simple summand whose Killing form is not zero:
`LieSuperalgebraB.map_mercedesAct_eq_zero_of_isDirectSumOfSimple`. (3) Departure: the source
does not say why the character vanishes; here it is Kac's classification of the simple Lie
superalgebras with a Killing form that is not zero, proved through a Cartan subspace
(`LieSuperalgebraB.IsMetrized.exists_isCartanSubspace_of_isSimple`), the roots and their
classification (`LieSuperalgebraB.SuperRootDatum.exists_isType`), which give Chevalley
generators with the Gram matrix of one of six families
(`LieSuperalgebraB.IsSimple.exists_cartanDatum_of_killing_ne_zero`), and the isomorphism
theorem for Chevalley generators
(`LieSuperalgebraB.CartanDatum.isIsomorphic_of_hasGram_of_isMetrized`):
`LieSuperalgebraB.IsSimple.isBasicSimple_of_killing_ne_zero`. (4) On a basic simple Lie
superalgebra that is not a `D(2,1;α)` the character of `vogelU` vanishes
(`LieSuperalgebraB.IsBasicSimple.vogelCharacter_vogelU`), and the Killing form of `D(2,1;α)` is
zero (`LieSuperalgebraB.IsDTwoOneAlpha.supertrace_bracket_comp_bracket`):
`LieSuperalgebraB.IsSimple.vogelCharacter_vogelU_of_killing_ne_zero`. -/
theorem exists_isSymbol_notMem_span_universalWeightSystem_proved :
    ∃ (n : ℕ) (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ)
      (f : {D : ChordDiagram.OnCircles 1 // D.order = n} → ℂ),
      Link.IsVassilievOfOrderLE n v ∧ Vassiliev.IsSymbol n v f ∧
      f ∉ Submodule.span ℂ {w | ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module ℂ L)
        (_ : FiniteDimensional ℂ L) (g : LieSuperalgebraB ℂ L) (B : LinearMap.BilinForm ℂ L)
        (h : g.IsMetrized B) (ξ : superCenter (UniversalEnveloping.part g) →ₗ[ℂ] ℂ),
        g.IsDirectSumOfSimple ∧ w = fun D => ξ (universalWeightSystem g B h D.1)} :=
  exists_isSymbol_notMem_span_universalWeightSystem_of_vogelCharacter
    fun _ _ _ _ _ _ hs h hK => hs.vogelCharacter_vogelU_of_killing_ne_zero h hK

end LieSuper
