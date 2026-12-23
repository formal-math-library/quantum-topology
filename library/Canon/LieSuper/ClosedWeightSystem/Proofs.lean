import Canon.LieSuper.ClosedWeightSystem.Statements
import Canon.Lemmas.LieSuper.Ladder.DTwoOneWitness
import Canon.Lemmas.LieSuper.Universal.BasicSemisimple

/-!
# A closed diagram on which the weight systems of Lie superalgebras vanish: proof

The element of Vogel's algebra `Λ` is `Jacobi.Lambda.vogelU`, a product of five polynomials in
the triangle `t` and the ladders `x_3` and `x_5`. On a simple metrized Lie superalgebra the
character of `Λ` is a ring homomorphism, its value at `t` is half the constant of the Killing
form, and its value at the ladder `x_k` is read off from the ladder operator
(`LieSuperalgebraB.diagramTensor_vogelX`). For `sl(m|n)`, `psl(n|n)`, `osp(m|2n)` and the
exceptional Lie algebras the rung operator satisfies a cubic relation on the symmetric tensors,
which gives the values at all ladders in terms of three parameters, and each family is killed by
one factor of the element; for `G(3)`, `F(4)` and `D(2,1;2)` the ladder operators are computed
in the models.
-/

universe u

namespace LieSuperalgebraB

open Jacobi

/-- **Vogel's closed diagram not detected by Lie superalgebras**, proved. There is an element
`λ` of Vogel's algebra `Λ` such that: its character is nonzero for some basic simple complex Lie
superalgebra `D(2,1;α)` with a metrizing form; its character is zero for every basic simple
complex Lie superalgebra that is not isomorphic to any `D(2,1;α)`, with any metrizing form; the
closed diagram `λ · t₁`, where `t₁` is the Mercedes-Benz diagram, is not zero; and the universal
weight system of every finite direct sum of basic simple complex Lie superalgebras (the zero Lie
superalgebra included), with any metrizing form, vanishes on `λ · t₁`, and with it the weight system
of every representation by matrices on a finite-dimensional super vector space.

Route: the source only sketches Vogel's construction and refers to Vogel and to Lieberum for the
details; the one result that it cites, its Lemma 7.4.4 (the map `G ↦ G ∨ t₁` is injective), is
`Jacobi.mercedesAct_injective`, which gives `Jacobi.mercedesAct_vogelU_ne_zero`. Departure: the
element is not Vogel's but `Jacobi.Lambda.vogelU`, a polynomial in the triangle and the ladders
`x_3`, `x_5` (`Jacobi.vogelX_mem_lambda`), and its characters are computed here directly. (1) The
tensor of the ladder `x_k` is a matrix coefficient of the ladder operator:
`LieSuperalgebraB.diagramTensor_vogelX`; so one value of the ladder operator on a simple Lie
superalgebra gives the character at `x_k`: `LieSuperalgebraB.HasLadderValue.vogelCharacter_eq`. (2)
A cubic relation for the rung operator on the symmetric tensors gives all ladder operators:
`LieSuperalgebraB.ladderOp_eq_of_hasRungCubic`; the relation holds for `sl(m|n)` and `psl(n|n)`
(`LieSuperalgebraB.IsSl.exists_hasVogelParameters`,
`LieSuperalgebraB.IsPsl.exists_hasVogelParameters`), for `osp(m|2n)`
(`LieSuperalgebraB.IsOsp.exists_hasVogelParameters`) and, by the classification of the simple Lie
algebras and the quartic trace identity of the exceptional ones, for every simple Lie algebra that
is not of these kinds (`LieSuperalgebraB.exists_isSl_or_isOsp_or_hasVogelParameters`). (3) For
`G(3)` and `F(4)` the ladder operator with three rungs is computed in the models
(`LieSuperalgebraB.IsGThree.exists_hasLadderValue`,
`LieSuperalgebraB.IsFFour.exists_hasLadderValue`). Together:
`LieSuperalgebraB.IsBasicSimple.vogelCharacter_vogelU`. (4) For `D(2,1;2)` the Killing form vanishes
and the ladder operators with three and five rungs are computed in the model:
`LieSuperalgebraB.exists_isDTwoOneAlpha_vogelCharacter_vogelU_ne_zero`. (5) On a direct sum the
universal weight system of `λ · t₁`, composed with a linear functional on `U(g)`, is the sum over
the summands of the character at `λ` times the value on `t₁`, which vanishes for `D(2,1;α)` because
its Killing form is zero: `LieSuperalgebraB.closedUniversalWeightSystem_eq_zero_of_mercedesAct_eq`;
and for representations:
`LieSuperalgebraB.weightSystem_mercedesAct_eq_zero_of_isBasicSemisimple`. -/
theorem exists_vogelAlgebra_vertexAct_mercedes_ne_zero_and_weightSystem_eq_zero_proved :
    ∃ u : Jacobi.Lambda,
      (∃ (L : Type u) (_ : AddCommGroup L) (_ : Module ℂ L) (g : LieSuperalgebraB ℂ L)
          (B : LinearMap.BilinForm ℂ L) (α : ℂ),
          g.IsBasicSimple ∧ g.IsDTwoOneAlpha α ∧ g.IsMetrized B ∧ g.vogelCharacter B u ≠ 0) ∧
      (∀ (L : Type u) [AddCommGroup L] [Module ℂ L] (g : LieSuperalgebraB ℂ L)
          (B : LinearMap.BilinForm ℂ L),
          g.IsBasicSimple → (¬∃ α : ℂ, g.IsDTwoOneAlpha α) → g.IsMetrized B →
            g.vogelCharacter B u = 0) ∧
      Jacobi.mercedesAct u ≠ 0 ∧
      ∀ (L : Type u) [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
        (g : LieSuperalgebraB ℂ L) (B : LinearMap.BilinForm ℂ L),
        Subsingleton L ∨ g.IsBasicSemisimple → g.IsMetrized B →
          (∀ (n : ℕ) (t s : Fin n → ℕ) (D : ∀ i, Jacobi.Diagram (Fin (t i)) (Fin (s i)))
              (a : Fin n → ℚ), Jacobi.mercedesAct u = ∑ i, a i • (D i).closedClass ℚ →
            g.closedUniversalWeightSystem B (∑ i, (a i : ℂ) • (D i).closedClass ℂ) = 0) ∧
          ∀ (r : ℕ) (ε : Fin r → ZMod 2) (ρ : L →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ),
            g.IsRepresentation ε ρ → g.weightSystem ℚ B ε ρ (Jacobi.mercedesAct u) = 0 :=
  ⟨Lambda.vogelU, exists_isDTwoOneAlpha_vogelCharacter_vogelU_ne_zero.{u, 0} (K := ℂ),
    fun _ _ _ _ _ hbs hD hm => hbs.vogelCharacter_vogelU hD hm, mercedesAct_vogelU_ne_zero,
    fun _ _ _ _ _ _ hg hm =>
      ⟨fun _ _ _ _ _ => closedUniversalWeightSystem_eq_zero_of_mercedesAct_eq Lambda.vogelU
        (fun _ _ _ _ _ hs hD h => hs.vogelCharacter_vogelU hD h) hg hm,
      fun _ _ _ => weightSystem_mercedesAct_eq_zero_of_isBasicSemisimple Lambda.vogelU
        (fun _ _ _ _ _ hs hD h => hs.vogelCharacter_vogelU hD h) hg hm⟩⟩

end LieSuperalgebraB
