/-
The centre of the skein algebra of the torus.
-/
import Canon.Lemmas.Skein.QuantumTorusCenter
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Lemmas.Skein.TorusCurveSpan
import Canon.Lemmas.Skein.Shadow.Span
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.Orientation.Basic

/-!
# The centre of the skein algebra of the torus

Over a commutative ring without zero divisors and at a unit `A` which is not a root of unity,
the centre of the Kauffman bracket skein algebra of the torus consists of the multiples of the
unit (Bullock and Przytycki, Theorem 5.2 (1)).  By the theorem of Frohman and Gelca the skein
algebra of the torus with its standard orientation is the symmetric part of the quantum torus,
whose centre is the ground ring (`Skein.QuantumTorus.center_symmetricSubalgebra_detForm_eq_bot`).
The torus has one other orientation, the reversed one, and the exchange of the two factors is a
diffeomorphism between the two oriented tori, which induces an isomorphism of skein algebras.

## Main results

* `AlgEquiv.center_eq_bot`: an isomorphism of algebras carries a trivial centre to a trivial
  centre.
* `Skein.center_skeinAlgebra_torusOrientation`: the centre of the skein algebra of the torus with
  its standard orientation is trivial.
* `Skein.center_skeinAlgebra_torus`: the same for every orientation of the torus.
-/

open scoped Manifold ContDiff

/-- An isomorphism of algebras carries a trivial centre to a trivial centre. -/
theorem AlgEquiv.center_eq_bot {R S S' : Type*} [CommSemiring R] [Semiring S] [Semiring S']
    [Algebra R S] [Algebra R S'] (e : S ≃ₐ[R] S') (h : Subalgebra.center R S = ⊥) :
    Subalgebra.center R S' = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have h1 : e.symm x ∈ Subalgebra.center R S := by
    rw [Subalgebra.mem_center_iff] at hx ⊢
    intro a
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact hx (e a)
  rw [h] at h1
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 h1
  exact Algebra.mem_bot.2 ⟨r, by rw [← e.commutes r, hr, e.apply_symm_apply]⟩

namespace Skein

variable (R : Type*) [CommRing R] [NoZeroDivisors R] (A : Rˣ)

/-- **The centre of the skein algebra of the torus, standard orientation.**  Over a commutative
ring without zero divisors and at a unit `A` which is not a root of unity, the centre of the
skein algebra of the torus `Circle × Circle` with its standard orientation consists of the
multiples of the unit. -/
theorem center_skeinAlgebra_torusOrientation (hA : ∀ n : ℕ, 0 < n → (A : R) ^ n ≠ 1) :
    Subalgebra.center R (SkeinModule (thickenedOrientation Surface.torusOrientation) R A) = ⊥ := by
  have : Nontrivial R := nontrivial_of_ne _ _ (hA 1 one_pos)
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  obtain ⟨⟨Υ, -⟩, -⟩ := exists_algEquiv_symmetricSubalgebra_detForm_of_span
    (span_repFamily_torusThreaded_eq_top _ _ (span_curveClass_torus_eq_top _ _)) R A
  exact Υ.symm.center_eq_bot (QuantumTorus.center_symmetricSubalgebra_detForm_eq_bot A hA)

/-- **The centre of the skein algebra of the torus** (Bullock and Przytycki, Theorem 5.2 (1)).
Over a commutative ring without zero divisors and at a unit `A` which is not a root of unity, the
centre of the skein algebra of the torus `Circle × Circle`, with any orientation, consists of the
multiples of the unit. -/
theorem center_skeinAlgebra_torus (hA : ∀ n : ℕ, 0 < n → (A : R) ^ n ≠ 1)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) :
    Subalgebra.center R (SkeinModule (thickenedOrientation o) R A) = ⊥ := by
  rcases Manifold.Orientation.eq_or_eq_neg o Surface.torusOrientation with rfl | rfl
  · exact center_skeinAlgebra_torusOrientation R A hA
  · exact (SkeinAlgebra.mapAlgEquiv (R := R) (A := A)
      (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)
      Surface.reverses_torusOrientation_swap).center_eq_bot
      (center_skeinAlgebra_torusOrientation R A hA)

end Skein
