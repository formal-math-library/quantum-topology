import Canon.LieSuper.Duflo.Statements
import Canon.KashiwaraVergne.Solution.Proofs
import Canon.Lemmas.LieSuper.Duflo.Multiplicative

/-!
# The Duflo isomorphism: proof of the multiplicativity

The Duflo–Kirillov map of a finite-dimensional metrized Lie superalgebra over a field of
characteristic zero is multiplicative on the invariants of the symmetric algebra.  The proof
goes through the Kashiwara–Vergne problem: a solution of it exists
(`KV.exists_symmetric_solution_proved`), every solution with Duflo function `a` makes the map
`χ ∘ ∂_{J_a}` multiplicative on the invariants of every Lie superalgebra on a finite-dimensional
space (`LieSuper.Duflo.dufloMapOf_mul`), the case of `gl(1|1)` identifies the even coefficients
of `a` with the modified Bernoulli numbers (`LieSuper.Duflo.coeff_eq_modifiedBernoulli_of_mul`),
and for a metrized Lie superalgebra the odd coefficients do not matter
(`LieSuper.Duflo.dufloSqrtOf_eq_dufloSqrt`).
-/

namespace LieSuper

/-- **Duflo isomorphism, multiplicativity**, proved. Let `g` be a finite-dimensional metrized Lie
superalgebra over a field of characteristic zero.  The Duflo–Kirillov map
`χ ∘ ∂_{j^(1/2)} : S(g) → U(g)` restricts to a homomorphism of algebras on the invariants
`S(g)^g` of the symmetric algebra: it sends `1` to `1`, and the product of two invariants to the
product of their images in `U(g)`.

Route: the source deduces the claim from its Theorem 2 (Wheeling), through its equation (7) for
the Kontsevich integral of the Hopf link, carried by the weight system of `g` to its equation
(11), and through the computation of that integral by the wheels element in its Section 6.
Departure: none of these is used here; the proof goes through the Kashiwara–Vergne problem,
after Kashiwara and Vergne and after Alekseev and Torossian. (1) A
solution `u` of the Kashiwara–Vergne problem with a Duflo function `a` exists over every field
of characteristic zero: `KV.exists_symmetric_solution_proved`. (2) For such a solution and every
Lie superalgebra `s` on a finite-dimensional space, the map `χ ∘ ∂_{J_a}`, where `J_a` is the
exponential of `x ↦ ∑ aₙ str ((ad x)ⁿ)`, is multiplicative on the invariants of `S(s)`:
`LieSuper.Duflo.dufloMapOf_mul`, from the identity `LieSuper.Duflo.duflo_identity` on the
invariants of `S(s × s)`, which rests on the integration by parts
`LieSuper.Duflo.tanCoder_apply_of_mem_symmetricInvariants` and on
`LieSuper.Duflo.trEval_jac` and `LieSuper.Duflo.trEval_tanExp`. (3) Applied to `gl(1|1)`, (2)
forces the even coefficients of `a` from degree two on to be the modified Bernoulli numbers:
`LieSuper.Duflo.coeff_eq_modifiedBernoulli_of_mul`. (4) For a metrized `g` the supertraces of
the odd powers of `ad x` vanish (`LieSuper.supertrace_comp_adPow_eq_zero`), so that `J_a` is
the square root of the Duflo function: `LieSuper.Duflo.dufloSqrtOf_eq_dufloSqrt`.
`1 ↦ 1` is `LieSuper.dufloKirillov_one`. -/
theorem dufloKirillov_mul_proved {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L]
    [Module k L] [FiniteDimensional k L] (g : LieSuperalgebraB k L) (B : LinearMap.BilinForm k L)
    (hB : g.IsMetrized B) :
    dufloKirillov g 1 = 1 ∧ ∀ a ∈ symmetricInvariants g, ∀ b ∈ symmetricInvariants g,
      dufloKirillov g (a * b) = dufloKirillov g a * dufloKirillov g b := by
  refine ⟨dufloKirillov_one g, fun a ha b hb => ?_⟩
  obtain ⟨-, u, -, ⟨h1, φ, h2⟩, -⟩ := (KV.exists_symmetric_solution_proved (K := k)).2
  have hJ := Duflo.dufloSqrtOf_eq_dufloSqrt g B hB φ fun n hn hn2 =>
    Duflo.coeff_eq_modifiedBernoulli_of_mul φ
      (fun W _ _ _ s x y hx hy => Duflo.dufloMapOf_mul s u h1 φ h2 hx hy) hn hn2
  have key := Duflo.dufloMapOf_mul g u h1 φ h2 ha hb
  rw [Duflo.dufloMapOf, hJ] at key
  exact key

end LieSuper
