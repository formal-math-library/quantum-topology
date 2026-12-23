/-
Graded manifolds with an odd symplectic form.
-/
import Canon.Lemmas.Supergeometry.DomainMaps
import Canon.Lemmas.Supergeometry.OpenEmbeddings

/-!
# Odd symplectic manifolds

A graded manifold is a supermanifold with a `ℤ`-grading of its functions, given by the Euler field
`E` that multiplies functions of degree `k` by `k`.  An odd symplectic form of degree `-1` on it is
given by the antibracket of functions.

## Main definitions

* `QuantisationTheory.BVBFV.OddSymplecticStructure M`: gradings and odd symplectic forms on `M`.
-/

open TopologicalSpace Supermanifold

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A `ℤ`-grading and an **odd symplectic form** of degree `-1` on a supermanifold `M`.  The grading
is given by its Euler field and the form by its antibracket, an odd biderivation of degree one.  Near
every point there are homogeneous coordinates, and there are Darboux coordinates `xⁱ`, `ξᵢ`, with
`{xⁱ, ξⱼ} = δᵢⱼ` and all other brackets zero, so that the form is closed and nondegenerate.

See more: cmr-perturbative-quantum-gauge p.12
See more: cmr-perturbative-quantum-gauge p.15
See more: cmr-classical-bv-theories p.53 -/
structure OddSymplecticStructure (M : Supermanifold.{0}) where
  /-- The Euler field. -/
  euler (U : Opens M.space) : M.functions U →ₗ[ℝ] M.functions U
  /-- The antibracket. -/
  bracket (U : Opens M.space) : M.functions U →ₗ[ℝ] M.functions U →ₗ[ℝ] M.functions U
  euler_restrict : ∀ {U V : Opens M.space} (h : U ≤ V) a,
    euler U (M.restrict h a) = M.restrict h (euler V a)
  bracket_restrict : ∀ {U V : Opens M.space} (h : U ≤ V) a b,
    bracket U (M.restrict h a) (M.restrict h b) = M.restrict h (bracket V a b)
  parity_euler : ∀ U a, (M.functions U).parity (euler U a) = euler U ((M.functions U).parity a)
  parity_bracket : ∀ U a b, (M.functions U).parity (bracket U a b) =
    -bracket U ((M.functions U).parity a) ((M.functions U).parity b)
  euler_mul : ∀ U a b, euler U (a * b) = euler U a * b + a * euler U b
  euler_bracket : ∀ U a b,
    euler U (bracket U a b) = bracket U (euler U a) b + bracket U a (euler U b) + bracket U a b
  bracket_comm_of_even : ∀ U a b, (M.functions U).parity a = a →
    bracket U a b = bracket U ((M.functions U).parity b) a
  bracket_comm_of_odd : ∀ U a b, (M.functions U).parity a = -a → bracket U a b = -bracket U b a
  bracket_mul_of_even : ∀ U a b c, (M.functions U).parity a = a →
    bracket U a (b * c) = bracket U a b * c + (M.functions U).parity b * bracket U a c
  bracket_mul_of_odd : ∀ U a b c, (M.functions U).parity a = -a →
    bracket U a (b * c) = bracket U a b * c + b * bracket U a c
  exists_homogeneous : ∃ (d : Fin M.evenDim → ℤ) (e : Fin M.oddDim → ℤ), ∀ x : M.space,
    ∃ (U : Opens M.space) (c : Hom (M.sub U) (superDomain M.evenDim M.oddDim ⊤)), x ∈ U ∧
      c.IsOpenEmbeddingOn ⊤ ∧
      (∀ i, euler _ (c.onGlobal (evenCoordinate i)) = (d i : ℝ) • c.onGlobal (evenCoordinate i)) ∧
      ∀ j, euler _ (c.onGlobal (oddCoordinate j)) = (e j : ℝ) • c.onGlobal (oddCoordinate j)
  exists_darboux : ∀ x : M.space, ∃ (U : Opens M.space) (n : ℕ)
    (c : Hom (M.sub U) (superDomain n n ⊤)), x ∈ U ∧ c.IsOpenEmbeddingOn ⊤ ∧ ∀ i j,
      bracket _ (c.onGlobal (evenCoordinate i)) (c.onGlobal (oddCoordinate j)) =
        (if i = j then 1 else 0) ∧
      bracket _ (c.onGlobal (evenCoordinate i)) (c.onGlobal (evenCoordinate j)) = 0 ∧
      bracket _ (c.onGlobal (oddCoordinate i)) (c.onGlobal (oddCoordinate j)) = 0

end QuantisationTheory.BVBFV
