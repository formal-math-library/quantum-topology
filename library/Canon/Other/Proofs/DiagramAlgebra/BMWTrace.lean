import Canon.Other.Proofs.DiagramAlgebra.BMWAlgebra
import Canon.Other.Proofs.Braid.Basic

/-!
# Markov traces on the tower of BMW algebras

The braid group maps to the units of the BMW algebra, and a Markov trace is a compatible family
of normalised traces that behaves in a prescribed way when one strand is added.
-/

noncomputable section

namespace Canon

universe u

variable {R : Type u} [CommRing R]

namespace BMWAlgebra

/-- The homomorphism from the braid group to the units of the BMW algebra that sends each Artin
generator to the crossing `g` with the same index.

-/
def braidHom (p : BMWParameters R) (n : ℕ) : BraidGroup n →* (BMWAlgebra p n)ˣ :=
  BraidGroup.lift (g p) (fun i j h => g_comm i j (.inl h)) braid

@[simp]
lemma braidHom_σ (p : BMWParameters R) {n : ℕ} (i : Fin (n - 1)) :
    braidHom p n (BraidGroup.σ i) = g p i :=
  BraidGroup.lift_σ _ _ _ i

end BMWAlgebra

open BMWAlgebra

/-- A Markov trace on the tower of BMW algebras, the component with index `n` living on `n + 1`
strands: it is `1` at `1`, agrees with itself along the inclusions, is unchanged by cyclic
permutation, and multiplying by the new crossing, its inverse or the new cup-cap multiplies `δ`
times it by `a`, `a⁻¹` and `1`.

-/
structure IsBMWMarkovTrace (p : BMWParameters R)
    (tr : ∀ n, BMWAlgebra p (n + 1) →ₗ[R] R) : Prop where
  /-- The normalisation on one strand. -/
  one : tr 0 1 = 1
  /-- Compatibility with the inclusions. -/
  incl : ∀ n x, tr (n + 1) (incl p (n + 1) x) = tr n x
  /-- The trace property. -/
  mul_comm : ∀ n x y, tr n (x * y) = tr n (y * x)
  /-- A new positive crossing. -/
  mul_g : ∀ n x, p.δ * tr (n + 1) (BMWAlgebra.incl p (n + 1) x *
    (g p (n := n + 1 + 1) ⟨n, by omega⟩ : BMWAlgebra p (n + 1 + 1))) =
    (p.a : R) * tr n x
  /-- A new negative crossing. -/
  mul_gInv : ∀ n x, p.δ * tr (n + 1) (BMWAlgebra.incl p (n + 1) x *
    (↑(g p (n := n + 1 + 1) ⟨n, by omega⟩)⁻¹ : BMWAlgebra p (n + 1 + 1))) =
    (↑p.a⁻¹ : R) * tr n x
  /-- A new cup-cap. -/
  mul_e : ∀ n x, p.δ * tr (n + 1) (BMWAlgebra.incl p (n + 1) x *
    e p (n := n + 1 + 1) ⟨n, by omega⟩) =
    tr n x

end Canon
