import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Families of loop generators in an algebra

Three stages of relations between candidates for the generators of the quantum loop algebra in an
algebra `A`: those of the modes of degree at most one, those with all shifts by the modes `±1` of
the Cartan generators, and those of all currents and Cartan series.  The passage from the first
to the last shows that an action of the modes of degree at most one extends to the whole algebra.

## Main definitions

* `QuantumGroup.QuantumAffine.LoopSeed`, `LoopShifts`, `LoopRelations`.
-/

namespace QuantumGroup.QuantumAffine

variable {I : Type} {A : Type*} [Ring A] [Algebra ℂ A]

/-- The relations of the modes of degree at most one: `x s i r` for `r ∈ {-1, 0, 1}` stand for
`x^s_{i,r}` and `H s i` for `h_{i,s}`. -/
structure LoopSeed (C : CartanDatum I) (q : ℂˣ) (k : I → Aˣ) (x : ℤˣ → I → ℤ → A)
    (H : ℤˣ → I → A) : Prop where
  /-- The units commute. -/
  k_comm : ∀ i j, Commute (k i) (k j)
  /-- The weights of the currents. -/
  k_x : ∀ (s : ℤˣ) (i j : I) (r : ℤ), |r| ≤ 1 → (k i : A) * x s j r =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j r * k i)
  /-- The Cartan modes have weight zero. -/
  k_H : ∀ i t a, Commute (k i : A) (H t a)
  /-- The Cartan modes shift the currents. -/
  H_x : ∀ (t s : ℤˣ) (a j : I) (r : ℤ), |r| ≤ 1 → |r + (t : ℤ)| ≤ 1 →
    ⁅H t a, x s j r⁆ =
      (((s : ℤ) : ℂ) * qInt (qPow C q a) (C.cartan a j)) • x s j (r + (t : ℤ))
  /-- The commutator of the modes of opposite degrees at a node. -/
  x_zero : ∀ (i : I) (r : ℤ), |r| ≤ 1 → ⁅x 1 i r, x (-1) i (-r)⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ))
  /-- The commutator of a mode of degree one with a raising mode of degree zero. -/
  x_unit_left : ∀ (i : I) (t : ℤˣ),
    ⁅x 1 i (t : ℤ), x (-1) i 0⁆ = ((k i ^ (t : ℤ) : Aˣ) : A) * H t i
  /-- The commutator of a mode of degree one with a lowering mode of degree zero. -/
  x_unit_right : ∀ (i : I) (t : ℤˣ),
    ⁅x 1 i 0, x (-1) i (t : ℤ)⁆ = ((k i ^ (t : ℤ) : Aˣ) : A) * H t i
  /-- Modes of opposite degrees at two nodes commute. -/
  x_ne_zero : ∀ i j, i ≠ j → ∀ r : ℤ, |r| ≤ 1 → Commute (x 1 i r) (x (-1) j (-r))
  /-- The Serre relations of degree zero. -/
  serre : ∀ (s : ℤˣ) (i j : I), i ≠ j →
    qSerre ℂ (qPow C q i) (C.serreExp i j) (x s i 0) (x s j 0) = 0

/-- The relations of a seed together with all shifts of the currents by the Cartan modes `±1`. -/
structure LoopShifts (C : CartanDatum I) (q : ℂˣ) (k : I → Aˣ) (x : ℤˣ → I → ℤ → A)
    (H : ℤˣ → I → A) : Prop extends LoopSeed C q k x H where
  /-- The weights of all currents. -/
  k_x_all : ∀ (s : ℤˣ) (i j : I) (r : ℤ), (k i : A) * x s j r =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j r * k i)
  /-- The Cartan modes commute. -/
  H_comm : ∀ s t a b, Commute (H s a) (H t b)
  /-- The Cartan modes shift all currents. -/
  H_x_all : ∀ (t s : ℤˣ) (a j : I) (r : ℤ), ⁅H t a, x s j r⁆ =
    (((s : ℤ) : ℂ) * qInt (qPow C q a) (C.cartan a j)) • x s j (r + (t : ℤ))

/-- The relations of all currents and Cartan series: `φ u i n` stands for `φ^u_{i,n}`. -/
structure LoopRelations (C : CartanDatum I) (q : ℂˣ) (k : I → Aˣ) (x : ℤˣ → I → ℤ → A)
    (φ : ℤˣ → I → ℤ → A) : Prop where
  /-- The units commute. -/
  k_comm : ∀ i j, Commute (k i) (k j)
  /-- The weights of the currents. -/
  k_x : ∀ (s : ℤˣ) (i j : I) (r : ℤ), (k i : A) * x s j r =
    ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j r * k i)
  /-- The constant terms of the series. -/
  φ_zero : ∀ (u : ℤˣ) (i : I), φ u i 0 = ((k i ^ (u : ℤ) : Aˣ) : A)
  /-- The series are one-sided. -/
  φ_eq_zero : ∀ (u : ℤˣ) (i : I) (n : ℤ), (u : ℤ) * n < 0 → φ u i n = 0
  /-- The series commute with the units. -/
  k_φ : ∀ u i j n, Commute (k i : A) (φ u j n)
  /-- The series commute. -/
  φ_comm : ∀ u u' i j n m, Commute (φ u i n) (φ u' j m)
  /-- The exchange of the series and the currents. -/
  exchange : ∀ (u s : ℤˣ) (i j : I) (n l : ℤ),
    φ u i (n + 1) * x s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (φ u i n * x s j (l + 1)) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j l * φ u i (n + 1)) -
        x s j (l + 1) * φ u i n
  /-- The commutator of the two currents. -/
  x_comm : ∀ (i : I) (r l : ℤ), ⁅x 1 i r, x (-1) i l⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (φ 1 i (r + l) - φ (-1) i (r + l))
  /-- The currents at two nodes commute. -/
  x_ne : ∀ i j, i ≠ j → ∀ r l, Commute (x 1 i r) (x (-1) j l)
  /-- The quadratic relations. -/
  x_exchange : ∀ (s : ℤˣ) (i j : I) (r l : ℤ),
    x s i (r + 1) * x s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j l * x s i (r + 1)) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s i r * x s j (l + 1)) -
        x s j (l + 1) * x s i r
  /-- The Serre relations of degree zero. -/
  serre : ∀ (s : ℤˣ) (i j : I), i ≠ j →
    qSerre ℂ (qPow C q i) (C.serreExp i j) (x s i 0) (x s j 0) = 0

end QuantumGroup.QuantumAffine
