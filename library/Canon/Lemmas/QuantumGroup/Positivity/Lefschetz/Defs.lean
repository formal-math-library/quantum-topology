/-
Graded algebras with a perfect pairing and the mixed Hodge–Riemann property.
-/
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Lefschetz algebras and the mixed Hodge–Riemann property

A Lefschetz algebra here is a finite-dimensional graded commutative `ℝ`-algebra, generated in
degree `1`, with a functional on the top degree whose pairing is perfect.  The mixed
Hodge–Riemann property is stated relative to an element `C` of degree `m`: it is the property
of the algebra `A / ann C` with the functional `x ↦ deg (C x)`, so that descents need no
quotient types.

* `HodgeRiemann.LefschetzAlgebra`: the algebras.
* `HodgeRiemann.IsOpenCone`: open convex cones of classes of degree `1`.
* `HodgeRiemann.IsNef`: classes of the closure of an open cone.
* `HodgeRiemann.IsRelInterior`: a nef class interior to the nef classes of a linear span.
* `HodgeRiemann.IsMixedHR`: the mixed Hodge–Riemann property relative to `C`.
-/

namespace HodgeRiemann

/-- A finite-dimensional graded commutative `ℝ`-algebra, generated in degree `1`, with a
functional vanishing outside the top degree `dim` whose pairing is perfect. -/
structure LefschetzAlgebra (A : Type*) [CommRing A] [Algebra ℝ A] where
  /-- The graded pieces. -/
  gr : ℕ → Submodule ℝ A
  /-- The pieces form a grading of the algebra. -/
  graded : GradedAlgebra gr
  /-- The socle degree. -/
  dim : ℕ
  /-- The functional on the top degree. -/
  deg : A →ₗ[ℝ] ℝ
  deg_eq_zero : ∀ n, n ≠ dim → ∀ x ∈ gr n, deg x = 0
  perfect : ∀ x, (∀ y, deg (x * y) = 0) → x = 0
  finite : Module.Finite ℝ A
  generated : Algebra.adjoin ℝ (gr 1 : Set A) = ⊤

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- A nonempty convex cone of classes of degree `1` that is open in the space of these
classes. -/
structure IsOpenCone (L : LefschetzAlgebra A) (K : Set A) : Prop where
  nonempty : K.Nonempty
  subset : K ⊆ L.gr 1
  smul_mem : ∀ t : ℝ, 0 < t → ∀ l ∈ K, t • l ∈ K
  add_mem : ∀ l ∈ K, ∀ l' ∈ K, l + l' ∈ K
  exists_add_mem : ∀ l ∈ K, ∀ v ∈ L.gr 1, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → l + t • v ∈ K

/-- A class of degree `1` in the closure of the open cone `K`: adding it to a member of `K`
stays in `K`. -/
def IsNef (L : LefschetzAlgebra A) (K : Set A) (c : A) : Prop :=
  c ∈ L.gr 1 ∧ ∀ t : ℝ, 0 ≤ t → ∀ l ∈ K, t • c + l ∈ K

/-- The class `c` is nef and interior to the nef classes of the span `F`. -/
def IsRelInterior (L : LefschetzAlgebra A) (K : Set A) (F : Submodule ℝ A) (c : A) : Prop :=
  F ≤ L.gr 1 ∧ c ∈ F ∧ IsNef L K c ∧
    ∀ f ∈ F, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε → IsNef L K (c + t • f)

/-- The mixed Hodge–Riemann property of `A / ann C`, where `C` has degree `L.dim - e`: for
`2 i + j = e` and classes `l t` in `K`, multiplication by their product is injective on degree
`i` modulo the annihilator of `C`, and `(-1) ^ i deg (C (∏ l) x²)` is definite on the primitive
classes for `l₀ ∈ K`. -/
def IsMixedHR (L : LefschetzAlgebra A) (K : Set A) (C : A) (e : ℕ) : Prop :=
  ∀ i j : ℕ, 2 * i + j = e → ∀ l : Fin j → A, (∀ t, l t ∈ K) → ∀ x ∈ L.gr i,
    (C * (∏ t, l t) * x = 0 → C * x = 0) ∧
    ∀ l₀ ∈ K, C * (∏ t, l t) * l₀ * x = 0 →
      0 ≤ (-1) ^ i * L.deg (C * (∏ t, l t) * x * x) ∧
        (L.deg (C * (∏ t, l t) * x * x) = 0 → C * x = 0)

end HodgeRiemann
