/-
The once-punctured torus through the plane: lifted curves and their classes in the skein algebra.
-/
import Canon.Skein.CurveClass
import Canon.Surface.PuncturedTorus
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Skein.TorusAlgebraUnique
import Canon.Lemmas.Torus.Covering
import Canon.Lemmas.Torus.Puncture
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Curves of the once-punctured torus, lifted to the plane

The once-punctured torus `Surface.puncturedTorus` is the quotient of the plane without the integer
lattice by the integer lattice.  A simple closed curve on it lifts to a curve of the plane which
closes up modulo the lattice.  This file fixes the vocabulary for such lifts, for the classes of
the curves in the skein algebra, and for the position of the lifts with respect to the walls
`x ∈ ℤ` and `y ∈ ℤ`, which cut the plane without the lattice into open unit squares.

## Main definitions

* `Skein.Punctured.proj`: the covering of the punctured torus by the plane without the lattice.
* `Skein.Punctured.IsPLoop`, `Skein.Punctured.IsPMulti`: lifts of simple closed curves and of
  systems of disjoint simple closed curves.
* `Skein.Punctured.pClass`: the class of such a system in the skein algebra.
* `Skein.Punctured.punctureClass`, `Skein.Punctured.slopeClass`: the classes of the loop round
  the puncture and of the curve of a given slope.
* `Skein.Punctured.mono`: the monomials in these classes which form a basis of the skein algebra.
* `Skein.Punctured.LMove`: two lifts are joined by a straight-line homotopy in the plane without
  the lattice which keeps one point of the curve apart from the others.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum

/-- The integer lattice of the plane. -/
def lattice : AddSubgroup (ℝ × ℝ) :=
  ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)).range

/-- The covering of the torus by the plane whose fibres are the cosets of the integer lattice:
`(x, y) ↦ (exp (2πix), exp (2πiy))`. -/
def pexp (p : ℝ × ℝ) : Circle × Circle :=
  SmoothCover.torus ((2 * Real.pi) • p)

/-- The point `(-1, -1)` of the punctured torus. -/
def basePoint : Surface.puncturedTorus :=
  ⟨(-1, -1), fun h => Torus.neg_one_ne_one (congrArg Prod.fst h)⟩

open Classical in
/-- The covering of the punctured torus by the plane without the lattice, extended to the whole
plane by the value `Skein.Punctured.basePoint` on the lattice. -/
def proj (p : ℝ × ℝ) : Surface.puncturedTorus :=
  if h : pexp p ∈ Surface.puncturedTorus then ⟨pexp p, h⟩ else basePoint

/-- The curve `c` of the plane is the lift of a smooth simple closed curve of the punctured torus
which advances by the integer vector `w` in one turn: it is smooth, `c (s + 1) = c s + w`, its
velocity vanishes nowhere, it avoids the lattice, and two of its points differ by a lattice
vector only at parameters differing by an integer. -/
def IsPLoop (c : ℝ → ℝ × ℝ) (w : ℤ × ℤ) : Prop :=
  ContDiff ℝ ∞ c ∧ (∀ s, c (s + 1) = c s + ((w.1 : ℝ), (w.2 : ℝ))) ∧ (∀ s, deriv c s ≠ 0) ∧
    (∀ s, c s ∉ lattice) ∧ ∀ s s', c s - c s' ∈ lattice → ∃ k : ℤ, s' = s + k

/-- The curves `γ i` of the plane are the lifts of the components of a link of the punctured
torus: each is the lift of a simple closed curve, and points of different curves never differ by
a lattice vector. -/
def IsPMulti {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ) : Prop :=
  (∀ i, ∃ w, IsPLoop (γ i) w) ∧ ∀ i j s s', γ i s - γ j s' ∈ lattice → i = j

/-- The subset of the punctured torus covered by the curves `γ i`. -/
def pSet {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ) : Set Surface.puncturedTorus :=
  ⋃ i, Set.range fun s => proj (γ i s)

/-- The class, in the skein algebra of the punctured torus, of the link covered by the curves
`γ i`, framed vertically. -/
def pClass (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ) :
    SkeinAlgebra o' R A :=
  curveClass o' R A (pSet γ)

/-- The punctured torus has no boundary, so the class of the link covered by the curves `γ i`
is the class of the vertical band over the subset covered by the curves, or of the empty link if
this band is no framed link. -/
theorem pClass_eq_mk_ofSet (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ} (γ : Fin n → ℝ → ℝ × ℝ) :
    pClass o' R A γ = SkeinModule.mk (thickenedOrientation o') R A
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (pSet γ ×ˢ Set.Icc (-1 : ℝ) 1)) :=
  curveClass_of_boundaryless o' R A _

/-- The straight line of direction `u` through the point `(-u₂, u₁) / (2 |u|²)`, which lies off
the lattice when `u₁` and `u₂` are coprime. -/
def slopeLoop (u : ℤ × ℤ) (s : ℝ) : ℝ × ℝ :=
  (1 / (2 * ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2))) • (-(u.2 : ℝ), (u.1 : ℝ)) + s • ((u.1 : ℝ), (u.2 : ℝ))

/-- The circle of radius `1 / (2π)` about the origin of the plane: the lift of a loop round the
puncture, the image of the unit circle under `z ↦ (exp (i Re z), exp (i Im z))`. -/
def punctureLoop (s : ℝ) : ℝ × ℝ :=
  (1 / (2 * Real.pi)) • (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s))

/-- The class of the curve of slope `u` of the punctured torus. -/
def slopeClass (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) (u : ℤ × ℤ) : SkeinAlgebra o' R A :=
  pClass o' R A ![slopeLoop u]

/-- The class of the loop round the puncture. -/
def punctureClass (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) : SkeinAlgebra o' R A :=
  pClass o' R A ![punctureLoop]

/-- The slopes: the pairs of coprime integers, one from each pair `u`, `-u`. -/
def Slope : Type :=
  {u : ℤ × ℤ // IsCoprime u.1 u.2 ∧ IsRep u}

/-- The unit and the positive powers of the classes of the curves of the various slopes. -/
def slopeBasis (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) : Option (ℕ × Slope) → SkeinAlgebra o' R A
  | none => 1
  | some p => slopeClass o' R A p.2.1 ^ (p.1 + 1)

/-- The monomials `∂ ^ m`, `∂ ^ m * x_u ^ (k + 1)` in the class `∂` of the loop round the
puncture and in the classes `x_u` of the curves of the various slopes. -/
def mono (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) (p : ℕ × Option (ℕ × Slope)) : SkeinAlgebra o' R A :=
  punctureClass o' R A ^ p.1 * slopeBasis o' R A p.2

/-- The element `y` of the skein algebra is a multiple of a monomial `∂ ^ m * x_u ^ c` with
`m + c ≤ n`. -/
def IsStd (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) (n : ℕ) (y : SkeinAlgebra o' R A) : Prop :=
  ∃ (r : R) (m c : ℕ) (u : ℤ × ℤ), m + c ≤ n ∧ IsCoprime u.1 u.2 ∧
    y = r • (punctureClass o' R A ^ m * slopeClass o' R A u ^ c)

/-- The element `y` of the skein algebra is a multiple of the unit, of the class of the loop
round the puncture, or, if `w₁` and `w₂` are coprime, of the class of the curve of slope `w`:
the possible classes of a simple closed curve whose lift advances by `w`. -/
def IsStdLoop (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) (w : ℤ × ℤ) (y : SkeinAlgebra o' R A) : Prop :=
  ∃ r : R, y = r • (1 : SkeinAlgebra o' R A) ∨ y = r • punctureClass o' R A ∨
    (IsCoprime w.1 w.2 ∧ y = r • slopeClass o' R A w)

/-- The curve of the thickened punctured torus over the plane curve `c` at the heights `z`. -/
def liftCore (c : ℝ → ℝ × ℝ) (z : ℝ → ℝ) (s : ℝ) : Surface.puncturedTorus × ℝ :=
  (proj (c s), z s)

/-- The curve `c'` is reached from the curve `c` by a **straight move**: both are lifts of simple
closed curves advancing by the same vector; the straight-line homotopy
`(1 - t) • c s + t • c' s` avoids the lattice; and there are a parameter `s₀` and a linear form
`ν` positive on the velocities of `c` and of `c'` at `s₀` such that at no time of the homotopy
the point of parameter `s₀` differs by a lattice vector from another point of the curve. -/
def LMove (c c' : ℝ → ℝ × ℝ) : Prop :=
  ∃ (w : ℤ × ℤ) (s₀ : ℝ) (ν : ℝ × ℝ →L[ℝ] ℝ), IsPLoop c w ∧ IsPLoop c' w ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s, AffineMap.lineMap (k := ℝ) (c s) (c' s) t ∉ lattice) ∧
    0 < ν (deriv c s₀) ∧ 0 < ν (deriv c' s₀) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s,
      AffineMap.lineMap (k := ℝ) (c s) (c' s) t - AffineMap.lineMap (k := ℝ) (c s₀) (c' s₀) t ∈
        lattice → ∃ k : ℤ, s = s₀ + k

/-! ### Walls -/

/-- The parameter `s` is a **wall parameter** of the curve `c`: the point `c s` lies on a wall
`x ∈ ℤ` or on a wall `y ∈ ℤ`. -/
def IsWall (c : ℝ → ℝ × ℝ) (s : ℝ) : Prop :=
  (∃ m : ℤ, (c s).1 = m) ∨ ∃ m : ℤ, (c s).2 = m

/-- The curve `c` crosses the walls `x ∈ ℤ` and `y ∈ ℤ` transversally. -/
def IsTransverse (c : ℝ → ℝ × ℝ) : Prop :=
  ∀ s, ((∃ m : ℤ, (c s).1 = m) → (deriv c s).1 ≠ 0) ∧
    ((∃ m : ℤ, (c s).2 = m) → (deriv c s).2 ≠ 0)

/-- The number of points in which the curve `c` meets the walls, counted in one period. -/
def wallCount (c : ℝ → ℝ × ℝ) : ℕ :=
  Nat.card {s : ℝ // s ∈ Set.Ico (0 : ℝ) 1 ∧ IsWall c s}

/-- The curve `c` has a **returning arc**: between two consecutive wall parameters `a < b` it
leaves a wall and comes back to the same wall. -/
def HasReturn (c : ℝ → ℝ × ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ (∀ s ∈ Set.Ioo a b, ¬ IsWall c s) ∧
    ((∃ m : ℤ, (c a).1 = m ∧ (c b).1 = m) ∨ ∃ m : ℤ, (c a).2 = m ∧ (c b).2 = m)

/-- The lifted simple closed curve `c`, advancing by `w`, **reduces**: its class is one of the
possible classes, or it is the image, under a map which carries the possible classes for some
`w'` to the possible classes for `w`, of the class of a curve advancing by `w'`, transverse to
the walls, with fewer wall points. -/
def Reduces (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
    (R : Type*) [CommRing R] (A : Rˣ) (w : ℤ × ℤ) (c : ℝ → ℝ × ℝ) : Prop :=
  IsStdLoop o' R A w (pClass o' R A ![c]) ∨
    ∃ (w' : ℤ × ℤ) (c' : ℝ → ℝ × ℝ) (f : SkeinAlgebra o' R A → SkeinAlgebra o' R A),
      IsPLoop c' w' ∧ IsTransverse c' ∧ wallCount c' < wallCount c ∧
      (∀ y, IsStdLoop o' R A w' y → IsStdLoop o' R A w (f y)) ∧
      pClass o' R A ![c] = f (pClass o' R A ![c'])

/-! ### Shears -/

/-- The shear `(x, y) ↦ (x + k y, y)` of the plane. -/
def shearX (k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + k * p.2, p.2)

/-- The shear `(x, y) ↦ (x, y + k x)` of the plane. -/
def shearY (k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + k * p.1)

end Skein.Punctured
