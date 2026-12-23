import Canon.Lemmas.NgDGA.TwistedDerivation
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Matrix.Basic

/-!
# Twists of the cord matrices

The cords on a finite index set `ι` are the generators `a i j` with `i ≠ j` of a free algebra. A
weight makes two matrices of cords: `A`, with entries `α i j • a i j` and diagonal `δ`, and `Â`,
with entries `β i j • a i j` and diagonal `γ`. A twist is an endomorphism `φ` of the algebra with
matrices `L`, `R`; it is valid when `φ(A) = L A R` and `φ(Â) = L Â R`. Twists compose as the
braid action and Ng's matrices `Φ^L`, `Φ^R` do, and form a monoid.
-/

namespace NgDGA

/-- Ordered pairs of two different indices. -/
abbrev OffDiag (ι : Type*) : Type _ := {p : ι × ι // p.1 ≠ p.2}

/-- The algebra of cords: the free algebra on the ordered pairs of different indices. -/
abbrev CordAlg (R : Type*) [CommRing R] (ι : Type*) : Type _ := FreeAlgebra R (OffDiag ι)

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] {S T : Type*} [Ring S] [Algebra R S]
  [Ring T] [Algebra R T]

/-- The square matrix with weighted off-diagonal entries `α i j • v (i, j)` and diagonal `δ`. -/
def weighted (α : ι → ι → R) (δ : R) (v : OffDiag ι → S) : Matrix ι ι S :=
  fun i j => if h : i = j then algebraMap R S δ else α i j • v ⟨(i, j), h⟩

/-- The diagonal of a weighted matrix. -/
@[simp]
theorem weighted_self (α : ι → ι → R) (δ : R) (v : OffDiag ι → S) (i : ι) :
    weighted α δ v i i = algebraMap R S δ := by
  simp [weighted]

/-- An entry of a weighted matrix off the diagonal. -/
theorem weighted_ne (α : ι → ι → R) (δ : R) (v : OffDiag ι → S) {i j : ι} (h : i ≠ j) :
    weighted α δ v i j = α i j • v ⟨(i, j), h⟩ := by
  simp [weighted, h]

/-- Algebra maps commute with forming weighted matrices. -/
theorem weighted_map (α : ι → ι → R) (δ : R) (v : OffDiag ι → S) (F : S →ₐ[R] T) :
    (weighted α δ v).map F = weighted α δ (F ∘ v) := by
  ext i j
  by_cases h : i = j <;> simp [weighted, h]

/-- The two weights and the two diagonal values of the cord matrices `A` and `Â`. -/
structure Weight (R : Type*) (ι : Type*) where
  /-- The weights of `A`. -/
  α : ι → ι → R
  /-- The weights of `Â`. -/
  β : ι → ι → R
  /-- The diagonal value of `A`. -/
  δ : R
  /-- The diagonal value of `Â`. -/
  γ : R

/-- The cord matrix `A`. -/
noncomputable def Weight.mA (w : Weight R ι) : Matrix ι ι (CordAlg R ι) :=
  weighted w.α w.δ (FreeAlgebra.ι R)

/-- The cord matrix `Â`. -/
noncomputable def Weight.mH (w : Weight R ι) : Matrix ι ι (CordAlg R ι) :=
  weighted w.β w.γ (FreeAlgebra.ι R)

/-- An endomorphism of the cord algebra with a left and a right matrix. -/
@[ext]
structure Twist (R : Type*) [CommRing R] (ι : Type*) where
  /-- The endomorphism. -/
  φ : CordAlg R ι →ₐ[R] CordAlg R ι
  /-- The left matrix. -/
  L : Matrix ι ι (CordAlg R ι)
  /-- The right matrix. -/
  R' : Matrix ι ι (CordAlg R ι)

variable [Fintype ι]

namespace Twist

/-- The identity twist. -/
noncomputable instance : One (Twist R ι) := ⟨⟨AlgHom.id R _, 1, 1⟩⟩

/-- Composition of twists. -/
noncomputable instance : Mul (Twist R ι) :=
  ⟨fun g h => ⟨g.φ.comp h.φ, h.L.map g.φ * g.L, g.R' * h.R'.map g.φ⟩⟩

omit [Fintype ι] in
/-- The endomorphism of the identity twist. -/
@[simp] theorem one_φ : (1 : Twist R ι).φ = AlgHom.id R _ := rfl
omit [Fintype ι] in
/-- The left matrix of the identity twist. -/
@[simp] theorem one_L : (1 : Twist R ι).L = 1 := rfl
omit [Fintype ι] in
/-- The right matrix of the identity twist. -/
@[simp] theorem one_R' : (1 : Twist R ι).R' = 1 := rfl
omit [DecidableEq ι] in
/-- The endomorphism of a composite. -/
@[simp] theorem mul_φ (g h : Twist R ι) : (g * h).φ = g.φ.comp h.φ := rfl
omit [DecidableEq ι] in
/-- The left matrix of a composite. -/
theorem mul_L (g h : Twist R ι) : (g * h).L = h.L.map g.φ * g.L := rfl
omit [DecidableEq ι] in
/-- The right matrix of a composite. -/
theorem mul_R' (g h : Twist R ι) : (g * h).R' = g.R' * h.R'.map g.φ := rfl

/-- Twists form a monoid. -/
noncomputable instance : Monoid (Twist R ι) where
  mul_assoc g h k := by
    refine Twist.ext (AlgHom.comp_assoc _ _ _) ?_ ?_
    · simp [mul_L, Matrix.map_mul, Matrix.map_map, Matrix.mul_assoc]
    · simp [mul_R', Matrix.map_mul, Matrix.map_map, Matrix.mul_assoc]
  one_mul g := by
    refine Twist.ext (AlgHom.id_comp _) ?_ ?_ <;> simp [mul_L, mul_R']
  mul_one g := by
    refine Twist.ext (AlgHom.comp_id _) ?_ ?_ <;> simp [mul_L, mul_R']

/-- A twist is valid for a weight when it carries each cord matrix to the product with its two
matrices. -/
structure IsValid (w : Weight R ι) (g : Twist R ι) : Prop where
  /-- The rule for `A`. -/
  mapA : w.mA.map g.φ = g.L * w.mA * g.R'
  /-- The rule for `Â`. -/
  mapH : w.mH.map g.φ = g.L * w.mH * g.R'

/-- The identity twist is valid. -/
theorem isValid_one (w : Weight R ι) : IsValid w 1 := by
  constructor <;> simp

/-- Composites of valid twists are valid. -/
theorem IsValid.mul {w : Weight R ι} {g h : Twist R ι} (hg : IsValid w g) (hh : IsValid w h) :
    IsValid w (g * h) := by
  have key : ∀ M : Matrix ι ι (CordAlg R ι), M.map g.φ = g.L * M * g.R' →
      M.map h.φ = h.L * M * h.R' → M.map (g * h).φ = (g * h).L * M * (g * h).R' := by
    intro M h1 h2
    calc M.map (g * h).φ = (M.map h.φ).map g.φ := by simp [Matrix.map_map]
      _ = (g * h).L * M * (g * h).R' := by
        rw [h2, Matrix.map_mul, Matrix.map_mul, h1, mul_L, mul_R']
        simp only [Matrix.mul_assoc]
  exact ⟨key _ hg.mapA hh.mapA, key _ hg.mapH hh.mapH⟩

end Twist

end NgDGA
