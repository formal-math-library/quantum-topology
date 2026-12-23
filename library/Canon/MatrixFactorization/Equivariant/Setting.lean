import Canon.Lemmas.MatrixFactorization.AlgebraicGroup
import Canon.MatrixFactorization.Equivariant.CoordinateRing
import Canon.NumberTheory.Automorphic.FunctionField.GLn
import Mathlib.Data.Prod.Lex
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RepresentationTheory.Basic

/-!
# Spaces with an action of `G × B^ℓ × T_sc`

A matrix factorization of Oblomkov and Rozansky lives on a space with an action of a group
`G × B^ℓ × T_sc`, where `G` is an algebraic group, `B` is the Borel subgroup of `GL n` and
`T_sc = ℂˣ × ℂˣ`.  It is equivariant in the strong sense for `G × T^ℓ × T_sc`, `T` the diagonal
torus, and in the weak sense, with correction differentials in Chevalley–Eilenberg forms, for the
unipotent radicals.

This file has the group, the odd generators, and the structure of such a space.
-/

noncomputable section

open Matrix

namespace MatrixFactorization

variable {n ℓ : ℕ}

/-- A position strictly above the diagonal in one of `ℓ` copies of an `n × n` matrix: a root of
the `ℓ` copies of the unipotent radical. -/
@[ext]
structure Root (n ℓ : ℕ) where
  /-- The copy. -/
  copy : Fin ℓ
  /-- The row. -/
  row : Fin n
  /-- The column. -/
  col : Fin n
  row_lt_col : row < col

namespace Root

/-- Copy, row and column, ordered lexicographically. -/
def toLexTriple (a : Root n ℓ) : Fin ℓ ×ₗ (Fin n ×ₗ Fin n) :=
  toLex (a.copy, toLex (a.row, a.col))

theorem toLexTriple_injective : Function.Injective (toLexTriple (n := n) (ℓ := ℓ)) := by
  rintro ⟨k, i, j, h⟩ ⟨k', i', j', h'⟩ e
  simpa [toLexTriple] using e

/-- Roots are ordered by copy, then row, then column. -/
instance : LinearOrder (Root n ℓ) :=
  LinearOrder.lift' toLexTriple toLexTriple_injective

instance : Fintype (Root n ℓ) :=
  Fintype.ofEquiv {p : Fin ℓ × Fin n × Fin n // p.2.1 < p.2.2}
    { toFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      invFun := fun a => ⟨(a.copy, a.row, a.col), a.row_lt_col⟩ }

theorem ext' {a b : Root n ℓ} (h₁ : a.copy = b.copy) (h₂ : a.row = b.row) (h₃ : a.col = b.col) :
    a = b :=
  Root.ext h₁ h₂ h₃

/-- The same position in another copy. -/
abbrev moveTo {ℓ' : ℕ} (a : Root n ℓ) (k : Fin ℓ') : Root n ℓ' :=
  { a with copy := k }

end Root

/-- The Borel subgroup of upper triangular matrices in `GL n ℂ`. -/
abbrev borelSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℂ) :=
  Matrix.GeneralLinearGroup.borel (Fin n) ℂ

/-- The diagonal matrix with diagonal `c`, in the Borel subgroup. -/
def borelDiag : (Fin n → ℂˣ) →* borelSubgroup n where
  toFun c := ⟨⟨diagonal fun i => (c i : ℂ), diagonal fun i => ((c i)⁻¹ : ℂˣ),
      by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal]⟩,
    blockTriangular_diagonal _⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' c d := Subtype.ext (Units.ext (by simp [diagonal_mul_diagonal]))

@[simp] theorem coe_borelDiag (c : Fin n → ℂˣ) :
    ((borelDiag c : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = diagonal fun i => (c i : ℂ) :=
  rfl

/-- The elementary unipotent matrix `1 + t E_{ij}`, `i < j`, in the Borel subgroup. -/
def borelTransvection (i j : Fin n) (h : i < j) (t : ℂ) : borelSubgroup n :=
  ⟨⟨transvection i j t, transvection i j (-t),
      by rw [transvection_mul_transvection_same _ _ h.ne]; simp,
      by rw [transvection_mul_transvection_same _ _ h.ne]; simp⟩, fun p q hpq => by
    have hne : ¬(i = p ∧ j = q) := fun e => not_lt.2 h.le (e.1 ▸ e.2 ▸ hpq)
    simp [transvection, one_apply_ne (ne_of_gt (show q < p from hpq)), hne]⟩

@[simp] theorem coe_borelTransvection (i j : Fin n) (h : i < j) (t : ℂ) :
    ((borelTransvection i j h t : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = transvection i j t :=
  rfl

/-- The group `G × B^ℓ × T_sc`. -/
abbrev EquivGroup (G : Type) (n ℓ : ℕ) : Type :=
  G × (Fin ℓ → borelSubgroup n) × (ℂˣ × ℂˣ)

/-- The group `G × T^ℓ × T_sc`, acting in the strong sense. -/
abbrev StrongGroup (G : Type) (n ℓ : ℕ) : Type :=
  G × (Fin ℓ → Fin n → ℂˣ) × (ℂˣ × ℂˣ)

variable {G : Type} [Group G]

/-- The inclusion `G × T^ℓ × T_sc → G × B^ℓ × T_sc`. -/
def strongIncl (G : Type) [Group G] (n ℓ : ℕ) : StrongGroup G n ℓ →* EquivGroup G n ℓ where
  toFun s := (s.1, fun k => borelDiag (s.2.1 k), s.2.2)
  map_one' := Prod.ext rfl (Prod.ext (funext fun _ => map_one borelDiag) rfl)
  map_mul' _ _ := Prod.ext rfl (Prod.ext (funext fun _ => map_mul borelDiag _ _) rfl)

/-- The one-parameter subgroup `t ↦ 1 + t E_{ij}` of the root `(k, i, j)`. -/
def rootSubgroup (a : Root n ℓ) (t : ℂ) : EquivGroup G n ℓ :=
  (1, Function.update 1 a.copy (borelTransvection a.row a.col a.row_lt_col t), 1)

/-- The character of `G × T^ℓ × T_sc` by which it acts on the odd generator dual to a root: the
inverse of the root, times the inverse of `μ`, as the generators have degree `t`. -/
def rootWeight (G : Type) [Group G] (a : Root n ℓ) : StrongGroup G n ℓ →* ℂˣ where
  toFun s := s.2.1 a.copy a.col * (s.2.1 a.copy a.row)⁻¹ * s.2.2.2⁻¹
  map_one' := by simp
  map_mul' s s' := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_inv]
    rw [mul_mul_mul_comm (s.2.1 a.copy a.col), mul_mul_mul_comm]

/-- The character by which `G × T^ℓ × T_sc` acts on the monomial `ξ^S`. -/
def monomialWeight (G : Type) [Group G] (S : Finset (Root n ℓ)) : StrongGroup G n ℓ →* ℂˣ :=
  ∏ a ∈ S, rootWeight G a

/-- The regular functions on `G × B^ℓ × T_sc`, given those on `G`: generated by those on `G`, the
entries of each element of `B`, the inverses of its diagonal entries, and `λ^±1`, `μ^±1`. -/
def equivGroupRing (R₀ : Subalgebra ℂ (G → ℂ)) (n ℓ : ℕ) :
    Subalgebra ℂ (EquivGroup G n ℓ → ℂ) :=
  Algebra.adjoin ℂ ((fun a h => a h.1) '' (R₀ : Set (G → ℂ)) ∪
    Set.range (fun (p : Fin ℓ × Fin n × Fin n) h =>
      ((h.2.1 p.1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2) ∪
    Set.range (fun (p : Fin ℓ × Fin n) h =>
      (((h.2.1 p.1 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹) ∪
    {fun h => (h.2.2.1 : ℂ), fun h => (h.2.2.1 : ℂ)⁻¹, fun h => (h.2.2.2 : ℂ),
      fun h => (h.2.2.2 : ℂ)⁻¹})

/-- An affine variety with a regular action of `G × B^ℓ × T_sc`, given by its complex points, its
coordinate ring, and an action that carries each regular function to a regular function on the
product.  Here `G` is an affine algebraic group, given with its regular functions `R₀`: the source
takes `GL n` on p.46 and has no `G` on p.45.

See more: oblomkov-rozansky-knot-homology-sheaves p.45, a variety with an action of `B^ℓ`
See more: oblomkov-rozansky-knot-homology-sheaves p.46, the actions of `G` and `T_sc`
See more: oblomkov-rozansky-knot-homology-sheaves p.11, affine varieties and their functions
Convention: `𝒵`, given by functions on complex points, is affine, as on p.39. On p.45 only `B^ℓ` acts; `G` and `T_sc` act from p.46 on, where `G = GL n`. Here all three act, and `G` is any affine algebraic group. Factors of `G × B^ℓ × T_sc` may act trivially, so p.45 has `G = 1` and a trivial action of `T_sc`. -/
structure BorelSpace (G : Type) [Group G] (R₀ : Subalgebra ℂ (G → ℂ)) (n ℓ : ℕ) where
  /-- The points. -/
  Point : Type
  [action : MulAction (EquivGroup G n ℓ) Point]
  /-- The regular functions. -/
  ring : Subalgebra ℂ (Point → ℂ)
  /-- The points are an affine variety with the coordinate ring `ring`. -/
  variety : IsCoordinateRing ring := by
    first
    | exact MatrixFactorization.isCoordinateRing_top
    | exact MatrixFactorization.BorelSpace.variety _
  /-- `G` is an affine algebraic group: its product is regular, and it is an affine variety with the
  coordinate ring `R₀`. -/
  algebraic : (∀ a ∈ R₀, (fun p : G × G => a (p.1 * p.2)) ∈ prodRing R₀ R₀) ∧
      IsCoordinateRing R₀ := by
    first
    | exact MatrixFactorization.isAlgebraicMonoid_of_finite
    | exact MatrixFactorization.isAlgebraicMonoid_regularFunctions _
    | exact MatrixFactorization.BorelSpace.algebraic ‹_›
  regular_inv : ∀ a ∈ R₀, (fun g => a g⁻¹) ∈ R₀
  regular_smul : ∀ a ∈ ring, (fun p : EquivGroup G n ℓ × Point => a (p.1 • p.2)) ∈
    prodRing (equivGroupRing R₀ n ℓ) ring

instance BorelSpace.instMulAction {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ) :
    MulAction (EquivGroup G n ℓ) S.Point :=
  S.action

end MatrixFactorization
