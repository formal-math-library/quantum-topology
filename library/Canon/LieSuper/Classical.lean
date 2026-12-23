import Canon.LieSuper.DirectSum
import Canon.LieSuper.SuperCenter
import Canon.Lemmas.LieSuper.SuperMatrix
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Prod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.LinearCombination

/-!
# The basic classical Lie superalgebras

This file describes the families `sl(m|n)`, `psl(n|n)`, `osp(m|2n)`, `D(2,1;α)`, `F(4)` and
`G(3)` of Lie superalgebras, each as a predicate on a Lie superalgebra `g`, and the notions built
on them.

## Main definitions

* `LieSuperalgebraB.IsSl g m n`: `g` is isomorphic to `sl(m|n)`, the matrices of supertrace zero.
* `LieSuperalgebraB.IsPsl g n`: `g` is isomorphic to `psl(n|n)`, the quotient of `sl(n|n)` by the
  scalar matrices.
* `LieSuperalgebraB.IsOsp g m n`: `g` is isomorphic to `osp(m|n)`, the matrices that preserve an
  even supersymmetric non-degenerate bilinear form on a super vector space with even part of
  dimension `m` and odd part of dimension `n`; here `n` is even, so these are the `osp(m|2k)`.
* `LieSuperalgebraB.IsDTwoOneAlpha g α`: `g` is isomorphic to `D(2,1;α)`, with even part three
  copies of `sl(2)` and odd part the tensor product of their two-dimensional representations.
* `LieSuperalgebraB.IsFFour g`: `g` is isomorphic to `F(4)`, with even part `sl(2) × so(7)` and
  odd part the tensor product of the plane and the spinor representation of `so(7)`.
* `LieSuperalgebraB.IsGThree g`: `g` is isomorphic to `G(3)`, with even part `sl(2) × G₂` and odd
  part the tensor product of the plane and the seven-dimensional representation of `G₂`.
* `LieSuperalgebraB.IsBasicSimple g`: `g` is a simple Lie algebra or a simple member of one of
  these families, over an algebraically closed field of characteristic zero.
* `LieSuperalgebraB.IsBasicSemisimple g`: `g` is a finite direct sum of basic simple ones.

The matrix families, `D(2,1;α)`, `F(4)` and `G(3)` are given inside a larger space, as the
matrices or tuples that satisfy a linear condition, or as a quotient of such a space;
`LieSuperalgebraB.IsSubquotientOf` says that `g` is isomorphic to such a subquotient without
building it as a type of its own.  The spinor representation of `so(7)` and the Lie algebra `G₂`
are realised on the octonions.
-/

open Matrix

universe u v

namespace LieSuperalgebraB

variable {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L]

/-! ### Subquotients -/

/-- The Lie superalgebra `g` is isomorphic to the quotient `S / (S ∩ Z)` of the subspace `S` of a
super vector space `M` with parts `p 0`, `p 1` and a bracket `b`.

This asks that `S` is closed under `b` and is the sum of its even and its odd part, and that
there is a surjective linear map `φ : S → g` whose kernel is `S ∩ Z`, which sends homogeneous
elements to homogeneous elements of the same degree and `b x y` to `[φ x, φ y]`. -/
def IsSubquotientOf {M : Type*} [AddCommGroup M] [Module R M] (g : LieSuperalgebraB R L)
    (p : ZMod 2 → Submodule R M) (b : M → M → M) (S Z : Submodule R M) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, b x y ∈ S) ∧ S ≤ (S ⊓ p 0) ⊔ (S ⊓ p 1) ∧
    ∃ φ : S →ₗ[R] L, Function.Surjective φ ∧ (∀ x : S, φ x = 0 ↔ (x : M) ∈ Z) ∧
      (∀ (i : ZMod 2) (x : S), (x : M) ∈ p i → φ x ∈ g.part i) ∧
      ∀ x y z : S, (z : M) = b x y → φ z = g.bracket (φ x) (φ y)

/-! ### The matrix families -/

/-- The degrees of the basis vectors of a super vector space with basis indexed by `ι ⊕ κ`: the
vectors indexed by `ι` are even and those indexed by `κ` are odd. -/
def blockParity (ι κ : Type*) : ι ⊕ κ → ZMod 2 :=
  Sum.elim (fun _ => 0) (fun _ => 1)

/-- The Lie superalgebra `g` is isomorphic to **`sl(m|n)`**: the `(m + n) × (m + n)` matrices of
supertrace zero, where the first `m` basis vectors are even and the last `n` are odd, with the
supercommutator as bracket.

See more: standard textbooks -/
def IsSl (g : LieSuperalgebraB R L) (m n : ℕ) : Prop :=
  g.IsSubquotientOf (parityPart (blockParity (Fin m) (Fin n)))
    (fun X Y => LieSuper.superCommutator (parityPart (R := R) (blockParity (Fin m) (Fin n))) X Y)
    (LinearMap.ker (supertrace (R := R) (blockParity (Fin m) (Fin n)))) ⊥

/-- The Lie superalgebra `g` is isomorphic to **`psl(n|n)`**: the quotient of `sl(n|n)`, the
`2n × 2n` matrices of supertrace zero under the supercommutator, by the scalar matrices.

See more: standard textbooks -/
def IsPsl (g : LieSuperalgebraB R L) (n : ℕ) : Prop :=
  g.IsSubquotientOf (parityPart (blockParity (Fin n) (Fin n)))
    (fun X Y => LieSuper.superCommutator (parityPart (R := R) (blockParity (Fin n) (Fin n))) X Y)
    (LinearMap.ker (supertrace (R := R) (blockParity (Fin n) (Fin n))))
    (Submodule.span R {(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)})

/-- The Gram matrix of the standard even supersymmetric bilinear form on the super vector space of
dimension `m + 2n`: the identity matrix on the `m` even basis vectors and the standard symplectic
matrix `J` on the `2n` odd basis vectors. -/
def ospForm (R : Type*) [CommRing R] (m n : ℕ) :
    Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) R :=
  Matrix.fromBlocks 1 0 0 (Matrix.J (Fin n) R)

/-- The matrices `X` that preserve the form with Gram matrix `ospForm` in the graded sense:
`B (X v) w + (-1)^(|X| |v|) B v (X w) = 0` for homogeneous `X` and `v`.  In terms of the entries,
`(Xᵀ G) a b + (-1)^((ε a + ε b) (ε a)) (G X) a b = 0` for all indices `a`, `b` of degrees `ε a`,
`ε b`. -/
def ospSubmodule (R : Type*) [CommRing R] (m n : ℕ) :
    Submodule R (Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) R) where
  carrier := {X | ∀ a b, (Xᵀ * ospForm R m n) a b +
    (-1 : R) ^ ((blockParity (Fin m) (Fin n ⊕ Fin n) a + blockParity (Fin m) (Fin n ⊕ Fin n) b).val *
      (blockParity (Fin m) (Fin n ⊕ Fin n) a).val) * (ospForm R m n * X) a b = 0}
  add_mem' := fun {X Y} hX hY a b => by
    have h1 := hX a b
    have h2 := hY a b
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply] at h1 h2 ⊢
    linear_combination h1 + h2
  zero_mem' := fun a b => by simp
  smul_mem' := fun c X hX a b => by
    have h1 := hX a b
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
      smul_eq_mul] at h1 ⊢
    linear_combination c * h1

/-- The Lie superalgebra `g` is isomorphic to **`osp(m|n)`**: the matrices of a super vector
space with even part of dimension `m` and odd part of dimension `n` that preserve an even
supersymmetric non-degenerate bilinear form in the graded sense, with the supercommutator as
bracket.  Such a form exists only when `n` is even, and for `n = 2k` it is taken in its standard
shape, with Gram matrix `ospForm`.  For odd `n` no Lie superalgebra is `osp(m|n)`.

See more: standard textbooks -/
def IsOsp (g : LieSuperalgebraB R L) (m n : ℕ) : Prop :=
  ∃ k : ℕ, n = 2 * k ∧
    g.IsSubquotientOf (parityPart (blockParity (Fin m) (Fin k ⊕ Fin k)))
      (fun X Y =>
        LieSuper.superCommutator (parityPart (R := R) (blockParity (Fin m) (Fin k ⊕ Fin k))) X Y)
      (ospSubmodule R m k) ⊥

/-! ### The family `D(2,1;α)` -/

/-- The matrix of the symplectic form `ω(u, v) = u 0 * v 1 - u 1 * v 0` of the plane. -/
def symplecticTwo (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; -1, 0]

/-- The space of tensors `T i j k` with three indices in `Fin 2`: the tensor product of three
planes. -/
abbrev Tensor₃ (R : Type*) : Type _ :=
  Fin 2 → Fin 2 → Fin 2 → R

/-- Exchange of the first two indices of a tensor. -/
def swapLeft (T : Tensor₃ R) : Tensor₃ R :=
  fun i j k => T j i k

/-- Exchange of the first and the last index of a tensor. -/
def swapOuter (T : Tensor₃ R) : Tensor₃ R :=
  fun i j k => T k j i

/-- The action of a `2 × 2` matrix on the first index of a tensor. -/
def actFirst (A : Matrix (Fin 2) (Fin 2) R) (T : Tensor₃ R) : Tensor₃ R :=
  fun i j k => ∑ l, A i l * T l j k

/-- The contraction of the last two indices of two tensors by the symplectic form. -/
def contractFirst (T U : Tensor₃ R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i i' => ∑ j, ∑ j', ∑ k, ∑ k',
    symplecticTwo R j j' * symplecticTwo R k k' * T i j k * U i' j' k'

/-- The `sl(2)`-valued pairing of two tensors in the first index.  On `x ⊗ y ⊗ z` and
`x' ⊗ y' ⊗ z'` it is `ω(y, y') ω(z, z') P(x, x')`, where `P(x, x')` is the traceless matrix
`w ↦ ω(x', w) x + ω(x, w) x'`. -/
def pairFirst (T U : Tensor₃ R) : Matrix (Fin 2) (Fin 2) R :=
  (contractFirst T U + (contractFirst T U)ᵀ) * symplecticTwo R

/-- The space `gl(2) × gl(2) × gl(2) × (k² ⊗ k² ⊗ k²)` in which `D(2,1;α)` lives. -/
abbrev DTwoOneSpace (R : Type*) [CommRing R] : Type _ :=
  (Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R × Matrix (Fin 2) (Fin 2) R) × Tensor₃ R

/-- The degrees of `DTwoOneSpace`: triples of matrices are even and tensors are odd. -/
def dTwoOnePart (R : Type*) [CommRing R] (i : ZMod 2) : Submodule R (DTwoOneSpace R) :=
  if i = 0 then Submodule.prod ⊤ ⊥ else Submodule.prod ⊥ ⊤

/-- The elements of `DTwoOneSpace` whose three matrices have trace zero:
`sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)`. -/
def dTwoOneSubmodule (R : Type*) [CommRing R] : Submodule R (DTwoOneSpace R) :=
  Submodule.prod
    (Submodule.prod (LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R))
      (Submodule.prod (LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R))
        (LinearMap.ker (Matrix.traceLinearMap (Fin 2) R R)))) ⊤

/-- The bracket with parameters `σ₁`, `σ₂`, `σ₃` on `DTwoOneSpace`.  Matrices bracket by the
commutator in each of the three places; the `p`-th matrix acts on the `p`-th index of a tensor;
and the bracket of two tensors `T`, `U` has as `p`-th matrix `σ_p` times the `sl(2)`-valued
pairing of `T` and `U` in the `p`-th index. -/
def dTwoOneBracket (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R) : DTwoOneSpace R :=
  ((X.1.1 * Y.1.1 - Y.1.1 * X.1.1 + σ₁ • pairFirst X.2 Y.2,
    X.1.2.1 * Y.1.2.1 - Y.1.2.1 * X.1.2.1 + σ₂ • pairFirst (swapLeft X.2) (swapLeft Y.2),
    X.1.2.2 * Y.1.2.2 - Y.1.2.2 * X.1.2.2 + σ₃ • pairFirst (swapOuter X.2) (swapOuter Y.2)),
    actFirst X.1.1 Y.2 + swapLeft (actFirst X.1.2.1 (swapLeft Y.2)) +
        swapOuter (actFirst X.1.2.2 (swapOuter Y.2)) -
      (actFirst Y.1.1 X.2 + swapLeft (actFirst Y.1.2.1 (swapLeft X.2)) +
        swapOuter (actFirst Y.1.2.2 (swapOuter X.2))))

/-- The Lie superalgebra `g` is isomorphic to **`D(2,1;α)`**: the space
`sl(2) × sl(2) × sl(2) × (k² ⊗ k² ⊗ k²)`, with the three copies of `sl(2)` even and the tensors
odd, under the bracket `dTwoOneBracket` with parameters `1 + α`, `-1`, `-α`.

See more: standard textbooks
Convention: the parameters are `(σ₁, σ₂, σ₃) = (1 + α, -1, -α)`, which add up to zero: the algebra `Γ(σ₁, σ₂, σ₃)` of Scheunert, Nahm and Rittenberg. -/
def IsDTwoOneAlpha (g : LieSuperalgebraB R L) (α : R) : Prop :=
  g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket (1 + α) (-1) (-α)) (dTwoOneSubmodule R) ⊥

/-! ### The exceptional Lie superalgebras `F(4)` and `G(3)` -/

section Exceptional

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type u} [Field K]

/-- The seven lines of the Fano plane, each in its cyclic order: for a triple `(a, b, c)` of this
list the imaginary basis octonions satisfy `e_a e_b = e_c`, `e_b e_c = e_a` and `e_c e_a = e_b`. -/
def octLines : List (Fin 8 × Fin 8 × Fin 8) :=
  [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]

/-- The sign `ε(a, b)` in the product `e_a e_b = ε(a, b) e_c` of two of the eight basis
octonions `e_0 = 1`, `e_1`, ..., `e_7`, where the index `c` is the bitwise exclusive or of `a`
and `b`.  The sign is `1` when one of the two is the unit `e_0`, and `-1` for the square of an
imaginary unit; for two different imaginary units it is `1` when `b` follows `a` in the cyclic
order of a line of the Fano plane, and `-1` otherwise. -/
def octSign (a b : Fin 8) : ℤ :=
  if a = 0 ∨ b = 0 then 1
  else if a = b then -1
  else if ∃ l ∈ octLines, (a, b) = (l.1, l.2.1) ∨ (a, b) = (l.2.1, l.2.2) ∨ (a, b) = (l.2.2, l.1)
    then 1
  else -1

/-- The matrix `γ_i` of left multiplication by the `i`-th imaginary unit on the octonions.  These
seven matrices satisfy the Clifford relation `γ_i γ_j + γ_j γ_i = -2 δ_ij`. -/
def octGamma (R : Type*) [CommRing R] (i : Fin 7) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun a b => if a = i.succ ^^^ b then (octSign i.succ b : R) else 0

/-- The matrix `-¼ Σ X_ij γ_i γ_j` by which a `7 × 7` matrix `X` acts on the spinors; on the
skew-symmetric matrices this is the spinor representation of `so(7)`. -/
def spinorMatrix (X : Matrix (Fin 7) (Fin 7) K) : Matrix (Fin 8) (Fin 8) K :=
  (-(4 : K)⁻¹) • ∑ i, ∑ j, X i j • (octGamma K i * octGamma K j)

/-- The pairing of two spinors with values in `so(7)`: the skew-symmetric matrix with entries
`⟨(γ_j γ_i - γ_i γ_j) s, t⟩`. -/
def spinorPairing (s t : Fin 8 → K) : Matrix (Fin 7) (Fin 7) K :=
  Matrix.of fun i j => t ⬝ᵥ ((octGamma K j * octGamma K i - octGamma K i * octGamma K j) *ᵥ s)

/-- The cross product of two imaginary octonions, the imaginary part of their product:
`e_i × e_j = ε(i, j) e_k` for `i ≠ j`, where `e_i e_j = ε(i, j) e_k`, and `e_i × e_i = 0`. -/
def octCross (u v : Fin 7 → K) : Fin 7 → K :=
  fun k => ∑ i, ∑ j,
    if i ≠ j ∧ i.succ ^^^ j.succ = k.succ then (octSign i.succ j.succ : K) * (u i * v j) else 0

/-- The Lie algebra of type `G₂` inside `so(7)`: the skew-symmetric `7 × 7` matrices that are
derivations of the cross product of the imaginary octonions. -/
def gTwoSubmodule (K : Type*) [Field K] : Submodule K (Matrix (Fin 7) (Fin 7) K) where
  carrier := {X | Xᵀ = -X ∧
    ∀ u v, X *ᵥ octCross u v = octCross (X *ᵥ u) v + octCross u (X *ᵥ v)}
  add_mem' := fun {X Y} hX hY => ⟨by rw [Matrix.transpose_add, hX.1, hY.1, neg_add], fun u v => by
    rw [Matrix.add_mulVec, hX.2, hY.2, Matrix.add_mulVec, Matrix.add_mulVec]
    funext k
    simp only [octCross, Pi.add_apply, add_mul, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring⟩
  zero_mem' := ⟨by simp, fun u v => by
    funext k
    simp [octCross]⟩
  smul_mem' := fun c X hX => ⟨by rw [Matrix.transpose_smul, hX.1, smul_neg], fun u v => by
    rw [Matrix.smul_mulVec, hX.2, Matrix.smul_mulVec, Matrix.smul_mulVec]
    funext k
    simp only [octCross, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring⟩

/-- The derivation `D(s, t)` of the octonions attached to two imaginary octonions `s` and `t`,
as a matrix on the imaginary octonions:
`D(s, t) x = (s × t) × x + 3 s × (t × x) + 3 ⟨s, t⟩ x - 3 ⟨t, x⟩ s`.  In terms of the octonion
product this is `[[s, t], x] - 3 ((s t) x - s (t x))`. -/
def octDerivation (s t : Fin 7 → K) : Matrix (Fin 7) (Fin 7) K :=
  Matrix.of fun a b => (octCross (octCross s t) (Pi.single b 1) +
    (3 : K) • octCross s (octCross t (Pi.single b 1)) + (3 * s ⬝ᵥ t) • Pi.single b (1 : K) -
    (3 * t b) • s : Fin 7 → K) a

/-- The space `gl(2) × gl(n) × (k² ⊗ k^d)` in which `F(4)` and `G(3)` live; an element of
`k² ⊗ k^d` is written as a pair of vectors, `(s₁, s₂)` for `e₁ ⊗ s₁ + e₂ ⊗ s₂`. -/
abbrev PlaneSpace (K : Type*) (n d : ℕ) : Type _ :=
  (Matrix (Fin 2) (Fin 2) K × Matrix (Fin n) (Fin n) K) × ((Fin d → K) × (Fin d → K))

/-- The degrees of `PlaneSpace`: pairs of matrices are even and pairs of vectors are odd. -/
def planePart (K : Type*) [Field K] (n d : ℕ) (i : ZMod 2) : Submodule K (PlaneSpace K n d) :=
  if i = 0 then Submodule.prod ⊤ ⊥ else Submodule.prod ⊥ ⊤

/-- The bracket on `PlaneSpace` made of a map `ρ` from the `n × n` to the `d × d` matrices, a
pairing `Φ` of two vectors with values in the `n × n` matrices and a constant `c`.  Matrices
bracket by the commutator in each of the two places; a pair `(A, X)` of matrices acts on
`k² ⊗ k^d` by `A ⊗ 1 + 1 ⊗ ρ X`; and the bracket of `x ⊗ s` and `y ⊗ t` is `c ⟨s, t⟩ P(x, y)` in
the first place, where `P(x, y)` is the traceless matrix `w ↦ ω(y, w) x + ω(x, w) y` and
`ω(x, y) = x₁ y₂ - x₂ y₁`, and `ω(x, y) Φ(s, t)` in the second place. -/
def planeBracket {n d : ℕ} (ρ : Matrix (Fin n) (Fin n) K → Matrix (Fin d) (Fin d) K)
    (Φ : (Fin d → K) → (Fin d → K) → Matrix (Fin n) (Fin n) K) (c : K)
    (X Y : PlaneSpace K n d) : PlaneSpace K n d :=
  ((X.1.1 * Y.1.1 - Y.1.1 * X.1.1 +
      c • !![-(X.2.1 ⬝ᵥ Y.2.2 + X.2.2 ⬝ᵥ Y.2.1), 2 * X.2.1 ⬝ᵥ Y.2.1;
        -(2 * X.2.2 ⬝ᵥ Y.2.2), X.2.1 ⬝ᵥ Y.2.2 + X.2.2 ⬝ᵥ Y.2.1],
    X.1.2 * Y.1.2 - Y.1.2 * X.1.2 + (Φ X.2.1 Y.2.2 - Φ X.2.2 Y.2.1)),
    (X.1.1 0 0 • Y.2.1 + X.1.1 0 1 • Y.2.2 + ρ X.1.2 *ᵥ Y.2.1 -
        (Y.1.1 0 0 • X.2.1 + Y.1.1 0 1 • X.2.2 + ρ Y.1.2 *ᵥ X.2.1),
      X.1.1 1 0 • Y.2.1 + X.1.1 1 1 • Y.2.2 + ρ X.1.2 *ᵥ Y.2.2 -
        (Y.1.1 1 0 • X.2.1 + Y.1.1 1 1 • X.2.2 + ρ Y.1.2 *ᵥ X.2.2)))

/-- The elements of `PlaneSpace` whose first matrix lies in `sl(2)`, the matrices of trace zero,
and whose second matrix lies in a given subspace `G`: the space `sl(2) × G × (k² ⊗ k^d)`. -/
def planeSubmodule (K : Type*) [Field K] {n : ℕ} (G : Submodule K (Matrix (Fin n) (Fin n) K))
    (d : ℕ) : Submodule K (PlaneSpace K n d) :=
  Submodule.prod (Submodule.prod (LieAlgebra.SpecialLinear.sl (Fin 2) K).toSubmodule G) ⊤

/-- The Lie superalgebra `g` is isomorphic to **`F(4)`**: the space
`sl(2) × so(7) × (k² ⊗ S)`, where `S = k⁸` carries the spinor representation of `so(7)` by the
matrices `γ_i` of the octonions, with `sl(2) × so(7)` even and `k² ⊗ S` odd, under the bracket
`planeBracket` made of the spinor representation, the `so(7)`-valued pairing of two spinors and
the constant `-3`.

Over an algebraically closed field of characteristic zero this is the exceptional simple Lie
superalgebra `F(4)` of dimension `40`.  Over another field of characteristic zero it is the form
of `F(4)` whose even part is `sl(2) × so(7)` for the sum of squares, and in positive
characteristic it is whatever these formulas give.

See more: standard textbooks
Convention: `K` is any field; the notion is that of characteristic zero, and in characteristic `2` the factor `1 / 4` of the spinor representation is `0`; in positive characteristic the predicate is whatever the formulas give. -/
def IsFFour {L : Type v} [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L) : Prop :=
  g.IsSubquotientOf (planePart K 7 8) (planeBracket spinorMatrix spinorPairing (-3))
    (planeSubmodule K (LieAlgebra.Orthogonal.so (Fin 7) K).toSubmodule 8) ⊥

/-- The Lie superalgebra `g` is isomorphic to **`G(3)`**: the space `sl(2) × G₂ × (k² ⊗ V)`,
where `V = k⁷` is the space of imaginary octonions and `G₂` is the Lie algebra of derivations of
the octonions acting on it, with `sl(2) × G₂` even and `k² ⊗ V` odd, under the bracket
`planeBracket` made of this action, the `G₂`-valued pairing `D(s, t)` of two imaginary octonions
and the constant `-4`.

Over an algebraically closed field of characteristic zero this is the exceptional simple Lie
superalgebra `G(3)` of dimension `31`.  Over another field of characteristic zero it is the form
of `G(3)` whose even part is `sl(2) × G₂` for the derivations of the octonions with the sum of
squares as norm, and in positive characteristic it is whatever these formulas give.

See more: standard textbooks
Convention: `K` is any field; the notion is that of characteristic zero, and in positive characteristic, where constants of the bracket may vanish, the predicate is whatever the formulas give. -/
def IsGThree {L : Type v} [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L) : Prop :=
  g.IsSubquotientOf (planePart K 7 7) (planeBracket id octDerivation (-4))
    (planeSubmodule K (gTwoSubmodule K) 7) ⊥

end Exceptional

/-! ### Basic simple and semisimple Lie superalgebras -/

section BasicSimple

variable {K : Type u} [Field K] {L : Type v} [AddCommGroup L] [Module K L]

/-- A Lie superalgebra over an algebraically closed field of characteristic zero, such as the
complex numbers, is **basic simple** if it is finite-dimensional, simple, and either a Lie algebra
(its odd part is zero) or a member of one of the families `sl(m|n)` with `m ≠ n`, `psl(n|n)`,
`osp(m|2n)`, `D(2,1;α)` with `α ≠ 0, -1`, `F(4)`, `G(3)`.

This is the list of the simple Lie algebras and the basic classical Lie superalgebras.  Kac defines
the latter without a list, as the finite-dimensional simple Lie superalgebras with a reductive even
part and a non-degenerate even supersymmetric invariant form: this is
`ComparisonTheorems.BasicClassical.IsBasicClassical`, and the theorem
`ComparisonTheorems.BasicClassical.isBasicClassical_iff_isBasicSimple_proved` says that the two agree.

See more: standard textbooks
Convention: a simple Lie algebra, that is a simple Lie superalgebra with zero odd part, counts as basic simple: the basic simple Lie superalgebras are the simple Lie algebras and the simple members of the listed families. -/
def IsBasicSimple [IsAlgClosed K] [CharZero K] (g : LieSuperalgebraB K L) : Prop :=
  Module.Finite K L ∧ g.IsSimple ∧
    (g.part 1 = ⊥ ∨ (∃ m n : ℕ, m ≠ n ∧ g.IsSl m n) ∨ (∃ n : ℕ, g.IsPsl n) ∨
      (∃ m n : ℕ, g.IsOsp m (2 * n)) ∨ (∃ α : K, α ≠ 0 ∧ α ≠ -1 ∧ g.IsDTwoOneAlpha α) ∨
      g.IsFFour ∨ g.IsGThree)

/-- A Lie superalgebra over an algebraically closed field of characteristic zero is a **direct
sum of basic simple Lie superalgebras** if it is isomorphic to the direct sum of a finite,
nonempty family of basic simple Lie superalgebras; a family with one member gives the basic
simple Lie superalgebras themselves.

See more: standard textbooks
Convention: the family is nonempty, so that the zero Lie superalgebra is not counted as a direct sum of basic simple Lie superalgebras. -/
def IsBasicSemisimple [IsAlgClosed K] [CharZero K] (g : LieSuperalgebraB K L) : Prop :=
  ∃ (n : ℕ) (V : Fin (n + 1) → Type v) (_ : ∀ k, AddCommGroup (V k)) (_ : ∀ k, Module K (V k))
    (s : ∀ k, LieSuperalgebraB K (V k)), (∀ k, (s k).IsBasicSimple) ∧ g.IsIsomorphic (pi s)

end BasicSimple

end LieSuperalgebraB
