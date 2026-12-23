import Canon.LieSuper.Classical
import Canon.LieSuper.Constructions
import Canon.LieSuper.Basic.Sanity
import Canon.LieSuper.DirectSum.Sanity
import Canon.LieSuper.SuperMatrix.Sanity
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.DTwoOne
import Canon.Lemmas.LieSuper.DTwoOneForm
import Canon.Lemmas.LieSuper.DTwoOneOsp
import Canon.Lemmas.LieSuper.DTwoOneSymmetry
import Canon.Lemmas.LieSuper.FFour
import Canon.Lemmas.LieSuper.GThree
import Canon.Lemmas.LieSuper.OspDim
import Canon.Lemmas.LieSuper.ParityShift
import Canon.Lemmas.LieSuper.PlaneForm
import Canon.Lemmas.LieSuper.QTwo
import Canon.Lemmas.LieSuper.SpecialLinear
import Canon.Lemmas.FurtherNotions.LieSuper.EmptySum
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Tests for the basic classical Lie superalgebras

* Subquotients: a Lie superalgebra is the subquotient of itself by zero, a subquotient is
  determined up to isomorphism, and being a subquotient is invariant under isomorphism.
* `sl(m|n)`: the matrices of supertrace zero over a field `F` form a Lie superalgebra `sl F m n`
  for all `m`, `n`, of dimension `(m + n)² - 1`; a Lie superalgebra is `sl(m|n)` exactly when it
  is isomorphic to it; in characteristic zero `sl(m|n)`, and every Lie superalgebra of this form,
  is simple exactly when `m ≠ n` and `m + n ≥ 2`; for `m ≠ n` the supertrace form
  `(X, Y) ↦ sTr (X Y)` makes `sl(m|n)` a metrized Lie superalgebra, and on `sl(n|n)`, `n ≥ 1`,
  it is degenerate; `gl(1|1)` is not of the form `sl(m|n)`;
  `sl(m|0)` is Mathlib's Lie algebra `sl(m)` of the matrices of trace zero, all even, with the
  commutator.
* `psl(n|n)`: for `n ≥ 1` the matrices of supertrace zero and trace zero over a field `F` of
  characteristic zero, with the supercommutator followed by the projection along the scalar
  matrices, form a Lie superalgebra `psl F n` that is `psl(n|n)`; the dimension of `psl(n|n)` is
  `(2n)² - 2`; all brackets of `psl(1|1)` vanish; `psl(n|n)`, and every Lie superalgebra of this
  form, is simple exactly when `n ≥ 2`; `gl(1|1)` is not of the form `psl(n|n)`.
* `osp(m|n)`, where `n` is the dimension of the odd part: the matrices of size `m + 2n` that
  preserve the form in the graded sense are a Lie superalgebra `osp m n` for all `m`, `n`, and a
  Lie superalgebra is `osp(m|2n)` exactly when it is isomorphic to it; nothing is `osp(m|n)` for
  odd `n`; the even part of `osp(m|2n)` is the Lie algebra `so(m) × sp(2n)`, and its odd matrices
  are those with blocks `B = -Cᵀ J` and `C`; the dimension of `osp(m|2n)` is
  `m (m - 1) / 2 + n (2n + 1) + 2 m n`, and `osp(m|0)`, `osp(0|n)` are Lie algebras, namely
  Mathlib's `so(m)` and `sp(2n)`.  The matrices that preserve the standard skew-supersymmetric
  form on a super vector space with even part of dimension `2m` and odd part of dimension `n`
  form a Lie superalgebra `spo m n` with even part `sp(2m) × so(n)`, and it is `osp(n|2m)`: the
  two kinds of forms give the same family, with the even and the odd part exchanged.  The
  supertrace form `(X, Y) ↦ sTr (X Y)` makes `osp(m|2n)` a metrized Lie superalgebra for all
  `m` and `n`.  The Lie
  superalgebra `osp12Over F` given over a field `F` of characteristic zero by the structure
  constants of `osp(1|2)` is simple, is `osp(m|n)` for `m = 1`, `n = 2`, and has a nonzero odd
  part; over the rationals it is `osp12`; a Lie superalgebra `osp(1|2)` has dimension `5`;
  `gl(1|1)` is not `osp(1|2)`.
* `D(2,1;α)`: the bracket with parameters `1 + α`, `-1`, `-α` gives a Lie superalgebra
  `dTwoOneAlpha α` for every `α`; a Lie superalgebra `D(2,1;α)` has dimension `17` and even part
  `sl(2) × sl(2) × sl(2)`; it is simple exactly when `α ≠ 0` and `α ≠ -1`; over the complex
  numbers a Lie superalgebra is `D(2,1;1)` exactly when it is `osp(4|2)`; the Lie superalgebras
  `D(2,1;α)` and `D(2,1;-1-α)` are the same.
* `F(4)` and `G(3)`: the cross product of the imaginary octonions follows the seven lines of the
  Fano plane, is antisymmetric and satisfies `⟨u × v, u × v⟩ = ⟨u, u⟩ ⟨v, v⟩ - ⟨u, v⟩²`; the
  matrices `γ_i` satisfy the Clifford relations; the spinor matrices form a representation of
  `so(7)` that covers the vector representation; the derivations of the cross product form a Lie
  algebra of dimension `14`, a proper subalgebra of `so(7)`, spanned by the `D(s, t)`.  The Lie
  superalgebra `fFour` on `sl(2) × so(7)` and two copies of the octonions is `F(4)`, and `gThree`
  on `sl(2) × G₂` and two copies of the imaginary octonions is `G(3)`; a Lie superalgebra is
  `F(4)`, or `G(3)`, exactly when it is isomorphic to `fFour`, or `gThree`; `F(4)` and `G(3)` are
  simple, with even parts `sl(2) × so(7)` and `sl(2) × G₂`, odd parts of dimensions `16` and `14`
  and dimensions `40` and `31`, and they are different; their brackets satisfy the super Jacobi
  identity; in `fFour` the bracket of `e₁ ⊗ 1` and `e₂ ⊗ 1` is `diag(3, -3)`, and in `gThree` the
  bracket of `e₁ ⊗ v` and `e₂ ⊗ v` is `diag(4, -4)`.  A Lie superalgebra with the right even part
  and the right dimension of the odd part, but with zero brackets on the odd part, is neither;
  Lie algebras, `gl(1|1)` and `osp(1|2)` are neither.  In characteristic zero `F(4)` and `G(3)`
  are metrized Lie superalgebras: the forms `4 tr(A A') - 3 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`
  on `fFour` and `3 tr(A A') - 2 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)` on `gThree` are
  non-degenerate, even, supersymmetric and invariant.
* The families and their data: two Lie superalgebras that are subquotients of the same data are
  isomorphic, so that each of the six families contains both of them or neither.
* Basic simple and semisimple Lie superalgebras, over an algebraically closed field of
  characteristic zero: a basic simple Lie superalgebra is simple and finite-dimensional, and it
  is a direct sum of basic simple ones with one summand; a Lie algebra is basic simple exactly
  when it is finite-dimensional and simple; `sl(m|n)` for `m ≠ n` and `m + n ≥ 2`, `psl(n|n)`
  for `n ≥ 2`, `osp(1|2)`, `F(4)`, `G(3)` and `D(2,1;α)` for `α ≠ 0, -1` are basic simple, and
  `sl(2|1)`, `psl(n|n)` and `osp(1|2)` are not Lie algebras; such a `D(2,1;α)` carries a
  nondegenerate even supersymmetric invariant form; the general linear Lie superalgebra of a
  nonzero super vector space, for instance
  `gl(1|1)`, is neither basic simple nor a direct sum of basic simple Lie superalgebras, and
  neither is the zero Lie superalgebra, the direct sum of the empty family, nor the direct sum of
  `osp(1|2)` and an abelian Lie superalgebra; with the zero Lie superalgebra added, all finite
  families of basic simple ones are allowed; a direct sum of basic simple Lie superalgebras is
  finite-dimensional, a direct sum of simple ones, and has a nonzero bracket; two copies of a
  basic simple Lie superalgebra, for instance of `osp(1|2)`, form a direct sum of basic simple
  Lie superalgebras that is not basic simple.  The dimension of a basic simple Lie superalgebra
  that is not a Lie algebra is one of the dimensions of the list, and none has dimension `10` or
  `16`; being basic simple is invariant under isomorphism, and a Lie superalgebra is basic
  simple exactly when it is simple and a direct sum of basic simple Lie superalgebras; the queer
  Lie superalgebra `psq(3)`, of dimension `16`, is simple and is neither basic simple nor a
  direct sum of basic simple Lie superalgebras.
-/

namespace LieSuperalgebraB.ClassicalSanity

open Matrix LieSuperalgebraB.Sanity LieSuperalgebraB.DirectSumSanity

universe u v

/-! ### Subquotients -/

section Subquotient

variable {R : Type*} {L L' M : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module R L'] [AddCommGroup M] [Module R M]

/-- Being the subquotient of a Lie superalgebra `g'` by zero is being isomorphic to `g'`. -/
theorem isSubquotientOf_self_iff (g : LieSuperalgebraB R L) (g' : LieSuperalgebraB R L') :
    g.IsSubquotientOf g'.part (fun x y => g'.bracket x y) ⊤ ⊥ ↔ g'.IsIsomorphic g :=
  isSubquotientOf_top_bot_iff g g'

/-- Two Lie superalgebras that are subquotients of the same data are isomorphic. -/
theorem isIsomorphic_of_isSubquotientOf {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    {p : ZMod 2 → Submodule R M} {b : M → M → M} {S Z : Submodule R M}
    (h : g.IsSubquotientOf p b S Z) (h' : g'.IsSubquotientOf p b S Z) : g.IsIsomorphic g' :=
  h.isIsomorphic h'

/-- Being a subquotient of given data is invariant under isomorphism. -/
theorem isSubquotientOf_of_isIsomorphic {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'}
    {p : ZMod 2 → Submodule R M} {b : M → M → M} {S Z : Submodule R M}
    (h : g.IsSubquotientOf p b S Z) (hiso : g.IsIsomorphic g') : g'.IsSubquotientOf p b S Z :=
  h.of_isIsomorphic hiso

/-- A subspace that is not the sum of its even and its odd part gives no subquotient: in the
space `ℚ × ℚ` with the first coordinate even, the second odd and the zero bracket, the diagonal is
closed under the bracket, but no Lie superalgebra is its subquotient. -/
theorem not_isSubquotientOf_diagonal {V : Type*} [AddCommGroup V] [Module ℚ V]
    (g : LieSuperalgebraB ℚ V) (Z : Submodule ℚ (ℚ × ℚ)) :
    ¬g.IsSubquotientOf abelian11.part (fun _ _ => 0) (Submodule.span ℚ {((1 : ℚ), (1 : ℚ))}) Z := by
  rintro ⟨-, hgr, -⟩
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Submodule.mem_sup.1 (hgr (Submodule.mem_span_singleton_self ((1 : ℚ), (1 : ℚ))))
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu.1
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hv.1
  have h1 : c = 0 := by simpa [abelian11] using hu.2
  have h2 : d = 0 := by simpa [abelian11] using hv.2
  rw [h1, h2] at huv
  have h3 := congrArg Prod.fst huv
  simp at h3

end Subquotient

/-! ### The supertrace form of a Lie superalgebra of matrices -/

section StrForm

/-- A bilinear form is invariant as soon as it is invariant on homogeneous elements. -/
theorem isInvariantForm_of_homogeneous {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (h : ∀ (i j k : ZMod 2) (x y z : L), x ∈ g.part i → y ∈ g.part j → z ∈ g.part k →
      B (g.bracket x y) z = B x (g.bracket y z)) : g.IsInvariantForm B := by
  intro x y z
  obtain ⟨x0, hx0, x1, hx1, rfl⟩ := exists_even_add_odd g x
  obtain ⟨y0, hy0, y1, hy1, rfl⟩ := exists_even_add_odd g y
  obtain ⟨z0, hz0, z1, hz1, rfl⟩ := exists_even_add_odd g z
  simp only [map_add, LinearMap.add_apply]
  rw [h 0 0 0 x0 y0 z0 hx0 hy0 hz0, h 0 0 1 x0 y0 z1 hx0 hy0 hz1, h 0 1 0 x0 y1 z0 hx0 hy1 hz0,
    h 0 1 1 x0 y1 z1 hx0 hy1 hz1, h 1 0 0 x1 y0 z0 hx1 hy0 hz0, h 1 0 1 x1 y0 z1 hx1 hy0 hz1,
    h 1 1 0 x1 y1 z0 hx1 hy1 hz0, h 1 1 1 x1 y1 z1 hx1 hy1 hz1]

/-- An even supersymmetric form with zero left kernel is non-degenerate. -/
theorem nondegenerate_of_separatingLeft {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) (he : g.IsEvenForm B)
    (hs : g.IsSupersymmetricForm B) (hl : ∀ x : L, (∀ y : L, B x y = 0) → x = 0) :
    B.Nondegenerate := by
  refine ⟨hl, fun y hy => ?_⟩
  obtain ⟨y0, hy0, y1, hy1, rfl⟩ := exists_even_add_odd g y
  have h0 : y0 = 0 := by
    refine hl y0 fun x => ?_
    obtain ⟨x0, hx0, x1, hx1, rfl⟩ := exists_even_add_odd g x
    have h1 := hy x0
    rw [map_add, (he x0 hx0 y1 hy1).1, add_zero, hs 0 0 x0 y0 hx0 hy0] at h1
    rw [map_add, (he y0 hy0 x1 hx1).1, add_zero]
    simpa using h1
  have h1 : y1 = 0 := by
    refine hl y1 fun x => ?_
    obtain ⟨x0, hx0, x1, hx1, rfl⟩ := exists_even_add_odd g x
    have h2 := hy x1
    rw [map_add, (he y0 hy0 x1 hx1).2, zero_add, hs 1 1 x1 y1 hx1 hy1] at h2
    rw [map_add, (he x0 hx0 y1 hy1).2, zero_add]
    simpa [ZMod.val_one] using h2
  rw [h0, h1, add_zero]

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2)
  (S : Submodule F (Matrix ι ι F))

/-- The supertrace form `(X, Y) ↦ sTr (X Y)` on a space of matrices. -/
noncomputable def strFormOn : LinearMap.BilinForm F S :=
  ((LinearMap.mul F (Matrix ι ι F)).compr₂ (supertrace ε)).domRestrict₁₂ S S

/-- The value of the supertrace form. -/
theorem strFormOn_apply (X Y : S) :
    strFormOn ε S X Y = supertrace ε ((X : Matrix ι ι F) * (Y : Matrix ι ι F)) :=
  rfl

variable (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator (parityPart (R := F) ε) x y ∈ S)
  (hgr : S ≤ (S ⊓ parityPart (R := F) ε 0) ⊔ (S ⊓ parityPart (R := F) ε 1))

/-- On a Lie superalgebra of matrices the supertrace form is even. -/
theorem ofSubmodule_isEvenForm :
    (ofSubmodule (parityPart (R := F) ε) S hcl hgr).IsEvenForm (strFormOn ε S) := by
  intro x hx y hy
  have h1 : ((x : Matrix ι ι F) * (y : Matrix ι ι F)) ∈ parityPart ε 1 := by
    simpa using mul_mem_parityPart ε 0 1 _ _ hx hy
  have h2 : ((y : Matrix ι ι F) * (x : Matrix ι ι F)) ∈ parityPart ε 1 := by
    simpa using mul_mem_parityPart ε 1 0 _ _ hy hx
  exact ⟨supertrace_of_mem_parityPart_one ε h1, supertrace_of_mem_parityPart_one ε h2⟩

/-- On a Lie superalgebra of matrices the supertrace form is supersymmetric. -/
theorem ofSubmodule_isSupersymmetricForm :
    (ofSubmodule (parityPart (R := F) ε) S hcl hgr).IsSupersymmetricForm (strFormOn ε S) :=
  fun _ _ _ _ hx hy => supertrace_mul_comm ε hx hy

/-- On a Lie superalgebra of matrices the supertrace form is invariant. -/
theorem ofSubmodule_isInvariantForm :
    (ofSubmodule (parityPart (R := F) ε) S hcl hgr).IsInvariantForm (strFormOn ε S) := by
  refine isInvariantForm_of_homogeneous _ _ fun i j k x y z hx hy hz => ?_
  change supertrace ε (LieSuper.superCommutator (parityPart (R := F) ε) (x : Matrix ι ι F)
      (y : Matrix ι ι F) * (z : Matrix ι ι F)) =
    supertrace ε ((x : Matrix ι ι F) * LieSuper.superCommutator (parityPart (R := F) ε)
      (y : Matrix ι ι F) (z : Matrix ι ι F))
  rw [LieSuper.superCommutator_of_mem hx hy, LieSuper.superCommutator_of_mem hy hz]
  exact Matrix.SuperSanity.supertrace_supercommutator_mul ε i j k _ _ _ hx hy hz

end StrForm

/-! ### The family `sl(m|n)` -/

section Sl

variable (F : Type*) [Field F]

/-- The degrees of the basis vectors: the first block is even and the second is odd. -/
theorem blockParity_inl_inr (ι κ : Type*) (a : ι) (b : κ) :
    blockParity ι κ (Sum.inl a) = 0 ∧ blockParity ι κ (Sum.inr b) = 1 :=
  ⟨rfl, rfl⟩

/-- The Lie superalgebra `sl(m|n)` over a field `F`: the matrices of supertrace zero with the
supercommutator. -/
noncomputable def sl (m n : ℕ) :
    LieSuperalgebraB F (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n)))) :=
  ofSubmodule (parityPart (R := F) (blockParity (Fin m) (Fin n)))
    (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))))
    (ker_supertrace_closed (blockParity (Fin m) (Fin n)))
    (ker_supertrace_graded (blockParity (Fin m) (Fin n)))

/-- The matrices of supertrace zero are an instance of `sl(m|n)`. -/
theorem sl_isSl (m n : ℕ) : (sl F m n).IsSl m n :=
  ofSubmodule_isSubquotientOf (parityPart (R := F) (blockParity (Fin m) (Fin n)))
    (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))))
    (ker_supertrace_closed (blockParity (Fin m) (Fin n)))
    (ker_supertrace_graded (blockParity (Fin m) (Fin n)))

/-- There is a Lie superalgebra `sl(m|n)` for all `m` and `n`. -/
theorem exists_isSl (m n : ℕ) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℚ L) (g : LieSuperalgebraB ℚ L), g.IsSl m n :=
  ⟨_, _, _, sl ℚ m n, sl_isSl ℚ m n⟩

variable {F} in
/-- A Lie superalgebra is `sl(m|n)` exactly when it is isomorphic to the Lie superalgebra of
matrices of supertrace zero. -/
theorem isSl_iff_isIsomorphic_sl {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (m n : ℕ) : g.IsSl m n ↔ (sl F m n).IsIsomorphic g :=
  ⟨fun h => (sl_isSl F m n).isIsomorphic h, fun h => (sl_isSl F m n).of_isIsomorphic h⟩

/-- The bracket of `sl(m|n)` on homogeneous matrices of degrees `i` and `j` is
`X Y - (-1)^(i j) Y X`. -/
theorem sl_bracket_of_mem (m n : ℕ) {i j : ZMod 2}
    (X Y : LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))))
    (hX : X ∈ (sl F m n).part i) (hY : Y ∈ (sl F m n).part j) :
    ((sl F m n).bracket X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) =
      (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) * Y -
        (-1 : F) ^ (i.val * j.val) • ((Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) * X) :=
  LieSuper.superCommutator_of_mem hX hY

/-- A matrix of supertrace zero is even in `sl(m|n)` exactly when its off-diagonal blocks
vanish. -/
theorem mem_sl_part_zero_iff (m n : ℕ)
    (X : LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n)))) :
    X ∈ (sl F m n).part 0 ↔
      (∀ a b, (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) (Sum.inl a) (Sum.inr b) = 0) ∧
        ∀ a b, (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) (Sum.inr a) (Sum.inl b) = 0 := by
  constructor
  · intro h
    exact ⟨fun a b => h _ _ (by simp [blockParity]), fun a b => h _ _ (by simp [blockParity])⟩
  · rintro ⟨h1, h2⟩ (a | a) (b | b) hab
    · simp [blockParity] at hab
    · exact h1 a b
    · exact h2 a b
    · exact absurd (by simp [blockParity]; decide) hab

/-- The supertrace of a diagonal matrix unit is `1` at an even index and `-1` at an odd one. -/
theorem supertrace_single_self {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ZMod 2) (a : ι) :
    supertrace (R := F) ε (Matrix.single a a 1) = (-1) ^ (ε a).val := by
  rw [supertrace_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The dimension of `sl(m|n)` is `(m + n)² - 1`. -/
theorem finrank_sl (m n : ℕ) (hmn : 0 < m + n) :
    Module.finrank F (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n)))) + 1 =
      (m + n) ^ 2 := by
  have hne : supertrace (R := F) (blockParity (Fin m) (Fin n)) ≠ 0 := by
    have hcard : 0 < Fintype.card (Fin m ⊕ Fin n) := by simpa using hmn
    obtain ⟨a⟩ := Fintype.card_pos_iff.1 hcard
    intro h
    have h1 := supertrace_single_self F (blockParity (Fin m) (Fin n)) a
    rw [h] at h1
    exact pow_ne_zero _ (by norm_num) h1.symm
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Module.finrank_matrix] at h
  simp at h
  rw [h]
  ring

variable {F} in
/-- A Lie superalgebra of the form `sl(m|n)` has dimension `(m + n)² - 1`. -/
theorem finrank_of_isSl {L : Type*} [AddCommGroup L] [Module F L] (g : LieSuperalgebraB F L)
    (m n : ℕ) (hmn : 0 < m + n) (h : g.IsSl m n) : Module.finrank F L + 1 = (m + n) ^ 2 := by
  rw [IsSubquotientOf.finrank_eq h]
  exact finrank_sl F m n hmn

/-- `gl(1|1)`, of dimension `4`, is not of the form `sl(m|n)`. -/
theorem gl11_not_isSl (m n : ℕ) : ¬gl11.IsSl m n := by
  intro h
  have h4 : Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 := by
    rw [Module.finrank_matrix]
    simp
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
  · have hle := Submodule.finrank_le
      (LinearMap.ker (supertrace (R := ℚ) (blockParity (Fin m) (Fin n))))
    rw [← IsSubquotientOf.finrank_eq h, h4, Module.finrank_matrix] at hle
    have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm hn
    simp at hle
  · have h5 := finrank_of_isSl gl11 m n hpos h
    rw [h4] at h5
    have hk : m + n ≤ 2 ∨ 3 ≤ m + n := by omega
    rcases hk with hk | hk
    · have : (m + n) ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hk 2
      omega
    · have : 3 ^ 2 ≤ (m + n) ^ 2 := Nat.pow_le_pow_left hk 2
      omega

/-- The identity matrix has supertrace zero when there are as many even as odd basis vectors. -/
theorem supertrace_one_eq_zero (n : ℕ) :
    supertrace (R := F) (blockParity (Fin n) (Fin n)) 1 = 0 := by
  rw [supertrace_apply, Fintype.sum_sum_type]
  simp [blockParity, ZMod.val_one]

/-- `sl(n|n)` is not simple for `n ≥ 1`: the identity matrix has supertrace zero and its bracket
with every matrix vanishes. -/
theorem sl_self_not_isSimple (n : ℕ) (hn : 0 < n) : ¬(sl F n n).IsSimple := by
  intro h
  have hz := IsSimple.eq_zero_of_bracket_eq_zero (sl F n n) h
    ⟨1, LinearMap.mem_ker.2 (supertrace_one_eq_zero F n)⟩
    (fun x => Subtype.ext (LieSuper.superCommutator_one_right _ _))
    (Or.inl (one_mem_parityPart _))
  have h1 := congrArg
    (fun x : LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) =>
      (x : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩)) hz
  simp at h1

variable {F} in
/-- A Lie superalgebra of the form `sl(n|n)` with `n ≥ 1` is not simple. -/
theorem not_isSimple_of_isSl_self {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (n : ℕ) (hn : 0 < n) (h : g.IsSl n n) : ¬g.IsSimple :=
  fun hg => sl_self_not_isSimple F n hn
    (IsIsomorphic.isSimple ((isSl_iff_isIsomorphic_sl g n n).1 h) hg)

/-- `sl(m|n)` is simple exactly when `m ≠ n` and `m + n ≥ 2`: `sl(n|n)` contains the identity
matrix, and `sl(1|0)` and `sl(0|1)` are zero. -/
theorem sl_isSimple_iff [CharZero F] (m n : ℕ) : (sl F m n).IsSimple ↔ m ≠ n ∧ 2 ≤ m + n := by
  constructor
  · intro h
    have hzero : ¬m + n ≤ 1 := by
      intro hle
      obtain ⟨x, y, hxy⟩ := h.1
      apply hxy
      have hx : x = 0 := Subtype.ext (eq_zero_of_mem_ker_supertrace m n hle x.2)
      rw [hx, map_zero, LinearMap.zero_apply]
    refine ⟨fun hmn => ?_, by omega⟩
    subst hmn
    exact sl_self_not_isSimple F m (by omega) h
  · rintro ⟨hmn, h2⟩
    exact ofSubmodule_ker_supertrace_isSimple m n hmn h2

variable {F} in
/-- A Lie superalgebra of the form `sl(m|n)` is simple exactly when `m ≠ n` and `m + n ≥ 2`. -/
theorem isSimple_iff_of_isSl [CharZero F] {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (m n : ℕ) (h : g.IsSl m n) : g.IsSimple ↔ m ≠ n ∧ 2 ≤ m + n := by
  have hiso := (isSl_iff_isIsomorphic_sl g m n).1 h
  rw [← sl_isSimple_iff F]
  exact ⟨IsIsomorphic.isSimple hiso, IsIsomorphic.isSimple (IsIsomorphic.symm hiso)⟩

section Mathlib

attribute [local instance 100] LieRing.ofAssociativeRing

/-- For `n = 0` the supertrace is the trace, so that the space of `sl(m|0)` is Mathlib's Lie
algebra `sl(m)` of the matrices of trace zero. -/
theorem mem_ker_supertrace_zero_right_iff (m : ℕ)
    (X : Matrix (Fin m ⊕ Fin 0) (Fin m ⊕ Fin 0) F) :
    X ∈ LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin 0))) ↔
      X ∈ LieAlgebra.SpecialLinear.sl (Fin m ⊕ Fin 0) F := by
  rw [LinearMap.mem_ker, supertrace_apply, LieAlgebra.SpecialLinear.sl, LieSubalgebra.mem_mk_iff',
    LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace]
  simp [blockParity]

/-- In `sl(m|0)` every element is even and the bracket is the commutator of matrices: the Lie
superalgebra `sl(m|0)` is the Lie algebra `sl(m)` of Mathlib. -/
theorem sl_zero_right (m : ℕ)
    (X Y : LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin 0)))) :
    X ∈ (sl F m 0).part 0 ∧
      ((sl F m 0).bracket X Y : Matrix (Fin m ⊕ Fin 0) (Fin m ⊕ Fin 0) F) =
        ⁅(X : Matrix (Fin m ⊕ Fin 0) (Fin m ⊕ Fin 0) F), (Y : Matrix _ _ F)⁆ := by
  have h : ∀ Z : LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin 0))),
      Z ∈ (sl F m 0).part 0 := fun Z =>
    (mem_sl_part_zero_iff F m 0 Z).2 ⟨fun _ b => b.elim0, fun a _ => a.elim0⟩
  refine ⟨h X, ?_⟩
  rw [sl_bracket_of_mem F m 0 X Y (h X) (h Y), Ring.lie_def]
  simp

end Mathlib

variable {F} in
/-- `sl(m|0)` and `sl(0|n)` are Lie algebras: a Lie superalgebra of this form has no odd part. -/
theorem part_one_eq_bot_of_isSl {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (m n : ℕ) (hmn : m = 0 ∨ n = 0) (h : g.IsSl m n) :
    g.part 1 = ⊥ := by
  obtain ⟨-, -, φ, hφs, -, hφp, -⟩ := h
  have h0 : g.part 0 = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := hφs y
    refine hφp 0 x ?_
    rw [mem_parityPart]
    rintro (a | a) (b | b) hab
    · exact absurd rfl hab
    · rcases hmn with rfl | rfl
      · exact a.elim0
      · exact b.elim0
    · rcases hmn with rfl | rfl
      · exact b.elim0
      · exact a.elim0
    · exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hab
  exact eq_bot_of_top_isCompl (h0 ▸ g.isCompl)

/-- In characteristic zero and for `m ≠ n` the supertrace form `(X, Y) ↦ sTr (X Y)` makes
`sl(m|n)` a metrized Lie superalgebra: it is non-degenerate, even, supersymmetric and
invariant. -/
theorem sl_isMetrized [CharZero F] {m n : ℕ} (hmn : m ≠ n) :
    (sl F m n).IsSl m n ∧ (sl F m n).IsMetrized (strFormOn (blockParity (Fin m) (Fin n))
      (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))))) := by
  have he := ofSubmodule_isEvenForm (blockParity (Fin m) (Fin n))
    (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))))
    (ker_supertrace_closed (blockParity (Fin m) (Fin n)))
    (ker_supertrace_graded (blockParity (Fin m) (Fin n)))
  have hs := ofSubmodule_isSupersymmetricForm (blockParity (Fin m) (Fin n))
    (LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))))
    (ker_supertrace_closed (blockParity (Fin m) (Fin n)))
    (ker_supertrace_graded (blockParity (Fin m) (Fin n)))
  have h1 : supertrace (R := F) (blockParity (Fin m) (Fin n)) 1 = (m : F) - n := by
    rw [supertrace_apply, Fintype.sum_sum_type]
    simp [blockParity, ZMod.val_one, sub_eq_add_neg]
  have hne : (m : F) - n ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hmn)
  refine ⟨sl_isSl F m n, nondegenerate_of_separatingLeft _ _ he hs fun X hX => Subtype.ext ?_,
    he, hs, ofSubmodule_isInvariantForm _ _ _ _⟩
  refine Matrix.SuperSanity.eq_zero_of_supertrace_mul_eq_zero (blockParity (Fin m) (Fin n))
    (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) fun N => ?_
  -- `N` is a matrix of supertrace zero plus a scalar matrix
  set c : F := supertrace (blockParity (Fin m) (Fin n)) N / ((m : F) - n) with hc
  have hN : N - c • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) ∈
      LinearMap.ker (supertrace (R := F) (blockParity (Fin m) (Fin n))) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, h1, hc, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
  have h2 := hX ⟨_, hN⟩
  rw [strFormOn_apply] at h2
  have h3 : (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) * N =
      (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) *
        (N - c • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F)) +
        c • (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_add_cancel]
  rw [h3, map_add, h2, map_smul, LinearMap.mem_ker.1 X.2, smul_zero, add_zero]

/-- The supertrace form of `sl(n|n)` is degenerate for `n ≥ 1`: the identity matrix has supertrace
zero and is orthogonal to all matrices of supertrace zero. -/
theorem sl_not_isMetrized {n : ℕ} (hn : 0 < n) :
    (sl F n n).IsSl n n ∧ ¬(sl F n n).IsMetrized (strFormOn (blockParity (Fin n) (Fin n))
      (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))) := by
  refine ⟨sl_isSl F n n, fun h => ?_⟩
  have h0 := h.nondegenerate.1 ⟨1, LinearMap.mem_ker.2 (supertrace_one_eq_zero F n)⟩ fun Y => by
    rw [strFormOn_apply, Matrix.one_mul]
    exact LinearMap.mem_ker.1 Y.2
  have h1 := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl ⟨0, hn⟩)) (Sum.inl ⟨0, hn⟩)
  simp at h1

end Sl

/-! ### The families `psl(n|n)` and `osp(m|2n)` -/

section PslOsp

variable {F : Type*} [Field F] {L L' : Type*} [AddCommGroup L] [Module F L] [AddCommGroup L']
  [Module F L']

/-- The dimension of `psl(n|n)` is `(2n)² - 2`: one less than that of `sl(n|n)`. -/
theorem finrank_of_isPsl (g : LieSuperalgebraB F L) (n : ℕ) (hn : 0 < n) (h : g.IsPsl n) :
    Module.finrank F L + 2 = (n + n) ^ 2 := by
  obtain ⟨-, -, φ, hφs, hφk, -, -⟩ := h
  have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) ∈
      LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) :=
    LinearMap.mem_ker.2 (supertrace_one_eq_zero F n)
  have hker : LinearMap.ker φ = Submodule.span F
      {(⟨1, h1⟩ : LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))} := by
    ext x
    rw [LinearMap.mem_ker, hφk, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg Subtype.val hc⟩
  have hne : (⟨1, h1⟩ : LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n)))) ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun (congrArg Subtype.val h0) (Sum.inl ⟨0, hn⟩)) (Sum.inl ⟨0, hn⟩)
    simp at h00
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hφs, finrank_top, hker, finrank_span_singleton hne] at hrank
  have hsl := finrank_sl F n n (by omega)
  omega

/-- `gl(1|1)`, of dimension `4`, is not of the form `psl(n|n)`. -/
theorem gl11_not_isPsl (n : ℕ) : ¬gl11.IsPsl n := by
  intro h
  have h4 : Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 := by
    rw [Module.finrank_matrix]
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨-, -, φ, hφs, -, -, -⟩ := h
    have hle := (LinearMap.finrank_range_le φ).trans
      (Submodule.finrank_le (LinearMap.ker (supertrace (R := ℚ) (blockParity (Fin 0) (Fin 0)))))
    rw [LinearMap.range_eq_top.2 hφs, finrank_top, h4, Module.finrank_matrix] at hle
    simp at hle
  · have h6 := finrank_of_isPsl gl11 n hpos h
    rw [h4] at h6
    have hk : n = 1 ∨ 2 ≤ n := by omega
    rcases hk with rfl | hk
    · norm_num at h6
    · have : (2 + 2) ^ 2 ≤ (n + n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega

/-- Two Lie superalgebras of the form `psl(n|n)`, or of the form `osp(m|n)`, are isomorphic. -/
theorem isIsomorphic_of_isPsl_of_isOsp (g : LieSuperalgebraB F L) (g' : LieSuperalgebraB F L')
    (m n : ℕ) :
    (g.IsPsl n → g'.IsPsl n → g.IsIsomorphic g') ∧
      (g.IsOsp m n → g'.IsOsp m n → g.IsIsomorphic g') :=
  ⟨fun h h' => h.isIsomorphic h', fun h h' => h.isIsomorphic h'⟩

/-- Being of the form `psl(n|n)`, or of the form `osp(m|n)`, is invariant under isomorphism. -/
theorem isPsl_isOsp_of_isIsomorphic (g : LieSuperalgebraB F L) (g' : LieSuperalgebraB F L')
    (hiso : g.IsIsomorphic g') (m n : ℕ) :
    (g.IsPsl n → g'.IsPsl n) ∧ (g.IsOsp m n → g'.IsOsp m n) :=
  ⟨fun h => h.of_isIsomorphic hiso, fun h => h.of_isIsomorphic hiso⟩

end PslOsp

/-! ### The family `psl(n|n)` -/

section Psl

variable (F : Type*) [Field F]

/-- The Lie superalgebra `psl(n|n)` over a field `F` of characteristic zero, for `n ≥ 1`, on the
matrices of
supertrace zero and trace zero: the bracket is the supercommutator followed by the projection
`X ↦ X - (tr X / 2n) 1` along the scalar matrices. -/
noncomputable def psl [CharZero F] (n : ℕ) (hn : 0 < n) :
    LieSuperalgebraB F (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))) ⊓
      LinearMap.ker (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F) :
        Submodule F (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) :=
  modCentral (parityPart (R := F) (blockParity (Fin n) (Fin n)))
    (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))
    ((2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))
    (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F)
    (ker_supertrace_closed (blockParity (Fin n) (Fin n)))
    (ker_supertrace_graded (blockParity (Fin n) (Fin n)))
    (LinearMap.mem_ker.2 (by rw [map_smul, supertrace_blockParity_one, smul_zero]))
    (Submodule.smul_mem _ _ (one_mem_parityPart (blockParity (Fin n) (Fin n))))
    (fun x => by rw [map_smul, LieSuper.superCommutator_one_right, smul_zero])
    (trace_inv_smul_one n hn)
    (fun _ hx => trace_of_mem_parityPart_one _ hx)

/-- The Lie superalgebra `psl n` is an instance of `psl(n|n)`: it is the quotient of `sl(n|n)` by
the scalar matrices. -/
theorem psl_isPsl [CharZero F] (n : ℕ) (hn : 0 < n) : (psl F n hn).IsPsl n := by
  have hn' : (2 * (n : F))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hn.ne'))
  have h := modCentral_isSubquotientOf (parityPart (R := F) (blockParity (Fin n) (Fin n)))
    (LinearMap.ker (supertrace (R := F) (blockParity (Fin n) (Fin n))))
    ((2 * (n : F))⁻¹ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F))
    (Matrix.traceLinearMap (Fin n ⊕ Fin n) F F)
    (ker_supertrace_closed (blockParity (Fin n) (Fin n)))
    (ker_supertrace_graded (blockParity (Fin n) (Fin n)))
    (LinearMap.mem_ker.2 (by rw [map_smul, supertrace_blockParity_one, smul_zero]))
    (Submodule.smul_mem _ _ (one_mem_parityPart (blockParity (Fin n) (Fin n))))
    (fun x => by rw [map_smul, LieSuper.superCommutator_one_right, smul_zero])
    (fun x => by
      rw [map_smul, LinearMap.smul_apply, LieSuper.superCommutator_one_left, smul_zero])
    (trace_inv_smul_one n hn)
    (fun _ hx => trace_of_mem_parityPart_one _ hx)
  rw [Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hn')] at h
  exact h

/-- There is a Lie superalgebra `psl(n|n)` for all `n ≥ 1`. -/
theorem exists_isPsl (n : ℕ) (hn : 0 < n) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℚ L) (g : LieSuperalgebraB ℚ L), g.IsPsl n :=
  ⟨_, _, _, psl ℚ n hn, psl_isPsl ℚ n hn⟩

variable {F} in
/-- A Lie superalgebra is `psl(n|n)` exactly when it is isomorphic to `psl n`. -/
theorem isPsl_iff_isIsomorphic_psl [CharZero F] {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (n : ℕ) (hn : 0 < n) : g.IsPsl n ↔ (psl F n hn).IsIsomorphic g :=
  ⟨fun h => (psl_isPsl F n hn).isIsomorphic h, fun h => (psl_isPsl F n hn).of_isIsomorphic h⟩

variable {F} in
/-- All brackets of `psl(1|1)` vanish: the supercommutator of two matrices of supertrace zero of
size `1 + 1` is a scalar matrix.  In particular `psl(1|1)` is not simple. -/
theorem bracket_eq_zero_of_isPsl_one {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (h : g.IsPsl 1) (x y : L) : g.bracket x y = 0 := by
  obtain ⟨hcl, -, φ, hφs, hφk, -, hφb⟩ := h
  obtain ⟨X, rfl⟩ := hφs x
  obtain ⟨Y, rfl⟩ := hφs y
  rw [← hφb X Y ⟨_, hcl X X.2 Y Y.2⟩ rfl, hφk, Submodule.mem_span_singleton]
  have hX := LinearMap.mem_ker.1 X.2
  have hY := LinearMap.mem_ker.1 Y.2
  rw [supertrace_apply, Fintype.sum_sum_type] at hX hY
  simp [blockParity, ZMod.val_one] at hX hY
  have hX' : X.1 (Sum.inr 0) (Sum.inr 0) = X.1 (Sum.inl 0) (Sum.inl 0) := by
    linear_combination -hX
  have hY' : Y.1 (Sum.inr 0) (Sum.inr 0) = Y.1 (Sum.inl 0) (Sum.inl 0) := by
    linear_combination -hY
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have e : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
  have key : (X.1 (Sum.inl 0) (Sum.inr 0) * Y.1 (Sum.inr 0) (Sum.inl 0) +
      Y.1 (Sum.inl 0) (Sum.inr 0) * X.1 (Sum.inr 0) (Sum.inl 0)) •
        (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) F) =
      LieSuper.superCommutator (parityPart (blockParity (Fin 1) (Fin 1))) X.1 Y.1 := by
    ext a b
    rw [superCommutator_matrix_apply]
    rcases a with a | a <;> rcases b with b | b <;> rw [e a, e b] <;>
      simp [Fintype.sum_sum_type, blockParity, h11, ZMod.val_one, hX', hY'] <;> ring
  exact ⟨_, key⟩

/-- `psl(n|n)` is simple exactly when `n ≥ 2`. -/
theorem psl_isSimple_iff [CharZero F] (n : ℕ) (hn : 0 < n) : (psl F n hn).IsSimple ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    have h1 : n = 1 := by omega
    subst h1
    obtain ⟨x, y, hxy⟩ := h.1
    exact hxy (bracket_eq_zero_of_isPsl_one _ (psl_isPsl F 1 hn) x y)
  · intro h2
    exact modCentral_ker_supertrace_isSimple n h2 _ _ _ _ _ _ _

variable {F} in
/-- A Lie superalgebra of the form `psl(n|n)` is simple exactly when `n ≥ 2`. -/
theorem isSimple_iff_of_isPsl [CharZero F] {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (n : ℕ) (h : g.IsPsl n) : g.IsSimple ↔ 2 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun hs => ?_, fun h2 => absurd h2 (by norm_num)⟩
    obtain ⟨x, y, hxy⟩ := hs.1
    obtain ⟨-, -, φ, hφs, -, -, -⟩ := h
    obtain ⟨X, rfl⟩ := hφs x
    have hX : X = 0 := Subtype.ext (by
      ext a
      rcases a with a | a <;> exact a.elim0)
    rw [hX, map_zero, map_zero, LinearMap.zero_apply] at hxy
    exact absurd rfl hxy
  · have hiso := (isPsl_iff_isIsomorphic_psl g n hn).1 h
    rw [← psl_isSimple_iff F n hn]
    exact ⟨IsIsomorphic.isSimple hiso, IsIsomorphic.isSimple (IsIsomorphic.symm hiso)⟩

end Psl

/-! ### The family `osp(m|2n)` -/

section Osp

/-- The Lie superalgebra `osp(m|2n)` over the rationals: the matrices that preserve the standard
even supersymmetric form in the graded sense, with the supercommutator as bracket. -/
noncomputable def osp (m n : ℕ) : LieSuperalgebraB ℚ (ospSubmodule ℚ m n) :=
  ofSubmodule (parityPart (R := ℚ) (blockParity (Fin m) (Fin n ⊕ Fin n))) (ospSubmodule ℚ m n)
    (ospSubmodule_closed ℚ m n) (ospSubmodule_graded ℚ m n)

/-- The Lie superalgebra `osp m n`, on the matrices of size `m + 2n`, is an instance of
`osp(m|2n)`: the second index of `IsOsp` is the dimension `2n` of the odd part. -/
theorem osp_isOsp (m n : ℕ) : (osp m n).IsOsp m (2 * n) :=
  ⟨n, rfl, ofSubmodule_isSubquotientOf (parityPart (R := ℚ) (blockParity (Fin m) (Fin n ⊕ Fin n)))
    (ospSubmodule ℚ m n) (ospSubmodule_closed ℚ m n) (ospSubmodule_graded ℚ m n)⟩

/-- A Lie superalgebra is `osp(m|2n)` exactly when it is isomorphic to `osp m n`. -/
theorem isOsp_iff_isIsomorphic_osp {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (m n : ℕ) : g.IsOsp m (2 * n) ↔ (osp m n).IsIsomorphic g :=
  ⟨fun h => (osp_isOsp m n).isIsomorphic h, fun h => (osp_isOsp m n).of_isIsomorphic h⟩

/-- The second index of `osp(m|n)` is the dimension of the odd part, which is even: nothing is
`osp(m|n)` for odd `n`, in particular nothing is `osp(1|1)` or `osp(2|3)`. -/
theorem not_isOsp_of_odd_index {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (m n : ℕ) : ¬g.IsOsp m (2 * n + 1) ∧ ¬g.IsOsp 1 1 ∧ ¬g.IsOsp 2 3 :=
  ⟨not_isOsp_of_odd g m _ ⟨n, rfl⟩, not_isOsp_of_odd g 1 1 (by decide),
    not_isOsp_of_odd g 2 3 (by decide)⟩

/-- The dimension of `osp(m|2n)` is `m (m - 1) / 2 + n (2n + 1) + 2 m n`: the dimensions of
`so(m)`, of `sp(2n)` and of the odd part, the matrices with `2n` rows and `m` columns. -/
theorem finrank_of_isOsp {F : Type*} [Field F] [CharZero F] {L : Type*} [AddCommGroup L]
    [Module F L] (g : LieSuperalgebraB F L) (m n : ℕ) (h : g.IsOsp m (2 * n)) :
    Module.finrank F L = m * (m - 1) / 2 + n * (2 * n + 1) + 2 * m * n := by
  rw [IsSubquotientOf.finrank_eq ((isOsp_two_mul_iff g m n).1 h), finrank_ospSubmodule]

/-- `osp(m|0)` and `osp(0|n)` are Lie algebras: their odd parts are zero. -/
theorem part_one_eq_bot_of_isOsp {F : Type*} [Field F] {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (m n : ℕ) :
    (g.IsOsp m 0 → g.part 1 = ⊥) ∧ (g.IsOsp 0 n → g.part 1 = ⊥) := by
  have key : ∀ (m k : ℕ), (m = 0 ∨ k = 0) →
      g.IsSubquotientOf (parityPart (blockParity (Fin m) (Fin k ⊕ Fin k)))
        (fun X Y =>
          LieSuper.superCommutator (parityPart (R := F) (blockParity (Fin m) (Fin k ⊕ Fin k))) X Y)
        (ospSubmodule F m k) ⊥ → g.part 1 = ⊥ := by
    rintro m k hmk ⟨-, -, φ, hφs, -, hφp, -⟩
    have h0 : g.part 0 = ⊤ := by
      refine eq_top_iff.2 fun y _ => ?_
      obtain ⟨x, rfl⟩ := hφs y
      refine hφp 0 x ?_
      rw [mem_parityPart]
      rintro (a | a) (b | b) hab
      · exact absurd rfl hab
      · rcases hmk with rfl | rfl
        · exact a.elim0
        · rcases b with b | b <;> exact b.elim0
      · rcases hmk with rfl | rfl
        · exact b.elim0
        · rcases a with a | a <;> exact a.elim0
      · exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hab
    exact eq_bot_of_top_isCompl (h0 ▸ g.isCompl)
  constructor
  · rintro ⟨k, hk, h⟩
    exact key m k (Or.inr (by omega)) h
  · rintro ⟨k, -, h⟩
    exact key 0 k (Or.inl rfl) h

/-- The even part of `osp(m|2n)` is `so(m) × sp(2n)`: a block diagonal matrix preserves the form
in the graded sense exactly when its first block is skew-symmetric and its second block is
symplectic. -/
theorem fromBlocks_diagonal_mem_ospSubmodule_iff (m n : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℚ) :
    Matrix.fromBlocks A 0 0 D ∈ ospSubmodule ℚ m n ↔
      A ∈ LieAlgebra.Orthogonal.so (Fin m) ℚ ∧ D ∈ LieAlgebra.Symplectic.sp (Fin n) ℚ := by
  have h1 : (Matrix.fromBlocks A 0 0 D)ᵀ * ospForm ℚ m n =
      Matrix.fromBlocks Aᵀ 0 0 (Dᵀ * Matrix.J (Fin n) ℚ) := by
    simp [ospForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have h2 : ospForm ℚ m n * Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks A 0 0 (Matrix.J (Fin n) ℚ * D) := by
    simp [ospForm, Matrix.fromBlocks_multiply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  change (∀ a b, ((Matrix.fromBlocks A 0 0 D)ᵀ * ospForm ℚ m n) a b + _ *
    (ospForm ℚ m n * Matrix.fromBlocks A 0 0 D) a b = 0) ↔ _
  rw [h1, h2, LieAlgebra.Orthogonal.mem_so, LieAlgebra.Symplectic.sp,
    mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  constructor
  · intro h
    constructor
    · ext a b
      have := h (Sum.inl a) (Sum.inl b)
      simp [blockParity] at this
      rw [Matrix.neg_apply, Matrix.transpose_apply]
      linarith
    · ext a b
      have := h (Sum.inr a) (Sum.inr b)
      simp only [blockParity, Sum.elim_inr, h11, ZMod.val_zero, zero_mul, pow_zero, one_mul,
        Matrix.fromBlocks_apply₂₂] at this
      rw [Matrix.mul_neg, Matrix.neg_apply]
      linarith
  · rintro ⟨hA, hD⟩ (a | a) (b | b)
    · simp [blockParity, hA]
    · simp
    · simp
    · simp [blockParity, h11, hD]

/-- The even part of `osp(m|2n)` is the Lie algebra `so(m) × sp(2n)`. -/
theorem evenPartIs_of_isOsp {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (m n : ℕ) (h : g.IsOsp m (2 * n)) :
    g.EvenPartIs (LieAlgebra.Orthogonal.so (Fin m) ℚ × LieAlgebra.Symplectic.sp (Fin n) ℚ) := by
  obtain ⟨-, hgr, φ, hφs, hφk, hφp, hφb⟩ := (isOsp_two_mul_iff g m n).1 h
  let j : (LieAlgebra.Orthogonal.so (Fin m) ℚ × LieAlgebra.Symplectic.sp (Fin n) ℚ) →ₗ[ℚ]
      ospSubmodule ℚ m n :=
    { toFun := fun a => ⟨Matrix.fromBlocks a.1.1 0 0 a.2.1,
        (fromBlocks_diagonal_mem_ospSubmodule_iff m n _ _).2 ⟨a.1.2, a.2.2⟩⟩
      map_add' := fun a b => Subtype.ext (by simp [Matrix.fromBlocks_add])
      map_smul' := fun c a => Subtype.ext (by simp [Matrix.fromBlocks_smul]) }
  have hj0 : ∀ a, (j a).1 ∈ parityPart (blockParity (Fin m) (Fin n ⊕ Fin n)) 0 := by
    intro a
    rw [mem_parityPart]
    rintro (u | u) (v | v) huv
    · exact absurd rfl huv
    · rfl
    · rfl
    · exact absurd (by decide : (1 : ZMod 2) + 1 = 0) huv
  refine ⟨φ ∘ₗ j, ?_, ?_, fun a b => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h0 := (Submodule.mem_bot ℚ).1 ((hφk (j a)).1 ha)
    have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
    exact Prod.ext (Subtype.ext h1.1) (Subtype.ext h1.2.2.2)
  · ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact hφp 0 (j a) (hj0 a)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := exists_homogeneous_preimage g hgr hφs hφp hy
      rw [mem_parityPart] at hx
      have hx' : x.1 = Matrix.fromBlocks x.1.toBlocks₁₁ 0 0 x.1.toBlocks₂₂ := by
        ext (u | u) (v | v)
        · rfl
        · exact hx _ _ (by simp [blockParity])
        · exact hx _ _ (by simp [blockParity])
        · rfl
      have hmem := x.2
      rw [hx', fromBlocks_diagonal_mem_ospSubmodule_iff] at hmem
      refine ⟨(⟨_, hmem.1⟩, ⟨_, hmem.2⟩), ?_⟩
      have : j (⟨_, hmem.1⟩, ⟨_, hmem.2⟩) = x := Subtype.ext hx'.symm
      rw [LinearMap.comp_apply, this]
  · refine hφb (j a) (j b) (j ⁅a, b⁆) ?_
    change _ = LieSuper.superCommutator (parityPart (blockParity (Fin m) (Fin n ⊕ Fin n)))
      (j a).1 (j b).1
    rw [LieSuper.superCommutator_of_mem (hj0 a) (hj0 b)]
    simp only [j, LinearMap.coe_mk, AddHom.coe_mk, Matrix.fromBlocks_multiply, ZMod.val_zero,
      mul_zero, pow_zero, one_smul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    ext (u | u) (v | v) <;> simp [Ring.lie_def]

/-- The odd part of `osp(m|2n)`: a block antidiagonal matrix with blocks `B` and `C` preserves
the form in the graded sense exactly when `B = -Cᵀ J`. -/
theorem fromBlocks_antidiagonal_mem_ospSubmodule_iff (m n : ℕ)
    (B : Matrix (Fin m) (Fin n ⊕ Fin n) ℚ) (C : Matrix (Fin n ⊕ Fin n) (Fin m) ℚ) :
    Matrix.fromBlocks 0 B C 0 ∈ ospSubmodule ℚ m n ↔ B = -(Cᵀ * Matrix.J (Fin n) ℚ) := by
  have h1 : (Matrix.fromBlocks 0 B C 0)ᵀ * ospForm ℚ m n =
      Matrix.fromBlocks 0 (Cᵀ * Matrix.J (Fin n) ℚ) Bᵀ 0 := by
    simp [ospForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have h2 : ospForm ℚ m n * Matrix.fromBlocks 0 B C 0 =
      Matrix.fromBlocks 0 B (Matrix.J (Fin n) ℚ * C) 0 := by
    simp [ospForm, Matrix.fromBlocks_multiply]
  change (∀ a b, ((Matrix.fromBlocks 0 B C 0)ᵀ * ospForm ℚ m n) a b + _ *
    (ospForm ℚ m n * Matrix.fromBlocks 0 B C 0) a b = 0) ↔ _
  rw [h1, h2]
  constructor
  · intro h
    ext a b
    have := h (Sum.inl a) (Sum.inr b)
    simp only [blockParity, Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, mul_zero, pow_zero,
      one_mul, Matrix.fromBlocks_apply₁₂] at this
    rw [Matrix.neg_apply]
    linarith
  · rintro rfl (a | a) (b | b)
    · simp
    · simp [blockParity]
    · have hJ : (-(Cᵀ * Matrix.J (Fin n) ℚ))ᵀ = Matrix.J (Fin n) ℚ * C := by
        rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.J_transpose,
          Matrix.transpose_transpose, Matrix.neg_mul, neg_neg]
      simp [blockParity, ZMod.val_one, hJ]
    · simp

/-! The Lie algebras `so(m)` and `sp(2n)` of Mathlib as members of the family. -/

/-- A Lie superalgebra without odd part whose even part is a copy of the Lie algebra `K` is the
Lie algebra `K`, regarded as a Lie superalgebra. -/
theorem ofLie_isIsomorphic_of_evenPartIs {L K : Type*} [AddCommGroup L] [Module ℚ L] [LieRing K]
    [LieAlgebra ℚ K] (g : LieSuperalgebraB ℚ L) (h1 : g.part 1 = ⊥) (h : g.EvenPartIs K) :
    (ofLie ℚ K).IsIsomorphic g := by
  obtain ⟨f, hf, hr, hb⟩ := h
  have h0 : g.part 0 = ⊤ := by
    have hc := g.isCompl
    rw [h1] at hc
    exact eq_top_of_isCompl_bot hc
  have hs : Function.Surjective f := LinearMap.range_eq_top.1 (hr.trans h0)
  refine ⟨LinearEquiv.ofBijective f ⟨hf, hs⟩, fun i x hx => ?_, fun x y => ?_⟩
  · rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [h0]
      exact Submodule.mem_top
    · rw [ofLie_part_one, Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _
  · exact hb x y

/-- Mathlib's Lie algebras `so(m)` and `sp(2n)`, regarded as Lie superalgebras without odd part,
are `osp(m|0)` and `osp(0|2n)`. -/
theorem ofLie_so_isOsp_ofLie_sp_isOsp (m n : ℕ) :
    (ofLie ℚ (LieAlgebra.Orthogonal.so (Fin m) ℚ)).IsOsp m 0 ∧
      (ofLie ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)).IsOsp 0 (2 * n) := by
  constructor
  · have hA : (osp m 0).IsOsp m 0 := osp_isOsp m 0
    have hiso := ofLie_isIsomorphic_of_evenPartIs (osp m 0)
      ((part_one_eq_bot_of_isOsp (osp m 0) m 0).1 hA) (evenPartIs_of_isOsp (osp m 0) m 0 hA)
    have hiso' : (ofLie ℚ (LieAlgebra.Orthogonal.so (Fin m) ℚ)).IsIsomorphic
        (ofLie ℚ (LieAlgebra.Orthogonal.so (Fin m) ℚ × LieAlgebra.Symplectic.sp (Fin 0) ℚ)) :=
      (ofLie_isIsomorphic_iff ℚ _ _).2
        ⟨{ toFun := fun a => (a, 0)
           map_add' := fun a b => by simp
           map_smul' := fun c a => by simp
           map_lie' := fun {a b} => by simp
           invFun := fun p => p.1
           left_inv := fun a => rfl
           right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _) }⟩
    exact hA.of_isIsomorphic (IsIsomorphic.symm (IsIsomorphic.trans hiso' hiso))
  · have hA : (osp 0 n).IsOsp 0 (2 * n) := osp_isOsp 0 n
    have hiso := ofLie_isIsomorphic_of_evenPartIs (osp 0 n)
      ((part_one_eq_bot_of_isOsp (osp 0 n) 0 (2 * n)).2 hA) (evenPartIs_of_isOsp (osp 0 n) 0 n hA)
    have hiso' : (ofLie ℚ (LieAlgebra.Symplectic.sp (Fin n) ℚ)).IsIsomorphic
        (ofLie ℚ (LieAlgebra.Orthogonal.so (Fin 0) ℚ × LieAlgebra.Symplectic.sp (Fin n) ℚ)) :=
      (ofLie_isIsomorphic_iff ℚ _ _).2
        ⟨{ toFun := fun a => (0, a)
           map_add' := fun a b => by simp
           map_smul' := fun c a => by simp
           map_lie' := fun {a b} => by simp
           invFun := fun p => p.2
           left_inv := fun a => rfl
           right_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl }⟩
    exact hA.of_isIsomorphic (IsIsomorphic.symm (IsIsomorphic.trans hiso' hiso))

/-! The Lie superalgebra of a skew-supersymmetric form, which is named `osp` as well: the
exchange of the even and the odd part of the super vector space. -/

/-- The Gram matrix of the standard even skew-supersymmetric bilinear form on the super vector
space with even part of dimension `2m` and odd part of dimension `n`: the standard symplectic
matrix `J` on the `2m` even basis vectors and the identity matrix on the `n` odd ones. -/
def spoForm (m n : ℕ) : Matrix ((Fin m ⊕ Fin m) ⊕ Fin n) ((Fin m ⊕ Fin m) ⊕ Fin n) ℚ :=
  Matrix.fromBlocks (Matrix.J (Fin m) ℚ) 0 0 1

/-- The form of `osp(m|2n)` is supersymmetric, `B(w, v) = (-1)^(|v| |w|) B(v, w)`, and the form
`spoForm` is skew-supersymmetric, `B(w, v) = -(-1)^(|v| |w|) B(v, w)`. -/
theorem ospForm_symm_spoForm_skew (m n : ℕ) :
    (∀ a b, ospForm ℚ m n b a =
        (-1) ^ ((blockParity (Fin m) (Fin n ⊕ Fin n) a).val *
          (blockParity (Fin m) (Fin n ⊕ Fin n) b).val) * ospForm ℚ m n a b) ∧
      ∀ a b, spoForm n m b a =
        -((-1) ^ ((blockParity (Fin n ⊕ Fin n) (Fin m) a).val *
          (blockParity (Fin n ⊕ Fin n) (Fin m) b).val) * spoForm n m a b) := by
  have hJ : ∀ a b, Matrix.J (Fin n) ℚ b a = -Matrix.J (Fin n) ℚ a b := fun a b => by
    have := congrFun (congrFun (Matrix.J_transpose (Fin n) ℚ) a) b
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at this
  have h1 : ∀ a b : Fin m, (1 : Matrix (Fin m) (Fin m) ℚ) b a =
      (1 : Matrix (Fin m) (Fin m) ℚ) a b := fun a b => by
    rw [Matrix.one_apply, Matrix.one_apply]
    simp [eq_comm]
  constructor
  · rintro (a | a) (b | b)
    · simpa [ospForm, blockParity] using h1 a b
    · simp [ospForm, blockParity]
    · simp [ospForm, blockParity]
    · simpa [ospForm, blockParity, ZMod.val_one] using hJ a b
  · rintro (a | a) (b | b)
    · simpa [spoForm, blockParity] using hJ a b
    · simp [spoForm, blockParity]
    · simp [spoForm, blockParity]
    · simpa [spoForm, blockParity, ZMod.val_one] using h1 a b

/-- The form `spoForm` is even: its entries between an even and an odd basis vector are zero. -/
theorem spoForm_apply_of_ne (m n : ℕ) (a b : (Fin m ⊕ Fin m) ⊕ Fin n)
    (h : blockParity (Fin m ⊕ Fin m) (Fin n) a ≠ blockParity (Fin m ⊕ Fin m) (Fin n) b) :
    spoForm m n a b = 0 := by
  rcases a with a | a <;> rcases b with b | b
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

/-- The matrices `X` that preserve the form with Gram matrix `spoForm` in the graded sense, by
the condition on the entries that defines `ospSubmodule`. -/
def spoSubmodule (m n : ℕ) :
    Submodule ℚ (Matrix ((Fin m ⊕ Fin m) ⊕ Fin n) ((Fin m ⊕ Fin m) ⊕ Fin n) ℚ) where
  carrier := {X | ∀ a b, (Xᵀ * spoForm m n) a b +
    (-1 : ℚ) ^ ((blockParity (Fin m ⊕ Fin m) (Fin n) a +
        blockParity (Fin m ⊕ Fin m) (Fin n) b).val *
      (blockParity (Fin m ⊕ Fin m) (Fin n) a).val) * (spoForm m n * X) a b = 0}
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

/-- The Lie superalgebra of the matrices that preserve the standard even skew-supersymmetric form
on the super vector space with even part of dimension `2m` and odd part of dimension `n`, with
the supercommutator as bracket. -/
noncomputable def spo (m n : ℕ) : LieSuperalgebraB ℚ (spoSubmodule m n) :=
  ofSubmodule (parityPart (R := ℚ) (blockParity (Fin m ⊕ Fin m) (Fin n))) (spoSubmodule m n)
    (fun _ hX _ hY => superSkew_closed (blockParity (Fin m ⊕ Fin m) (Fin n))
      (spoForm_apply_of_ne m n) hX hY)
    (fun X hX => by
      rw [← parityComponent_zero_add_one (blockParity (Fin m ⊕ Fin m) (Fin n)) X]
      exact Submodule.add_mem_sup
        ⟨superSkew_parityComponent _ (spoForm_apply_of_ne m n) hX 0, parityComponent_mem _ 0 X⟩
        ⟨superSkew_parityComponent _ (spoForm_apply_of_ne m n) hX 1, parityComponent_mem _ 1 X⟩)

/-- A matrix with blocks `A`, `B`, `C`, `D` preserves the skew-supersymmetric form in the graded
sense exactly when `A` is symplectic, `D` is skew-symmetric and `C = Bᵀ J`: the even part of the
Lie superalgebra `spo m n` is `sp(2m) × so(n)`. -/
theorem fromBlocks_mem_spoSubmodule_iff (m n : ℕ) (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ)
    (B : Matrix (Fin m ⊕ Fin m) (Fin n) ℚ) (C : Matrix (Fin n) (Fin m ⊕ Fin m) ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) :
    Matrix.fromBlocks A B C D ∈ spoSubmodule m n ↔
      A ∈ LieAlgebra.Symplectic.sp (Fin m) ℚ ∧ D ∈ LieAlgebra.Orthogonal.so (Fin n) ℚ ∧
        C = Bᵀ * Matrix.J (Fin m) ℚ := by
  have h1 : (Matrix.fromBlocks A B C D)ᵀ * spoForm m n =
      Matrix.fromBlocks (Aᵀ * Matrix.J (Fin m) ℚ) Cᵀ (Bᵀ * Matrix.J (Fin m) ℚ) Dᵀ := by
    simp [spoForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have h2 : spoForm m n * Matrix.fromBlocks A B C D =
      Matrix.fromBlocks (Matrix.J (Fin m) ℚ * A) (Matrix.J (Fin m) ℚ * B) C D := by
    simp [spoForm, Matrix.fromBlocks_multiply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hJ : (Matrix.J (Fin m) ℚ)ᵀ = -Matrix.J (Fin m) ℚ := Matrix.J_transpose _ _
  change (∀ a b, ((Matrix.fromBlocks A B C D)ᵀ * spoForm m n) a b + _ *
    (spoForm m n * Matrix.fromBlocks A B C D) a b = 0) ↔ _
  rw [h1, h2, LieAlgebra.Orthogonal.mem_so, LieAlgebra.Symplectic.sp,
    mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext a b
      have h3 := h (Sum.inl a) (Sum.inl b)
      simp only [blockParity, Sum.elim_inl, add_zero, ZMod.val_zero, mul_zero, pow_zero, one_mul,
        Matrix.fromBlocks_apply₁₁] at h3
      rw [Matrix.mul_neg, Matrix.neg_apply]
      linarith
    · ext a b
      have h3 := h (Sum.inr a) (Sum.inr b)
      simp only [blockParity, Sum.elim_inr, h11, ZMod.val_zero, zero_mul, pow_zero, one_mul,
        Matrix.fromBlocks_apply₂₂] at h3
      rw [Matrix.neg_apply]
      linarith
    · ext a b
      have h3 := h (Sum.inr a) (Sum.inl b)
      simp only [blockParity, Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_one, mul_one,
        pow_one, Matrix.fromBlocks_apply₂₁] at h3
      linarith
  · rintro ⟨hA, hD, rfl⟩ (a | a) (b | b)
    · simp [blockParity, hA]
    · have hC : (Bᵀ * Matrix.J (Fin m) ℚ)ᵀ = -(Matrix.J (Fin m) ℚ * B) := by
        rw [Matrix.transpose_mul, hJ, Matrix.transpose_transpose, Matrix.neg_mul]
      simp [blockParity, hC]
    · simp [blockParity, ZMod.val_one]
    · simp [blockParity, h11, hD]

/-- The exchange of the even and the odd basis vectors, together with the exchange of the two
halves of the symplectic basis. -/
def spoIndex (m n : ℕ) : Fin n ⊕ (Fin m ⊕ Fin m) ≃ (Fin m ⊕ Fin m) ⊕ Fin n :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _))

/-- The naming of the orthosymplectic Lie superalgebra of a skew-supersymmetric form: the Lie
superalgebra of the even skew-supersymmetric form on a super vector space with even part of
dimension `2m` and odd part of dimension `n` is `osp(n|2m)`, by the exchange of the even and the
odd basis vectors. -/
theorem spo_isOsp (m n : ℕ) : (spo m n).IsOsp n (2 * m) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have he : ∀ a, blockParity (Fin m ⊕ Fin m) (Fin n) (spoIndex m n a) =
      blockParity (Fin n) (Fin m ⊕ Fin m) a + 1 := by
    rintro (a | a | a) <;> simp [spoIndex, blockParity, h11]
  have hG : ∀ a b, spoForm m n (spoIndex m n a) (spoIndex m n b) =
      (-1 : ℚ) ^ (blockParity (Fin n) (Fin m ⊕ Fin m) a).val * ospForm ℚ n m a b := by
    rintro (a | a | a) (b | b | b) <;>
      simp [spoIndex, blockParity, spoForm, ospForm, Matrix.J, ZMod.val_one, Matrix.one_apply] <;>
      split_ifs <;> simp
  have hmem : ∀ X : Matrix (Fin n ⊕ (Fin m ⊕ Fin m)) (Fin n ⊕ (Fin m ⊕ Fin m)) ℚ,
      Matrix.reindex (spoIndex m n) (spoIndex m n) X ∈ spoSubmodule m n ↔
        X ∈ ospSubmodule ℚ n m := fun X =>
    superSkew_reindex_iff (spoIndex m n) he (ospForm_apply_of_ne ℚ n m) hG X
  let E : ospSubmodule ℚ n m ≃ₗ[ℚ] spoSubmodule m n :=
    { toFun := fun X => ⟨Matrix.reindex (spoIndex m n) (spoIndex m n) X.1, (hmem X.1).2 X.2⟩
      invFun := fun X => ⟨Matrix.reindex (spoIndex m n).symm (spoIndex m n).symm X.1,
        (hmem _).1 (by simp)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun X => Subtype.ext (by simp)
      right_inv := fun X => Subtype.ext (by simp) }
  refine (osp_isOsp n m).of_isIsomorphic ⟨E, fun i X hX => ?_, fun X Y => Subtype.ext ?_⟩
  · exact (reindex_mem_parityPart_iff (spoIndex m n) he).2 hX
  · exact (superCommutator_reindex (spoIndex m n) he X.1 Y.1).symm

/-- The naming of the Lie superalgebra of a skew-supersymmetric form.  On the super vector space
with even part of dimension `2m` and odd part of dimension `n`, the matrices `X` that preserve in
the graded sense the form with Gram matrix `J` on the even and `1` on the odd basis vectors are
those with blocks `A` in `sp(2m)`, `D` in `so(n)` and `C = Bᵀ J`, and a Lie superalgebra is
`osp(n|2m)` exactly when it is isomorphic to the space of these matrices under the
supercommutator. -/
theorem isOsp_iff_isSubquotientOf_skew (m n : ℕ) :
    ∃ S : Submodule ℚ (Matrix ((Fin m ⊕ Fin m) ⊕ Fin n) ((Fin m ⊕ Fin m) ⊕ Fin n) ℚ),
      (∀ X : Matrix ((Fin m ⊕ Fin m) ⊕ Fin n) ((Fin m ⊕ Fin m) ⊕ Fin n) ℚ,
        X ∈ S ↔ ∀ a b, (Xᵀ * Matrix.fromBlocks (Matrix.J (Fin m) ℚ) 0 0 1 : Matrix _ _ ℚ) a b +
          (-1 : ℚ) ^ ((blockParity (Fin m ⊕ Fin m) (Fin n) a +
              blockParity (Fin m ⊕ Fin m) (Fin n) b).val *
            (blockParity (Fin m ⊕ Fin m) (Fin n) a).val) *
            (Matrix.fromBlocks (Matrix.J (Fin m) ℚ) 0 0 1 * X : Matrix _ _ ℚ) a b = 0) ∧
      (∀ A B C D, Matrix.fromBlocks A B C D ∈ S ↔
        A ∈ LieAlgebra.Symplectic.sp (Fin m) ℚ ∧ D ∈ LieAlgebra.Orthogonal.so (Fin n) ℚ ∧
          C = Bᵀ * Matrix.J (Fin m) ℚ) ∧
      ∀ {L : Type u} [AddCommGroup L] [Module ℚ L] (g : LieSuperalgebraB ℚ L),
        g.IsOsp n (2 * m) ↔
          g.IsSubquotientOf (parityPart (blockParity (Fin m ⊕ Fin m) (Fin n)))
            (fun X Y => LieSuper.superCommutator
              (parityPart (R := ℚ) (blockParity (Fin m ⊕ Fin m) (Fin n))) X Y) S ⊥ := by
  refine ⟨spoSubmodule m n, fun X => Iff.rfl, fromBlocks_mem_spoSubmodule_iff m n, fun g => ?_⟩
  have hS : (spo m n).IsSubquotientOf (parityPart (blockParity (Fin m ⊕ Fin m) (Fin n)))
      (fun X Y => LieSuper.superCommutator
        (parityPart (R := ℚ) (blockParity (Fin m ⊕ Fin m) (Fin n))) X Y) (spoSubmodule m n) ⊥ :=
    ofSubmodule_isSubquotientOf _ _ _ _
  exact ⟨fun h => hS.of_isIsomorphic ((spo_isOsp m n).isIsomorphic h),
    fun h => (spo_isOsp m n).of_isIsomorphic (hS.isIsomorphic h)⟩

section Form

variable {F : Type*} [Field F] (m n : ℕ)

/-- The supertrace of a matrix in blocks is the trace of the even block minus the trace of the
odd block. -/
theorem supertrace_blockParity_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι F) (B : Matrix ι κ F)
    (C : Matrix κ ι F) (D : Matrix κ κ F) :
    supertrace (blockParity ι κ) (Matrix.fromBlocks A B C D) = Matrix.trace A - Matrix.trace D := by
  rw [supertrace_apply, Fintype.sum_sum_type]
  simp [blockParity, Matrix.trace, ZMod.val_one, sub_eq_add_neg]

/-- For a matrix `X` of `osp(m|2n)` and any matrix `N`, twice `sTr (X N)` is `sTr (X Q)` for a
matrix `Q` of `osp(m|2n)` made from the blocks of `N`. -/
theorem two_mul_supertrace_mul_eq {A : Matrix (Fin m) (Fin m) F}
    {B : Matrix (Fin m) (Fin n ⊕ Fin n) F} {C : Matrix (Fin n ⊕ Fin n) (Fin m) F}
    {D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F}
    (hA : Aᵀ = -A) (hB : B = -(Cᵀ * Matrix.J (Fin n) F))
    (hD : (Matrix.J (Fin n) F * D)ᵀ = Matrix.J (Fin n) F * D)
    (A' : Matrix (Fin m) (Fin m) F) (B' : Matrix (Fin m) (Fin n ⊕ Fin n) F)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin m) F) (D' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :
    supertrace (blockParity (Fin m) (Fin n ⊕ Fin n)) (Matrix.fromBlocks A B C D *
        Matrix.fromBlocks (A' - A'ᵀ) (-((C' - Matrix.J (Fin n) F * B'ᵀ)ᵀ * Matrix.J (Fin n) F))
          (C' - Matrix.J (Fin n) F * B'ᵀ)
          (D' + Matrix.J (Fin n) F * D'ᵀ * Matrix.J (Fin n) F)) =
      2 * supertrace (blockParity (Fin m) (Fin n ⊕ Fin n)) (Matrix.fromBlocks A B C D *
        Matrix.fromBlocks A' B' C' D') := by
  have hJT : (Matrix.J (Fin n) F)ᵀ = -Matrix.J (Fin n) F := Matrix.J_transpose _ _
  have hJJ : Matrix.J (Fin n) F * Matrix.J (Fin n) F = -1 := Matrix.J_squared _ _
  have hD' : Dᵀ * Matrix.J (Fin n) F = -(Matrix.J (Fin n) F * D) := by
    rw [← hD, Matrix.transpose_mul, hJT, Matrix.mul_neg, neg_neg]
  have hBJ : B * Matrix.J (Fin n) F = Cᵀ := by
    rw [hB, Matrix.neg_mul, Matrix.mul_assoc, hJJ, Matrix.mul_neg, Matrix.mul_one, neg_neg]
  have e1 : Matrix.trace (A * A'ᵀ) = -Matrix.trace (A * A') := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hA,
      Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  have e2 : Matrix.trace (B * (Matrix.J (Fin n) F * B'ᵀ)) = Matrix.trace (C * B') := by
    rw [← Matrix.mul_assoc, hBJ, ← Matrix.transpose_mul, Matrix.trace_transpose,
      Matrix.trace_mul_comm]
  have e3 : Matrix.trace (C * ((C' - Matrix.J (Fin n) F * B'ᵀ)ᵀ * Matrix.J (Fin n) F)) =
      Matrix.trace (B * C') - Matrix.trace (C * B') := by
    have h1 : C * ((C' - Matrix.J (Fin n) F * B'ᵀ)ᵀ * Matrix.J (Fin n) F) =
        C * C'ᵀ * Matrix.J (Fin n) F - C * B' := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hJT,
        Matrix.mul_neg, sub_neg_eq_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc B',
        hJJ, Matrix.mul_neg, Matrix.mul_one, Matrix.mul_neg, ← Matrix.mul_assoc, sub_eq_add_neg]
    have h2 : Matrix.trace (C * C'ᵀ * Matrix.J (Fin n) F) = Matrix.trace (B * C') := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.trace_transpose,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hJT,
        Matrix.mul_neg, ← hB, Matrix.trace_mul_comm]
    rw [h1, Matrix.trace_sub, h2]
  have e4 : Matrix.trace (D * (Matrix.J (Fin n) F * D'ᵀ * Matrix.J (Fin n) F)) =
      Matrix.trace (D * D') := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hJT, Matrix.trace_mul_comm]
    have h1 : Dᵀ * (-Matrix.J (Fin n) F * (D' * -Matrix.J (Fin n) F)) =
        Dᵀ * Matrix.J (Fin n) F * (D' * Matrix.J (Fin n) F) := by
      simp [Matrix.mul_assoc]
    rw [h1, hD', Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.mul_assoc, hJJ]
    simp
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, supertrace_blockParity_fromBlocks,
    supertrace_blockParity_fromBlocks]
  simp only [Matrix.trace_add, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.mul_neg,
    Matrix.trace_neg, e1, e2, e3, e4]
  ring

/-- The matrix made from the blocks of a matrix `N` in `two_mul_supertrace_mul_eq` preserves the
form of `osp(m|2n)`. -/
theorem ospTwist_mem (A' : Matrix (Fin m) (Fin m) F) (B' : Matrix (Fin m) (Fin n ⊕ Fin n) F)
    (C' : Matrix (Fin n ⊕ Fin n) (Fin m) F) (D' : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F) :
    Matrix.fromBlocks (A' - A'ᵀ) (-((C' - Matrix.J (Fin n) F * B'ᵀ)ᵀ * Matrix.J (Fin n) F))
      (C' - Matrix.J (Fin n) F * B'ᵀ)
      (D' + Matrix.J (Fin n) F * D'ᵀ * Matrix.J (Fin n) F) ∈ ospSubmodule F m n := by
  have hJT : (Matrix.J (Fin n) F)ᵀ = -Matrix.J (Fin n) F := Matrix.J_transpose _ _
  have hJJ : Matrix.J (Fin n) F * Matrix.J (Fin n) F = -1 := Matrix.J_squared _ _
  refine (fromBlocks_mem_ospSubmodule_iff m n _ _ _ _).2 ⟨?_, rfl, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJJ, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hJT]
    simp [add_comm]

/-- The supertrace form is non-degenerate on `osp(m|2n)` when `2` is invertible: a matrix of
`osp(m|2n)` that is orthogonal to all of `osp(m|2n)` is zero. -/
theorem eq_zero_of_supertrace_mul_ospSubmodule (h2 : (2 : F) ≠ 0)
    (X : Matrix (Fin m ⊕ (Fin n ⊕ Fin n)) (Fin m ⊕ (Fin n ⊕ Fin n)) F)
    (hX : X ∈ ospSubmodule F m n)
    (h : ∀ Y ∈ ospSubmodule F m n,
      supertrace (blockParity (Fin m) (Fin n ⊕ Fin n)) (X * Y) = 0) : X = 0 := by
  refine Matrix.SuperSanity.eq_zero_of_supertrace_mul_eq_zero
    (blockParity (Fin m) (Fin n ⊕ Fin n)) X fun N => ?_
  rw [← Matrix.fromBlocks_toBlocks X] at hX h ⊢
  obtain ⟨hA, hB, hD⟩ := (fromBlocks_mem_ospSubmodule_iff m n _ _ _ _).1 hX
  rw [← Matrix.fromBlocks_toBlocks N]
  have h3 := two_mul_supertrace_mul_eq m n hA hB hD N.toBlocks₁₁ N.toBlocks₁₂ N.toBlocks₂₁
    N.toBlocks₂₂
  rw [h _ (ospTwist_mem m n _ _ _ _)] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left h2

/-- The supertrace form `(X, Y) ↦ sTr (X Y)` makes `osp(m|2n)` a metrized Lie superalgebra for
all `m` and `n`: it is non-degenerate, even, supersymmetric and invariant. -/
theorem osp_isMetrized (m n : ℕ) :
    (osp m n).IsOsp m (2 * n) ∧ (osp m n).IsMetrized
      (strFormOn (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule ℚ m n)) := by
  have he := ofSubmodule_isEvenForm (blockParity (Fin m) (Fin n ⊕ Fin n)) (ospSubmodule ℚ m n)
    (ospSubmodule_closed ℚ m n) (ospSubmodule_graded ℚ m n)
  have hs := ofSubmodule_isSupersymmetricForm (blockParity (Fin m) (Fin n ⊕ Fin n))
    (ospSubmodule ℚ m n) (ospSubmodule_closed ℚ m n) (ospSubmodule_graded ℚ m n)
  exact ⟨osp_isOsp m n, nondegenerate_of_separatingLeft _ _ he hs fun X hX => Subtype.ext
      (eq_zero_of_supertrace_mul_ospSubmodule m n two_ne_zero X X.2 fun Y hY => hX ⟨Y, hY⟩),
    he, hs, ofSubmodule_isInvariantForm _ _ _ _⟩

end Form

end Osp

/-! ### The Lie superalgebra `osp(1|2)` -/

section Osp12

variable {F : Type*} [Field F]

/-- A matrix belongs to `osp(1|2)` exactly when its entries satisfy four linear relations. -/
theorem mem_ospSubmodule_one_one_iff [CharZero F]
    (X : Matrix (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) F) :
    X ∈ ospSubmodule F 1 1 ↔
      X (Sum.inl 0) (Sum.inl 0) = 0 ∧
      X (Sum.inl 0) (Sum.inr (Sum.inl 0)) = -X (Sum.inr (Sum.inr 0)) (Sum.inl 0) ∧
      X (Sum.inl 0) (Sum.inr (Sum.inr 0)) = X (Sum.inr (Sum.inl 0)) (Sum.inl 0) ∧
      X (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) =
        -X (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  change (∀ a b, (Xᵀ * ospForm F 1 1) a b + _ * (ospForm F 1 1 * X) a b = 0) ↔ _
  simp only [Sum.forall, Fin.forall_fin_one, ospForm, Matrix.J, Matrix.mul_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, blockParity,
    Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∀ i j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) F) i j = 1 := fun i j => by
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
  simp only [h1, h11, ZMod.val_one, ZMod.val_zero, Matrix.zero_apply, Matrix.neg_apply, mul_zero,
    zero_mul, add_zero, zero_add, mul_one, one_mul, pow_zero, pow_one, mul_neg, neg_mul,
    Fin.default_eq_zero]
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h2 : (2 : F) * X (Sum.inl 0) (Sum.inl 0) = 0 := by linear_combination a1
      exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
    · linear_combination a2
    · linear_combination a3
    · linear_combination c2
  · rintro ⟨a, b, c, d⟩
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination 2 * a
    · linear_combination b
    · linear_combination c
    · linear_combination b
    · ring
    · linear_combination -d
    · linear_combination c
    · linear_combination d
    · ring

/-- The coordinates of a matrix of `osp(1|2)` in the basis `h, e, f, q₁, q₂`. -/
def ospCoord : ospSubmodule F 1 1 →ₗ[F] (Fin 5 → F) where
  toFun X := ![X.1 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)),
    -X.1 (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)),
    -X.1 (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 0)),
    -X.1 (Sum.inr (Sum.inl 0)) (Sum.inl 0),
    X.1 (Sum.inr (Sum.inr 0)) (Sum.inl 0)]
  map_add' X Y := by
    ext k
    fin_cases k <;> simp <;> ring
  map_smul' c X := by
    ext k
    fin_cases k <;> simp

/-- A Lie superalgebra on `F⁵`, for a field `F` of characteristic zero, whose even part is
spanned by the first three basis vectors `h, e, f`, whose odd part is spanned by the last two
`q₁, q₂`, and whose brackets are `[h, e] = 2e`, `[h, f] = -2f`, `[e, f] = h`, `[h, q₁] = q₁`,
`[h, q₂] = -q₂`, `[e, q₂] = q₁`, `[f, q₁] = q₂`, `[q₁, q₁] = -2e`, `[q₂, q₂] = 2f`,
`[q₁, q₂] = h` is `osp(1|2)`. -/
theorem isOsp_one_two_of_bracket [CharZero F] (g : LieSuperalgebraB F (Fin 5 → F))
    (h0 : ∀ v, v ∈ g.part 0 ↔ v 3 = 0 ∧ v 4 = 0)
    (h1 : ∀ v, v ∈ g.part 1 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)
    (hb : ∀ v w, g.bracket v w =
      ![v 1 * w 2 - v 2 * w 1 + v 3 * w 4 + v 4 * w 3,
        2 * (v 0 * w 1 - v 1 * w 0) - 2 * v 3 * w 3,
        2 * (v 2 * w 0 - v 0 * w 2) + 2 * v 4 * w 4,
        v 0 * w 3 + v 1 * w 4 - v 3 * w 0 - v 4 * w 1,
        v 2 * w 3 - v 0 * w 4 + v 4 * w 0 - v 3 * w 2]) : g.IsOsp 1 2 := by
  refine ⟨1, rfl, ospSubmodule_closed F 1 1, ospSubmodule_graded F 1 1, ospCoord, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨⟨Matrix.fromBlocks 0 (Matrix.of fun _ => Sum.elim (fun _ => -v 4) (fun _ => -v 3))
      (Matrix.of fun b _ => Sum.elim (fun _ => -v 3) (fun _ => v 4) b)
      (Matrix.fromBlocks (Matrix.of fun _ _ => v 0) (Matrix.of fun _ _ => -v 1)
        (Matrix.of fun _ _ => -v 2) (Matrix.of fun _ _ => -v 0)), ?_⟩, ?_⟩
    · rw [mem_ospSubmodule_one_one_iff]
      simp
    · ext k
      fin_cases k <;> simp [ospCoord]
  · intro X
    rw [Submodule.mem_bot]
    constructor
    · intro h
      obtain ⟨r1, r2, r3, r4⟩ := (mem_ospSubmodule_one_one_iff X.1).1 X.2
      have e0 := congrFun h 0
      have e1 := congrFun h 1
      have e2 := congrFun h 2
      have e3 := congrFun h 3
      have e4 := congrFun h 4
      simp [ospCoord] at e0 e1 e2 e3 e4
      have e : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim i 0
      ext a b
      rcases a with a | a | a <;> rcases b with b | b | b <;> rw [e a, e b] <;>
        simp [r1, r2, r3, r4, e0, e1, e2, e3, e4]
    · intro h
      have hX : X = 0 := Subtype.ext h
      rw [hX, map_zero]
  · intro i X hX
    rw [mem_parityPart] at hX
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · rw [h0]
      have h3 := hX (Sum.inr (Sum.inl 0)) (Sum.inl 0) (by simp [blockParity])
      have h4 := hX (Sum.inr (Sum.inr 0)) (Sum.inl 0) (by simp [blockParity])
      simp [ospCoord, h3, h4]
    · rw [h1]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have e0 := hX (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inl 0)) (by simp [blockParity, h11])
      have e1 := hX (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) (by simp [blockParity, h11])
      have e2 := hX (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inl 0)) (by simp [blockParity, h11])
      simp [ospCoord, e0, e1, e2]
  · intro x y z hz
    obtain ⟨x1, x2, x3, x4⟩ := (mem_ospSubmodule_one_one_iff x.1).1 x.2
    obtain ⟨y1, y2, y3, y4⟩ := (mem_ospSubmodule_one_one_iff y.1).1 y.2
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hz' : ∀ a b, z.1 a b = ∑ c, (x.1 a c * y.1 c b -
        (-1 : F) ^ ((blockParity (Fin 1) (Fin 1 ⊕ Fin 1) a +
          blockParity (Fin 1) (Fin 1 ⊕ Fin 1) c).val *
            (blockParity (Fin 1) (Fin 1 ⊕ Fin 1) c +
              blockParity (Fin 1) (Fin 1 ⊕ Fin 1) b).val) * (y.1 a c * x.1 c b)) := fun a b => by
      rw [hz]
      exact superCommutator_matrix_apply _ _ _ a b
    rw [hb]
    ext k
    fin_cases k <;>
      simp [ospCoord, hz', Fintype.sum_sum_type, blockParity, h11, ZMod.val_one] <;>
      simp only [x1, x2, x3, x4, y1, y2, y3, y4] <;> ring

variable (F) in
/-- The Lie superalgebra `osp(1|2)` over a field `F`, of dimension `3 + 2`, in the basis `h, e, f`
of the even part and `q₁, q₂` of the odd part: the structure constants of `osp12` read in `F`. -/
def osp12Over : LieSuperalgebraB F (Fin 5 → F) where
  part := Witness.ospPart
  isCompl := Witness.isCompl_ospPart
  bracket := Witness.ospBracket
  bracket_mem := Witness.ospBracket_mem
  bracket_skew := Witness.ospBracket_skew
  jacobi := Witness.ospBracket_jacobi

/-- The bracket of `osp12Over F` in the coordinates of the basis `h, e, f, q₁, q₂`. -/
theorem osp12Over_bracket_apply (v w : Fin 5 → F) :
    (osp12Over F).bracket v w =
      ![v 1 * w 2 - v 2 * w 1 + v 3 * w 4 + v 4 * w 3,
        2 * (v 0 * w 1 - v 1 * w 0) - 2 * v 3 * w 3,
        2 * (v 2 * w 0 - v 0 * w 2) + 2 * v 4 * w 4,
        v 0 * w 3 + v 1 * w 4 - v 3 * w 0 - v 4 * w 1,
        v 2 * w 3 - v 0 * w 4 + v 4 * w 0 - v 3 * w 2] :=
  rfl

/-- The even part of `osp12Over F` is spanned by `h, e, f` and the odd part by `q₁, q₂`. -/
theorem mem_osp12Over_part (v : Fin 5 → F) :
    (v ∈ (osp12Over F).part 0 ↔ v 3 = 0 ∧ v 4 = 0) ∧
      (v ∈ (osp12Over F).part 1 ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) :=
  ⟨Iff.rfl, Iff.rfl⟩

variable (F) in
/-- In characteristic zero `osp12Over F` is simple. -/
theorem osp12Over_isSimple [CharZero F] : (osp12Over F).IsSimple := by
  refine ⟨⟨![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], fun h => ?_⟩, fun I hI => ?_⟩
  · have h0 := congrFun h 0
    simp [osp12Over_bracket_apply] at h0
  · by_cases hne : I = ⊥
    · exact Or.inl hne
    · exact Or.inr (Witness.osp_eq_top_of_stable I hI.1 hI.2 hne)

variable (F) in
/-- In characteristic zero `osp12Over F` is an instance of `osp(m|n)` for `m = 1`, `n = 2`. -/
theorem osp12Over_isOsp [CharZero F] : (osp12Over F).IsOsp 1 2 :=
  isOsp_one_two_of_bracket _ (fun v => (mem_osp12Over_part v).1) (fun v => (mem_osp12Over_part v).2)
    osp12Over_bracket_apply

variable (F) in
/-- The odd part of `osp12Over F` is not zero. -/
theorem osp12Over_part_one_ne_bot : (osp12Over F).part 1 ≠ ⊥ := by
  intro h
  have hq : (![0, 0, 0, 1, 0] : Fin 5 → F) ∈ (osp12Over F).part 1 :=
    (mem_osp12Over_part _).2.2 (by simp)
  rw [h, Submodule.mem_bot] at hq
  have h3 := congrFun hq 3
  simp at h3

/-- Over the rationals `osp12Over` is the Lie superalgebra `osp12`. -/
theorem osp12Over_rat : osp12Over ℚ = osp12 :=
  rfl

/-- The Lie superalgebra `osp(1|2)` given by its structure constants is an instance of
`osp(m|n)` for `m = 1`, `n = 2`. -/
theorem osp12_isOsp : osp12.IsOsp 1 2 :=
  isOsp_one_two_of_bracket osp12 mem_osp12_part_zero mem_osp12_part_one osp12_bracket_apply

/-- A Lie superalgebra `osp(1|2)` has dimension `5`. -/
theorem finrank_of_isOsp_one_two {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (h : g.IsOsp 1 2) : Module.finrank ℚ L = 5 := by
  obtain ⟨e, -, -⟩ := h.isIsomorphic osp12_isOsp
  rw [e.finrank_eq]
  simp

/-- A Lie superalgebra `osp(1|2)` is simple, so `gl(1|1)` is not one. -/
theorem gl11_not_isOsp_one_two : ¬gl11.IsOsp 1 2 := fun h =>
  gl11_not_isSimple (IsIsomorphic.isSimple (h.isIsomorphic osp12_isOsp) osp12_isSimple)

end Osp12

/-! ### The family `D(2,1;α)` -/

section DTwoOne

/-- The Lie superalgebra `D(2,1;α)` over a commutative ring `R`: the space
`sl(2) × sl(2) × sl(2) × (R² ⊗ R² ⊗ R²)` with the bracket of parameters `1 + α`, `-1`, `-α`. -/
def dTwoOneAlpha {R : Type*} [CommRing R] (α : R) : LieSuperalgebraB R (dTwoOneSubmodule R) :=
  dTwoOne (1 + α) (-1) (-α) (by ring)

/-- The Lie superalgebra `dTwoOneAlpha α` is an instance of `D(2,1;α)`. -/
theorem dTwoOneAlpha_isDTwoOneAlpha {R : Type*} [CommRing R] (α : R) :
    (dTwoOneAlpha α).IsDTwoOneAlpha α :=
  dTwoOne_isSubquotientOf (1 + α) (-1) (-α) (by ring)

/-- For every `α` there is a Lie superalgebra `D(2,1;α)`. -/
theorem exists_isDTwoOneAlpha (α : ℚ) :
    ∃ g : LieSuperalgebraB ℚ (dTwoOneSubmodule ℚ), g.IsDTwoOneAlpha α :=
  ⟨dTwoOneAlpha α, dTwoOneAlpha_isDTwoOneAlpha α⟩

/-- A Lie superalgebra is `D(2,1;α)` exactly when it is isomorphic to `dTwoOneAlpha α`. -/
theorem isDTwoOneAlpha_iff_isIsomorphic {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (α : ℚ) : g.IsDTwoOneAlpha α ↔ (dTwoOneAlpha α).IsIsomorphic g :=
  ⟨fun h => (dTwoOneAlpha_isDTwoOneAlpha α).isIsomorphic h,
    fun h => (dTwoOneAlpha_isDTwoOneAlpha α).of_isIsomorphic h⟩

/-- The space of `D(2,1;α)` has dimension `3 + 3 + 3 + 8 = 17`. -/
theorem finrank_dTwoOneSubmodule (F : Type*) [Field F] :
    Module.finrank F (dTwoOneSubmodule F) = 17 := by
  have hne : Matrix.traceLinearMap (Fin 2) F F ≠ 0 := by
    intro h0
    have h1 := congrArg
      (fun f : Matrix (Fin 2) (Fin 2) F →ₗ[F] F => f (Matrix.single 0 0 1)) h0
    simp at h1
  have h3 := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [Module.finrank_matrix] at h3
  simp at h3
  let e : dTwoOneSubmodule F ≃ₗ[F]
      (LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F) ×
        LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F) ×
        LinearMap.ker (Matrix.traceLinearMap (Fin 2) F F)) × Tensor₃ F :=
    { toFun := fun x =>
        ((⟨x.1.1.1, x.2.1.1⟩, ⟨x.1.1.2.1, x.2.1.2.1⟩, ⟨x.1.1.2.2, x.2.1.2.2⟩), x.1.2)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y => ⟨((y.1.1.1, y.1.2.1.1, y.1.2.2.1), y.2),
        ⟨⟨y.1.1.2, y.1.2.1.2, y.1.2.2.2⟩, trivial⟩⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod]
  simp [Module.finrank_pi_fintype]
  omega

/-- A Lie superalgebra `D(2,1;α)` has dimension `17`. -/
theorem finrank_of_isDTwoOneAlpha {F : Type*} [Field F] {L : Type*} [AddCommGroup L] [Module F L]
    (g : LieSuperalgebraB F L) (α : F) (h : g.IsDTwoOneAlpha α) : Module.finrank F L = 17 := by
  rw [IsSubquotientOf.finrank_eq h, finrank_dTwoOneSubmodule]

/-- `gl(1|1)`, of dimension `4`, is not of the form `D(2,1;α)`. -/
theorem gl11_not_isDTwoOneAlpha (α : ℚ) : ¬gl11.IsDTwoOneAlpha α := by
  intro h
  have h17 := finrank_of_isDTwoOneAlpha gl11 α h
  rw [Module.finrank_matrix] at h17
  simp at h17

/-- The even part of `D(2,1;α)` is the Lie algebra `sl(2) × sl(2) × sl(2)`. -/
theorem evenPartIs_of_isDTwoOneAlpha {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (α : ℚ) (h : g.IsDTwoOneAlpha α) :
    g.EvenPartIs (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × LieAlgebra.SpecialLinear.sl (Fin 2) ℚ ×
      LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) := by
  obtain ⟨-, hgr, φ, hφs, hφk, hφp, hφb⟩ := h
  let j : (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × LieAlgebra.SpecialLinear.sl (Fin 2) ℚ ×
      LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) →ₗ[ℚ] dTwoOneSubmodule ℚ :=
    { toFun := fun a => ⟨((a.1.1, a.2.1.1, a.2.2.1), 0), ⟨⟨a.1.2, a.2.1.2, a.2.2.2⟩, trivial⟩⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
  have hj0 : ∀ a, ((j a : dTwoOneSubmodule ℚ) : DTwoOneSpace ℚ) ∈ dTwoOnePart ℚ 0 := fun a =>
    mem_dTwoOnePart_zero.2 rfl
  refine ⟨φ ∘ₗ j, ?_, ?_, fun a b => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h0 : ((j a : dTwoOneSubmodule ℚ) : DTwoOneSpace ℚ) = 0 :=
      (Submodule.mem_bot ℚ).1 ((hφk (j a)).1 ha)
    have h1 := congrArg (fun x : DTwoOneSpace ℚ => x.1.1) h0
    have h2 := congrArg (fun x : DTwoOneSpace ℚ => x.1.2.1) h0
    have h3 := congrArg (fun x : DTwoOneSpace ℚ => x.1.2.2) h0
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
  · ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact hφp 0 (j a) (hj0 a)
    · intro hy
      obtain ⟨x, hx, rfl⟩ := exists_homogeneous_preimage g hgr hφs hφp hy
      have hx2 : x.1.2 = 0 := mem_dTwoOnePart_zero.1 hx
      refine ⟨(⟨x.1.1.1, x.2.1.1⟩, ⟨x.1.1.2.1, x.2.1.2.1⟩, ⟨x.1.1.2.2, x.2.1.2.2⟩), ?_⟩
      have : j (⟨x.1.1.1, x.2.1.1⟩, ⟨x.1.1.2.1, x.2.1.2.1⟩, ⟨x.1.1.2.2, x.2.1.2.2⟩) = x :=
        Subtype.ext (Prod.ext rfl hx2.symm)
      rw [LinearMap.comp_apply, this]
  · have hc : contractFirst (0 : Tensor₃ ℚ) 0 = 0 := by
      ext i k
      simp [contractFirst]
    have hp : pairFirst (0 : Tensor₃ ℚ) 0 = 0 := by
      rw [pairFirst, hc]
      simp
    have hl : swapLeft (0 : Tensor₃ ℚ) = 0 := rfl
    have ho : swapOuter (0 : Tensor₃ ℚ) = 0 := rfl
    have ha : ∀ A : Matrix (Fin 2) (Fin 2) ℚ, actFirst A (0 : Tensor₃ ℚ) = 0 := fun A => by
      funext i j k
      simp [actFirst]
    refine hφb (j a) (j b) (j ⁅a, b⁆) ?_
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · simp [j, dTwoOneBracket, hp, Ring.lie_def]
    · simp [j, dTwoOneBracket, hp, hl, Ring.lie_def]
    · simp [j, dTwoOneBracket, hp, ho, Ring.lie_def]
    · simp [j, dTwoOneBracket, ha, hl, ho]

/-- The even part of `D(2,1;α)` consists of the triples of matrices and the odd part of the
tensors. -/
theorem mem_dTwoOneAlpha_part (α : ℚ) (x : dTwoOneSubmodule ℚ) :
    (x ∈ (dTwoOneAlpha α).part 0 ↔ (x : DTwoOneSpace ℚ).2 = 0) ∧
      (x ∈ (dTwoOneAlpha α).part 1 ↔ (x : DTwoOneSpace ℚ).1 = 0) :=
  ⟨mem_dTwoOnePart_zero, mem_dTwoOnePart_one⟩

/-- The tensor `e₀ ⊗ e₀ ⊗ e₀`. -/
def tensorZero : Tensor₃ ℚ :=
  fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then 1 else 0

/-- The tensor `e₁ ⊗ e₁ ⊗ e₁`. -/
def tensorOne : Tensor₃ ℚ :=
  fun i j k => if i = 1 ∧ j = 1 ∧ k = 1 then 1 else 0

/-- In `D(2,1;α)` the bracket of the odd elements `e₀ ⊗ e₀ ⊗ e₀` and `e₁ ⊗ e₁ ⊗ e₁` is the triple
`(-(1 + α) H, H, α H)` with `H` the diagonal matrix with entries `1`, `-1`: the three copies of
`sl(2)` enter with the weights `1 + α`, `-1`, `-α`. -/
theorem dTwoOneBracket_tensorZero_tensorOne (α : ℚ) :
    dTwoOneBracket (1 + α) (-1) (-α) ((0, 0, 0), tensorZero) ((0, 0, 0), tensorOne) =
      ((-(1 + α) • !![1, 0; 0, -1], !![1, 0; 0, -1], α • !![1, 0; 0, -1]), 0) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        tensorZero, tensorOne]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        swapLeft, tensorZero, tensorOne]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        swapOuter, tensorZero, tensorOne]
  · funext i j k
    simp [dTwoOneBracket, actFirst_apply, swapLeft, swapOuter]

/-- The matrix with a single entry `1` above the diagonal, of trace zero. -/
theorem upper_mem_dTwoOneSubmodule (p : Fin 3) :
    ((if p = 0 then !![0, 1; 0, 0] else 0, if p = 1 then !![0, 1; 0, 0] else 0,
      if p = 2 then !![0, 1; 0, 0] else 0), (0 : Tensor₃ ℚ)) ∈ dTwoOneSubmodule ℚ := by
  rw [mem_dTwoOneSubmodule]
  fin_cases p <;> simp

/-- When the third parameter vanishes, the third copy of `sl(2)` does not occur in brackets of
odd elements, and the elements whose third matrix is zero form a proper nonzero ideal: the Lie
superalgebra is not simple. -/
theorem dTwoOne_not_isSimple_of_third (σ₁ σ₂ σ₃ : ℚ) (hσ : σ₁ + σ₂ + σ₃ = 0) (h3 : σ₃ = 0) :
    ¬(dTwoOne σ₁ σ₂ σ₃ hσ).IsSimple := by
  intro h
  let π : dTwoOneSubmodule ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (LinearMap.snd ℚ _ _ ∘ₗ LinearMap.snd ℚ _ _ ∘ₗ LinearMap.fst ℚ _ _) ∘ₗ
      (dTwoOneSubmodule ℚ).subtype
  have hπ : ∀ x : dTwoOneSubmodule ℚ, π x = (x : DTwoOneSpace ℚ).1.2.2 := fun x => rfl
  have hI : (dTwoOne σ₁ σ₂ σ₃ hσ).IsIdeal (LinearMap.ker π) := by
    constructor
    · intro x hx
      have hu : ((x : DTwoOneSpace ℚ).1, (0 : Tensor₃ ℚ)) ∈ dTwoOneSubmodule ℚ :=
        mem_dTwoOneSubmodule.2 (mem_dTwoOneSubmodule.1 x.2)
      have hv : ((0 : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ ×
          Matrix (Fin 2) (Fin 2) ℚ), (x : DTwoOneSpace ℚ).2) ∈ dTwoOneSubmodule ℚ :=
        mem_dTwoOneSubmodule.2 (by simp)
      have hsum : x = (⟨_, hu⟩ : dTwoOneSubmodule ℚ) + ⟨_, hv⟩ := Subtype.ext (by simp)
      rw [hsum]
      refine Submodule.add_mem_sup ⟨?_, mem_dTwoOnePart_zero.2 rfl⟩
        ⟨?_, mem_dTwoOnePart_one.2 rfl⟩
      · have hx' := LinearMap.mem_ker.1 hx
        rw [hπ] at hx'
        exact LinearMap.mem_ker.2 hx'
      · exact LinearMap.mem_ker.2 rfl
    · intro x y hy
      rw [LinearMap.mem_ker, hπ] at hy ⊢
      show (dTwoOneBracket σ₁ σ₂ σ₃ x y).1.2.2 = 0
      simp [dTwoOneBracket, hy, h3]
  rcases h.2 _ hI with h0 | h1
  · have hmem : (⟨_, upper_mem_dTwoOneSubmodule 0⟩ : dTwoOneSubmodule ℚ) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, hπ]
      simp
    rw [h0, Submodule.mem_bot] at hmem
    have h01 := congrFun (congrFun (congrArg (fun x : dTwoOneSubmodule ℚ =>
      (x : DTwoOneSpace ℚ).1.1) hmem) 0) 1
    simp at h01
  · have hmem : (⟨_, upper_mem_dTwoOneSubmodule 2⟩ : dTwoOneSubmodule ℚ) ∈ LinearMap.ker π := by
      rw [h1]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, hπ] at hmem
    have h01 := congrFun (congrFun hmem 0) 1
    simp at h01

/-- When the first parameter vanishes, the first copy of `sl(2)` does not occur in brackets of
odd elements, and the elements whose first matrix is zero form a proper nonzero ideal: the Lie
superalgebra is not simple. -/
theorem dTwoOne_not_isSimple_of_first (σ₁ σ₂ σ₃ : ℚ) (hσ : σ₁ + σ₂ + σ₃ = 0) (h1 : σ₁ = 0) :
    ¬(dTwoOne σ₁ σ₂ σ₃ hσ).IsSimple := by
  intro h
  let π : dTwoOneSubmodule ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    (LinearMap.fst ℚ _ _ ∘ₗ LinearMap.fst ℚ _ _) ∘ₗ (dTwoOneSubmodule ℚ).subtype
  have hπ : ∀ x : dTwoOneSubmodule ℚ, π x = (x : DTwoOneSpace ℚ).1.1 := fun x => rfl
  have hI : (dTwoOne σ₁ σ₂ σ₃ hσ).IsIdeal (LinearMap.ker π) := by
    constructor
    · intro x hx
      have hu : ((x : DTwoOneSpace ℚ).1, (0 : Tensor₃ ℚ)) ∈ dTwoOneSubmodule ℚ :=
        mem_dTwoOneSubmodule.2 (mem_dTwoOneSubmodule.1 x.2)
      have hv : ((0 : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ ×
          Matrix (Fin 2) (Fin 2) ℚ), (x : DTwoOneSpace ℚ).2) ∈ dTwoOneSubmodule ℚ :=
        mem_dTwoOneSubmodule.2 (by simp)
      have hsum : x = (⟨_, hu⟩ : dTwoOneSubmodule ℚ) + ⟨_, hv⟩ := Subtype.ext (by simp)
      rw [hsum]
      refine Submodule.add_mem_sup ⟨?_, mem_dTwoOnePart_zero.2 rfl⟩
        ⟨?_, mem_dTwoOnePart_one.2 rfl⟩
      · have hx' := LinearMap.mem_ker.1 hx
        rw [hπ] at hx'
        exact LinearMap.mem_ker.2 hx'
      · exact LinearMap.mem_ker.2 rfl
    · intro x y hy
      rw [LinearMap.mem_ker, hπ] at hy ⊢
      show (dTwoOneBracket σ₁ σ₂ σ₃ x y).1.1 = 0
      simp [dTwoOneBracket, hy, h1]
  rcases h.2 _ hI with h0 | h1
  · have hmem : (⟨_, upper_mem_dTwoOneSubmodule 1⟩ : dTwoOneSubmodule ℚ) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, hπ]
      simp
    rw [h0, Submodule.mem_bot] at hmem
    have h01 := congrFun (congrFun (congrArg (fun x : dTwoOneSubmodule ℚ =>
      (x : DTwoOneSpace ℚ).1.2.1) hmem) 0) 1
    simp at h01
  · have hmem : (⟨_, upper_mem_dTwoOneSubmodule 0⟩ : dTwoOneSubmodule ℚ) ∈ LinearMap.ker π := by
      rw [h1]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker, hπ] at hmem
    have h01 := congrFun (congrFun hmem 0) 1
    simp at h01

/-- `D(2,1;0)` is not simple. -/
theorem dTwoOneAlpha_zero_not_isSimple : ¬(dTwoOneAlpha (0 : ℚ)).IsSimple :=
  dTwoOne_not_isSimple_of_third _ _ _ _ neg_zero

/-- A Lie superalgebra of the form `D(2,1;0)` is not simple. -/
theorem not_isSimple_of_isDTwoOneAlpha_zero {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (h : g.IsDTwoOneAlpha 0) : ¬g.IsSimple :=
  fun hg => dTwoOneAlpha_zero_not_isSimple
    (IsIsomorphic.isSimple ((isDTwoOneAlpha_iff_isIsomorphic g 0).1 h) hg)

/-- `D(2,1;-1)` is not simple. -/
theorem dTwoOneAlpha_neg_one_not_isSimple : ¬(dTwoOneAlpha (-1 : ℚ)).IsSimple :=
  dTwoOne_not_isSimple_of_first _ _ _ _ (by norm_num)

/-- `D(2,1;α)` is simple exactly when `α ≠ 0` and `α ≠ -1`. -/
theorem dTwoOneAlpha_isSimple_iff (α : ℚ) : (dTwoOneAlpha α).IsSimple ↔ α ≠ 0 ∧ α ≠ -1 := by
  constructor
  · intro h
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · subst h0
      exact dTwoOneAlpha_zero_not_isSimple h
    · subst h1
      exact dTwoOneAlpha_neg_one_not_isSimple h
  · rintro ⟨h0, h1⟩
    exact dTwoOne_isSimple two_ne_zero _ _ _ _ (fun h => h1 (by linarith)) (by norm_num)
      (neg_ne_zero.2 h0)

/-- A Lie superalgebra of the form `D(2,1;α)` is simple exactly when `α ≠ 0` and `α ≠ -1`. -/
theorem isSimple_iff_of_isDTwoOneAlpha {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (α : ℚ) (h : g.IsDTwoOneAlpha α) :
    g.IsSimple ↔ α ≠ 0 ∧ α ≠ -1 := by
  have hiso := (isDTwoOneAlpha_iff_isIsomorphic g α).1 h
  rw [← dTwoOneAlpha_isSimple_iff]
  exact ⟨fun hg => IsIsomorphic.isSimple hiso hg,
    fun hg => IsIsomorphic.isSimple (IsIsomorphic.symm hiso) hg⟩

/-- Over the complex numbers `D(2,1;1)` is `osp(4|2)`: a Lie superalgebra is of the form
`D(2,1;1)` exactly when it is of the form `osp(4|2)`.  This fixes the parameter: the even part
`sl(2) × sl(2) × sl(2)` is `sp(2) × so(4)`, and the first `sl(2)`, with parameter `1 + α = 2`, is
`sp(2)`. -/
theorem isDTwoOneAlpha_one_iff_isOsp_four_two {L : Type*} [AddCommGroup L] [Module ℂ L]
    (g : LieSuperalgebraB ℂ L) : g.IsDTwoOneAlpha 1 ↔ g.IsOsp 4 2 := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  exact isDTwoOneAlpha_one_iff_isOsp Complex.I_mul_I g

/-- The Lie superalgebras `D(2,1;α)` and `D(2,1;-1-α)` are the same: the exchange of the first
and the third copy of `sl(2)`, and of the first and the third index of the tensors, carries the
bracket with parameters `1 + α`, `-1`, `-α` to the bracket with parameters `-α`, `-1`, `1 + α`. -/
theorem isDTwoOneAlpha_neg_one_sub_iff {L : Type*} [AddCommGroup L] [Module ℚ L]
    (g : LieSuperalgebraB ℚ L) (α : ℚ) : g.IsDTwoOneAlpha (-1 - α) ↔ g.IsDTwoOneAlpha α :=
  isDTwoOneAlpha_neg_one_sub g α

/-- The Lie superalgebras `dTwoOneAlpha α` and `dTwoOneAlpha (-1 - α)` are isomorphic. -/
theorem dTwoOneAlpha_isIsomorphic_neg_one_sub (α : ℚ) :
    (dTwoOneAlpha α).IsIsomorphic (dTwoOneAlpha (-1 - α)) :=
  (isDTwoOneAlpha_iff_isIsomorphic _ α).1
    ((isDTwoOneAlpha_neg_one_sub _ α).1 (dTwoOneAlpha_isDTwoOneAlpha (-1 - α)))

end DTwoOne

/-! ### `F(4)` and `G(3)` -/

section Exceptional

section TrivialExtension

variable (R : Type*) (K : Type*) (V : Type*) [CommRing R] [LieRing K] [LieAlgebra R K]
  [AddCommGroup V] [Module R V]

/-- The Lie superalgebra with even part the Lie algebra `K` and odd part the module `V`, in which
every bracket with an odd element is zero. -/
def trivialExtension : LieSuperalgebraB R (K × V) where
  part := fun i => if i = 0 then LinearMap.ker (LinearMap.snd R K V) else
    LinearMap.ker (LinearMap.fst R K V)
  isCompl := by
    have h := LinearMap.isCompl_range_inl_inr (R := R) (M := K) (M₂ := V)
    rw [LinearMap.range_inl, LinearMap.range_inr] at h
    simpa using h
  bracket := LinearMap.mk₂ R (fun x y => (⁅x.1, y.1⁆, 0))
    (fun x x' y => by simp) (fun c x y => by simp) (fun x y y' => by simp)
    (fun c x y => by simp)
  bracket_mem := by
    intro i j x y hx hy
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  bracket_skew := by
    intro i j x y hx hy
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;> simp_all
  jacobi := by
    intro i j k x y z hx hy hz
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one j with rfl | rfl <;>
      rcases ZMod.two_eq_zero_or_one k with rfl | rfl <;> simp_all
    rw [leibniz_lie x.1 y.1 z.1, ← lie_skew z.1 ⁅x.1, y.1⁆, ← lie_skew x.1 z.1, lie_neg]
    abel

/-- The even part of the trivial extension is the Lie algebra `K`. -/
theorem trivialExtension_evenPartIs : (trivialExtension R K V).EvenPartIs K := by
  refine ⟨LinearMap.inl R K V, LinearMap.inl_injective, ?_, fun a b => ?_⟩
  · rw [LinearMap.range_inl]
    rfl
  · simp [trivialExtension]

/-- The odd part of the trivial extension is `V`. -/
theorem trivialExtension_part_one :
    (trivialExtension R K V).part 1 = LinearMap.range (LinearMap.inr R K V) := by
  rw [LinearMap.range_inr]
  simp [trivialExtension]

/-- The trivial extension by a nonzero module is not simple: its odd part is an ideal. -/
theorem trivialExtension_not_isSimple [Nontrivial V] : ¬(trivialExtension R K V).IsSimple := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hz := IsSimple.eq_zero_of_bracket_eq_zero (trivialExtension R K V) h ((0 : K), v)
    (fun x => by simp [trivialExtension]) (Or.inr (by simp [trivialExtension]))
  exact hv (congrArg Prod.snd hz)

end TrivialExtension

section Invariance

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- The even part of a Lie superalgebra is carried to the even part by an isomorphism. -/
theorem evenPartIs_of_isIsomorphic {L' : Type*} [AddCommGroup L'] [Module R L']
    {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'} (K : Type*) [LieRing K]
    [LieAlgebra R K] (hiso : g.IsIsomorphic g') (h : g.EvenPartIs K) : g'.EvenPartIs K := by
  obtain ⟨e, he, hb⟩ := hiso
  obtain ⟨f, hf, hr, hfb⟩ := h
  refine ⟨(e : L →ₗ[R] L') ∘ₗ f, e.injective.comp hf, ?_, fun a b => ?_⟩
  · ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact he 0 _ (hr ▸ LinearMap.mem_range_self f a)
    · intro hy
      have hy' := symm_mem_part e he 0 y hy
      rw [← hr] at hy'
      obtain ⟨a, ha⟩ := hy'
      exact ⟨a, by simp [ha]⟩
  · simp [hfb, hb]

/-- The dimension of the odd part is invariant under isomorphism. -/
theorem finrank_part_of_isIsomorphic {L' : Type*} [AddCommGroup L'] [Module R L']
    {g : LieSuperalgebraB R L} {g' : LieSuperalgebraB R L'} (hiso : g.IsIsomorphic g')
    (i : ZMod 2) : Module.finrank R (g'.part i) = Module.finrank R (g.part i) := by
  obtain ⟨e, he, hb⟩ := hiso
  have hmap : (g.part i).map (e : L →ₗ[R] L') = g'.part i := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact he i x hx
    · intro hy
      exact ⟨e.symm y, symm_mem_part e he i y hy, by simp⟩
  rw [← hmap]
  exact LinearEquiv.finrank_map_eq e (g.part i)

end Invariance

/-! The octonions: the cross product of the imaginary octonions and the matrices `γ_i`. -/

section Octonion

variable {K : Type*} [Field K] [CharZero K]

/-- The seven lines of the Fano plane: `e₁ × e₂ = e₃`, `e₁ × e₄ = e₅`, `e₁ × e₇ = e₆`,
`e₂ × e₄ = e₆`, `e₂ × e₅ = e₇`, `e₃ × e₄ = e₇` and `e₃ × e₆ = e₅`, for the imaginary units
`e₁`, ..., `e₇`, which are the basis vectors with indices `0`, ..., `6`. -/
theorem octCross_single :
    octCross (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 (1 : ℚ) ∧
      octCross (Pi.single 0 1) (Pi.single 3 1) = Pi.single 4 (1 : ℚ) ∧
      octCross (Pi.single 0 1) (Pi.single 6 1) = Pi.single 5 (1 : ℚ) ∧
      octCross (Pi.single 1 1) (Pi.single 3 1) = Pi.single 5 (1 : ℚ) ∧
      octCross (Pi.single 1 1) (Pi.single 4 1) = Pi.single 6 (1 : ℚ) ∧
      octCross (Pi.single 2 1) (Pi.single 3 1) = Pi.single 6 (1 : ℚ) ∧
      octCross (Pi.single 2 1) (Pi.single 5 1) = Pi.single 4 (1 : ℚ) := by
  decide +kernel

omit [CharZero K] in
/-- The cross product is antisymmetric. -/
theorem octCross_antisymm (u v : Fin 7 → K) : octCross u v = -octCross v u := by
  rw [octCross_eq, octCross_eq, octLeft_mulVec_comm]

omit [CharZero K] in
/-- The double cross product:
`u × (v × x) + v × (u × x) = ⟨u, x⟩ v + ⟨v, x⟩ u - 2 ⟨u, v⟩ x`. -/
theorem octCross_octCross (u v x : Fin 7 → K) :
    octCross u (octCross v x) + octCross v (octCross u x) =
      (u ⬝ᵥ x) • v + (v ⬝ᵥ x) • u - (2 * u ⬝ᵥ v) • x := by
  have h := congrArg (fun M : Matrix (Fin 7) (Fin 7) K => M *ᵥ x) (octLeft_mul_add u v)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul] at h
  rw [octCross_eq, octCross_eq, octCross_eq, octCross_eq, h]

/-- The cross product of two vectors is orthogonal to the second one, and by antisymmetry to the
first one. -/
theorem octCross_dotProduct (u v : Fin 7 → K) : octCross u v ⬝ᵥ v = 0 := by
  have h1 := mulVec_dotProduct_of_transpose (octLeft_transpose u) v v
  rw [dotProduct_comm v, ← octCross_eq] at h1
  have h2 : (2 : K) * (octCross u v ⬝ᵥ v) = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The length of the cross product: `⟨u × v, u × v⟩ = ⟨u, u⟩ ⟨v, v⟩ - ⟨u, v⟩²`. -/
theorem octCross_dotProduct_self (u v : Fin 7 → K) :
    octCross u v ⬝ᵥ octCross u v = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  have h := octCross_octCross u u v
  have h2 : octCross u (octCross u v) = (u ⬝ᵥ v) • u - (u ⬝ᵥ u) • v := by
    have h' : (2 : K) • octCross u (octCross u v) = (2 : K) • ((u ⬝ᵥ v) • u - (u ⬝ᵥ u) • v) := by
      rw [two_smul, h]
      module
    exact smul_right_injective _ two_ne_zero h'
  have h3 := mulVec_dotProduct_of_transpose (octLeft_transpose u) v (octCross u v)
  rw [← octCross_eq, ← octCross_eq, h2] at h3
  rw [h3, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm v u]
  ring

omit [CharZero K] in
/-- The matrices `γ_i` satisfy the Clifford relation `γ_i γ_j + γ_j γ_i = -2 δ_ij` and are
skew-symmetric. -/
theorem octGamma_clifford (i j : Fin 7) :
    octGamma K i * octGamma K j + octGamma K j * octGamma K i =
        (if i = j then (-2 : K) else 0) • (1 : Matrix (Fin 8) (Fin 8) K) ∧
      (octGamma K i)ᵀ = -octGamma K i :=
  ⟨octGamma_mul_add K i j, octGamma_transpose K i⟩

/-- The matrix `γ_i` is the left multiplication by the imaginary unit `e_i`: it sends `1` to
`e_i` and `e_i` to `-1`. -/
theorem octGamma_mulVec_single (i : Fin 7) :
    octGamma ℚ i *ᵥ Pi.single 0 1 = Pi.single i.succ 1 ∧
      octGamma ℚ i *ᵥ Pi.single i.succ 1 = -Pi.single 0 1 := by
  revert i
  decide +kernel

end Octonion

/-! The spinor representation of `so(7)` and the pairing of two spinors. -/

section Spinor

variable {K : Type*} [Field K] [CharZero K]

/-- The matrices `spinorMatrix X` of the skew-symmetric `X` form a representation of `so(7)`. -/
theorem spinorMatrix_mul_sub {X Y : Matrix (Fin 7) (Fin 7) K} (hY : Yᵀ = -Y) :
    spinorMatrix (X * Y - Y * X) =
      spinorMatrix X * spinorMatrix Y - spinorMatrix Y * spinorMatrix X :=
  spinMatrix_mul_sub hY

/-- The spinor representation covers the vector representation: the commutator of
`spinorMatrix X` with `γ_k` is `Σ_j X_{jk} γ_j`, for skew-symmetric `X`. -/
theorem spinorMatrix_mul_octGamma_sub {X : Matrix (Fin 7) (Fin 7) K} (hX : Xᵀ = -X) (k : Fin 7) :
    spinorMatrix X * octGamma K k - octGamma K k * spinorMatrix X =
      ∑ j, X j k • octGamma K j := by
  have h := cliffordSum_mul_octGamma_sub hX k
  have e : spinorMatrix X = (-(4 : K)⁻¹) • cliffordSum K X := rfl
  rw [e, smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_smul]
  norm_num

omit [CharZero K] in
/-- The pairing of two spinors is a skew-symmetric matrix, antisymmetric in the two spinors. -/
theorem spinorPairing_transpose (s t : Fin 8 → K) :
    (spinorPairing s t)ᵀ = -spinorPairing s t ∧ spinorPairing s t = -spinorPairing t s :=
  ⟨coe_transpose_so (spinPair K s t), congrArg Subtype.val (spinPair_antisymm s t)⟩

/-- The identity that makes `F(4)` a Lie superalgebra, with its constant `-3`:
`Φ(t, u) s + Φ(s, u) t = -3 (⟨t, u⟩ s + ⟨s, u⟩ t - 2 ⟨s, t⟩ u)` for the pairing `Φ` of two
spinors, acting by the spinor representation. -/
theorem spinorMatrix_spinorPairing_add (s t u : Fin 8 → K) :
    spinorMatrix (spinorPairing t u) *ᵥ s + spinorMatrix (spinorPairing s u) *ᵥ t =
      (-3 : K) • ((t ⬝ᵥ u) • s + (s ⬝ᵥ u) • t - (2 * (s ⬝ᵥ t)) • u) :=
  spinAct_spinPair_add s t u

/-- Every skew-symmetric matrix is a combination of pairings of spinors:
`Σ_p Φ(e_p, X e_p) = 8 X`. -/
theorem sum_spinorPairing_single {X : Matrix (Fin 7) (Fin 7) K} (hX : Xᵀ = -X) :
    ∑ p, spinorPairing (Pi.single p 1) (spinorMatrix X *ᵥ Pi.single p 1) = (8 : K) • X := by
  have h := congrArg Subtype.val
    (sum_spinPair_single (⟨X, (LieAlgebra.Orthogonal.mem_so _ _ _).2 hX⟩ :
      LieAlgebra.Orthogonal.so (Fin 7) K))
  rw [AddSubmonoidClass.coe_finsetSum] at h
  exact h

/-- The spinor action of the pairing of the first two basis spinors on the first one is three
times the second one. -/
theorem spinorMatrix_spinorPairing_single :
    spinorMatrix (spinorPairing (Pi.single 0 1) (Pi.single 1 1)) *ᵥ Pi.single 0 (1 : ℚ) =
      (3 : ℚ) • Pi.single 1 (1 : ℚ) := by
  decide +kernel

end Spinor

/-! The Lie algebra `G₂` of derivations of the cross product and the pairing `D`. -/

section Derivation

variable {K : Type*} [Field K]

/-- The matrices `D(s, t)` are skew-symmetric derivations of the cross product, antisymmetric in
`s` and `t`. -/
theorem octDerivation_mem_gTwoSubmodule (s t : Fin 7 → K) :
    octDerivation s t ∈ gTwoSubmodule K ∧ octDerivation s t = -octDerivation t s :=
  ⟨octDerivation_mem s t, octDerivation_antisymm s t⟩

/-- The derivations of the cross product are closed under the commutator. -/
theorem mul_sub_mem_gTwoSubmodule {X Y : Matrix (Fin 7) (Fin 7) K} (hX : X ∈ gTwoSubmodule K)
    (hY : Y ∈ gTwoSubmodule K) : X * Y - Y * X ∈ gTwoSubmodule K :=
  _root_.LieSuperalgebraB.mul_sub_mem_gTwoSubmodule hX hY

/-- The derivations of the cross product have dimension `14`, the dimension of `G₂`. -/
theorem finrank_gTwoSubmodule [CharZero K] : Module.finrank K (gTwoSubmodule K) = 14 :=
  _root_.LieSuperalgebraB.finrank_gTwoSubmodule K

/-- The skew-symmetric matrix `E₁₂ - E₂₁` is not a derivation of the cross product, while
`E₂₃ - E₃₂ + E₆₇ - E₇₆` is one: `G₂` is a proper subalgebra of `so(7)`. -/
theorem single_sub_single_not_mem_gTwoSubmodule :
    (Matrix.single 0 1 1 - Matrix.single 1 0 1 : Matrix (Fin 7) (Fin 7) ℚ) ∉ gTwoSubmodule ℚ ∧
      (Matrix.single 1 2 1 - Matrix.single 2 1 1 + (Matrix.single 5 6 1 - Matrix.single 6 5 1) :
        Matrix (Fin 7) (Fin 7) ℚ) ∈ gTwoSubmodule ℚ := by
  refine ⟨fun h => ?_, ?_⟩
  · have h2 := h.2 (Pi.single 0 1) (Pi.single 3 1)
    revert h2
    decide +kernel
  · have e : (Matrix.single 1 2 1 - Matrix.single 2 1 1 +
        (Matrix.single 5 6 1 - Matrix.single 6 5 1) : Matrix (Fin 7) (Fin 7) ℚ) =
        gTwoBasis ℚ 0 := by
      decide +kernel
    rw [e]
    exact gTwoBasis_mem ℚ 0

/-- The identity that makes `G(3)` a Lie superalgebra, with its constant `-4`:
`D(t, u) s + D(s, u) t = -4 (⟨t, u⟩ s + ⟨s, u⟩ t - 2 ⟨s, t⟩ u)`. -/
theorem octDerivation_mulVec_add (s t u : Fin 7 → K) :
    octDerivation t u *ᵥ s + octDerivation s u *ᵥ t =
      (-4 : K) • ((t ⬝ᵥ u) • s + (s ⬝ᵥ u) • t - (2 * s ⬝ᵥ t) • u) :=
  _root_.LieSuperalgebraB.octDerivation_mulVec_add s t u

/-- Every derivation of the cross product is a combination of the derivations `D(s, t)`:
`Σ_p D(e_p, X e_p) = 12 X`. -/
theorem sum_octDerivation_single [CharZero K] {X : Matrix (Fin 7) (Fin 7) K}
    (hX : X ∈ gTwoSubmodule K) :
    ∑ p, octDerivation (Pi.single p 1) (X *ᵥ Pi.single p 1) = (12 : K) • X :=
  _root_.LieSuperalgebraB.sum_octDerivation_single hX

/-- The derivation `D(e₁, e₂)` sends `e₁` to `4 e₂` and `e₃ = e₁ × e₂` to `0`. -/
theorem octDerivation_single_mulVec :
    octDerivation (Pi.single 0 1) (Pi.single 1 1) *ᵥ Pi.single 0 (1 : ℚ) =
        (4 : ℚ) • Pi.single 1 (1 : ℚ) ∧
      octDerivation (Pi.single 0 1) (Pi.single 1 1) *ᵥ Pi.single 2 (1 : ℚ) = 0 := by
  decide +kernel

end Derivation

/-! The Lie superalgebras `F(4)` and `G(3)`. -/

section FFourGThree

open LieAlgebra.Orthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]

/-- The Lie superalgebra `fFour`, with even part `sl(2) × so(7)` and odd part two copies of the
spinor representation of `so(7)` on the octonions, is `F(4)`, over every field of characteristic
zero. -/
theorem fFour_isFFour (F : Type*) [Field F] [CharZero F] : (fFour F).IsFFour :=
  _root_.LieSuperalgebraB.fFour_isFFour F

/-- The Lie superalgebra `gThree`, with even part `sl(2) × G₂` and odd part two copies of the
imaginary octonions, is `G(3)`, over every field. -/
theorem gThree_isGThree (F : Type*) [Field F] : (gThree F).IsGThree :=
  _root_.LieSuperalgebraB.gThree_isGThree F

/-- There is a Lie superalgebra `F(4)` and a Lie superalgebra `G(3)` over the rational
numbers. -/
theorem exists_isFFour :
    (∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℚ L) (g : LieSuperalgebraB ℚ L), g.IsFFour) ∧
      ∃ (L : Type) (_ : AddCommGroup L) (_ : Module ℚ L) (g : LieSuperalgebraB ℚ L), g.IsGThree :=
  ⟨⟨_, _, _, fFour ℚ, fFour_isFFour ℚ⟩, ⟨_, _, _, gThree ℚ, gThree_isGThree ℚ⟩⟩

/-- A Lie superalgebra is `F(4)` exactly when it is isomorphic to `fFour`. -/
theorem isFFour_iff_isIsomorphic (g : LieSuperalgebraB K L) :
    g.IsFFour ↔ (fFour K).IsIsomorphic g :=
  ⟨fun h => (fFour_isFFour K).isIsomorphic h, fun h => (fFour_isFFour K).of_isIsomorphic h⟩

omit [CharZero K] in
/-- A Lie superalgebra is `G(3)` exactly when it is isomorphic to `gThree`. -/
theorem isGThree_iff_isIsomorphic (g : LieSuperalgebraB K L) :
    g.IsGThree ↔ (gThree K).IsIsomorphic g :=
  ⟨fun h => (gThree_isGThree K).isIsomorphic h, fun h => (gThree_isGThree K).of_isIsomorphic h⟩

omit [CharZero K] in
/-- Being `F(4)` and being `G(3)` are invariant under isomorphism. -/
theorem isFFour_of_isIsomorphic {L' : Type*} [AddCommGroup L'] [Module K L']
    {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} (hiso : g.IsIsomorphic g') :
    (g.IsFFour → g'.IsFFour) ∧ (g.IsGThree → g'.IsGThree) :=
  ⟨fun h => h.of_isIsomorphic hiso, fun h => h.of_isIsomorphic hiso⟩

/-- A Lie superalgebra `F(4)` is simple, its even part is `sl(2) × so(7)` and its odd part has
dimension `16`. -/
theorem isSimple_of_isFFour (g : LieSuperalgebraB K L) (h : g.IsFFour) :
    g.IsSimple ∧ g.EvenPartIs (LieAlgebra.SpecialLinear.sl (Fin 2) K × so (Fin 7) K) ∧
      Module.finrank K (g.part 1) = 16 := by
  have hiso := (isFFour_iff_isIsomorphic g).1 h
  exact ⟨IsIsomorphic.isSimple (IsIsomorphic.symm hiso) (fFour_isSimple K),
    evenPartIs_of_isIsomorphic _ hiso (fFour_evenPartIs K),
    (finrank_part_of_isIsomorphic hiso 1).trans (finrank_fFour_part_one K)⟩

/-- A Lie superalgebra `G(3)` is simple, its even part is `sl(2) × G₂`, for the Lie algebra `G₂`
of derivations of the cross product, and its odd part has dimension `14`. -/
theorem isSimple_of_isGThree (g : LieSuperalgebraB K L) (h : g.IsGThree) :
    g.IsSimple ∧ g.EvenPartIs (LieAlgebra.SpecialLinear.sl (Fin 2) K × gTwo K) ∧
      Module.finrank K (g.part 1) = 14 := by
  have hiso := (isGThree_iff_isIsomorphic g).1 h
  exact ⟨IsIsomorphic.isSimple (IsIsomorphic.symm hiso) (gThree_isSimple K),
    evenPartIs_of_isIsomorphic _ hiso (gThree_evenPartIs K),
    (finrank_part_of_isIsomorphic hiso 1).trans (finrank_gThree_part_one K)⟩

/-- A Lie superalgebra `F(4)` has dimension `40`: its even part `sl(2) × so(7)` has dimension
`3 + 21` and its odd part has dimension `16`. -/
theorem finrank_of_isFFour (g : LieSuperalgebraB K L) (h : g.IsFFour) :
    Module.finrank K L = 40 := by
  obtain ⟨e, -, -⟩ := (isFFour_iff_isIsomorphic g).1 h
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    finrank_sl_two, finrank_so_fin]
  simp

/-- A Lie superalgebra `G(3)` has dimension `31`: its even part `sl(2) × G₂` has dimension
`3 + 14` and its odd part has dimension `14`. -/
theorem finrank_of_isGThree (g : LieSuperalgebraB K L) (h : g.IsGThree) :
    Module.finrank K L = 31 := by
  obtain ⟨e, -, -⟩ := (isGThree_iff_isIsomorphic g).1 h
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    finrank_sl_two, finrank_gTwo]
  simp

/-- `F(4)` and `G(3)` are different: their odd parts have dimensions `16` and `14`. -/
theorem not_isFFour_and_isGThree (g : LieSuperalgebraB K L) : ¬(g.IsFFour ∧ g.IsGThree) := by
  rintro ⟨h1, h2⟩
  have e1 := (isSimple_of_isFFour g h1).2.2
  have e2 := (isSimple_of_isGThree g h2).2.2
  omega

/-- `fFour` is not `G(3)` and `gThree` is not `F(4)`. -/
theorem fFour_not_isGThree : ¬(fFour ℚ).IsGThree ∧ ¬(gThree ℚ).IsFFour :=
  ⟨fun h => not_isFFour_and_isGThree _ ⟨fFour_isFFour ℚ, h⟩,
    fun h => not_isFFour_and_isGThree _ ⟨h, gThree_isGThree ℚ⟩⟩

/-- The bracket of `F(4)` satisfies the super Jacobi identity on the homogeneous elements of
`sl(2) × so(7) × (k² ⊗ k⁸)`; this ties the constant `-3` to the spinor representation and the
pairing of two spinors. -/
theorem planeBracket_jacobi_of_fFour {i j k : ZMod 2} {x y z : PlaneSpace ℚ 7 8}
    (hx : x ∈ planeSubmodule ℚ (so (Fin 7) ℚ).toSubmodule 8)
    (hy : y ∈ planeSubmodule ℚ (so (Fin 7) ℚ).toSubmodule 8)
    (hz : z ∈ planeSubmodule ℚ (so (Fin 7) ℚ).toSubmodule 8)
    (hxi : x ∈ planePart ℚ 7 8 i) (hyj : y ∈ planePart ℚ 7 8 j) (hzk : z ∈ planePart ℚ 7 8 k) :
    (-1 : ℚ) ^ (k.val * i.val) • planeBracket spinorMatrix spinorPairing (-3) x
          (planeBracket spinorMatrix spinorPairing (-3) y z) +
        (-1 : ℚ) ^ (j.val * k.val) • planeBracket spinorMatrix spinorPairing (-3) z
          (planeBracket spinorMatrix spinorPairing (-3) x y) +
        (-1 : ℚ) ^ (i.val * j.val) • planeBracket spinorMatrix spinorPairing (-3) y
          (planeBracket spinorMatrix spinorPairing (-3) z x) = 0 :=
  (Submodule.mem_bot ℚ).1 ((fFour_isFFour ℚ).jacobi_mem hx hy hz hxi hyj hzk)

/-- The bracket of `G(3)` satisfies the super Jacobi identity on the homogeneous elements of
`sl(2) × G₂ × (k² ⊗ k⁷)`; this ties the constant `-4` to the pairing `D` of two imaginary
octonions. -/
theorem planeBracket_jacobi_of_gThree {i j k : ZMod 2} {x y z : PlaneSpace ℚ 7 7}
    (hx : x ∈ planeSubmodule ℚ (gTwoSubmodule ℚ) 7)
    (hy : y ∈ planeSubmodule ℚ (gTwoSubmodule ℚ) 7)
    (hz : z ∈ planeSubmodule ℚ (gTwoSubmodule ℚ) 7)
    (hxi : x ∈ planePart ℚ 7 7 i) (hyj : y ∈ planePart ℚ 7 7 j) (hzk : z ∈ planePart ℚ 7 7 k) :
    (-1 : ℚ) ^ (k.val * i.val) • planeBracket id octDerivation (-4) x
          (planeBracket id octDerivation (-4) y z) +
        (-1 : ℚ) ^ (j.val * k.val) • planeBracket id octDerivation (-4) z
          (planeBracket id octDerivation (-4) x y) +
        (-1 : ℚ) ^ (i.val * j.val) • planeBracket id octDerivation (-4) y
          (planeBracket id octDerivation (-4) z x) = 0 :=
  (Submodule.mem_bot ℚ).1 ((gThree_isGThree ℚ).jacobi_mem hx hy hz hxi hyj hzk)

/-- In `fFour` the bracket of the odd elements `e₁ ⊗ 1` and `e₂ ⊗ 1`, for the basis `e₁`, `e₂` of
the plane and the unit octonion `1`, is the diagonal matrix `diag(3, -3)` of `sl(2)`: the
constant of the odd bracket is `c = -3`. -/
theorem fFour_bracket_single :
    (fFour ℚ).bracket (0, (Pi.single 0 1, 0)) (0, (0, Pi.single 0 1)) =
      ((LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (3 : ℚ), 0), 0) := by
  have h0 : spinPair ℚ (Pi.single 0 1) (Pi.single 0 1) = 0 := by
    have h := spinPair_antisymm (F := ℚ) (Pi.single 0 1) (Pi.single 0 1)
    linear_combination (norm := module) (1 / 2 : ℚ) • h
  unfold fFour planeExtension
  rw [ofPairing_bracket]
  refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [planePair_apply, planeMoment_apply]
  · simp [planePair_apply, h0]
  · simp

/-- In `gThree` the bracket of the odd elements `e₁ ⊗ v` and `e₂ ⊗ v`, for the basis `e₁`, `e₂`
of the plane and the first imaginary unit `v`, is the diagonal matrix `diag(4, -4)` of `sl(2)`:
the constant of the odd bracket is `c = -4`. -/
theorem gThree_bracket_single :
    (gThree ℚ).bracket (0, (Pi.single 0 1, 0)) (0, (0, Pi.single 0 1)) =
      ((LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (4 : ℚ), 0), 0) := by
  have h0 : gTwoPair ℚ (Pi.single 0 1) (Pi.single 0 1) = 0 := by
    have h := gTwoPair_antisymm (F := ℚ) (Pi.single 0 1) (Pi.single 0 1)
    linear_combination (norm := module) (1 / 2 : ℚ) • h
  unfold gThree planeExtension
  rw [ofPairing_bracket]
  refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [planePair_apply, planeMoment_apply]
  · simp [planePair_apply, h0]
  · simp

/-- A Lie superalgebra with even part `sl(2) × so(7)` and odd part of dimension `16` is not `F(4)`
when its odd part brackets trivially: `F(4)` is simple. -/
theorem trivialExtension_not_isFFour :
    (trivialExtension ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × so (Fin 7) ℚ)
        (Fin 16 → ℚ)).EvenPartIs (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × so (Fin 7) ℚ) ∧
      Module.finrank ℚ ((trivialExtension ℚ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × so (Fin 7) ℚ) (Fin 16 → ℚ)).part 1) = 16 ∧
      ¬(trivialExtension ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × so (Fin 7) ℚ)
        (Fin 16 → ℚ)).IsFFour := by
  refine ⟨trivialExtension_evenPartIs _ _ _, ?_,
    fun h => trivialExtension_not_isSimple _ _ _ (isSimple_of_isFFour _ h).1⟩
  rw [trivialExtension_part_one, LinearMap.finrank_range_of_inj LinearMap.inr_injective]
  simp

/-- A Lie superalgebra with even part `sl(2) × G₂` and odd part of dimension `14` is not `G(3)`
when its odd part brackets trivially: `G(3)` is simple. -/
theorem trivialExtension_not_isGThree :
    (trivialExtension ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × gTwo ℚ)
        (Fin 14 → ℚ)).EvenPartIs (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × gTwo ℚ) ∧
      Module.finrank ℚ ((trivialExtension ℚ
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × gTwo ℚ) (Fin 14 → ℚ)).part 1) = 14 ∧
      ¬(trivialExtension ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ × gTwo ℚ)
        (Fin 14 → ℚ)).IsGThree := by
  refine ⟨trivialExtension_evenPartIs _ _ _, ?_,
    fun h => trivialExtension_not_isSimple _ _ _ (isSimple_of_isGThree _ h).1⟩
  rw [trivialExtension_part_one, LinearMap.finrank_range_of_inj LinearMap.inr_injective]
  simp

/-- A Lie superalgebra whose odd part is zero is neither `F(4)` nor `G(3)`. -/
theorem not_isFFour_of_part_one_eq_bot (g : LieSuperalgebraB K L) (h : g.part 1 = ⊥) :
    ¬g.IsFFour ∧ ¬g.IsGThree := by
  constructor
  · intro hF
    have h16 := (isSimple_of_isFFour g hF).2.2
    rw [h] at h16
    simp at h16
  · intro hG
    have h14 := (isSimple_of_isGThree g hG).2.2
    rw [h] at h14
    simp at h14

/-- `gl(1|1)` is neither `F(4)` nor `G(3)`. -/
theorem gl11_not_isFFour : ¬gl11.IsFFour ∧ ¬gl11.IsGThree :=
  ⟨fun h => gl11_not_isSimple (isSimple_of_isFFour _ h).1,
    fun h => gl11_not_isSimple (isSimple_of_isGThree _ h).1⟩

/-- `osp(1|2)` is simple but neither `F(4)` nor `G(3)`: its odd part is too small. -/
theorem osp12_not_isFFour : ¬osp12.IsFFour ∧ ¬osp12.IsGThree := by
  have h5 : Module.finrank ℚ (osp12.part 1) ≤ 5 := by
    have h := Submodule.finrank_le (osp12.part 1)
    simpa using h
  constructor
  · intro h
    rw [(isSimple_of_isFFour _ h).2.2] at h5
    omega
  · intro h
    rw [(isSimple_of_isGThree _ h).2.2] at h5
    omega

/-- In characteristic zero `F(4)` is a metrized Lie superalgebra: on `fFour` the form
`4 tr(A A') - 3 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`, for elements `(A, X, s₁, s₂)` and
`(A', X', t₁, t₂)` of `sl(2) × so(7) × (k² ⊗ S)`, is non-degenerate, even, supersymmetric and
invariant. -/
theorem exists_isMetrized_fFour :
    ∃ B : LinearMap.BilinForm K
        ((LieAlgebra.SpecialLinear.sl (Fin 2) K × so (Fin 7) K) × ((Fin 8 → K) × (Fin 8 → K))),
      (fFour K).IsFFour ∧ (fFour K).IsMetrized B ∧ ∀ x y, B x y =
        4 * Matrix.trace ((x.1.1 : Matrix (Fin 2) (Fin 2) K) * (y.1.1 : Matrix (Fin 2) (Fin 2) K)) -
          3 * Matrix.trace
            ((x.1.2 : Matrix (Fin 7) (Fin 7) K) * (y.1.2 : Matrix (Fin 7) (Fin 7) K)) +
          24 * (x.2.1 ⬝ᵥ y.2.2 - x.2.2 ⬝ᵥ y.2.1) :=
  ⟨_, fFour_isFFour K, _root_.LieSuperalgebraB.fFour_isMetrized, fun x y => by
    simp only [pairingForm_apply, planeEvenForm_apply, planeOddForm_apply, traceFormOn_apply,
      dotProductBilin_apply_apply]
    ring⟩

/-- In characteristic zero `G(3)` is a metrized Lie superalgebra: on `gThree` the form
`3 tr(A A') - 2 tr(X X') + 24 (⟨s₁, t₂⟩ - ⟨s₂, t₁⟩)`, for elements `(A, X, s₁, s₂)` and
`(A', X', t₁, t₂)` of `sl(2) × G₂ × (k² ⊗ V)`, is non-degenerate, even, supersymmetric and
invariant. -/
theorem exists_isMetrized_gThree :
    ∃ B : LinearMap.BilinForm K
        ((LieAlgebra.SpecialLinear.sl (Fin 2) K × gTwo K) × ((Fin 7 → K) × (Fin 7 → K))),
      (gThree K).IsGThree ∧ (gThree K).IsMetrized B ∧ ∀ x y, B x y =
        3 * Matrix.trace ((x.1.1 : Matrix (Fin 2) (Fin 2) K) * (y.1.1 : Matrix (Fin 2) (Fin 2) K)) -
          2 * Matrix.trace
            ((x.1.2 : Matrix (Fin 7) (Fin 7) K) * (y.1.2 : Matrix (Fin 7) (Fin 7) K)) +
          24 * (x.2.1 ⬝ᵥ y.2.2 - x.2.2 ⬝ᵥ y.2.1) :=
  ⟨_, gThree_isGThree K, _root_.LieSuperalgebraB.gThree_isMetrized, fun x y => by
    simp only [pairingForm_apply, planeEvenForm_apply, planeOddForm_apply, traceFormOn_apply,
      dotProductBilin_apply_apply]
    ring⟩

end FFourGThree

end Exceptional

/-! ### The families and the data of their definitions -/

section Families

/-- Two Lie superalgebras that are subquotients of the same data are isomorphic, so that each of
the six families `sl(m|n)`, `psl(n|n)`, `osp(m|n)`, `D(2,1;α)`, `F(4)` and `G(3)` contains both of
them or neither: the families are classes of isomorphism. -/
theorem isIsomorphic_and_iff_of_isSubquotientOf {K : Type*} [Field K] {L L' M : Type*}
    [AddCommGroup L] [Module K L] [AddCommGroup L'] [Module K L'] [AddCommGroup M] [Module K M]
    {g : LieSuperalgebraB K L} {g' : LieSuperalgebraB K L'} {p : ZMod 2 → Submodule K M}
    {b : M → M → M} {S Z : Submodule K M} (h : g.IsSubquotientOf p b S Z)
    (h' : g'.IsSubquotientOf p b S Z) :
    g.IsIsomorphic g' ∧ (∀ m n, g.IsSl m n ↔ g'.IsSl m n) ∧ (∀ n, g.IsPsl n ↔ g'.IsPsl n) ∧
      (∀ m n, g.IsOsp m n ↔ g'.IsOsp m n) ∧ (∀ α, g.IsDTwoOneAlpha α ↔ g'.IsDTwoOneAlpha α) ∧
      (g.IsFFour ↔ g'.IsFFour) ∧ (g.IsGThree ↔ g'.IsGThree) := by
  have e := h.isIsomorphic h'
  have e' := h'.isIsomorphic h
  exact ⟨e, fun m n => ⟨fun hs => IsSubquotientOf.of_isIsomorphic hs e,
      fun hs => IsSubquotientOf.of_isIsomorphic hs e'⟩,
    fun n => ⟨fun hs => IsSubquotientOf.of_isIsomorphic hs e,
      fun hs => IsSubquotientOf.of_isIsomorphic hs e'⟩,
    fun m n => ⟨fun hs => hs.of_isIsomorphic e, fun hs => hs.of_isIsomorphic e'⟩,
    fun α => ⟨fun hs => IsSubquotientOf.of_isIsomorphic hs e,
      fun hs => IsSubquotientOf.of_isIsomorphic hs e'⟩,
    ⟨fun hs => IsSubquotientOf.of_isIsomorphic hs e,
      fun hs => IsSubquotientOf.of_isIsomorphic hs e'⟩,
    ⟨fun hs => IsSubquotientOf.of_isIsomorphic hs e,
      fun hs => IsSubquotientOf.of_isIsomorphic hs e'⟩⟩

end Families

/-! ### Basic simple and semisimple Lie superalgebras -/

section BasicSimple

variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {L : Type v} [AddCommGroup L]
  [Module K L]

/-- A basic simple Lie superalgebra is simple and finite-dimensional. -/
theorem isSimple_of_isBasicSimple (g : LieSuperalgebraB K L) (h : g.IsBasicSimple) :
    g.IsSimple ∧ Module.Finite K L :=
  ⟨h.2.1, h.1⟩

/-- A Lie algebra is basic simple as a Lie superalgebra exactly when it is a finite-dimensional
simple Lie algebra. -/
theorem ofLie_isBasicSimple_iff (K : Type u) (L : Type v) [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing L] [LieAlgebra K L] :
    (ofLie K L).IsBasicSimple ↔ Module.Finite K L ∧ LieAlgebra.IsSimple K L :=
  ⟨fun h => ⟨h.1, (ofLie_isSimple_iff K L).1 h.2.1⟩,
    fun h => ⟨h.1, (ofLie_isSimple_iff K L).2 h.2, Or.inl (ofLie_part_one K L)⟩⟩

/-- A basic simple Lie superalgebra is a direct sum of basic simple ones, with one summand. -/
theorem isBasicSemisimple_of_isBasicSimple (g : LieSuperalgebraB K L) (h : g.IsBasicSimple) :
    g.IsBasicSemisimple := by
  refine ⟨0, fun _ => L, fun _ => inferInstance, fun _ => inferInstance, fun _ => g, fun _ => h,
    (LinearEquiv.funUnique (Fin 1) K L).symm, fun i x hx => ?_, fun x y => ?_⟩
  · exact (mem_pi_part (fun _ : Fin 1 => g) i _).2 fun k => by simpa using hx
  · funext k
    simp [pi_bracket_apply]

/-- A direct sum of basic simple Lie superalgebras is a direct sum of simple ones. -/
theorem isDirectSumOfSimple_of_isBasicSemisimple (g : LieSuperalgebraB K L)
    (h : g.IsBasicSemisimple) : g.IsDirectSumOfSimple := by
  obtain ⟨n, V, i1, i2, s, hs, hiso⟩ := h
  exact ⟨n, V, i1, i2, s, fun k => (hs k).2.1, hiso⟩

/-- A direct sum of basic simple Lie superalgebras is finite-dimensional. -/
theorem finite_of_isBasicSemisimple (g : LieSuperalgebraB K L) (h : g.IsBasicSemisimple) :
    Module.Finite K L := by
  obtain ⟨n, V, i1, i2, s, hs, e, -, -⟩ := h
  have : ∀ k, Module.Finite K (V k) := fun k => (hs k).1
  exact Module.Finite.equiv e.symm

/-- A direct sum of basic simple Lie superalgebras has a nonzero bracket: the family of summands
is not empty and each summand is simple. -/
theorem exists_bracket_ne_zero_of_isBasicSemisimple (g : LieSuperalgebraB K L)
    (h : g.IsBasicSemisimple) : ∃ x y : L, g.bracket x y ≠ 0 :=
  IsDirectSumOfSimple.exists_bracket_ne_zero g (isDirectSumOfSimple_of_isBasicSemisimple g h)

/-- The zero Lie superalgebra is not a direct sum of basic simple Lie superalgebras. -/
theorem not_isBasicSemisimple_of_subsingleton [Subsingleton L] (g : LieSuperalgebraB K L) :
    ¬g.IsBasicSemisimple := fun h => by
  obtain ⟨x, y, hxy⟩ := exists_bracket_ne_zero_of_isBasicSemisimple g h
  exact hxy (Subsingleton.elim _ _)

/-- The zero Lie superalgebra and the direct sums of basic simple ones are together the direct sums
of the finite, possibly empty, families of basic simple Lie superalgebras. -/
theorem subsingleton_or_isBasicSemisimple_iff (g : LieSuperalgebraB K L) :
    Subsingleton L ∨ g.IsBasicSemisimple ↔
      ∃ (n : ℕ) (V : Fin n → Type v) (_ : ∀ k, AddCommGroup (V k)) (_ : ∀ k, Module K (V k))
        (s : ∀ k, LieSuperalgebraB K (V k)), (∀ k, (s k).IsBasicSimple) ∧ g.IsIsomorphic (pi s) :=
  (FurtherNotions.exists_isIsomorphic_pi_isBasicSimple_iff g).symm

/-- The general linear Lie superalgebra `gl(V)` of a nonzero super vector space `V`, for instance
`gl(1|1)`, is neither basic simple nor a direct sum of basic simple Lie superalgebras: the
identity matrix is central. -/
theorem gl_not_isBasicSemisimple {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ε : ι → ZMod 2) :
    ¬(gl (R := K) ε).IsBasicSimple ∧ ¬(gl (R := K) ε).IsBasicSemisimple := by
  have key : ¬(gl (R := K) ε).IsBasicSemisimple := fun h => by
    have h1 := IsDirectSumOfSimple.eq_zero_of_bracket_eq_zero _
      (isDirectSumOfSimple_of_isBasicSemisimple _ h) (1 : Matrix ι ι K)
      (fun x => LieSuper.superCommutator_one_right _ x) (Or.inl (one_mem_parityPart ε))
    exact one_ne_zero h1
  exact ⟨fun h => key (isBasicSemisimple_of_isBasicSimple _ h), key⟩

variable (K) in
/-- `F(4)` is basic simple, and hence a direct sum of basic simple Lie superalgebras. -/
theorem fFour_isBasicSimple : (fFour K).IsBasicSimple ∧ (fFour K).IsBasicSemisimple := by
  have h : (fFour K).IsBasicSimple :=
    ⟨inferInstance, fFour_isSimple K,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fFour_isFFour K))))))⟩
  exact ⟨h, isBasicSemisimple_of_isBasicSimple _ h⟩

variable (K) in
/-- `G(3)` is basic simple, and hence a direct sum of basic simple Lie superalgebras. -/
theorem gThree_isBasicSimple : (gThree K).IsBasicSimple ∧ (gThree K).IsBasicSemisimple := by
  have h : (gThree K).IsBasicSimple :=
    ⟨inferInstance, gThree_isSimple K,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gThree_isGThree K))))))⟩
  exact ⟨h, isBasicSemisimple_of_isBasicSimple _ h⟩

variable (K) in
/-- `sl(m|n)` is basic simple for `m ≠ n` and `m + n ≥ 2`, and hence a direct sum of basic simple
Lie superalgebras. -/
theorem sl_isBasicSimple (m n : ℕ) (hmn : m ≠ n) (h2 : 2 ≤ m + n) :
    (sl K m n).IsBasicSimple ∧ (sl K m n).IsBasicSemisimple := by
  have h : (sl K m n).IsBasicSimple :=
    ⟨inferInstance, (sl_isSimple_iff K m n).2 ⟨hmn, h2⟩, Or.inr (Or.inl ⟨m, n, hmn, sl_isSl K m n⟩)⟩
  exact ⟨h, isBasicSemisimple_of_isBasicSimple _ h⟩

variable (K) in
/-- `sl(2|1)` is basic simple, and it is not a Lie algebra: its odd part is not zero. -/
theorem sl_two_one_isBasicSimple : (sl K 2 1).IsBasicSimple ∧ (sl K 2 1).part 1 ≠ ⊥ := by
  refine ⟨(sl_isBasicSimple K 2 1 (by decide) (by decide)).1, fun h1 => ?_⟩
  have hS : single (Sum.inl 0 : Fin 2 ⊕ Fin 1) (Sum.inr 0) (1 : K) ∈
      LinearMap.ker (supertrace (R := K) (blockParity (Fin 2) (Fin 1))) :=
    single_mem_ker_supertrace _ (by simp)
  have hq : (⟨_, hS⟩ : LinearMap.ker (supertrace (R := K) (blockParity (Fin 2) (Fin 1)))) ∈
      (sl K 2 1).part 1 :=
    single_mem_parityPart (blockParity (Fin 2) (Fin 1)) (Sum.inl 0) (Sum.inr 0)
  rw [h1, Submodule.mem_bot] at hq
  have h3 := congrFun (congrFun (congrArg Subtype.val hq) (Sum.inl 0)) (Sum.inr 0)
  simp at h3

variable (K) in
/-- `psl(n|n)` is basic simple for `n ≥ 2`, hence a direct sum of basic simple Lie
superalgebras, and it is not a Lie algebra: its odd part is not zero. -/
theorem psl_isBasicSimple (n : ℕ) (hn : 2 ≤ n) :
    (psl K n (by omega)).IsBasicSimple ∧ (psl K n (by omega)).IsBasicSemisimple ∧
      (psl K n (by omega)).part 1 ≠ ⊥ := by
  have h : (psl K n (by omega)).IsBasicSimple :=
    ⟨inferInstance, (psl_isSimple_iff K n (by omega)).2 hn,
      Or.inr (Or.inr (Or.inl ⟨n, psl_isPsl K n (by omega)⟩))⟩
  refine ⟨h, isBasicSemisimple_of_isBasicSimple _ h, fun h1 => ?_⟩
  have hne : (Sum.inl ⟨0, by omega⟩ : Fin n ⊕ Fin n) ≠ Sum.inr ⟨0, by omega⟩ := by simp
  have hq : (⟨single (Sum.inl ⟨0, by omega⟩) (Sum.inr ⟨0, by omega⟩) (1 : K),
      single_mem_ker_supertrace _ hne, single_mem_ker_trace hne⟩ :
        (LinearMap.ker (supertrace (R := K) (blockParity (Fin n) (Fin n))) ⊓
          LinearMap.ker (Matrix.traceLinearMap (Fin n ⊕ Fin n) K K) :
            Submodule K (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K))) ∈
      (psl K n (by omega)).part 1 :=
    single_mem_parityPart (blockParity (Fin n) (Fin n)) (Sum.inl ⟨0, by omega⟩)
      (Sum.inr ⟨0, by omega⟩)
  rw [h1, Submodule.mem_bot] at hq
  have h3 := congrFun (congrFun (congrArg Subtype.val hq) (Sum.inl ⟨0, by omega⟩))
    (Sum.inr ⟨0, by omega⟩)
  simp at h3

/-- `D(2,1;α)` is basic simple for `α ≠ 0`, `α ≠ -1`, and hence a direct sum of basic simple Lie
superalgebras. -/
theorem dTwoOneAlpha_isBasicSimple (α : K) (h0 : α ≠ 0) (h1 : α ≠ -1) :
    (dTwoOneAlpha α).IsBasicSimple ∧ (dTwoOneAlpha α).IsBasicSemisimple := by
  have h : (dTwoOneAlpha α).IsBasicSimple :=
    ⟨inferInstance,
      dTwoOne_isSimple two_ne_zero (1 + α) (-1) (-α) (by ring)
        (fun h => h1 (by linear_combination h)) (by simp) (neg_ne_zero.2 h0),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, h0, h1, dTwoOneAlpha_isDTwoOneAlpha α⟩))))⟩
  exact ⟨h, isBasicSemisimple_of_isBasicSimple _ h⟩

/-- For `α ≠ 0`, `α ≠ -1` the basic simple Lie superalgebra `D(2,1;α)` is metrized: it carries
a nondegenerate even supersymmetric invariant bilinear form, namely `α`, `-α (1 + α)` and
`-(1 + α)` times the trace form on the three copies of `sl(2)` and `-2 α (1 + α)` times the
product of the three symplectic forms on the odd part. -/
theorem exists_isMetrized_dTwoOneAlpha (α : K) (h0 : α ≠ 0) (h1 : α ≠ -1) :
    ∃ B : LinearMap.BilinForm K (dTwoOneSubmodule K),
      (dTwoOneAlpha α).IsBasicSimple ∧ (dTwoOneAlpha α).IsDTwoOneAlpha α ∧
        (dTwoOneAlpha α).IsMetrized B :=
  ⟨dTwoOneForm (1 + α) (-1) (-α), (dTwoOneAlpha_isBasicSimple α h0 h1).1,
    dTwoOneAlpha_isDTwoOneAlpha α,
    dTwoOne_isMetrized two_ne_zero (1 + α) (-1) (-α) (by ring)
      (fun h => h1 (by linear_combination h)) (by simp) (neg_ne_zero.2 h0)⟩

omit [IsAlgClosed K] [CharZero K] in
/-- The direct sum of two copies of a Lie superalgebra on a nonzero space is not simple: the
first summand is a proper nonzero ideal. -/
theorem pi_two_not_isSimple (g : LieSuperalgebraB K L) {x : L} (hx : x ≠ 0) :
    ¬(pi fun _ : Fin 2 => g).IsSimple := by
  intro h
  rcases h.2 _ (isIdeal_range_single (fun _ : Fin 2 => g) 0) with h0 | h1
  · have hmem : (Pi.single 0 x : Fin 2 → L) ∈ (⊥ : Submodule K (Fin 2 → L)) := by
      rw [← h0]
      exact ⟨x, rfl⟩
    have h00 := congrFun ((Submodule.mem_bot K).1 hmem) 0
    simp at h00
    exact hx h00
  · have hmem : (Pi.single 1 x : Fin 2 → L) ∈
        LinearMap.range (LinearMap.single K (fun _ : Fin 2 => L) 0) := by
      rw [h1]
      exact Submodule.mem_top
    obtain ⟨y, hy⟩ := hmem
    have h10 := congrFun hy 1
    simp at h10
    exact hx h10.symm

/-- The direct sum of two copies of a basic simple Lie superalgebra is a direct sum of basic
simple Lie superalgebras, and it is not basic simple. -/
theorem pi_two_isBasicSemisimple (g : LieSuperalgebraB K L) (h : g.IsBasicSimple) :
    (pi fun _ : Fin 2 => g).IsBasicSemisimple ∧ ¬(pi fun _ : Fin 2 => g).IsBasicSimple := by
  refine ⟨⟨1, fun _ => L, fun _ => inferInstance, fun _ => inferInstance, fun _ => g,
    fun _ => h, isIsomorphic_refl _⟩, fun h2 => ?_⟩
  obtain ⟨x, y, hxy⟩ := h.2.1.1
  refine pi_two_not_isSimple g (x := x) (fun hx => hxy ?_) h2.2.1
  rw [hx, map_zero, LinearMap.zero_apply]

variable (K) in
/-- `osp(1|2)` is basic simple, and it is not a Lie algebra: its odd part is not zero. -/
theorem osp12Over_isBasicSimple :
    (osp12Over K).IsBasicSimple ∧ (osp12Over K).part 1 ≠ ⊥ :=
  ⟨⟨inferInstance, osp12Over_isSimple K,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, osp12Over_isOsp K⟩)))⟩, osp12Over_part_one_ne_bot K⟩

variable (K) in
/-- The direct sum of `osp(1|2)` and the abelian Lie superalgebra on the same super vector space
is not a direct sum of basic simple Lie superalgebras, although its first summand is basic
simple: the second summand is central. -/
theorem pi_osp12Over_abelian_not_isBasicSemisimple :
    (osp12Over K).IsBasicSimple ∧
      ¬(pi ![osp12Over K, abelian (osp12Over K).part (osp12Over K).isCompl]).IsBasicSemisimple := by
  refine ⟨(osp12Over_isBasicSimple K).1, fun h => ?_⟩
  have hz := IsDirectSumOfSimple.eq_zero_of_bracket_eq_zero _
    (isDirectSumOfSimple_of_isBasicSemisimple _ h) (Pi.single 1 ![1, 0, 0, 0, 0]) (fun x => ?_)
    (Or.inl fun k _ => ?_)
  · have h10 := congrFun (congrFun hz 1) 0
    simp at h10
  · funext k
    rw [pi_bracket_apply]
    fin_cases k
    · simp
    · rfl
  · fin_cases k
    · simp
    · exact (mem_osp12Over_part _).1.2 ⟨rfl, rfl⟩

variable (K) in
/-- `osp(1|2) ⊕ osp(1|2)` is a direct sum of basic simple Lie superalgebras, and it is not basic
simple. -/
theorem pi_osp12Over_isBasicSemisimple :
    (pi fun _ : Fin 2 => osp12Over K).IsBasicSemisimple ∧
      ¬(pi fun _ : Fin 2 => osp12Over K).IsBasicSimple :=
  pi_two_isBasicSemisimple _ (osp12Over_isBasicSimple K).1

/-- The dimension of a basic simple Lie superalgebra that is not a Lie algebra is
`(m + n)² - 1` with `m ≠ n`, as for `sl(m|n)`, or `(2n)² - 2` with `n ≥ 1`, as for `psl(n|n)`, or
`m (m - 1) / 2 + n (2n + 1) + 2 m n` with `m, n ≥ 1`, as for `osp(m|2n)`, or `17`, as for
`D(2,1;α)`, or `40`, as for `F(4)`, or `31`, as for `G(3)`. -/
theorem finrank_of_isBasicSimple (g : LieSuperalgebraB K L) (h : g.IsBasicSimple)
    (hodd : g.part 1 ≠ ⊥) :
    (∃ m n : ℕ, m ≠ n ∧ Module.finrank K L + 1 = (m + n) ^ 2) ∨
      (∃ n : ℕ, 0 < n ∧ Module.finrank K L + 2 = (n + n) ^ 2) ∨
      (∃ m n : ℕ, 0 < m ∧ 0 < n ∧
        Module.finrank K L = m * (m - 1) / 2 + n * (2 * n + 1) + 2 * m * n) ∨
      Module.finrank K L = 17 ∨ Module.finrank K L = 40 ∨ Module.finrank K L = 31 := by
  obtain ⟨-, -, h⟩ := h
  rcases h with h | ⟨m, n, hmn, h⟩ | ⟨n, h⟩ | ⟨m, n, h⟩ | ⟨α, -, -, h⟩ | h | h
  · exact absurd h hodd
  · exact Or.inl ⟨m, n, hmn, finrank_of_isSl g m n (by omega) h⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exfalso
      obtain ⟨-, -, φ, hφs, -, -, -⟩ := h
      refine hodd ((Submodule.eq_bot_iff _).2 fun y _ => ?_)
      obtain ⟨x, rfl⟩ := hφs y
      have hx : x = 0 := Subtype.ext (by
        ext a
        rcases a with a | a <;> exact a.elim0)
      rw [hx, map_zero]
    · exact Or.inr (Or.inl ⟨n, hpos, finrank_of_isPsl g n hpos h⟩)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd ((part_one_eq_bot_of_isOsp g m 0).1 h) hodd
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd ((part_one_eq_bot_of_isOsp g 0 (2 * n)).2 h) hodd
    exact Or.inr (Or.inr (Or.inl ⟨m, n, hm, hn, finrank_of_isOsp g m n h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (finrank_of_isDTwoOneAlpha g α h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (finrank_of_isFFour g h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (finrank_of_isGThree g h)))))

/-- No basic simple Lie superalgebra that is not a Lie algebra has dimension `10` or `16`. -/
theorem finrank_ne_of_isBasicSimple (g : LieSuperalgebraB K L) (h : g.IsBasicSimple)
    (hodd : g.part 1 ≠ ⊥) : Module.finrank K L ≠ 10 ∧ Module.finrank K L ≠ 16 := by
  have key : ∀ d : ℕ, d = 10 ∨ d = 16 → Module.finrank K L ≠ d := by
    intro d hd hfin
    have hlist := finrank_of_isBasicSimple g h hodd
    rw [hfin] at hlist
    rcases hlist with ⟨m, n, -, h1⟩ | ⟨n, -, h1⟩ | ⟨m, n, hm, hn, h1⟩ | h1 | h1 | h1
    · have hs : m + n ≤ 4 := by
        by_contra hc
        have : 5 ^ 2 ≤ (m + n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      generalize m + n = s at h1 hs
      interval_cases s <;> omega
    · have hs : n + n ≤ 4 := by
        by_contra hc
        have : 5 ^ 2 ≤ (n + n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      generalize n + n = s at h1 hs
      interval_cases s <;> omega
    · have hn2 : n ≤ 2 := by
        by_contra hc
        have : 3 * (2 * 3 + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hm8 : m ≤ 8 := by
        have : 2 * m * 1 ≤ 2 * m * n := Nat.mul_le_mul le_rfl hn
        omega
      interval_cases n <;> interval_cases m <;> norm_num at h1 <;> omega
    · omega
    · omega
    · omega
  exact ⟨key 10 (Or.inl rfl), key 16 (Or.inr rfl)⟩

/-- Being basic simple is invariant under isomorphism. -/
theorem isBasicSimple_of_isIsomorphic {L' : Type*} [AddCommGroup L'] [Module K L']
    (g : LieSuperalgebraB K L) (g' : LieSuperalgebraB K L') (hiso : g.IsIsomorphic g')
    (h : g.IsBasicSimple) : g'.IsBasicSimple := by
  obtain ⟨hfin, hs, hlist⟩ := h
  have hsymm := IsIsomorphic.symm hiso
  refine ⟨?_, IsIsomorphic.isSimple hsymm hs, ?_⟩
  · obtain ⟨e, -, -⟩ := hiso
    exact Module.Finite.equiv e
  · rcases hlist with h | ⟨m, n, hmn, h⟩ | ⟨n, h⟩ | ⟨m, n, h⟩ | ⟨α, h0, h1, h⟩ | h | h
    · left
      obtain ⟨e, he, -⟩ := hsymm
      refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      have hy' := he 1 y hy
      rw [h, Submodule.mem_bot] at hy'
      exact e.map_eq_zero_iff.1 hy'
    · exact Or.inr (Or.inl ⟨m, n, hmn, IsSubquotientOf.of_isIsomorphic h hiso⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, IsSubquotientOf.of_isIsomorphic h hiso⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, n, IsOsp.of_isIsomorphic h hiso⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨α, h0, h1, IsSubquotientOf.of_isIsomorphic h hiso⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (IsSubquotientOf.of_isIsomorphic h hiso))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (IsSubquotientOf.of_isIsomorphic h hiso))))))

/-- A Lie superalgebra is basic simple exactly when it is simple and a direct sum of basic simple
Lie superalgebras: a direct sum that is simple has one summand. -/
theorem isBasicSimple_iff_isSimple_and_isBasicSemisimple (g : LieSuperalgebraB K L) :
    g.IsBasicSimple ↔ g.IsSimple ∧ g.IsBasicSemisimple := by
  refine ⟨fun h => ⟨h.2.1, isBasicSemisimple_of_isBasicSimple g h⟩, fun ⟨hs, h⟩ => ?_⟩
  classical
  obtain ⟨n, V, i1, i2, s, hbs, hiso⟩ := h
  have hpi : (pi s).IsSimple := IsIsomorphic.isSimple (IsIsomorphic.symm hiso) hs
  obtain ⟨x, y, hxy⟩ := (hbs 0).2.1.1
  have hx : x ≠ 0 := fun hx => hxy (by rw [hx, map_zero, LinearMap.zero_apply])
  have htop : LinearMap.range (LinearMap.single K V 0) = ⊤ := by
    rcases hpi.2 _ (isIdeal_range_single s 0) with h0 | h1
    · exfalso
      have hmem : (Pi.single 0 x : ∀ k, V k) ∈ (⊥ : Submodule K (∀ k, V k)) := by
        rw [← h0]
        exact ⟨x, rfl⟩
      have h00 := congrFun ((Submodule.mem_bot K).1 hmem) 0
      rw [Pi.single_eq_same] at h00
      exact hx h00
    · exact h1
  have hmem : ∀ a : ∀ k, V k, ∃ z : V 0, Pi.single 0 z = a := fun a => by
    have ha : a ∈ LinearMap.range (LinearMap.single K V 0) := by
      rw [htop]
      exact Submodule.mem_top
    exact ha
  have hbij : Function.Bijective (LinearMap.proj (R := K) (φ := V) 0) := by
    constructor
    · intro a b hab
      obtain ⟨z, rfl⟩ := hmem a
      obtain ⟨w, rfl⟩ := hmem b
      have hzw : z = w := by simpa using hab
      rw [hzw]
    · intro z
      exact ⟨Pi.single 0 z, by simp⟩
  have hproj : (pi s).IsIsomorphic (s 0) :=
    ⟨LinearEquiv.ofBijective (LinearMap.proj 0) hbij,
      fun i a ha => (mem_pi_part s i a).1 ha 0, fun a b => pi_bracket_apply s a b 0⟩
  exact isBasicSimple_of_isIsomorphic (s 0) g (IsIsomorphic.symm (IsIsomorphic.trans hiso hproj))
    (hbs 0)

variable (K) in
/-- A simple Lie superalgebra that is not basic simple: the queer Lie superalgebra `psq(3)`,
written `Q(2)` in Kac's list of the classical Lie superalgebras.  On the pairs `(A, B)` of
`3 × 3` matrices of trace zero, `A` being even and `B` odd, the bracket
`[(A, B), (A', B')] = ([A, A'] + B B' + B' B - (2/3) tr(B B') 1, [A, B'] + [B, A'])`
gives a Lie superalgebra of dimension `16`; it is simple, and it is neither basic simple nor a
direct sum of basic simple Lie superalgebras. -/
theorem exists_isSimple_not_isBasicSimple :
    ∃ g : LieSuperalgebraB K
        (LieAlgebra.SpecialLinear.sl (Fin 3) K × LieAlgebra.SpecialLinear.sl (Fin 3) K),
      (∀ x, x ∈ g.part 0 ↔ x.2 = 0) ∧ (∀ x, x ∈ g.part 1 ↔ x.1 = 0) ∧
      (∀ x y, ((g.bracket x y).1 : Matrix (Fin 3) (Fin 3) K) =
          x.1.1 * y.1.1 - y.1.1 * x.1.1 + (x.2.1 * y.2.1 + y.2.1 * x.2.1) -
            ((2 / 3 : K) * Matrix.trace (x.2.1 * y.2.1)) • (1 : Matrix (Fin 3) (Fin 3) K) ∧
        ((g.bracket x y).2 : Matrix (Fin 3) (Fin 3) K) =
          x.1.1 * y.2.1 - y.2.1 * x.1.1 + (x.2.1 * y.1.1 - y.1.1 * x.2.1)) ∧
      Module.finrank K
        (LieAlgebra.SpecialLinear.sl (Fin 3) K × LieAlgebra.SpecialLinear.sl (Fin 3) K) = 16 ∧
      g.IsSimple ∧ ¬g.IsBasicSimple ∧ ¬g.IsBasicSemisimple := by
  have hnot : ¬(psq K).IsBasicSimple := fun h =>
    (finrank_ne_of_isBasicSimple _ h (psq_part_one_ne_bot K)).2 (finrank_psq K)
  refine ⟨psq K, fun x => mem_psq_part_zero K, fun x => mem_psq_part_one K, fun x y => ⟨?_, ?_⟩,
    finrank_psq K, psq_isSimple K, hnot, fun h =>
      hnot ((isBasicSimple_iff_isSimple_and_isBasicSemisimple _).2 ⟨psq_isSimple K, h⟩)⟩
  · rw [psq_bracket]
    simp only [AddMemClass.coe_add, LieAlgebra.SpecialLinear.sl_bracket, psqPairing_coe]
    abel
  · rw [psq_bracket]
    simp only [AddSubgroupClass.coe_sub, LieAlgebra.SpecialLinear.sl_bracket]
    abel

end BasicSimple

end LieSuperalgebraB.ClassicalSanity
