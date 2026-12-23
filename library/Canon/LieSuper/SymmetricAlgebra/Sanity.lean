/-
Tests for the symmetric algebra of a Lie superalgebra, the symmetrization map and the invariants.
-/
import Canon.LieSuper.SymmetricAlgebra
import Canon.LieSuper.Basic.Sanity
import Canon.Lemmas.LieSuper.SymmetricAlgebra
import Canon.Lemmas.LieSuper.SmallExamples
import Canon.Lemmas.LieSuper.PBW.Coalgebra
import Canon.Lemmas.LieSuper.SymmetrizationEquivariance

/-!
# Tests for the symmetric algebra, the symmetrization map and the invariants

* The symmetric algebra: homogeneous elements commute up to the Koszul sign, odd elements square
  to zero, `g` embeds in `S(g)`; for a purely even `g` the algebra is commutative and is the
  symmetric algebra of Mathlib, for a purely odd `g` it is the exterior algebra; on the odd plane
  `e₁ e₂ = -e₂ e₁`; on the super line with an even `h` and an odd `q` the monomials `hⁿ q` are
  not zero, `q² = 0` and `h q = q h`.
* The symmetrization map: `χ 1 = 1`, `χ x = x`, `χ (x y) = (x y ± y x) / 2`, `χ (xⁿ) = xⁿ` for
  even `x`; a product of `n` even elements goes to the average of their products in `U(g)` over
  all `n!` orders; on the rotation algebra `χ` is not multiplicative; for a purely even `g` it
  is a map of `g`-modules, `χ (x · u) = x χ(u) - χ(u) x`, and sends invariants into the centre
  of `U(g)`, so that `e₀² + e₁² + e₂²` is central in the enveloping algebra of the rotation
  algebra; it is not multiplicative on the invariants: for the Casimir element `C` of the
  rotation algebra `χ (C²) = χ (C)² + χ (C) / 3`; for every Lie superalgebra it is a map of
  coalgebras, `Δ (χ u) = (χ ⊗ χ) (Δ u)` and `ε (χ u) = ε u`, and a map of `g`-modules in the
  graded sense, `χ (x · u) = x χ(u) - (-1)^(|x| |u|) χ(u) x` for homogeneous `x` and `u`, which
  sends the even invariants into the centre of `U(g)`.
* The adjoint action and the invariants: a homogeneous `x ∈ g` of degree `p` acts by a derivation
  in the graded sense, `x · (a b) = (x · a) b + (-1)^(|x| |a|) a (x · b)`, which raises the degree
  by `p`; the invariants are closed under products and form a subalgebra; the unit and the
  Casimir element `e₀² + e₁² + e₂²` of the rotation algebra are invariant, a basis vector is
  not; on the twisted super line the odd basis vector `q` acts by `q · h = -q` and
  `q · h² = -2 h q`, and neither basis vector is invariant; on `gl(1|1)` the odd element `Q₊`
  acts by `Q₊ · (G Q₋) = G H - Q₊ Q₋`, and the quadratic Casimir element
  `H G + G H - Q₊ Q₋ + Q₋ Q₊` is invariant; for a zero bracket everything is invariant.
-/

namespace LieSuper.SymmetricAlgebraSanity

open LieSuper.UniversalEnveloping LieSuperalgebraB.Witness LieSuperalgebraB.Sanity

section General

variable {R : Type*} {L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

/-- Property. In the symmetric algebra homogeneous elements of `g` commute up to the Koszul
sign: `x y = (-1)^(|x| |y|) y x`. -/
theorem ι_mul_ι_eq {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y =
      (-1 : R) ^ (i.val * j.val) • (SuperSymmetricAlgebra.ι g y * SuperSymmetricAlgebra.ι g x) :=
  SuperSymmetricAlgebra.ι_mul_ι hx hy

/-- Property. An even element of `g` commutes with every homogeneous element of `g` in the
symmetric algebra. -/
theorem ι_mul_ι_comm_of_even {j : ZMod 2} {x y : L} (hx : x ∈ g.part 0) (hy : y ∈ g.part j) :
    SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y =
      SuperSymmetricAlgebra.ι g y * SuperSymmetricAlgebra.ι g x :=
  SuperSymmetricAlgebra.ι_mul_ι_of_even hx hy

/-- Value. The square of an odd element of `g` vanishes in the symmetric algebra, over every
commutative ring in which `2` is invertible. -/
theorem ι_mul_self_of_odd {x : L} (hx : x ∈ g.part 1) :
    SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g x = 0 :=
  SuperSymmetricAlgebra.ι_mul_self_of_odd hx

/-- Property. The canonical map from `g` to its symmetric algebra is injective. -/
theorem ι_injective_eq : Function.Injective (SuperSymmetricAlgebra.ι g) :=
  SuperSymmetricAlgebra.ι_injective

/-- Property. For a purely even `g`, that is, for a Lie algebra, the symmetric algebra is
commutative. -/
theorem mul_comm_of_purely_even (h : ∀ x : L, x ∈ g.part 0) (a b : SuperSymmetricAlgebra g) :
    a * b = b * a :=
  SuperSymmetricAlgebra.mul_comm_of_even h a b

/-- Link. For a purely even `g`, that is, for a Lie algebra, `S(g)` is the symmetric algebra of
Mathlib: there is an isomorphism of algebras that matches the canonical maps from `g`. -/
theorem exists_algEquiv_symmetricAlgebra (h : ∀ x : L, x ∈ g.part 0) :
    ∃ e : SuperSymmetricAlgebra g ≃ₐ[R] SymmetricAlgebra R L,
      ∀ x : L, e (SuperSymmetricAlgebra.ι g x) = SymmetricAlgebra.ι R L x :=
  ⟨SuperSymmetricAlgebra.equivSymmetricAlgebra h,
    SuperSymmetricAlgebra.equivSymmetricAlgebra_ι h⟩

/-- Link. For a purely odd `g` the algebra `S(g)` is the exterior algebra of the underlying
module: there is an isomorphism of algebras that matches the canonical maps from `g`. -/
theorem exists_algEquiv_exteriorAlgebra (h : ∀ x : L, x ∈ g.part 1) :
    ∃ e : SuperSymmetricAlgebra g ≃ₐ[R] ExteriorAlgebra R L,
      ∀ x : L, e (SuperSymmetricAlgebra.ι g x) = ExteriorAlgebra.ι R x :=
  ⟨SuperSymmetricAlgebra.equivExteriorAlgebra h,
    SuperSymmetricAlgebra.equivExteriorAlgebra_ι h⟩

/-- Value. The projection of `S(g)` onto `g` is the identity on `g` and vanishes on the unit and
on products of two elements of `g`. -/
theorem linearPart_values (x y : L) :
    SuperSymmetricAlgebra.linearPart g (SuperSymmetricAlgebra.ι g x) = x ∧
      SuperSymmetricAlgebra.linearPart g 1 = 0 ∧
        SuperSymmetricAlgebra.linearPart g
          (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) = 0 :=
  ⟨linearPart_ι _ x, linearPart_one _, linearPart_ι_mul_ι _ x y⟩

/-- Value. The adjoint action annihilates the unit and is the bracket on `g`. -/
theorem adjointAction_values (x y : L) :
    adjointAction g x 1 = 0 ∧
      adjointAction g x (SuperSymmetricAlgebra.ι g y) =
        SuperSymmetricAlgebra.ι g (g.bracket x y) :=
  ⟨adjointAction_one x, adjointAction_ι x y⟩

/-- Property. The adjoint action of a homogeneous element satisfies the Leibniz rule with the
Koszul sign on a product of two homogeneous elements of `g`:
`x · (y z) = [x, y] z + (-1)^(|x| |y|) y [x, z]`. -/
theorem adjointAction_leibniz {i j l : ZMod 2} {x y z : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) (hz : z ∈ g.part l) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y * SuperSymmetricAlgebra.ι g z) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * SuperSymmetricAlgebra.ι g z +
        (-1 : R) ^ (i.val * j.val) •
          (SuperSymmetricAlgebra.ι g y * SuperSymmetricAlgebra.ι g (g.bracket x z)) :=
  adjointAction_ι_mul_ι_leibniz hx hy hz

/-- Property. The adjoint action satisfies the Leibniz rule for a product with an even element
of `g` on the left: `x · (y u) = [x, y] u + y (x · u)` for all `u` in the symmetric algebra. -/
theorem adjointAction_ι_mul_of_even_eq (x : L) {y : L} (hy : y ∈ g.part 0)
    (u : SuperSymmetricAlgebra g) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y * u) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * u +
        SuperSymmetricAlgebra.ι g y * adjointAction g x u :=
  adjointAction_ι_mul_of_even x hy u

/-- Property. For a purely even `g`, that is, for a Lie algebra, every `x ∈ g` acts on the
symmetric algebra by a derivation: `x · (a b) = (x · a) b + a (x · b)`. -/
theorem adjointAction_mul_of_purely_even (h : ∀ y : L, y ∈ g.part 0) (x : L)
    (a b : SuperSymmetricAlgebra g) :
    adjointAction g x (a * b) = adjointAction g x a * b + a * adjointAction g x b :=
  adjointAction_mul_of_even h x a b

/-- Property. The adjoint action of a homogeneous `x ∈ g` satisfies the Leibniz rule with the
Koszul sign on a product with a homogeneous `y ∈ g` on the left:
`x · (y u) = [x, y] u + (-1)^(|x| |y|) y (x · u)`. -/
theorem adjointAction_ι_mul_of_homogeneous {p j : ZMod 2} {x y : L} (hx : x ∈ g.part p)
    (hy : y ∈ g.part j) (u : SuperSymmetricAlgebra g) :
    adjointAction g x (SuperSymmetricAlgebra.ι g y * u) =
      SuperSymmetricAlgebra.ι g (g.bracket x y) * u +
        (-1 : R) ^ (p.val * j.val) •
          (SuperSymmetricAlgebra.ι g y * adjointAction g x u) :=
  adjointAction_ι_mul hx hy u

/-- Property. The adjoint action of a homogeneous `x ∈ g` is a derivation of the symmetric
algebra in the graded sense: `x · (a b) = (x · a) b + (-1)^(|x| |a|) a (x · b)` for homogeneous
`a`.  An odd element acts by an odd derivation. -/
theorem adjointAction_mul_of_homogeneous {p i : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {a : SuperSymmetricAlgebra g} (ha : a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i)
    (b : SuperSymmetricAlgebra g) :
    adjointAction g x (a * b) =
      adjointAction g x a * b + (-1 : R) ^ (p.val * i.val) • (a * adjointAction g x b) :=
  adjointAction_mul hx ha b

/-- Property. The adjoint action of a homogeneous `x ∈ g` of degree `p` sends the elements of
degree `i` of the symmetric algebra to elements of degree `p + i`. -/
theorem adjointAction_mem_part_of_homogeneous {p i : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {a : SuperSymmetricAlgebra g} (ha : a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i) :
    adjointAction g x a ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) (p + i) :=
  adjointAction_mem_part hx ha

/-- Property. The invariants are closed under products. -/
theorem mul_mem_symmetricInvariants_eq {a b : SuperSymmetricAlgebra g}
    (ha : a ∈ symmetricInvariants g) (hb : b ∈ symmetricInvariants g) :
    a * b ∈ symmetricInvariants g :=
  mul_mem_symmetricInvariants ha hb

/-- Property. The invariants form a subalgebra of the symmetric algebra. -/
theorem exists_subalgebra_eq_symmetricInvariants :
    ∃ S : Subalgebra R (SuperSymmetricAlgebra g),
      Subalgebra.toSubmodule S = symmetricInvariants g :=
  ⟨{ carrier := symmetricInvariants g
     mul_mem' := fun ha hb => mul_mem_symmetricInvariants ha hb
     one_mem' := one_mem_symmetricInvariants
     add_mem' := fun ha hb => Submodule.add_mem _ ha hb
     zero_mem' := Submodule.zero_mem _
     algebraMap_mem' := fun r => by
       rw [Algebra.algebraMap_eq_smul_one]
       exact Submodule.smul_mem _ r one_mem_symmetricInvariants }, rfl⟩

/-- Property. The unit of the symmetric algebra is invariant. -/
theorem one_mem_symmetricInvariants_eq :
    (1 : SuperSymmetricAlgebra g) ∈ symmetricInvariants g :=
  one_mem_symmetricInvariants

/-- Degenerate case. When the bracket of `g` is zero every element of the symmetric algebra is
invariant. -/
theorem symmetricInvariants_eq_top_of_zero_bracket (hg : g.bracket = 0) :
    symmetricInvariants g = ⊤ :=
  symmetricInvariants_eq_top_of_bracket_eq_zero hg

end General

section Field

variable {k : Type*} {L : Type*} [Field k] [CharZero k] [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- Value. The symmetrization map sends the unit to the unit and is the canonical map on `g`. -/
theorem symmetrization_one_and_ι (x : L) :
    symmetrization g 1 = 1 ∧
      symmetrization g (SuperSymmetricAlgebra.ι g x) = UniversalEnveloping.ι g x :=
  ⟨symmetrization_one g, symmetrization_ι x⟩

/-- Value. The symmetrization map sends a product of two homogeneous elements `x`, `y` of `g` to
`(x y + (-1)^(|x| |y|) y x) / 2`, the average of the two signed products in `U(g)`. -/
theorem symmetrization_ι_mul_ι_eq {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) :
    symmetrization g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (2 : k)⁻¹ • (UniversalEnveloping.ι g x * UniversalEnveloping.ι g y +
        (-1 : k) ^ (i.val * j.val) • (UniversalEnveloping.ι g y * UniversalEnveloping.ι g x)) :=
  symmetrization_ι_mul_ι hx hy

/-- Value. For two odd elements `x`, `y` the symmetrization map sends `x y` to
`(x y - y x) / 2`. -/
theorem symmetrization_ι_mul_ι_of_odd {x y : L} (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) :
    symmetrization g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y) =
      (2 : k)⁻¹ • (UniversalEnveloping.ι g x * UniversalEnveloping.ι g y -
        UniversalEnveloping.ι g y * UniversalEnveloping.ι g x) := by
  rw [symmetrization_ι_mul_ι hx hy, ZMod.val_one, mul_one, pow_one, neg_one_smul,
    sub_eq_add_neg]

/-- Property. The symmetrization map sends the `n`-th power of an even element of `g` to its
`n`-th power in `U(g)`.  For a Lie algebra the powers span `S(g)`, so this determines the map. -/
theorem symmetrization_ι_pow_eq {x : L} (hx : x ∈ g.part 0) (n : ℕ) :
    symmetrization g (SuperSymmetricAlgebra.ι g x ^ n) = UniversalEnveloping.ι g x ^ n :=
  symmetrization_ι_pow hx n

/-- Property. The symmetrization map sends a product `y₀ ⋯ yₙ₋₁` of even elements of `g`, in
particular of any elements of a Lie algebra, to the average over all orders of the products of
the `yᵢ` in `U(g)`: `χ (y₀ ⋯ yₙ₋₁) = (1/n!) ∑ y_σ(0) ⋯ y_σ(n-1)`, the sum over the permutations
`σ` of the indices. -/
theorem symmetrization_prod_eq_average (n : ℕ) (y : Fin n → L) (hy : ∀ i, y i ∈ g.part 0) :
    symmetrization g (List.ofFn fun i => SuperSymmetricAlgebra.ι g (y i)).prod =
      (n.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin n),
        (List.ofFn fun i => UniversalEnveloping.ι g (y (σ i))).prod :=
  symmetrization_prod_eq_sum_perm n y hy

/-- Value. The symmetrization map sends a product of three even elements of `g` to the average
of their six products in `U(g)`. -/
theorem symmetrization_ι_mul_ι_mul_ι_eq {x y z : L} (hx : x ∈ g.part 0) (hy : y ∈ g.part 0)
    (hz : z ∈ g.part 0) :
    symmetrization g (SuperSymmetricAlgebra.ι g x * SuperSymmetricAlgebra.ι g y *
        SuperSymmetricAlgebra.ι g z) =
      (6 : k)⁻¹ •
        (UniversalEnveloping.ι g x * UniversalEnveloping.ι g y * UniversalEnveloping.ι g z +
        UniversalEnveloping.ι g x * UniversalEnveloping.ι g z * UniversalEnveloping.ι g y +
        UniversalEnveloping.ι g y * UniversalEnveloping.ι g x * UniversalEnveloping.ι g z +
        UniversalEnveloping.ι g y * UniversalEnveloping.ι g z * UniversalEnveloping.ι g x +
        UniversalEnveloping.ι g z * UniversalEnveloping.ι g x * UniversalEnveloping.ι g y +
        UniversalEnveloping.ι g z * UniversalEnveloping.ι g y * UniversalEnveloping.ι g x) :=
  symmetrization_ι_mul_ι_mul_ι hx hy hz

/-- Property. For a purely even `g`, that is, for a Lie algebra, the symmetrization map is a map
of `g`-modules from `S(g)` with the adjoint action to `U(g)` with the commutator:
`χ (x · u) = x χ(u) - χ(u) x`. -/
theorem symmetrization_adjointAction_of_purely_even (h : ∀ y : L, y ∈ g.part 0) (x : L)
    (u : SuperSymmetricAlgebra g) :
    symmetrization g (adjointAction g x u) =
      UniversalEnveloping.ι g x * symmetrization g u -
        symmetrization g u * UniversalEnveloping.ι g x :=
  symmetrization_adjointAction_of_even h x u

/-- Property. For a purely even `g`, that is, for a Lie algebra, the symmetrization map sends
the invariants of `S(g)` into the centre of `U(g)`. -/
theorem symmetrization_mem_center_of_purely_even (h : ∀ y : L, y ∈ g.part 0)
    {u : SuperSymmetricAlgebra g} (hu : u ∈ symmetricInvariants g) :
    symmetrization g u ∈ Subalgebra.center k (UniversalEnveloping g) :=
  symmetrization_mem_center_of_even h hu

/-- Property. For every Lie superalgebra the symmetrization map is a map of `g`-modules in the
graded sense: for homogeneous `x ∈ g` and `u ∈ S(g)` it intertwines the adjoint action with the
supercommutator, `χ (x · u) = x χ(u) - (-1)^(|x| |u|) χ(u) x`. -/
theorem symmetrization_adjointAction_of_homogeneous {p i : ZMod 2} {x : L} (hx : x ∈ g.part p)
    {u : SuperSymmetricAlgebra g}
    (hu : u ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) i) :
    symmetrization g (adjointAction g x u) =
      UniversalEnveloping.ι g x * symmetrization g u -
        (-1 : k) ^ (p.val * i.val) • (symmetrization g u * UniversalEnveloping.ι g x) :=
  symmetrization_adjointAction_of_mem_part hx hu

/-- Property. For every Lie superalgebra the symmetrization map sends the even invariants of
`S(g)` into the centre of `U(g)`. -/
theorem symmetrization_mem_center_of_even_invariant {u : SuperSymmetricAlgebra g}
    (hu : u ∈ symmetricInvariants g)
    (hu0 : u ∈ part (LieSuperalgebraB.abelian g.part g.isCompl) 0) :
    symmetrization g u ∈ Subalgebra.center k (UniversalEnveloping g) :=
  symmetrization_mem_center_of_mem_part_zero hu hu0

/-- Property. For every Lie superalgebra the symmetrization map is a map of coalgebras: it
commutes with the coproducts of `S(g)` and `U(g)`, `Δ (χ u) = (χ ⊗ χ) (Δ u)`, and with the
counits, `ε (χ u) = ε u`. -/
theorem symmetrization_comul_and_counit (u : SuperSymmetricAlgebra g) :
    UniversalEnveloping.comul g (symmetrization g u) =
        TensorProduct.map (symmetrization g) (symmetrization g)
          (UniversalEnveloping.comul (LieSuperalgebraB.abelian g.part g.isCompl) u) ∧
      UniversalEnveloping.counit g (symmetrization g u) =
        UniversalEnveloping.counit (LieSuperalgebraB.abelian g.part g.isCompl) u :=
  ⟨PBW.comul_symmetrization g u, PBW.counit_symmetrization g u⟩

end Field

/-! ### The line -/

/-- Value. On the line the symmetrization map sends the square of the generator to its
square. -/
theorem evenLine_symmetrization_sq :
    symmetrization evenLine (SuperSymmetricAlgebra.ι evenLine 1 ^ 2) =
      UniversalEnveloping.ι evenLine 1 ^ 2 :=
  symmetrization_ι_pow (mem_evenLine_part_zero 1) 2

/-! ### The odd plane -/

/-- Value. In the symmetric algebra of the odd plane, the exterior algebra on `e₁`, `e₂`, the
generators anticommute: `e₁ e₂ = -e₂ e₁`. -/
theorem oddPlane_ι_mul_ι :
    SuperSymmetricAlgebra.ι oddPlane (1, 0) * SuperSymmetricAlgebra.ι oddPlane (0, 1) =
      -(SuperSymmetricAlgebra.ι oddPlane (0, 1) * SuperSymmetricAlgebra.ι oddPlane (1, 0)) :=
  SuperSymmetricAlgebra.ι_mul_ι_of_odd (mem_oddPlane_part_one _) (mem_oddPlane_part_one _)

/-! ### The twisted super line -/

/-- Value. On the super line with the even basis vector `h = (1, 0)` and the odd basis vector
`q = (0, 1)` the symmetric algebra has `q² = 0` and `h q = q h`, and the monomials `hⁿ q` are not
zero. -/
theorem twistedSuperLine_ι_pow_mul_ι :
    SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) *
        SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) = 0 ∧
      SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) =
        SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) *
          SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) ∧
      ∀ n : ℕ, SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) ^ n *
        SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) ≠ 0 :=
  ⟨SuperSymmetricAlgebra.ι_mul_self_of_odd (mem_twistedSuperLine_part_one.2 rfl),
    SuperSymmetricAlgebra.ι_mul_ι_of_even (mem_twistedSuperLine_part_zero.2 rfl)
      (mem_twistedSuperLine_part_one.2 rfl),
    twistedSuperLine_ι_pow_mul_ι_ne_zero⟩

/-- Value. On the twisted super line the odd basis vector `q` sends the even basis vector `h`
to `[q, h] = -q`. -/
theorem twistedSuperLine_adjointAction_ι :
    adjointAction twistedSuperLine (0, 1) (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0)) =
      -SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) := by
  rw [adjointAction_ι, twistedSuperLine_bracket, ← map_neg]
  simp

/-- Value. On the twisted super line the odd basis vector `q` acts on `h²` by the Leibniz rule:
`q · h² = -2 h q`. -/
theorem twistedSuperLine_adjointAction_sq :
    adjointAction twistedSuperLine (0, 1)
        (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
          SuperSymmetricAlgebra.ι twistedSuperLine (1, 0)) =
      -((2 : ℚ) • (SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) *
        SuperSymmetricAlgebra.ι twistedSuperLine (0, 1))) := by
  have hq : ((0, 1) : ℚ × ℚ) ∈ twistedSuperLine.part 1 := mem_twistedSuperLine_part_one.2 rfl
  have hh : ((1, 0) : ℚ × ℚ) ∈ twistedSuperLine.part 0 := mem_twistedSuperLine_part_zero.2 rfl
  have hb : twistedSuperLine.bracket (0, 1) (1, 0) = -((0, 1) : ℚ × ℚ) := by
    rw [twistedSuperLine_bracket]
    simp
  rw [adjointAction_ι_mul hq hh, twistedSuperLine_adjointAction_ι, hb, map_neg, ZMod.val_zero,
    mul_zero, pow_zero, one_smul, neg_mul, mul_neg,
    ← SuperSymmetricAlgebra.ι_mul_ι_of_even hh hq, two_smul, neg_add]

/-- Non-example. On the twisted super line neither basis vector is invariant: `q · h = -q` and
`h · q = q`. -/
theorem twistedSuperLine_ι_not_mem_symmetricInvariants :
    SuperSymmetricAlgebra.ι twistedSuperLine (1, 0) ∉ symmetricInvariants twistedSuperLine ∧
      SuperSymmetricAlgebra.ι twistedSuperLine (0, 1) ∉ symmetricInvariants twistedSuperLine := by
  constructor
  · intro h
    have h1 := (mem_symmetricInvariants_iff _).1 h (0, 1)
    rw [twistedSuperLine_adjointAction_ι, neg_eq_zero] at h1
    have h2 := SuperSymmetricAlgebra.ι_injective (g := twistedSuperLine)
      (h1.trans (map_zero _).symm)
    simp at h2
  · intro h
    have h1 := (mem_symmetricInvariants_iff _).1 h (1, 0)
    rw [adjointAction_ι] at h1
    have h2 := SuperSymmetricAlgebra.ι_injective (g := twistedSuperLine)
      (h1.trans (map_zero _).symm)
    rw [twistedSuperLine_bracket] at h2
    simp at h2

/-! ### The algebra `gl(1|1)` -/

/-- Value. On `gl(1|1)` the odd element `Q₊` acts on the product `G Q₋` by the Leibniz rule
with the Koszul sign: `Q₊ · (G Q₋) = [Q₊, G] Q₋ + G [Q₊, Q₋] = G H - Q₊ Q₋`. -/
theorem gl11_adjointAction_ι_mul_ι :
    adjointAction gl11 Qp (SuperSymmetricAlgebra.ι gl11 G * SuperSymmetricAlgebra.ι gl11 Qm) =
      SuperSymmetricAlgebra.ι gl11 G * SuperSymmetricAlgebra.ι gl11 H -
        SuperSymmetricAlgebra.ι gl11 Qp * SuperSymmetricAlgebra.ι gl11 Qm := by
  have hG : gl11.bracket Qp G = -Qp := by
    rw [gl11_bracket_apply]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [G, Qp]
  rw [adjointAction_ι_mul_ι_leibniz Qp_mem_odd G_mem_even Qm_mem_odd, hG, gl11_bracket_Qp_Qm,
    ZMod.val_zero, mul_zero, pow_zero, one_smul, map_neg, neg_mul, neg_add_eq_sub]

/-- Example. The quadratic Casimir element `H G + G H - Q₊ Q₋ + Q₋ Q₊` of `gl(1|1)` is
invariant: the odd elements act by odd derivations, and the signs of the Leibniz rule make the
terms cancel. -/
theorem gl11_casimir_mem_symmetricInvariants :
    SuperSymmetricAlgebra.ι gl11 H * SuperSymmetricAlgebra.ι gl11 G +
        SuperSymmetricAlgebra.ι gl11 G * SuperSymmetricAlgebra.ι gl11 H -
        SuperSymmetricAlgebra.ι gl11 Qp * SuperSymmetricAlgebra.ι gl11 Qm +
        SuperSymmetricAlgebra.ι gl11 Qm * SuperSymmetricAlgebra.ι gl11 Qp ∈
      symmetricInvariants gl11 := by
  refine (mem_symmetricInvariants_iff _).2 fun x => ?_
  have hH : gl11.bracket x H = 0 := by
    rw [gl11_bracket_apply]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H]
  have hG : gl11.bracket x G = x 0 1 • Qm - x 1 0 • Qp := by
    rw [gl11_bracket_apply]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [G, Qm, Qp]
  have hp : gl11.bracket x Qp = (x 1 1 - x 0 0) • Qp + x 0 1 • H := by
    rw [gl11_bracket_apply]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H, Qp]
    ring
  have hm : gl11.bracket x Qm = (x 0 0 - x 1 1) • Qm + x 1 0 • H := by
    rw [gl11_bracket_apply]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [H, Qm]
  have c1 := SuperSymmetricAlgebra.ι_mul_ι_of_even H_mem_even Qp_mem_odd
  have c2 := SuperSymmetricAlgebra.ι_mul_ι_of_even H_mem_even Qm_mem_odd
  have c3 := SuperSymmetricAlgebra.ι_mul_ι_of_odd Qp_mem_odd Qm_mem_odd
  rw [map_add, map_sub, map_add, adjointAction_ι_mul_ι x H_mem_even G_mem_even,
    adjointAction_ι_mul_ι x G_mem_even H_mem_even, adjointAction_ι_mul_ι x Qp_mem_odd Qm_mem_odd,
    adjointAction_ι_mul_ι x Qm_mem_odd Qp_mem_odd, hH, hG, hp, hm]
  simp only [ZMod.val_zero, ZMod.val_one, mul_zero, mul_one, pow_zero, pow_one, one_smul,
    neg_one_smul, map_sub, map_add, map_smul, map_zero, zero_mul, add_zero, zero_add,
    add_mul, sub_mul, smul_mul_assoc]
  rw [c1, c2, c3]
  module

/-! ### The rotation algebra -/

/-- Non-example. The symmetrization map is not multiplicative: on the rotation algebra
`χ (e₀ e₁) ≠ χ (e₀) χ (e₁)`. -/
theorem rotation_symmetrization_mul_ne :
    symmetrization rotation
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) ≠
      symmetrization rotation (SuperSymmetricAlgebra.ι rotation ![1, 0, 0]) *
        symmetrization rotation (SuperSymmetricAlgebra.ι rotation ![0, 1, 0]) := by
  rw [symmetrization_ι, symmetrization_ι,
    symmetrization_ι_mul_ι (mem_evenPart_zero ![1, 0, 0]) (mem_evenPart_zero ![0, 1, 0]),
    ZMod.val_zero, zero_mul, pow_zero, one_smul]
  have h := UniversalEnveloping.ι_mul_ι (g := rotation) (mem_evenPart_zero ![1, 0, 0])
    (mem_evenPart_zero ![0, 1, 0])
  have hb : rotation.bracket ![1, 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
    rw [rotation_bracket, cross_apply]
    simp
  rw [ZMod.val_zero, zero_mul, pow_zero, one_smul, hb] at h
  intro hc
  apply ι_rotation_ne_zero
  have h2 : (2 : ℚ)⁻¹ • UniversalEnveloping.ι rotation ![0, 0, 1] = 0 := by
    rw [h] at hc
    have h3 : (2 : ℚ)⁻¹ • (UniversalEnveloping.ι rotation ![0, 1, 0] *
        UniversalEnveloping.ι rotation ![1, 0, 0] + UniversalEnveloping.ι rotation ![0, 0, 1] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![1, 0, 0]) -
        (UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1]) = 0 := sub_eq_zero.2 hc
    have key : ∀ a z : UniversalEnveloping rotation,
        (2 : ℚ)⁻¹ • z = -((2 : ℚ)⁻¹ • (a + z + a) - (a + z)) := by
      intro a z
      module
    rw [key (UniversalEnveloping.ι rotation ![0, 1, 0] *
      UniversalEnveloping.ι rotation ![1, 0, 0]), h3, neg_zero]
  exact (smul_eq_zero.1 h2).resolve_left (by norm_num)

/-- Example. The unit of the symmetric algebra of the rotation algebra is invariant. -/
theorem rotation_one_mem_symmetricInvariants :
    (1 : SuperSymmetricAlgebra rotation) ∈ symmetricInvariants rotation :=
  one_mem_symmetricInvariants

/-- Example. The quadratic Casimir element `e₀² + e₁² + e₂²` of the rotation algebra is
invariant. -/
theorem rotation_casimir_mem_symmetricInvariants :
    SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
        SuperSymmetricAlgebra.ι rotation ![0, 1, 0] * SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
        SuperSymmetricAlgebra.ι rotation ![0, 0, 1] * SuperSymmetricAlgebra.ι rotation ![0, 0, 1] ∈
      symmetricInvariants rotation := by
  refine (mem_symmetricInvariants_iff _).2 fun x => ?_
  have h0 : rotation.bracket x ![1, 0, 0] = x 2 • ![0, 1, 0] - x 1 • ![0, 0, 1] := by
    rw [rotation_bracket, cross_apply]
    ext i
    fin_cases i <;> simp
  have h1 : rotation.bracket x ![0, 1, 0] = x 0 • ![0, 0, 1] - x 2 • ![1, 0, 0] := by
    rw [rotation_bracket, cross_apply]
    ext i
    fin_cases i <;> simp
  have h2 : rotation.bracket x ![0, 0, 1] = x 1 • ![1, 0, 0] - x 0 • ![0, 1, 0] := by
    rw [rotation_bracket, cross_apply]
    ext i
    fin_cases i <;> simp
  have hev : ∀ y : Fin 3 → ℚ, y ∈ rotation.part 0 := mem_evenPart_zero
  rw [map_add, map_add, adjointAction_ι_mul_ι x (hev _) (hev _),
    adjointAction_ι_mul_ι x (hev _) (hev _), adjointAction_ι_mul_ι x (hev _) (hev _), h0, h1, h2]
  simp only [ZMod.val_zero, mul_zero, pow_zero, one_smul, map_sub, map_smul]
  apply (SuperSymmetricAlgebra.equivSymmetricAlgebra hev).injective
  simp only [map_add, map_mul, map_sub, map_zero,
    SuperSymmetricAlgebra.equivSymmetricAlgebra_ι, Algebra.smul_def]
  ring

/-- Example. The symmetrization of the quadratic Casimir element of the rotation algebra, the
element `e₀² + e₁² + e₂²` of `U(g)`, is central. -/
theorem rotation_casimir_mem_center :
    UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
        UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
        UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1] ∈
      Subalgebra.center ℚ (UniversalEnveloping rotation) := by
  have h := symmetrization_mem_center_of_even mem_evenPart_zero
    rotation_casimir_mem_symmetricInvariants
  have hsq : ∀ x : Fin 3 → ℚ,
      symmetrization rotation (SuperSymmetricAlgebra.ι rotation x *
        SuperSymmetricAlgebra.ι rotation x) =
      UniversalEnveloping.ι rotation x * UniversalEnveloping.ι rotation x := by
    intro x
    rw [← pow_two, symmetrization_ι_pow (mem_evenPart_zero x), pow_two]
  rwa [map_add, map_add, hsq, hsq, hsq] at h

/-- Value. On the rotation algebra the symmetrization map sends the square of the Casimir
element `e₀² + e₁² + e₂²` of the symmetric algebra, an invariant of degree four, to `C² + C / 3`,
where `C` is the Casimir element of the enveloping algebra. -/
theorem rotation_symmetrization_casimir_mul_self :
    symmetrization rotation
        ((SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
          SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) *
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1])) =
      (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1]) *
        (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1]) +
      (1 / 3 : ℚ) •
        (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] * UniversalEnveloping.ι rotation ![0, 0, 1]) :=
  rotation_symmetrization_casimir_sq

/-- Non-example. The symmetrization map is not multiplicative on the invariants either: on the
rotation algebra `χ (C²) ≠ χ (C)²` for the Casimir element `C = e₀² + e₁² + e₂²`. -/
theorem rotation_symmetrization_casimir_mul_self_ne :
    symmetrization rotation
        ((SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
          SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) *
        (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] * SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1])) ≠
      symmetrization rotation
          (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) *
        symmetrization rotation
          (SuperSymmetricAlgebra.ι rotation ![1, 0, 0] *
            SuperSymmetricAlgebra.ι rotation ![1, 0, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 1, 0] *
            SuperSymmetricAlgebra.ι rotation ![0, 1, 0] +
          SuperSymmetricAlgebra.ι rotation ![0, 0, 1] *
            SuperSymmetricAlgebra.ι rotation ![0, 0, 1]) := by
  have hsq : ∀ x : Fin 3 → ℚ,
      symmetrization rotation (SuperSymmetricAlgebra.ι rotation x *
        SuperSymmetricAlgebra.ι rotation x) =
      UniversalEnveloping.ι rotation x * UniversalEnveloping.ι rotation x := by
    intro x
    rw [← pow_two, symmetrization_ι_pow (mem_evenPart_zero x), pow_two]
  rw [rotation_symmetrization_casimir_sq, map_add, map_add, hsq, hsq, hsq]
  intro h
  have h0 : (1 / 3 : ℚ) •
      (UniversalEnveloping.ι rotation ![1, 0, 0] * UniversalEnveloping.ι rotation ![1, 0, 0] +
          UniversalEnveloping.ι rotation ![0, 1, 0] * UniversalEnveloping.ι rotation ![0, 1, 0] +
          UniversalEnveloping.ι rotation ![0, 0, 1] *
            UniversalEnveloping.ι rotation ![0, 0, 1]) = 0 :=
    add_eq_left.1 h
  exact rotation_casimir_ne_zero ((smul_eq_zero.1 h0).resolve_left (by norm_num))

/-- Non-example. The first basis vector of the rotation algebra is not invariant: the second
basis vector sends it to minus the third. -/
theorem rotation_ι_not_mem_symmetricInvariants :
    SuperSymmetricAlgebra.ι rotation ![1, 0, 0] ∉ symmetricInvariants rotation := by
  intro h
  have h1 := (mem_symmetricInvariants_iff _).1 h ![0, 1, 0]
  rw [adjointAction_ι] at h1
  have h2 := SuperSymmetricAlgebra.ι_injective (g := rotation) (h1.trans (map_zero _).symm)
  rw [rotation_bracket, cross_apply] at h2
  have h3 := congrFun h2 2
  simp at h3

end LieSuper.SymmetricAlgebraSanity
