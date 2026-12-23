import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Quotient.Operations

open Polynomial

namespace AbsoluteValue

variable {G R S : Type*} [Group G] [Semiring R] [MulSemiringAction G R] [Semiring S]
  [PartialOrder S]

/-- A group `G` acting on `R` by ring automorphisms (e.g. `G = Gal(L/K)` acting on `R = L`) acts
on the absolute values of `R` by transport of structure: `|x|_{σ(w)} = |σ⁻¹(x)|_w`. For
`σ ∈ Gal(L/K)` it preserves the restriction to `K`, so it acts on the absolute values of `L` above
a fixed absolute value `v` of `K`; on nonarchimedean `w` with prime `𝔓` it corresponds to
`𝔓 ↦ σ(𝔓)`.
See more: Sharifi, Algebraic Number Theory, Definition 6.2.7, Remark 6.2.8; Kedlaya, Notes on class
field theory.
Catalogue: nt-con-galois-action-on-absolute-values-primes-of-l-above-v. -/
instance mulAction : MulAction G (AbsoluteValue R S) where
  smul g w :=
    { toFun := fun x => w (g⁻¹ • x)
      map_mul' := fun x y => by rw [smul_mul', w.map_mul]
      nonneg' := fun x => w.nonneg _
      eq_zero' := fun x => w.eq_zero.trans (smul_eq_zero_iff_eq _)
      add_le' := fun x y => by rw [smul_add]; exact w.add_le _ _ }
  one_smul w := by
    ext x
    change w ((1 : G)⁻¹ • x) = w x
    rw [inv_one, one_smul]
  mul_smul g h w := by
    ext x
    change w ((g * h)⁻¹ • x) = w (h⁻¹ • g⁻¹ • x)
    rw [mul_inv_rev, mul_smul]

/-- The transported absolute value is `x ↦ |g⁻¹ • x|_w`.
See more: Sharifi, Algebraic Number Theory, Definition 6.2.7, Remark 6.2.8; Kedlaya, Notes on class
field theory.
Catalogue: nt-con-galois-action-on-absolute-values-primes-of-l-above-v. -/
@[simp] theorem smul_apply (g : G) (w : AbsoluteValue R S) (x : R) : (g • w) x = w (g⁻¹ • x) :=
  rfl

end AbsoluteValue

namespace Ideal

variable {R : Type*} [CommRing R] (p : Ideal R) (S : Type*) [CommRing S] [Algebra R S]

/-- A prime `𝔭` of `R = 𝒪_K` is totally ramified in `S = 𝒪_L`: `𝔭 ≠ 0` and `𝔭 𝒪_L = 𝔓^n` for a
single prime `𝔓` above `𝔭`, where `n = [L : K]` is the rank of `𝒪_L` over `𝒪_K` (equivalently,
for Dedekind extensions, exactly one prime above `𝔭`, with `e = n` and `f = 1`). No other
formulation is used here. The zero ideal is never totally ramified; in the trivial
extension `S = R` every nonzero prime is.
Original citation: Milne, Class Field Theory, p. 2.
See more: Sutherland, 18.785 Number theory I, Lecture 5 (Fall 2021), Definition 5.37; Stevenhagen,
Number Rings.
Catalogue: nt-def-totally-ramified. -/
def IsTotallyRamifiedIn : Prop :=
  p ≠ ⊥ ∧ ∃ P : Ideal S, P.IsPrime ∧ P.LiesOver p ∧ p.map (algebraMap R S) = P ^ Module.finrank R S

variable {S}

/-- The ideal `(𝔭, h(α))` of `S` attached to `α ∈ S` and a polynomial `g` over `R/𝔭` (in the
source a monic irreducible factor of the reduction of the minimal polynomial of `α`, with
`S = ℤ[α] = 𝒪_L` and `𝔭 = (p)`), where `h ∈ R[X]` is any lift of `g`; it is defined without
choosing a lift, as the image under `X ↦ α` of the kernel of `R[X] → (R/𝔭)[X] → (R/𝔭)[X]/(g)`,
i.e. of `(𝔭, h)`. The decomposition and inertia groups of Milne's Remark 8.12 are
`MulAction.stabilizer G (ofFactorMod 𝔭 α g)` and `Ideal.inertia G (ofFactorMod 𝔭 α g)`. For `g = 0`
it is `𝔭 S`; for `g` a unit it is `S`.
See more: Sutherland, 18.785 Number Theory I, Lecture 6 (Fall 2019), Theorem 6.14; Stevenhagen, Number
Rings, 3.1; Sharifi, Algebraic Number Theory, Theorem 2.5.12.
Catalogue: nt-con-computing-decomposition-and-inertia-groups-via-hensel-s-lemm. -/
noncomputable def ofFactorMod (α : S) (g : (R ⧸ p)[X]) : Ideal S :=
  (RingHom.ker ((Ideal.Quotient.mk (Ideal.span {g})).comp (mapRingHom (Ideal.Quotient.mk p)))).map
    (aeval α)

end Ideal
