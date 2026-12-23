/-
Bimodules over algebras over a commutative ring.
-/
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower

/-!
# Bimodules over `k`-algebras

Let `k` be a commutative ring and `A`, `B` two `k`-algebras, not necessarily commutative.

## Main definitions

* `Morita.Bimodule k A B X`: the structure of an `(A, B)`-bimodule on a `k`-module `X`, with `k`
  acting the same from both sides: a left action of `A` and a right action of `B` on `X`, both
  by `k`-linear endomorphisms, that commute. The right action of `b : B` is the action of
  `MulOpposite.op b`.
* `Morita.Bimodule.IsHom s t f`: the `k`-linear map `f` is a map of bimodules (an intertwiner).
* `Morita.Bimodule.regular k A`: the algebra `A` as a bimodule over itself.
-/

universe u v w

open MulOpposite

namespace Morita

/-- The structure of an `(A, B)`-bimodule on a module `X` over a commutative ring `k`, for
`k`-algebras `A` and `B`: a left action of `A` and a right action of `B` on `X` by `k`-linear
endomorphisms, the two actions commuting. The actions are algebra homomorphisms into the
endomorphism algebra of the `k`-module `X`, so that `k` acts the same through `A`, through `B`
and directly; the right action of `b : B` is `rsmul (MulOpposite.op b)`.

Convention: the rings are algebras over a commutative ring `k`, and `k` acts the same through `A`, through `B` and directly; for `k = ℤ` these are the bimodules over two rings. The right action of `B` is written as a left action of `Bᵐᵒᵖ`.

See more: webb-finite-group-rep-theory p.66 -/
structure Bimodule (k : Type u) [CommRing k] (A : Type v) (B : Type w) [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (X : Type*) [AddCommGroup X] [Module k X] where
  /-- The left action of `A`. -/
  lsmul : A →ₐ[k] Module.End k X
  /-- The right action of `B`, as a left action of the opposite algebra. -/
  rsmul : Bᵐᵒᵖ →ₐ[k] Module.End k X
  /-- The two actions commute. -/
  lsmul_rsmul : ∀ (a : A) (b : Bᵐᵒᵖ) (x : X), lsmul a (rsmul b x) = rsmul b (lsmul a x)

namespace Bimodule

variable {k : Type u} [CommRing k] {A : Type v} {B : Type w} [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- A `k`-linear map `f : X → Y` between two `(A, B)`-bimodules is a map of bimodules (an
intertwiner) if it commutes with the left actions of `A` and with the right actions of `B`. -/
def IsHom (s : Bimodule k A B X) (t : Bimodule k A B Y) (f : X →ₗ[k] Y) : Prop :=
  (∀ a x, f (s.lsmul a x) = t.lsmul a (f x)) ∧ ∀ b x, f (s.rsmul b x) = t.rsmul b (f x)

theorem IsHom.id (s : Bimodule k A B X) : IsHom s s LinearMap.id :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsHom.comp {Z : Type*} [AddCommGroup Z] [Module k Z] {s : Bimodule k A B X}
    {t : Bimodule k A B Y} {u : Bimodule k A B Z} {f : X →ₗ[k] Y} {g : Y →ₗ[k] Z}
    (hf : IsHom s t f) (hg : IsHom t u g) : IsHom s u (g ∘ₗ f) :=
  ⟨fun a x => by simp only [LinearMap.comp_apply, hf.1, hg.1],
    fun b x => by simp only [LinearMap.comp_apply, hf.2, hg.2]⟩

/-- The inverse of a bijective map of bimodules is a map of bimodules. -/
theorem IsHom.symm {s : Bimodule k A B X} {t : Bimodule k A B Y} {e : X ≃ₗ[k] Y}
    (he : IsHom s t e.toLinearMap) : IsHom t s e.symm.toLinearMap :=
  ⟨fun a y => e.injective (by
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        ← LinearEquiv.coe_toLinearMap e, he.1]),
    fun b y => e.injective (by
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        ← LinearEquiv.coe_toLinearMap e, he.2])⟩

variable (k A) in
/-- The algebra `A` as an `(A, A)`-bimodule, by multiplication on the two sides. -/
def regular : Bimodule k A A A where
  lsmul := Algebra.lsmul k k A
  rsmul := Algebra.lsmul k k A
  lsmul_rsmul a b x := smul_comm a b x

@[simp]
theorem regular_lsmul_apply (a x : A) : (regular k A).lsmul a x = a * x :=
  rfl

@[simp]
theorem regular_rsmul_apply (a : Aᵐᵒᵖ) (x : A) : (regular k A).rsmul a x = x * a.unop :=
  rfl

end Bimodule

end Morita
