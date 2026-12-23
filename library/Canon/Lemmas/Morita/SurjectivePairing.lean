/-
Morita contexts from surjective pairings.
-/
import Canon.Morita.ContextOps

/-!
# Morita contexts from surjective pairings

Let `M` be a `(B, A)`-bimodule and `N` an `(A, B)`-bimodule, with two pairings, maps of bimodules
`ε : N ⊗_B M → A` and `θ : M ⊗_A N → B` such that `m · ε (n ⊗ m') = θ (m ⊗ n) · m'` and
`ε (n ⊗ m) · n' = n · θ (m ⊗ n')`. If each pairing takes the value `1`, then both are
isomorphisms, and `M`, `N` with these pairings are a Morita context between `A` and `B`
(`Morita.Context.ofMapOne`).
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

namespace Alg2

/-- A map `f : X ⟶ A` from an `(A, A)`-bimodule with `f z · w = z · f w` that takes the value `1`
is an isomorphism. -/
def isoOfMapOne {X : A ⟶ A} (f : X ⟶ 𝟙 A)
    (h : ∀ z w : X.carrier, X.str.lsmul (f z : A) w = X.str.rsmul (op (f w : A)) z)
    (z : X.carrier) (hz : f z = (1 : A)) : X ≅ 𝟙 A :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap (BimoduleCat.Hom.toLinearMap f) (X.str.lsmul.toLinearMap.flip z)
      (LinearMap.ext fun a : A => by
        show f (X.str.lsmul a z) = a
        rw [map_lsmul, hz, id_lsmul_apply, mul_one])
      (LinearMap.ext fun x => by
        show X.str.lsmul (f x : A) z = x
        rw [h, hz, op_one, map_one, Module.End.one_apply]))
    f.2

/-- For two pairings `ε : N ⊗_B M → A` and `θ : M ⊗_A N → B` with
`m · ε (n ⊗ m') = θ (m ⊗ n) · m'` and `ε (n ⊗ m) · n' = n · θ (m ⊗ n')`, the first satisfies
`ε z · w = z · ε w`. -/
theorem lsmul_pairing {M : B ⟶ A} {N : A ⟶ B} (ε : N ≫ M ⟶ 𝟙 A) (θ : M ≫ N ⟶ 𝟙 B)
    (h₁ : ∀ m n m', M.str.rsmul (op (ε (tmul N.str M.str n m') : A)) m =
      M.str.lsmul (θ (tmul M.str N.str m n) : B) m')
    (h₂ : ∀ n m n', N.str.lsmul (ε (tmul N.str M.str n m) : A) n' =
      N.str.rsmul (op (θ (tmul M.str N.str m n') : B)) n) (z w : (N ≫ M).carrier) :
    (N ≫ M).str.lsmul (ε z : A) w = (N ≫ M).str.rsmul (op (ε w : A)) z := by
  induction z using Tensor.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [map_add, map_add, LinearMap.add_apply, hz, hz', map_add]
  | tmul n m =>
    induction w using Tensor.induction_on with
    | zero => simp
    | add w w' hw hw' => rw [map_add, map_add, hw, hw', op_add, map_add, LinearMap.add_apply]
    | tmul n' m' => rw [comp_lsmul_tmul, comp_rsmul_tmul, h₂, h₁, tmul_rsmul]

end Alg2

namespace Context

/-- The Morita context of two pairings `ε : N ⊗_B M → A` and `θ : M ⊗_A N → B` that take the value
`1` and satisfy `m · ε (n ⊗ m') = θ (m ⊗ n) · m'` and `ε (n ⊗ m) · n' = n · θ (m ⊗ n')`. -/
def ofMapOne {M : B ⟶ A} {N : A ⟶ B} (ε : N ≫ M ⟶ 𝟙 A) (θ : M ≫ N ⟶ 𝟙 B)
    (h₁ : ∀ m n m', M.str.rsmul (op (ε (tmul N.str M.str n m') : A)) m =
      M.str.lsmul (θ (tmul M.str N.str m n) : B) m')
    (h₂ : ∀ n m n', N.str.lsmul (ε (tmul N.str M.str n m) : A) n' =
      N.str.rsmul (op (θ (tmul M.str N.str m n') : B)) n)
    (z : (N ≫ M).carrier) (hz : ε z = (1 : A)) (w : (M ≫ N).carrier) (hw : θ w = (1 : B)) :
    Context A B :=
  ofPairing M N (Alg2.isoOfMapOne ε (Alg2.lsmul_pairing ε θ h₁ h₂) z hz)
    (Alg2.isoOfMapOne θ
      (Alg2.lsmul_pairing θ ε (fun n m n' => (h₂ n m n').symm) fun m n m' => (h₁ m n m').symm) w hw)
    (Alg2.hom₂_ext₃ h₁) (Alg2.hom₂_ext₃' h₂)

end Context

end Morita
