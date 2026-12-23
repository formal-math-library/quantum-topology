/-
Stellar structures from anti-involutions, on the ground ring, and their twists.
-/
import Mathlib.Algebra.Algebra.Opposite
import Canon.Lemmas.Morita.BlockTriangular
import Canon.Lemmas.Morita.Involution
import Canon.Lemmas.Morita.Pairing
import Canon.Morita.Stellar

/-!
# Examples of stellar structures

* `Morita.Stellar.ofInvolution τ hτ`: the stellar structure of an algebra `A` with an
  anti-involution `τ : A ≃ₐ[k] Aᵒᵖ`.
* `Morita.Stellar.unit k`: the stellar structure of the ground ring `k`, whose anti-involution
  is the identity.
* `Morita.Stellar.twist S c hc`: the twist of a stellar structure by a unit `c` of the ground
  ring with `c * c = 1`.
* `Morita.Stellar.unitNeg k`: the twist by `-1` of the stellar structure of the ground ring.
* `Morita.Stellar.swap k`: the stellar structure of `k × k` whose anti-involution exchanges
  the two factors.
* `Morita.Stellar.exists_isEmpty_algEquiv_op`: over a field not every stellar algebra has an
  anti-involution.
-/

universe u

open CategoryTheory MulOpposite

namespace Morita

namespace Stellar

open Bimodule

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- The stellar structure of an algebra with an anti-involution `τ : A ≃ₐ[k] Aᵒᵖ`,
`τ (τ a) = a`: the Morita context of `τ`, with `x ↦ τ x` on both bimodules. -/
def ofInvolution (τ : A.carrier ≃ₐ[k] A.op.carrier)
    (hτ : ∀ a : A.carrier, τ (Context.involution τ a) = Alg2.opEquiv A a) : Stellar A where
  s := Context.ofAlgEquiv τ
  σ := Context.ofInvolution τ hτ
  conj_comp := Context.ofInvolution_conjMap τ hτ

@[simp]
theorem ofInvolution_σ_hom_f_apply (τ : A.carrier ≃ₐ[k] A.op.carrier)
    (hτ : ∀ a : A.carrier, τ (Context.involution τ a) = Alg2.opEquiv A a) (m : A.carrier) :
    (ofInvolution τ hτ).σ.hom.f m = Context.involution τ m :=
  rfl

@[simp]
theorem ofInvolution_σ_hom_g_apply (τ : A.carrier ≃ₐ[k] A.op.carrier)
    (hτ : ∀ a : A.carrier, τ (Context.involution τ a) = Alg2.opEquiv A a) (n : A.carrier) :
    (ofInvolution τ hτ).σ.hom.g n = Context.involution τ n :=
  rfl

@[simp]
theorem ofInvolution_pairA (τ : A.carrier ≃ₐ[k] A.op.carrier)
    (hτ : ∀ a : A.carrier, τ (Context.involution τ a) = Alg2.opEquiv A a) (n m : A.carrier) :
    (ofInvolution τ hτ).s.pairA n m = n * m :=
  rfl

variable (k) in
/-- The stellar structure on a commutative ring `k`, as an algebra over itself, given by the
identity: both bimodules are `k`, both pairings are the multiplication, and the structure
isomorphism is the identity. -/
def unit : Stellar (Alg2.of k k) :=
  ofInvolution (A := Alg2.of k k) (AlgEquiv.toOpposite k k) fun _ => rfl

/-- The twist of a stellar structure by a unit `c` of the ground ring with `c * c = 1`: the
same Morita context, with structure isomorphism `(σ ∘ c, σ ∘ c⁻¹)`. -/
def twist (S : Stellar A) (c : kˣ) (hc : c * c = 1) : Stellar A where
  s := S.s
  σ := Context.smulIso c S.s ≪≫ S.σ
  conj_comp := by
    rw [Context.smulIso_trans_conjMap, S.conj_comp, ← Category.assoc,
      Context.smulIso_hom_comp_self c hc, Category.id_comp]

variable (k) in
/-- The twist by `-1` of the stellar structure of the ground ring: the same Morita context,
with structure isomorphism `x ↦ -x` on both bimodules. -/
def unitNeg : Stellar (Alg2.of k k) :=
  (unit k).twist (-1) ((neg_mul_neg 1 1).trans (one_mul 1))

variable (k) in
/-- The exchange of the two factors of `k × k`, as an isomorphism onto the opposite algebra. -/
def swapEquiv : (k × k) ≃ₐ[k] (k × k)ᵐᵒᵖ :=
  (AlgEquiv.ofRingEquiv (f := (RingEquiv.prodComm : k × k ≃+* k × k)) fun _ => rfl).trans
    (AlgEquiv.toOpposite k (k × k))

variable (k) in
/-- The stellar structure of the product `k × k` whose anti-involution exchanges the two
factors. -/
def swap : Stellar (Alg2.of k (k × k)) :=
  ofInvolution (A := Alg2.of k (k × k)) (swapEquiv k) fun _ => rfl

@[simp]
theorem swap_σ_hom_f_apply (x : k × k) : (swap k).σ.hom.f x = x.swap :=
  rfl

@[simp]
theorem swap_σ_hom_g_apply (x : k × k) : (swap k).σ.hom.g x = x.swap :=
  rfl

@[simp]
theorem swap_pairA (n m : k × k) : (swap k).s.pairA n m = n * m :=
  rfl

@[simp]
theorem unit_σ_hom_f_apply (x : k) : (unit k).σ.hom.f x = x :=
  rfl

@[simp]
theorem unit_σ_hom_g_apply (x : k) : (unit k).σ.hom.g x = x :=
  rfl

@[simp]
theorem unit_pairA (n m : k) : (unit k).s.pairA n m = n * m :=
  rfl

@[simp]
theorem unit_pairB (m n : k) : (unit k).s.pairB m n = Alg2.opEquiv (Alg2.of k k) (m * n) :=
  rfl

@[simp]
theorem twist_s (S : Stellar A) (c : kˣ) (hc : c * c = 1) : (S.twist c hc).s = S.s :=
  rfl

@[simp]
theorem twist_σ_hom_f_apply (S : Stellar A) (c : kˣ) (hc : c * c = 1) (m : S.s.M.carrier) :
    (S.twist c hc).σ.hom.f m = S.σ.hom.f ((c : k) • m) :=
  rfl

@[simp]
theorem twist_σ_hom_g_apply (S : Stellar A) (c : kˣ) (hc : c * c = 1) (n : S.s.N.carrier) :
    (S.twist c hc).σ.hom.g n = S.σ.hom.g (((c⁻¹ : kˣ) : k) • n) :=
  rfl

/-- **Not every stellar algebra has an anti-involution.**  Over every field some stellar algebra is
not isomorphic to its opposite. -/
theorem exists_isEmpty_algEquiv_op (k : Type u) [Field k] :
    ∃ A : Alg2.{u} k, Nonempty (Stellar A) ∧ IsEmpty (A.carrier ≃ₐ[k] A.op.carrier) :=
  ⟨_, ⟨⟨BlockTriangular.context k, BlockTriangular.conjIso k, BlockTriangular.conjIso_conjMap k⟩⟩,
    BlockTriangular.isEmpty_algEquiv k⟩

end Stellar

end Morita
