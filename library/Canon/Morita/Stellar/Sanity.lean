/-
Tests for stellar structures: the stellar structure of an algebra with an anti-involution (the
transpose of matrices, the identity of a commutative ring), the two actions and the pairings of
a conjugate context, the square of the structure isomorphism, twists by units of the ground
ring, a Morita context between an algebra and its opposite which is not isomorphic to its
conjugate and so carries no stellar structure, and a stellar algebra that is not isomorphic to its
opposite.
-/
import Mathlib.Data.Matrix.Basic
import Canon.Lemmas.Morita.BlockTriangular
import Canon.Lemmas.Morita.Involution
import Canon.Lemmas.Morita.Rotation
import Canon.Morita.Stellar

namespace Morita.StellarSanity

open CategoryTheory Bicategory MulOpposite Bimodule

/-- The bimodule `N̄` of the conjugate of the Morita context of a stellar structure has the two
actions of `N` exchanged: `a` acts on the left as it acted on the right, and on the right as it
acted on the left. -/
theorem conj_lsmul_rsmul (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A) (a b : A)
    (x : S.s.N.carrier) :
    S.s.conj.N.str.lsmul a (S.s.conj.N.str.rsmul (op (Alg2.opEquiv A b)) x) =
      S.s.N.str.rsmul (op (Alg2.opEquiv A a)) (S.s.N.str.lsmul b x) :=
  rfl

/-- The pairings of the conjugate of the Morita context `(M, N, ε, η)` of a stellar structure
are those of the context with the two arguments exchanged, read in the other algebra:
`ε̄ (n ⊗ m) = η⁻¹ (m ⊗ n)` and `η̄⁻¹ (m ⊗ n) = ε (n ⊗ m)`. -/
theorem conj_pairings (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A)
    (m : S.s.M.carrier) (n : S.s.N.carrier) :
    Alg2.opEquiv A (S.s.conj.counit.hom (tmul S.s.conj.N.str S.s.conj.M.str n m)) =
        S.s.unit.inv (tmul S.s.M.str S.s.N.str m n) ∧
      S.s.conj.unit.inv (tmul S.s.conj.M.str S.s.conj.N.str m n) =
        Alg2.opEquiv A (S.s.counit.hom (tmul S.s.N.str S.s.M.str n m)) :=
  ⟨(Alg2.opEquiv A).apply_symm_apply _, rfl⟩

/-- The canonical isomorphism from the Morita context of a stellar structure to its double
conjugate is the identity map on the two bimodules. -/
theorem conjConj_apply (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A)
    (m : S.s.M.carrier) (n : S.s.N.carrier) :
    (Context.conjConj S.s).hom.f m = m ∧ (Context.conjConj S.s).hom.g n = n :=
  ⟨rfl, rfl⟩

/-- The conjugate of the structure isomorphism of a stellar structure has the same underlying
maps as the structure isomorphism. -/
theorem conjMap_apply (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A)
    (m : S.s.M.carrier) (n : S.s.N.carrier) :
    (Context.conjMap S.σ.hom).f m = S.σ.hom.f m ∧ (Context.conjMap S.σ.hom).g n = S.σ.hom.g n :=
  ⟨rfl, rfl⟩

/-- The structure isomorphism of a stellar structure, applied twice, is the identity on both
bimodules. -/
theorem sigma_sigma_apply (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A)
    (m : S.s.M.carrier) (n : S.s.N.carrier) :
    S.σ.hom.f (S.σ.hom.f m) = m ∧ S.σ.hom.g (S.σ.hom.g n) = n :=
  ⟨congrArg (fun p : S.s ⟶ S.s.conj.conj => p.f m) S.conj_comp,
    congrArg (fun p : S.s ⟶ S.s.conj.conj => p.g n) S.conj_comp⟩

/-- The structure isomorphism of a stellar structure exchanges the two pairings:
`η⁻¹ (σ m ⊗ σ n) = ε (n ⊗ m)`, read in the opposite algebra. -/
theorem sigma_pairing (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A) (m : S.s.M.carrier)
    (n : S.s.N.carrier) :
    S.s.unit.inv (tmul S.s.M.str S.s.N.str (S.σ.hom.f m) (S.σ.hom.g n)) =
      Alg2.opEquiv A (S.s.counit.hom (tmul S.s.N.str S.s.M.str n m)) := by
  have h := S.σ.hom.counit_apply n m
  have h' : S.s.conj.counit.hom (tmul S.s.conj.N.str S.s.conj.M.str (S.σ.hom.g n)
      (S.σ.hom.f m)) = (Alg2.opEquiv A).symm
        (S.s.unit.inv (tmul S.s.M.str S.s.N.str (S.σ.hom.f m) (S.σ.hom.g n))) := rfl
  rw [← h, h', LinearEquiv.apply_symm_apply]

/-- The stellar structure of an algebra with an anti-involution `τ : A ≃ₐ[k] Aᵒᵖ`,
`τ (τ a) = a`: the Morita context of `τ`, with `x ↦ τ x` on both bimodules. -/
def ofInvolution {k : Type} [CommRing k] {A : Alg2 k} (τ : A.carrier ≃ₐ[k] A.op.carrier)
    (hτ : ∀ a : A.carrier, τ (Context.involution τ a) = Alg2.opEquiv A a) : Stellar A where
  s := Context.ofAlgEquiv τ
  σ := Context.ofInvolution τ hτ
  conj_comp := Context.ofInvolution_conjMap τ hτ

/-- The stellar structure on the algebra of `2 × 2` rational matrices given by the transpose. -/
def transpose : Stellar (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ)
    fun _ => rfl

/-- In the stellar structure of the transpose, both bimodules are the matrices, with
`a · n · b = a * n * bᵀ` on `N`, the pairing `ε (n ⊗ m) = n * m`, and the structure isomorphism
is the transpose. -/
theorem transpose_apply (a b n m : Matrix (Fin 2) (Fin 2) ℚ) :
    transpose.s.N.str.lsmul a (transpose.s.N.str.rsmul (op (op b)) n) = a * (n * b.transpose) ∧
      transpose.s.counit.hom (tmul transpose.s.N.str transpose.s.M.str n m) = n * m ∧
      transpose.σ.hom.f m = m.transpose ∧ transpose.σ.hom.g n = n.transpose :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The stellar structure on a commutative ring `k`, as an algebra over itself, given by the
identity. -/
def unit (k : Type) [CommRing k] : Stellar (Alg2.of k k) :=
  ofInvolution (A := Alg2.of k k) (AlgEquiv.toOpposite k k) fun _ => rfl

/-- The twist of a stellar structure by a unit `c` of the ground ring with `c * c = 1`: the
same Morita context, with structure isomorphism `(c • σ, c⁻¹ • σ)`. -/
def twist {k : Type} [CommRing k] {A : Alg2 k} (S : Stellar A) (c : kˣ) (hc : c * c = 1) :
    Stellar A where
  s := S.s
  σ := Context.smulIso c S.s ≪≫ S.σ
  conj_comp := by
    rw [Context.smulIso_trans_conjMap, S.conj_comp, ← Category.assoc,
      Context.smulIso_hom_comp_self c hc, Category.id_comp]

/-- The twist by `-1` of the stellar structure of the rational numbers is another stellar
structure on the same Morita context: its structure isomorphism sends `1` to `-1`. -/
theorem twist_neg_one_apply :
    (twist (unit ℚ) (-1) (by norm_num)).σ.hom.f (1 : ℚ) = (-1 : ℚ) ∧
      (unit ℚ).σ.hom.f (1 : ℚ) = (1 : ℚ) :=
  ⟨by
    show (AlgEquiv.toOpposite ℚ ℚ ((-1 : ℚ) • (1 : ℚ))).unop = -1
    norm_num, rfl⟩

/-- The isomorphism `(2, 1/2)` from the Morita context of the rational numbers to its conjugate
fails the condition of a stellar structure: composed with its conjugate it multiplies by `4`
and is not the canonical isomorphism onto the double conjugate. -/
theorem smulIso_two_conj_comp_ne :
    (Context.smulIso (Units.mk0 (2 : ℚ) two_ne_zero) (unit ℚ).s ≪≫ (unit ℚ).σ).hom ≫
        Context.conjMap
          (Context.smulIso (Units.mk0 (2 : ℚ) two_ne_zero) (unit ℚ).s ≪≫ (unit ℚ).σ).hom ≠
      (Context.conjConj (unit ℚ).s).hom := by
  intro h
  rw [Context.smulIso_trans_conjMap, (unit ℚ).conj_comp] at h
  have h₁ := congrArg (fun p : (unit ℚ).s ⟶ (unit ℚ).s.conj.conj => p.f (1 : ℚ)) h
  have h₂ : ((2 : ℚ) * ((2 : ℚ) * 1)) = 1 := h₁
  norm_num at h₂

/-- The Morita context of a stellar structure is isomorphic to its conjugate. -/
theorem nonempty_iso_conj (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A) :
    Nonempty (S.s ≅ S.s.conj) :=
  ⟨S.σ⟩

/-- Not every Morita context between an algebra and its opposite is that of a stellar
structure: the Morita context of the cyclic permutation of the three factors of `ℚ × ℚ × ℚ`
is not isomorphic to its conjugate, the Morita context of the inverse permutation. -/
theorem ne_ofAlgEquiv_rotEquiv (S : Stellar (Alg2.of ℚ (Fin 3 → ℚ))) :
    S.s ≠ Context.ofAlgEquiv Context.rotEquiv :=
  fun h => Context.isEmpty_iso_conj_rotEquiv.false
    (Eq.mp (congrArg (fun c : Context (Alg2.of ℚ (Fin 3 → ℚ)) (Alg2.of ℚ (Fin 3 → ℚ)).op =>
      c ≅ c.conj) h) S.σ)

/-- The stellar structure of the algebra of the `3 × 3` matrices whose first column vanishes below
the diagonal: the two bimodules are the matrices `m` with `m 0 0 = 0` and the matrices `n` with
`n i j = 0` for `i, j ≠ 0`, and the structure isomorphism is the transpose. -/
def blockTriangular (k : Type) [CommRing k] : Stellar (Alg2.of k (BlockTriangular.algebra k)) where
  s := BlockTriangular.context k
  σ := BlockTriangular.conjIso k
  conj_comp := BlockTriangular.conjIso_conjMap k

/-- A stellar algebra need not be isomorphic to its opposite, so not every stellar structure comes
from an anti-involution: the rational `3 × 3` matrices whose first column vanishes below the
diagonal have a one-dimensional left ideal and no one-dimensional right ideal. -/
theorem exists_stellar_isEmpty_algEquiv_op :
    ∃ A : Alg2.{0} ℚ, Nonempty (Stellar A) ∧ IsEmpty (A.carrier ≃ₐ[ℚ] A.op.carrier) :=
  ⟨_, ⟨blockTriangular ℚ⟩, BlockTriangular.isEmpty_algEquiv ℚ⟩

end Morita.StellarSanity
