/-
Tests for the transfer of a stellar structure along a Morita context: the two bimodules of the
transferred context and their actions, its two pairings, the transferred structure isomorphism
and its square, the transfer of the stellar structure of the rational numbers along the identity
context, the transfer of its twist by `-1`, the counit of the transfer of the stellar
structure of the transpose of matrices, the transfer from the rational numbers to the `2 × 2`
rational matrices along the context of column and row vectors (which is the stellar structure
of the transpose), and the isomorphism of a stellar structure with its transfer along the
identity context.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Matrix.Basic
import Canon.Lemmas.Morita.Involution
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.MatrixStellar
import Canon.Lemmas.Morita.Pure
import Canon.Lemmas.Morita.StellarLaws
import Canon.Morita.Transfer

namespace Morita.TransferSanity

open CategoryTheory Bicategory MulOpposite Bimodule

/-- The bimodules of the transfer along `f = (M, N, ε, η)` of a stellar structure with Morita
context `(M', N', ε', η')` are `N̲ ⊗ (M' ⊗ N)` and `(M ⊗ N') ⊗ M̲`, with `N̲`, `M̲` the flips. -/
theorem transfer_bimodules (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A)
    (f : Context A B) :
    (S.transfer f).s.M = Alg2.flip f.N ≫ S.s.M ≫ f.N ∧
      (S.transfer f).s.N = (f.M ≫ S.s.N) ≫ Alg2.flip f.M :=
  ⟨rfl, rfl⟩

/-- On the bimodule `N̲ ⊗ (M' ⊗ N)` of a transferred stellar structure on `B`, the opposite
algebra of `B` acts on the left through the right action of `B` on the first factor, and `B`
acts on the right on the last factor. -/
theorem transfer_lsmul_rsmul (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A)
    (f : Context A B) (b b' : B) (n₁ : f.N.carrier) (m : S.s.M.carrier) (n₂ : f.N.carrier) :
    (S.transfer f).s.M.str.lsmul (Alg2.opEquiv B b) ((S.transfer f).s.M.str.rsmul (op b')
        (tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁ (tmul S.s.M.str f.N.str m n₂))) =
      tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str (f.N.str.rsmul (op b) n₁)
        (tmul S.s.M.str f.N.str m (f.N.str.rsmul (op b') n₂)) :=
  rfl

/-- The counit of a transferred stellar structure pairs `(m₁ ⊗ n) ⊗ m₂` with `n₁ ⊗ (m ⊗ n₂)`
from the inside out: first `n₁` with `m₂` by the counit `ε` of `f`, then `n` with `m` by the
counit `ε'` of the stellar structure, then `m₁` with `n₂` by `η⁻¹`. -/
theorem transfer_counit (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A)
    (f : Context A B) (m₁ : f.M.carrier) (n : S.s.N.carrier) (m₂ : f.M.carrier)
    (n₁ : f.N.carrier) (m : S.s.M.carrier) (n₂ : f.N.carrier) :
    (S.transfer f).s.counit.hom (tmul (S.transfer f).s.N.str (S.transfer f).s.M.str
        (tmul (f.M ≫ S.s.N).str (Alg2.flip f.M).str (tmul f.M.str S.s.N.str m₁ n) m₂)
        (tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁ (tmul S.s.M.str f.N.str m n₂))) =
      f.unit.inv (tmul f.M.str f.N.str m₁ (f.N.str.lsmul (S.s.counit.hom (tmul S.s.N.str
        S.s.M.str n (S.s.M.str.lsmul (Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n₁ m₂)))
          m))) n₂)) :=
  rfl

/-- The inverse of the unit of a transferred stellar structure pairs `n₁ ⊗ (m ⊗ n₂)` with
`(m₁ ⊗ n) ⊗ m₂` from the inside out: first `n₂` with `m₁` by `ε`, then `m` with `n` by `η'⁻¹`,
then `m₂` with `n₁` by `η⁻¹`, read in the opposite algebra of `B`. -/
theorem transfer_unit_inv (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A)
    (f : Context A B) (n₁ : f.N.carrier) (m : S.s.M.carrier) (n₂ : f.N.carrier)
    (m₁ : f.M.carrier) (n : S.s.N.carrier) (m₂ : f.M.carrier) :
    (S.transfer f).s.unit.inv (tmul (S.transfer f).s.M.str (S.transfer f).s.N.str
        (tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁ (tmul S.s.M.str f.N.str m n₂))
        (tmul (f.M ≫ S.s.N).str (Alg2.flip f.M).str (tmul f.M.str S.s.N.str m₁ n) m₂)) =
      Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str
        (f.M.str.rsmul (op ((Alg2.opEquiv A).symm (S.s.unit.inv (tmul S.s.M.str S.s.N.str m
          (S.s.N.str.lsmul (f.counit.hom (tmul f.N.str f.M.str n₂ m₁)) n))))) m₂) n₁)) :=
  rfl

/-- The structure isomorphism of a transferred stellar structure applies `σ` to the middle
factor and exchanges the two outer factors: `n₁ ⊗ (m ⊗ n₂) ↦ n₂ ⊗ (σ m ⊗ n₁)` and
`(m₁ ⊗ n) ⊗ m₂ ↦ (m₂ ⊗ σ n) ⊗ m₁`. -/
theorem transfer_σ (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A) (f : Context A B)
    (n₁ n₂ : f.N.carrier) (m : S.s.M.carrier) (m₁ m₂ : f.M.carrier) (n : S.s.N.carrier) :
    (S.transfer f).σ.hom.f
          (tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁ (tmul S.s.M.str f.N.str m n₂)) =
        tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₂
          (tmul S.s.M.str f.N.str (S.σ.hom.f m) n₁) ∧
      (S.transfer f).σ.hom.g
          (tmul (f.M ≫ S.s.N).str (Alg2.flip f.M).str (tmul f.M.str S.s.N.str m₁ n) m₂) =
        tmul (f.M ≫ S.s.N).str (Alg2.flip f.M).str
          (tmul f.M.str S.s.N.str m₂ (S.σ.hom.g n)) m₁ :=
  ⟨rfl, rfl⟩

/-- The stellar structure on a commutative ring `k`, as an algebra over itself, given by the
identity. -/
def unit (k : Type) [CommRing k] : Stellar (Alg2.of k k) where
  s := Context.ofAlgEquiv (AlgEquiv.toOpposite k k)
  σ := Context.ofInvolution (A := Alg2.of k k) (AlgEquiv.toOpposite k k) fun _ => rfl
  conj_comp := Context.ofInvolution_conjMap (A := Alg2.of k k) (AlgEquiv.toOpposite k k)
    fun _ => rfl

/-- The transfer of the stellar structure of the rational numbers along the identity Morita
context of the rational numbers. -/
def unitTransfer : Stellar (Alg2.of ℚ ℚ) :=
  (unit ℚ).transfer (Context.refl (Alg2.of ℚ ℚ))

/-- In the transfer of the stellar structure of the rational numbers along the identity
context, the counit multiplies the six factors, and the structure isomorphism exchanges the two
outer factors. -/
theorem unitTransfer_apply (a b c d e g : ℚ) :
    unitTransfer.s.counit.hom (tmul unitTransfer.s.N.str unitTransfer.s.M.str
        (tmul (𝟙 (Alg2.of ℚ ℚ) ≫ (unit ℚ).s.N).str (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
          (tmul (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str (unit ℚ).s.N.str a b) c)
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str d
          (tmul (unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str e g))) =
        a * (b * (d * c * e) * g) ∧
      unitTransfer.σ.hom.f
          (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str d
            (tmul (unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str e g)) =
        tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str g
          (tmul (unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str e d) :=
  ⟨rfl, rfl⟩

/-- The structure isomorphism of a transferred stellar structure, applied twice, is the
identity on the pure tensors of the bimodule `N̲ ⊗ (M' ⊗ N)`. -/
theorem transfer_σ_σ (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A) (f : Context A B)
    (n₁ n₂ : f.N.carrier) (m : S.s.M.carrier) :
    (S.transfer f).σ.hom.f ((S.transfer f).σ.hom.f
        (tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁ (tmul S.s.M.str f.N.str m n₂))) =
      tmul (Alg2.flip f.N).str (S.s.M ≫ f.N).str n₁ (tmul S.s.M.str f.N.str m n₂) :=
  (S.transfer f).σ_f_σ_f _

/-- The twist by `-1` of the stellar structure of the rational numbers: the same Morita
context, with structure isomorphism `x ↦ -x` on both bimodules. -/
def unitNeg : Stellar (Alg2.of ℚ ℚ) where
  s := (unit ℚ).s
  σ := Context.smulIso (-1) (unit ℚ).s ≪≫ (unit ℚ).σ
  conj_comp := by
    rw [Context.smulIso_trans_conjMap, (unit ℚ).conj_comp, ← Category.assoc,
      Context.smulIso_hom_comp_self (-1) (by norm_num), Category.id_comp]

/-- The transfer keeps apart the stellar structure of the rational numbers and its twist by
`-1`: along the identity context, the two transferred structure isomorphisms differ on
`1 ⊗ (1 ⊗ 1)`. -/
theorem transfer_unitNeg_σ_ne :
    (unitNeg.transfer (Context.refl (Alg2.of ℚ ℚ))).σ.hom.f
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str (1 : ℚ)
          (tmul (unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str
            (1 : ℚ) (1 : ℚ))) ≠
      unitTransfer.σ.hom.f
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str ((unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str (1 : ℚ)
          (tmul (unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str
            (1 : ℚ) (1 : ℚ))) := by
  intro h
  have h₁ := congrArg (fun y => unitTransfer.s.counit.hom
    (tmul unitTransfer.s.N.str unitTransfer.s.M.str
      (tmul (𝟙 (Alg2.of ℚ ℚ) ≫ (unit ℚ).s.N).str (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
        (tmul (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str (unit ℚ).s.N.str (1 : ℚ) (1 : ℚ))
        (1 : ℚ)) y)) h
  have h₂ : (1 : ℚ) * (1 * (1 * 1 * ((-1 : ℚ) • (1 : ℚ))) * 1) = 1 * (1 * (1 * 1 * 1) * 1) := h₁
  have h₃ : (-1 : ℚ) = 1 := by simpa using h₂
  exact absurd h₃ (by decide)

/-- The stellar structure on the `2 × 2` rational matrices given by the transpose. -/
def transpose : Stellar (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) where
  s := Context.ofAlgEquiv (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ)
  σ := Context.ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl
  conj_comp := Context.ofInvolution_conjMap (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl

/-- In the transfer along the identity context of the stellar structure of the transpose of
the `2 × 2` rational matrices, all bimodules being the matrices, the counit sends
`((m₁ ⊗ n) ⊗ m₂) ⊗ (n₁ ⊗ (m ⊗ n₂))` to `m₁ * (n * ((n₁ * m₂)ᵀ * m) * n₂)`: the transferred
context is built from the context of the stellar structure, whose counit is `n ⊗ m ↦ n * m`,
and not from its conjugate, whose counit is `n ⊗ m ↦ (m * n)ᵀ`. -/
theorem transposeTransfer_counit (m₁ n m₂ n₁ m n₂ : Matrix (Fin 2) (Fin 2) ℚ) :
    (transpose.transfer (Context.refl _)).s.counit.hom
        (Alg2.pure (Alg2.pure (Alg2.pure m₁ n) m₂) (Alg2.pure n₁ (Alg2.pure m n₂))) =
      m₁ * (n * ((n₁ * m₂).transpose * m) * n₂) :=
  Context.transfer_counit_tmul (Context.refl _) transpose.s m₁ n m₂ n₁ m n₂

/-- The transfer of the stellar structure of the rational numbers to the algebra of `2 × 2`
rational matrices, along the Morita context of column vectors and row vectors. -/
def matrixTransfer : Stellar (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  (unit ℚ).transfer (Context.matrix ℚ (Fin 2))

/-- In the stellar structure transferred from the rational numbers to the `2 × 2` rational
matrices, the counit sends `((w ⊗ b) ⊗ w') ⊗ (v ⊗ (a ⊗ v'))`, for columns `w`, `w'`, rows `v`,
`v'` and numbers `a`, `b`, to the matrix `w (b (v · w') a v')`, and the structure isomorphism
exchanges the two rows of `v ⊗ (a ⊗ v')`. -/
theorem matrixTransfer_apply (w w' v v' : Fin 2 → ℚ) (a b : ℚ) :
    matrixTransfer.s.counit.hom
        (Alg2.pure (Alg2.pure (Alg2.pure w b) w') (Alg2.pure v (Alg2.pure a v'))) =
      Matrix.vecMulVec w ((b * ((v ⬝ᵥ w') * a)) • v') ∧
    matrixTransfer.σ.hom.f (Alg2.pure v (Alg2.pure a v')) = Alg2.pure v' (Alg2.pure a v) := by
  refine ⟨?_, rfl⟩
  refine (Context.transfer_counit_tmul (Context.matrix ℚ (Fin 2)) (unit ℚ).s w b w' v a v').trans ?_
  rfl

/-- The stellar structure transferred from the rational numbers to the `2 × 2` rational matrices
along the columns and rows is that of the transpose: there is an isomorphism of Morita contexts
from the transferred context to the context of the transpose which respects the two structure
isomorphisms, and it sends `v ⊗ (a ⊗ v')` to the matrix `a • vecMulVec v v'`, whose transpose
is the image `a • vecMulVec v' v` of `v' ⊗ (a ⊗ v)`. -/
theorem exists_iso_matrixTransfer_transpose :
    ∃ φ : matrixTransfer.s ≅ transpose.s,
      φ.hom ≫ transpose.σ.hom = matrixTransfer.σ.hom ≫ Context.conjMap φ.hom ∧
        ∀ (v v' : Fin 2 → ℚ) (a : ℚ),
          φ.hom.f (Alg2.pure v (Alg2.pure a v')) = a • Matrix.vecMulVec v v' :=
  ⟨Context.matrixTransferIso ℚ (Fin 2), Context.matrixTransferIso_comp_σ ℚ (Fin 2),
    fun _ _ _ => rfl⟩

/-- The transfer of a stellar structure along the identity Morita context is isomorphic to the
stellar structure: there is an isomorphism of Morita contexts from the transferred context to
the given one which respects the two structure isomorphisms. -/
theorem exists_iso_transfer_refl (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A) :
    ∃ φ : (S.transfer (Context.refl A)).s ≅ S.s,
      φ.hom ≫ S.σ.hom = (S.transfer (Context.refl A)).σ.hom ≫ Context.conjMap φ.hom :=
  ⟨Context.transferRefl S.s, Context.transferRefl_comp_conj S.σ.hom⟩

/-- The transfer is compatible with the composition of Morita contexts: the transfer along the
composite of `f` and `g` is isomorphic to the transfer along `g` of the transfer along `f`, by
an isomorphism of Morita contexts which respects the two structure isomorphisms. -/
theorem exists_iso_transfer_comp (k : Type) [CommRing k] (A B C : Alg2 k) (S : Stellar A)
    (f : Context A B) (g : Context B C) :
    ∃ φ : (S.transfer (f.comp g)).s ≅ ((S.transfer f).transfer g).s,
      φ.hom ≫ ((S.transfer f).transfer g).σ.hom =
        (S.transfer (f.comp g)).σ.hom ≫ Context.conjMap φ.hom := by
  refine ⟨Context.transferComp f g S.s, ?_⟩
  have h := Context.transferComp_comp_conj (s := S.s) (t := Context.transfer f S.s)
    (u := Context.transfer g (Context.transfer f S.s)) S.σ.hom
    (Context.transferMap f S.σ.hom ≫ (Context.transferConj f S.s).hom)
    (Context.transferMap g (Context.transferMap f S.σ.hom ≫ (Context.transferConj f S.s).hom) ≫
      (Context.transferConj g (Context.transfer f S.s)).hom) f g (𝟙 _) (𝟙 _)
    (by rw [Category.id_comp, Context.conjMap_id, Category.comp_id])
    (by rw [Category.id_comp, Context.conjMap_id, Category.comp_id])
  rw [Context.transferMap_id, Category.id_comp, Category.comp_id] at h
  exact h

end Morita.TransferSanity
