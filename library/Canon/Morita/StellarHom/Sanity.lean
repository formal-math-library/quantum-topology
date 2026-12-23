/-
Tests for 1-morphisms and 2-morphisms of stellar algebras: the condition on the structure
isomorphisms on pure tensors, the structure isomorphism of the target as determined by a
1-morphism, the 1-morphism to a transferred stellar structure, the identity 1-morphism of a
stellar algebra and the composite of two 1-morphisms (with their isomorphisms on pure tensors,
and their values for the `2 × 2` rational matrices with the transpose), the 1-morphism of the
column and row vectors from the rational numbers to the `2 × 2` rational matrices with the
transpose, the two stellar structures of the rational numbers (which no 1-morphism relates),
the left unit isomorphism of a Morita context and its automorphisms `(c, c⁻¹)` as 2-morphisms.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum
import Canon.Lemmas.Morita.MatrixStellar
import Canon.Lemmas.Morita.StellarExamples
import Canon.Lemmas.Morita.StellarLaws
import Canon.Lemmas.Morita.TwistObstruction
import Canon.Morita.StellarHom

namespace Morita.StellarHomSanity

open CategoryTheory Bicategory MulOpposite Bimodule

/-- A 1-morphism `(f, φ)` of stellar algebras intertwines the structure isomorphisms: on the
pure tensors of the two bimodules `N̲ ⊗ (M' ⊗ N)` and `(M ⊗ N') ⊗ M̲` of the transferred context,
`σ_B (φ (n₁ ⊗ (m ⊗ n₂))) = φ (n₂ ⊗ (σ_A m ⊗ n₁))` and
`σ_B (φ ((m₁ ⊗ n) ⊗ m₂)) = φ ((m₂ ⊗ σ_A n) ⊗ m₁)`. -/
theorem hom_φ_σ (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A) (T : Stellar B)
    (F : Stellar.Hom S T) (n₁ n₂ : F.f.N.carrier) (m : S.s.M.carrier) (m₁ m₂ : F.f.M.carrier)
    (n : S.s.N.carrier) :
    T.σ.hom.f (F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
          (tmul S.s.M.str F.f.N.str m n₂))) =
        F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₂
          (tmul S.s.M.str F.f.N.str (S.σ.hom.f m) n₁)) ∧
      T.σ.hom.g (F.φ.hom.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
          (tmul F.f.M.str S.s.N.str m₁ n) m₂)) =
        F.φ.hom.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str
          (tmul F.f.M.str S.s.N.str m₂ (S.σ.hom.g n)) m₁) :=
  ⟨congrArg (fun p : (S.transfer F.f).s ⟶ T.s.conj =>
      p.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁ (tmul S.s.M.str F.f.N.str m n₂)))
      F.φ_comp_σ,
    congrArg (fun p : (S.transfer F.f).s ⟶ T.s.conj =>
      p.g (tmul (F.f.M ≫ S.s.N).str (Alg2.flip F.f.M).str (tmul F.f.M.str S.s.N.str m₁ n) m₂))
      F.φ_comp_σ⟩

/-- A 1-morphism `(f, φ)` of stellar algebras determines the structure isomorphism of its
target: `σ_B = φ̄ ∘ f_*σ_A ∘ φ⁻¹`. -/
theorem hom_σ_eq (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A) (T : Stellar B)
    (F : Stellar.Hom S T) :
    T.σ.hom = F.φ.inv ≫ (S.transfer F.f).σ.hom ≫ Context.conjMap F.φ.hom := by
  rw [← F.φ_comp_σ, Iso.inv_hom_id_assoc]

/-- Every Morita context `f` between `A` and `B` is a 1-morphism from a stellar algebra
`(A, s, σ)` to its transfer `(B, f_*s, f_*σ)` along `f`, with the identity isomorphism. -/
def toTransfer {k : Type} [CommRing k] {A B : Alg2 k} (S : Stellar A) (f : Context A B) :
    Stellar.Hom S (S.transfer f) where
  f := f
  φ := Iso.refl _
  φ_comp_σ := by rw [Iso.refl_hom, Category.id_comp, Context.conjMap_id, Category.comp_id]

/-- The identity 1-morphism of a stellar algebra `(A, s, σ)`: the identity Morita context of
`A`, with the canonical isomorphism `(1_A)_*s ≅ s` from the transferred context. -/
def identity {k : Type} [CommRing k] {A : Alg2 k} (S : Stellar A) : Stellar.Hom S S where
  f := Context.refl A
  φ := Context.transferRefl S.s
  φ_comp_σ := Context.transferRefl_comp_conj S.σ.hom

/-- The isomorphism of the identity 1-morphism of a stellar algebra `(A, s, σ)` is
`a₁ ⊗ (m ⊗ a₂) ↦ a₁ · m · a₂` and `(a₁ ⊗ n) ⊗ a₂ ↦ a₁ · n · a₂` on the pure tensors of the two
bimodules of the transferred context. -/
theorem identity_φ_apply (k : Type) [CommRing k] (A : Alg2 k) (S : Stellar A) (a₁ a₂ : A.carrier)
    (m : S.s.M.carrier) (n : S.s.N.carrier) :
    (identity S).φ.hom.f (tmul (Alg2.flip (𝟙 A)).str (S.s.M ≫ 𝟙 A).str a₁
          (tmul S.s.M.str (𝟙 A : A ⟶ A).str m a₂)) =
        S.s.M.str.rsmul (op a₂) (S.s.M.str.lsmul (Alg2.opEquiv A a₁) m) ∧
      (identity S).φ.hom.g (tmul (𝟙 A ≫ S.s.N).str (Alg2.flip (𝟙 A)).str
          (tmul (𝟙 A : A ⟶ A).str S.s.N.str a₁ n) a₂) =
        S.s.N.str.lsmul a₁ (S.s.N.str.rsmul (op (Alg2.opEquiv A a₂)) n) :=
  ⟨rfl, rfl⟩

/-- The isomorphism of the identity 1-morphism of the rational numbers multiplies the three
factors of a pure tensor of `ℚ ⊗ (ℚ ⊗ ℚ)`. -/
theorem identity_unit_φ_apply (a b c : ℚ) :
    (identity (Stellar.unit ℚ)).φ.hom.f (tmul (Alg2.flip (𝟙 (Alg2.of ℚ ℚ))).str
        ((Stellar.unit ℚ).s.M ≫ 𝟙 (Alg2.of ℚ ℚ)).str a
        (tmul (Stellar.unit ℚ).s.M.str (𝟙 (Alg2.of ℚ ℚ) : Alg2.of ℚ ℚ ⟶ Alg2.of ℚ ℚ).str b c)) =
      a * (b * c) :=
  mul_assoc a b c

/-- The stellar structure on the algebra of `2 × 2` rational matrices given by the transpose. -/
def transpose : Stellar (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  Stellar.ofInvolution (A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (Matrix.transposeAlgEquiv (Fin 2) ℚ ℚ) fun _ => rfl

/-- The identity 1-morphism of the `2 × 2` rational matrices with the transpose: its
isomorphism is `φ (a₁ ⊗ (m ⊗ a₂)) = a₁ᵀ * m * a₂`, and the two sides of the condition on the
structure isomorphisms are `σ (φ (a₁ ⊗ (m ⊗ a₂))) = (a₁ᵀ * m * a₂)ᵀ` and, with the transferred
structure isomorphism `a₁ ⊗ (m ⊗ a₂) ↦ a₂ ⊗ (mᵀ ⊗ a₁)`, the matrix `a₂ᵀ * mᵀ * a₁`. -/
theorem identity_transpose_apply (a₁ a₂ m : Matrix (Fin 2) (Fin 2) ℚ) :
    (identity transpose).φ.hom.f
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)))).str
          (transpose.s.M ≫ 𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).str a₁
          (tmul transpose.s.M.str (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
            Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
            m a₂)) = a₁.transpose * m * a₂ ∧
      transpose.σ.hom.f ((identity transpose).φ.hom.f
        (tmul (Alg2.flip (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)))).str
          (transpose.s.M ≫ 𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).str a₁
          (tmul transpose.s.M.str (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
            Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
            m a₂))) = (a₁.transpose * m * a₂).transpose ∧
      (Context.conjMap (identity transpose).φ.hom).f
        ((transpose.transfer (Context.refl (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)))).σ.hom.f
          (tmul (Alg2.flip (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)))).str
            (transpose.s.M ≫ 𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).str a₁
            (tmul transpose.s.M.str (𝟙 (Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :
              Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ) ⟶ Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)).str
              m a₂))) = a₂.transpose * m.transpose * a₁ :=
  ⟨rfl, rfl, rfl⟩

/-- The column vectors and the row vectors as a 1-morphism of stellar algebras from the
rational numbers, with the stellar structure of the identity, to the `2 × 2` rational matrices
with the transpose: the Morita context is that of the columns and the rows, and the isomorphism
from the transferred context to the context of the transpose is made of products of a column
and a row. -/
def columns : Stellar.Hom (Stellar.unit ℚ) transpose where
  f := Context.matrix ℚ (Fin 2)
  φ := Context.matrixTransferIso ℚ (Fin 2)
  φ_comp_σ := Context.matrixTransferIso_comp_σ ℚ (Fin 2)

/-- The 1-morphism of the columns and rows from the rational numbers to the `2 × 2` rational
matrices: the pairings of its Morita context are `ε (v ⊗ w) = v ⬝ᵥ w` and
`η⁻¹ (w ⊗ v) = vecMulVec w v`, and its isomorphism is `φ (v ⊗ (a ⊗ v')) = a • vecMulVec v v'`
and `φ ((w ⊗ b) ⊗ w') = b • vecMulVec w w'` on the pure tensors of the two bimodules of the
transferred context. -/
theorem columns_apply (v v' w w' : Fin 2 → ℚ) (a b : ℚ) :
    columns.f.counit.hom (tmul columns.f.N.str columns.f.M.str v w) = v ⬝ᵥ w ∧
      columns.f.unit.inv (tmul columns.f.M.str columns.f.N.str w v) = Matrix.vecMulVec w v ∧
      columns.φ.hom.f (tmul (Alg2.flip columns.f.N).str ((Stellar.unit ℚ).s.M ≫ columns.f.N).str
          v (tmul (Stellar.unit ℚ).s.M.str columns.f.N.str a v')) = a • Matrix.vecMulVec v v' ∧
      columns.φ.hom.g (tmul (columns.f.M ≫ (Stellar.unit ℚ).s.N).str (Alg2.flip columns.f.M).str
          (tmul columns.f.M.str (Stellar.unit ℚ).s.N.str w b) w') = b • Matrix.vecMulVec w w' :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two sides of the condition on the structure isomorphisms for the 1-morphism of the
columns and rows: `σ (φ (v ⊗ (a ⊗ v')))` is the transpose of `a • vecMulVec v v'`, and, the
transferred structure isomorphism being `v ⊗ (a ⊗ v') ↦ v' ⊗ (a ⊗ v)`, the other side is
`a • vecMulVec v' v`. -/
theorem columns_σ_apply (v v' : Fin 2 → ℚ) (a : ℚ) :
    transpose.σ.hom.f (columns.φ.hom.f
        (tmul (Alg2.flip columns.f.N).str ((Stellar.unit ℚ).s.M ≫ columns.f.N).str
          v (tmul (Stellar.unit ℚ).s.M.str columns.f.N.str a v'))) =
        (a • Matrix.vecMulVec v v').transpose ∧
      (Context.conjMap columns.φ.hom).f (((Stellar.unit ℚ).transfer columns.f).σ.hom.f
        (tmul (Alg2.flip columns.f.N).str ((Stellar.unit ℚ).s.M ≫ columns.f.N).str
          v (tmul (Stellar.unit ℚ).s.M.str columns.f.N.str a v'))) =
        a • Matrix.vecMulVec v' v :=
  ⟨rfl, rfl⟩

/-- The composite of two 1-morphisms `(f, φ) : (A, s_A, σ_A) → (B, s_B, σ_B)` and
`(g, ψ) : (B, s_B, σ_B) → (C, s_C, σ_C)` of stellar algebras: the composite of the Morita
contexts `f` and `g`, with the isomorphism `(f ∘ g)_*s_A ≅ g_*(f_*s_A) ≅ g_*s_B ≅ s_C` made of
the canonical isomorphism, the transfer of `φ` along `g`, and `ψ`. -/
def composite {k : Type} [CommRing k] {A B C : Alg2 k} {S : Stellar A} {T : Stellar B}
    {U : Stellar C} (F : Stellar.Hom S T) (G : Stellar.Hom T U) : Stellar.Hom S U where
  f := F.f.comp G.f
  φ := Context.transferComp F.f G.f S.s ≪≫ Context.transferIso G.f F.φ ≪≫ G.φ
  φ_comp_σ := Context.transferComp_comp_conj S.σ.hom T.σ.hom U.σ.hom F.f G.f F.φ.hom G.φ.hom
    F.φ_comp_σ G.φ_comp_σ

/-- The isomorphism of the composite of two 1-morphisms `(f, φ)` and `(g, ψ)` of stellar
algebras is `(n₁ ⊗ n₁') ⊗ (m ⊗ (n₂ ⊗ n₂')) ↦ ψ (n₁' ⊗ (φ (n₁ ⊗ (m ⊗ n₂)) ⊗ n₂'))` on pure
tensors. -/
theorem composite_φ_apply (k : Type) [CommRing k] (A B C : Alg2 k) (S : Stellar A) (T : Stellar B)
    (U : Stellar C) (F : Stellar.Hom S T) (G : Stellar.Hom T U) (n₁ n₂ : F.f.N.carrier)
    (n₁' n₂' : G.f.N.carrier) (m : S.s.M.carrier) :
    (composite F G).φ.hom.f (tmul (Alg2.flip (F.f.N ≫ G.f.N)).str (S.s.M ≫ F.f.N ≫ G.f.N).str
        (tmul F.f.N.str G.f.N.str n₁ n₁')
        (tmul S.s.M.str (F.f.N ≫ G.f.N).str m (tmul F.f.N.str G.f.N.str n₂ n₂'))) =
      G.φ.hom.f (tmul (Alg2.flip G.f.N).str (T.s.M ≫ G.f.N).str n₁'
        (tmul T.s.M.str G.f.N.str
          (F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
            (tmul S.s.M.str F.f.N.str m n₂))) n₂')) :=
  rfl

/-- The composite of the 1-morphism of the columns and rows, from the rational numbers to the
`2 × 2` rational matrices, with the identity 1-morphism of the matrices with the transpose: its
isomorphism sends `(v ⊗ a₁) ⊗ (b ⊗ (v' ⊗ a₂))`, for rows `v`, `v'`, a number `b` and matrices
`a₁`, `a₂`, to `a₁ᵀ * (b • vecMulVec v v') * a₂`. -/
theorem composite_columns_identity_apply (v v' : Fin 2 → ℚ) (b : ℚ)
    (a₁ a₂ : Matrix (Fin 2) (Fin 2) ℚ) :
    (composite columns (identity transpose)).φ.hom.f
        (tmul (Alg2.flip (columns.f.N ≫ (identity transpose).f.N)).str
          ((Stellar.unit ℚ).s.M ≫ columns.f.N ≫ (identity transpose).f.N).str
          (tmul columns.f.N.str (identity transpose).f.N.str v a₁)
          (tmul (Stellar.unit ℚ).s.M.str (columns.f.N ≫ (identity transpose).f.N).str b
            (tmul columns.f.N.str (identity transpose).f.N.str v' a₂))) =
      a₁.transpose * (b • Matrix.vecMulVec v v') * a₂ :=
  rfl

/-- The left unit isomorphism of the Morita context `f` of a 1-morphism `(f, φ)` of stellar
algebras is a 2-morphism from the composite of the identity 1-morphism and `(f, φ)` to
`(f, φ)`. -/
theorem exists_hom₂_leftUnitor (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A)
    (T : Stellar B) (F : Stellar.Hom S T) :
    ∃ a : Stellar.Hom₂ (composite (identity S) F) F, a.α = Context.leftUnitor F.f :=
  ⟨⟨Context.leftUnitor F.f, Context.transferMapLeft_leftUnitor F.f F.φ.hom⟩, rfl⟩

/-- No 1-morphism of stellar algebras relates the two stellar structures of the rational
numbers, with structure isomorphisms the identity and `x ↦ -x`. -/
theorem isEmpty_hom_unit_unitNeg : IsEmpty (Stellar.Hom (Stellar.unit ℚ) (Stellar.unitNeg ℚ)) :=
  ⟨fun F => Stellar.transfer_unit_ne_unitNeg two_ne_zero F.f F.φ F.φ_comp_σ⟩

/-- A 2-morphism `α : (f, φ) ⇒ (f', φ')` of stellar algebras satisfies, on the pure tensors of
`N̲ ⊗ (M' ⊗ N)`, the equation `φ' (α n₁ ⊗ (m ⊗ α n₂)) = φ (n₁ ⊗ (m ⊗ n₂))`. -/
theorem hom₂_φ (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A) (T : Stellar B)
    (F G : Stellar.Hom S T) (a : Stellar.Hom₂ F G) (n₁ n₂ : F.f.N.carrier) (m : S.s.M.carrier) :
    G.φ.hom.f (tmul (Alg2.flip G.f.N).str (S.s.M ≫ G.f.N).str (a.α.hom.g n₁)
        (tmul S.s.M.str G.f.N.str m (a.α.hom.g n₂))) =
      F.φ.hom.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁
        (tmul S.s.M.str F.f.N.str m n₂)) :=
  congrArg (fun p : (S.transfer F.f).s ⟶ T.s =>
    p.f (tmul (Alg2.flip F.f.N).str (S.s.M ≫ F.f.N).str n₁ (tmul S.s.M.str F.f.N.str m n₂)))
    a.map_comp_φ

/-- For every 1-morphism `(f, φ)` of stellar algebras, the automorphism `(-1, -1)` of the
Morita context `f` is a 2-morphism from `(f, φ)` to itself. -/
theorem exists_hom₂_neg_one (k : Type) [CommRing k] (A B : Alg2 k) (S : Stellar A)
    (T : Stellar B) (F : Stellar.Hom S T) :
    ∃ a : Stellar.Hom₂ F F, a.α = Context.smulIso (-1) F.f :=
  ⟨⟨Context.smulIso (-1) F.f,
    (congrArg (fun p : Context.transfer F.f S.s ⟶ Context.transfer F.f S.s => p ≫ F.φ.hom)
      (Context.transferMapLeft_smulIso_hom_of_mul_self (-1)
        ((neg_mul_neg 1 1).trans (one_mul 1)) F.f S.s)).trans (Category.id_comp F.φ.hom)⟩, rfl⟩

/-- The automorphism `(2, 1/2)` of a Morita context `f` between the rational numbers and
themselves is not a 2-morphism from a 1-morphism `(f, φ)` of stellar algebras to itself. -/
theorem not_exists_hom₂_two (F : Stellar.Hom (Stellar.unit ℚ) (Stellar.unit ℚ)) :
    ¬ ∃ a : Stellar.Hom₂ F F, a.α = Context.smulIso (Units.mk0 (2 : ℚ) two_ne_zero) F.f := by
  rintro ⟨a, ha⟩
  have h := a.map_comp_φ
  rw [ha, Context.transferMapLeft_smulIso_hom] at h
  have h₁ := congrArg (fun p : ((Stellar.unit ℚ).transfer F.f).s ⟶ (Stellar.unit ℚ).s =>
    p.f (F.φ.inv.f (1 : ℚ))) h
  have h₂ : F.φ.hom.f (F.φ.inv.f (1 : ℚ)) = (1 : ℚ) :=
    congrArg (fun p : (Stellar.unit ℚ).s ⟶ (Stellar.unit ℚ).s => p.f (1 : ℚ)) F.φ.inv_hom_id
  have h₃ : F.φ.hom.f ((((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ * (Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ :
      ℚˣ) : ℚ) • F.φ.inv.f (1 : ℚ)) = F.φ.hom.f (F.φ.inv.f (1 : ℚ)) := h₁
  rw [map_smul, h₂] at h₃
  have h₄ : ((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) * 1 = 1 := h₃
  norm_num at h₄

end Morita.StellarHomSanity
