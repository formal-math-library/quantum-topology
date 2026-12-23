/-
Tests for the bicategory `Frob` of separable symmetric Frobenius algebras: the symmetry and the
non-vanishing of the Frobenius form of an object, the dual numbers (not separable), the rational
numbers with the forms `x ↦ c * x` and the matrices with the trace as objects; the two pairings
of a 1-morphism under the Frobenius forms, the 1-morphism of the column and row vectors from
the rational numbers to the matrices (and the Frobenius form of the rational numbers for which
it is none), two objects with no 1-morphism between them, the inverse of a 1-morphism; the
identity and the composite of 1-morphisms with the pairing of the composite, the 2-morphisms as
isomorphisms of Morita contexts, their composition, whiskerings, associator and unitors; and the
passage from the stellar separable symmetric Frobenius algebras, which forgets the stellar
structure.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Canon.Frobenius.Witnesses.Examples
import Canon.Lemmas.Frobenius.GroundRing
import Canon.Lemmas.Morita.Compatible
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.Pairing
import Canon.Lemmas.Morita.ScalarContext
import Canon.Morita.Frob
import Canon.Morita.FrobStarBicategory

namespace Morita.FrobSanity

open CategoryTheory Bicategory MulOpposite Bimodule

open FurtherTheorems.FrobeniusTheories (isFrobeniusCompatible_of_isCompatible)

open scoped TensorProduct

/-- The Frobenius form of a separable symmetric Frobenius algebra is symmetric: it takes the
same value on `a * b` and on `b * a`. -/
theorem form_mul_comm (k : Type) [CommRing k] (X : Frob k) (a b : X.A.carrier) :
    X.form (a * b) = X.form (b * a) :=
  X.frobenius.symmetric a b

/-- The algebra of an object of `Frob` over the rational numbers is not the algebra of dual
numbers, which is a symmetric Frobenius algebra but not separable. -/
theorem ne_dualNumber (X : Frob ℚ) : X.A ≠ Alg2.of ℚ (DualNumber ℚ) := fun h =>
  Frobenius.DualNumberWitness.not_isSeparableAlgebra_dualNumber (h ▸ X.separable)

/-- The Frobenius form of an object of `Frob` is not zero, unless the algebra is. -/
theorem form_ne_zero (k : Type) [CommRing k] (X : Frob k) [Nontrivial X.A.carrier] :
    X.form ≠ 0 := by
  intro h
  have h₁ := X.frobenius.frobenius.counit_rTensor
  rw [h, LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero] at h₁
  exact zero_ne_one h₁

/-- The rational numbers with the Frobenius form `x ↦ c * x` and the Frobenius element
`c⁻¹ • (1 ⊗ 1)`, for a non-zero rational number `c`. -/
def rat (c : ℚˣ) : Frob ℚ where
  A := Alg2.of ℚ ℚ
  e := ((c⁻¹ : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
  form := (c : ℚ) • LinearMap.id
  separable := Frobenius.isSeparableAlgebra_groundRing ℚ
  frobenius := Frobenius.isSymmetricFrobeniusTriple_groundRing c

/-- The `2 × 2` rational matrices with the trace as Frobenius form and the Frobenius element
`∑ Eᵢⱼ ⊗ Eⱼᵢ`. -/
noncomputable def matrix : Frob ℚ where
  A := Alg2.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)
  e := Frobenius.MatrixWitness.copairing ℚ (Fin 2)
  form := Matrix.traceLinearMap (Fin 2) ℚ ℚ
  separable := Frobenius.MatrixWitness.isSeparableAlgebra_matrix
  frobenius := Frobenius.MatrixWitness.isSymmetricFrobeniusTriple_trace_copairing

/-- A 1-morphism of `Frob` carries the pairings of its Morita context `(M, N, ε, η)` to each
other under the Frobenius forms: `λ_B (η⁻¹ (m ⊗ n)) = λ_A (ε (n ⊗ m))`. -/
theorem hom_form_pairing (k : Type) [CommRing k] (X Y : Frob k) (F : X ⟶ Y)
    (m : F.f.M.carrier) (n : F.f.N.carrier) :
    Y.form (F.f.unit.inv (tmul F.f.M.str F.f.N.str m n)) =
      X.form (F.f.counit.hom (tmul F.f.N.str F.f.M.str n m)) :=
  F.compatible.form.pairing m n

/-- The column vectors and the row vectors as a 1-morphism of `Frob` from the rational numbers
with the Frobenius form `x ↦ x` to the `2 × 2` rational matrices with the trace: the Morita
context is that of the columns and the rows, which is compatible with the Frobenius forms since
`tr (vecMulVec w v) = v ⬝ᵥ w`. -/
noncomputable def columns : rat 1 ⟶ matrix where
  f := Context.matrix ℚ (Fin 2)
  compatible := isFrobeniusCompatible_of_isCompatible (rat 1).frobenius matrix.frobenius
    (Context.isCompatible_of_pairing (fun x y => Matrix.trace_mul_comm x y)
      fun (w v : Fin 2 → ℚ) => by
        show Matrix.trace (Matrix.vecMulVec w v) = (1 : ℚ) • (v ⬝ᵥ w)
        rw [Matrix.trace_vecMulVec, one_smul, dotProduct_comm])

/-- The 1-morphism of the columns and rows carries the Frobenius element `1 ⊗ 1` of the rational
numbers to the Frobenius element `e = ∑ Eᵢⱼ ⊗ Eⱼᵢ` of the `2 × 2` matrices, which exchanges the rows
of two matrices of rank one: `(w v ⊗ w' v') e = w v' ⊗ w' v` for columns `w`, `w'` and rows `v`,
`v'`. -/
theorem columns_element (w w' v v' : Fin 2 → ℚ) :
    (Matrix.vecMulVec w v ⊗ₜ[ℚ] Matrix.vecMulVec w' v') *
        Frobenius.MatrixWitness.copairing ℚ (Fin 2) =
      Matrix.vecMulVec w v' ⊗ₜ[ℚ] Matrix.vecMulVec w' v := by
  have h₁ : (rat 1).e = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
    show (((1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = _
    rw [inv_one, Units.val_one, one_smul]
  have h₂ : ∀ p q : Fin 2 → ℚ, FurtherTheorems.SeparableFrobenius.sandwich columns.f p q (1 : ℚ) =
      Matrix.vecMulVec p q := fun p q => by
    show columns.f.pairB (columns.f.M.str.rsmul (op 1) p) q = _
    rw [op_one, map_one]
    rfl
  have h₃ := (FurtherTheorems.SeparableFrobenius.coe_transferElement_eq_iff _ _ _).1
    (congrArg Subtype.val columns.compatible.element) w w' v v'
  exact h₃.trans ((congrArg _ h₁).trans
    ((TensorProduct.map_tmul _ _ _ _).trans (congrArg₂ _ (h₂ w v') (h₂ w' v))))

/-- The condition on the Frobenius elements follows from the one on the Frobenius forms: the
1-morphisms of `Frob` are the Morita contexts that carry the one form to the other. -/
theorem exists_hom_iff (k : Type) [CommRing k] (X Y : Frob k) (f : Context X.A Y.A) :
    (∃ F : X ⟶ Y, F.f = f) ↔ f.IsCompatible X.form Y.form :=
  ⟨by rintro ⟨F, rfl⟩; exact F.compatible.form, fun h =>
    ⟨⟨f, isFrobeniusCompatible_of_isCompatible X.frobenius Y.frobenius h⟩, rfl⟩⟩

/-- The pairings of the 1-morphism of the columns and rows from the rational numbers to the
`2 × 2` rational matrices are `ε (v ⊗ w) = v ⬝ᵥ w` and `η⁻¹ (w ⊗ v) = vecMulVec w v`. -/
theorem columns_apply (v w : Fin 2 → ℚ) :
    columns.f.counit.hom (tmul columns.f.N.str columns.f.M.str v w) = v ⬝ᵥ w ∧
      columns.f.unit.inv (tmul columns.f.M.str columns.f.N.str w v) = Matrix.vecMulVec w v :=
  ⟨rfl, rfl⟩

/-- The rational numbers and the `2 × 2` rational matrices, two objects of `Frob` with
different algebras, are joined by a 1-morphism. -/
theorem nonempty_hom_rat_matrix : Nonempty (rat 1 ⟶ matrix) :=
  ⟨columns⟩

/-- A commutative ring and the matrices over it, two algebras that are in general not isomorphic,
are joined by a 1-morphism of `Frob`. -/
theorem exists_hom_matrix (k : Type) [CommRing k] (ι : Type) [Fintype ι] [DecidableEq ι]
    [Inhabited ι] : ∃ X Y : Frob k, X.A = Alg2.of k k ∧ Y.A = Alg2.of k (Matrix ι ι k) ∧
      Nonempty (X ⟶ Y) := by
  let X : Frob k := ⟨Alg2.of k k, _, _, Frobenius.isSeparableAlgebra_groundRing k,
    Frobenius.isSymmetricFrobeniusTriple_groundRing (1 : kˣ)⟩
  let Y : Frob k := ⟨Alg2.of k (Matrix ι ι k), _, _,
    Frobenius.MatrixWitness.isSeparableAlgebra_matrix,
    Frobenius.MatrixWitness.isSymmetricFrobeniusTriple_trace_copairing (k := k) (n := ι)⟩
  refine ⟨X, Y, rfl, rfl, ⟨⟨Context.matrix k ι, isFrobeniusCompatible_of_isCompatible X.frobenius
    Y.frobenius (Context.isCompatible_of_pairing (fun x y => Matrix.trace_mul_comm x y)
      fun (w v : ι → k) => ?_)⟩⟩⟩
  show Matrix.trace (Matrix.vecMulVec w v) = (1 : k) • (v ⬝ᵥ w)
  rw [Matrix.trace_vecMulVec, one_smul, dotProduct_comm]

/-- Two Frobenius forms on a field that are joined by a 1-morphism of `Frob` are equal. -/
theorem form_eq_of_hom (k : Type) [Field k] (X Y : Frob k) (hX : X.A = Alg2.of k k)
    (hY : Y.A = Alg2.of k k) (F : X ⟶ Y) : X.form 1 = Y.form 1 := by
  obtain ⟨A, e, l, hs, hf⟩ := X
  obtain ⟨B, e', l', hs', hf'⟩ := Y
  obtain rfl : A = Alg2.of k k := hX
  obtain rfl : B = Alg2.of k k := hY
  have : Nontrivial (Alg2.of k k).carrier := inferInstanceAs (Nontrivial k)
  obtain ⟨n, m, hnm⟩ := F.f.exists_pairA_ne_zero
  have h₁ : l' (F.f.pairB m n) = l (F.f.pairA n m) := F.compatible.form.pairing m n
  rw [Context.pairB_eq_pairA (k := k) F.f m n] at h₁
  have h₂ : ∀ (φ : k →ₗ[k] k) (x : k), φ x = x * φ 1 := fun φ x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact mul_left_cancel₀ hnm ((h₂ l _).symm.trans (h₁.symm.trans (h₂ l' _)))

/-- The Frobenius form is part of a 1-morphism of `Frob`: from the rational numbers with the
Frobenius form `x ↦ 2 * x` to the `2 × 2` rational matrices with the trace, no 1-morphism has
the Morita context of the columns and the rows, since `tr (vecMulVec e e) = 1` and
`2 * (e ⬝ᵥ e) = 2` for the first basis vector `e`. -/
theorem hom_rat_two_matrix_f_ne (F : rat (Units.mk0 (2 : ℚ) two_ne_zero) ⟶ matrix) :
    F.f ≠ Context.matrix ℚ (Fin 2) := fun h => by
  have hc : (Context.matrix ℚ (Fin 2)).IsCompatible (rat (Units.mk0 (2 : ℚ) two_ne_zero)).form
      matrix.form := h ▸ F.compatible.form
  have h₁ : Matrix.trace (Matrix.vecMulVec (Pi.single 0 1 : Fin 2 → ℚ) (Pi.single 0 1)) =
      (2 : ℚ) • ((Pi.single 0 1 : Fin 2 → ℚ) ⬝ᵥ Pi.single 0 1) :=
    hc.pairing (Pi.single 0 1) (Pi.single 0 1)
  rw [Matrix.trace_vecMulVec] at h₁
  norm_num at h₁

/-- There is no 1-morphism of `Frob` between the rational numbers with the Frobenius forms
`x ↦ x` and `x ↦ 2 * x`. -/
theorem isEmpty_hom_rat_one_two :
    IsEmpty (rat 1 ⟶ rat (Units.mk0 (2 : ℚ) two_ne_zero)) := by
  refine ⟨fun F => ?_⟩
  have h : (1 : ℚ) * 1 = 2 * 1 := form_eq_of_hom ℚ _ _ rfl rfl F
  norm_num at h

/-- Every 1-morphism of `Frob` has a 1-morphism in the other direction, whose Morita context
is the inverse context. -/
theorem exists_hom_symm (k : Type) [CommRing k] (X Y : Frob k) (F : X ⟶ Y) :
    ∃ G : Y ⟶ X, G.f = F.f.symm :=
  ⟨⟨F.f.symm, isFrobeniusCompatible_of_isCompatible Y.frobenius X.frobenius
    (F.compatible.form.symm X.frobenius.symmetric)⟩, rfl⟩

/-- The Morita contexts of the identity 1-morphism and of a composite of 1-morphisms of `Frob`
are the identity context and the composite of the two contexts. -/
theorem id_f_comp_f (k : Type) [CommRing k] (X Y Z : Frob k) (F : X ⟶ Y) (G : Y ⟶ Z) :
    (𝟙 X : X ⟶ X).f = Context.refl X.A ∧ (F ≫ G).f = F.f.comp G.f :=
  ⟨rfl, rfl⟩

/-- The pairing of the composite of two 1-morphisms `(M, N, ε, η)` and `(M', N', ε', η')` of
`Frob` is assembled from the two pairings: `(n ⊗ n') ⊗ (m' ⊗ m) ↦ ε (n ⊗ ε' (n' ⊗ m') · m)`. -/
theorem comp_counit_tmul (k : Type) [CommRing k] (X Y Z : Frob k) (F : X ⟶ Y) (G : Y ⟶ Z)
    (n : F.f.N.carrier) (n' : G.f.N.carrier) (m' : G.f.M.carrier) (m : F.f.M.carrier) :
    (F ≫ G).f.counit.hom (tmul (F ≫ G).f.N.str (F ≫ G).f.M.str (tmul F.f.N.str G.f.N.str n n')
        (tmul G.f.M.str F.f.M.str m' m)) =
      F.f.counit.hom (tmul F.f.N.str F.f.M.str n
        (F.f.M.str.lsmul (G.f.counit.hom (tmul G.f.N.str G.f.M.str n' m')) m)) :=
  Context.compCounit_hom_tmul F.f G.f n n' m' m

/-- The 2-morphisms of `Frob` between two 1-morphisms are the isomorphisms of their Morita
contexts, and every 2-morphism is invertible. -/
theorem hom₂_eq_iso (k : Type) [CommRing k] (X Y : Frob k) (F G : X ⟶ Y) (a : F ⟶ G) :
    (F ⟶ G) = (F.f ≅ G.f) ∧ IsIso a :=
  ⟨rfl, (Frob.Hom.isoMk a).isIso_hom⟩

/-- 2-morphisms of `Frob` are composed componentwise: the two bimodule maps of a composite are
the composites of the bimodule maps. -/
theorem comp₂_hom (k : Type) [CommRing k] (X Y : Frob k) (F G H : X ⟶ Y) (a : F ⟶ G)
    (b : G ⟶ H) :
    (a ≫ b : F ⟶ H).hom.f = a.hom.f ≫ b.hom.f ∧ (a ≫ b : F ⟶ H).hom.g = a.hom.g ≫ b.hom.g ∧
      (𝟙 F : F ⟶ F).hom = 𝟙 F.f :=
  ⟨rfl, rfl, rfl⟩

/-- The whiskerings of a 2-morphism of `Frob` by a 1-morphism are the tensor products of its
bimodule maps with the identity maps: on pure tensors, `m' ⊗ m ↦ β m' ⊗ m` and
`n ⊗ n' ↦ n ⊗ β n'` for `F ◁ β`, and `m' ⊗ m ↦ m' ⊗ α m` and `n ⊗ n' ↦ α n ⊗ n'` for
`α ▷ G`. -/
theorem whisker_hom_tmul (k : Type) [CommRing k] (X Y Z : Frob k) (F F' : X ⟶ Y)
    (G G' : Y ⟶ Z) (α : F ⟶ F') (β : G ⟶ G') (m : F.f.M.carrier) (n : F.f.N.carrier)
    (m' : G.f.M.carrier) (n' : G.f.N.carrier) :
    (F ◁ β).hom.f (tmul G.f.M.str F.f.M.str m' m) = tmul G'.f.M.str F.f.M.str (β.hom.f m') m ∧
      (F ◁ β).hom.g (tmul F.f.N.str G.f.N.str n n') =
        tmul F.f.N.str G'.f.N.str n (β.hom.g n') ∧
      (α ▷ G).hom.f (tmul G.f.M.str F.f.M.str m' m) = tmul G.f.M.str F'.f.M.str m' (α.hom.f m) ∧
      (α ▷ G).hom.g (tmul F.f.N.str G.f.N.str n n') =
        tmul F'.f.N.str G.f.N.str (α.hom.g n) n' :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The associator and the unitors of `Frob` are the associativity and unit isomorphisms of
the composition of Morita contexts. -/
theorem associator_unitors (k : Type) [CommRing k] (W X Y Z : Frob k) (F : W ⟶ X) (G : X ⟶ Y)
    (H : Y ⟶ Z) :
    (α_ F G H).hom = Context.assoc F.f G.f H.f ∧ (λ_ F).hom = Context.leftUnitor F.f ∧
      (ρ_ F).hom = Context.rightUnitor F.f :=
  ⟨rfl, rfl, rfl⟩

/-- A stellar separable symmetric Frobenius algebra `(A, s, σ, e, λ)` gives the object
`(A, e, λ)` of `Frob`: the stellar structure is forgotten. -/
def ofFrobStar {k : Type} [CommRing k] (X : FrobStar k) : Frob k where
  A := X.A
  e := X.e
  form := X.form
  separable := X.separable
  frobenius := X.frobenius

/-- A 1-morphism `(f, φ)` of `Frob*` gives the 1-morphism `f` of `Frob`. -/
def ofFrobStarHom {k : Type} [CommRing k] {X Y : FrobStar k} (F : X ⟶ Y) :
    ofFrobStar X ⟶ ofFrobStar Y where
  f := F.f
  compatible := isFrobeniusCompatible_of_isCompatible X.frobenius Y.frobenius F.compatible

/-- Forgetting the stellar structures is compatible with the identity 1-morphisms and with the
composition of 1-morphisms of `Frob*` and of `Frob`. -/
theorem ofFrobStarHom_id_comp (k : Type) [CommRing k] (X Y Z : FrobStar k) (F : X ⟶ Y)
    (G : Y ⟶ Z) :
    ofFrobStarHom (𝟙 X) = 𝟙 (ofFrobStar X) ∧
      ofFrobStarHom (F ≫ G) = ofFrobStarHom F ≫ ofFrobStarHom G :=
  ⟨rfl, rfl⟩

end Morita.FrobSanity
