/-
Tests for the symmetric monoidal Morita bicategory.
-/
import Canon.Morita.SymmetricMonoidal
import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Canon.Lemmas.Morita.CellNotNatural
import Canon.Lemmas.Morita.Companion
import Canon.Lemmas.Morita.MatrixContext
import Canon.Lemmas.Morita.ToBimod
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for `Morita.Alg2.symMonBicat`

* The objects, the tensor product of objects, of bimodules and of maps of bimodules, and the unit;
  the tensor product of bimodules is that of the bicategory of algebras made from Mathlib's.
* The components of the associator, of the unitors and of the braiding are free of rank one on
  `1`, with the right action through the canonical isomorphism of algebras; over `k × k` the
  braiding is not an identity, and the double braiding is.
* The naturality squares rearrange the tensor factors.
* The pentagonator, the 2-unitors, the hexagonators, the syllepsis, and the units and counits
  take the generator to the generator, and are the only maps of bimodules that do.
* In intrinsic terms: the 2-endomorphisms of the identity of the unit are the ground ring `k`,
  with composition its multiplication, and over `k × k` the braiding of an object with itself is
  not an identity.
* Naturality at companions of isomorphisms forces the elements of a syllepsis, a pentagonator
  and hexagonators to be natural in the algebras, so one component of them cannot be changed alone.
* The row vectors `k^(n + 1)` are an invertible 1-cell from `k` to the matrices that is the
  companion of no isomorphism of algebras, and the braiding is natural at it.
-/

namespace Morita.Alg2.SymMonBicatSanity

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

open Bimodule Morita.Alg2

variable (k : Type u) [CommRing k]

/-- The monoidal structure of `symMonBicat k`, on `Alg2 k`. -/
abbrev mon : MonoidalBicategory (Alg2.{u} k) :=
  (symMonBicat k).monoidal

/-- The symmetric structure of `symMonBicat k`, on `Alg2 k`. -/
abbrev sym : SymmetricMonoidalBicategory (mon k).toTensorAssociator (mon k).pentagonator
    (mon k).associahedron (mon k).tensorUnit (mon k).twoUnitors :=
  (symMonBicat k).symmetric


/-! ### Objects, bimodules and their tensor product -/

theorem carrier_eq : (symMonBicat k).carrier = Alg2.{u} k :=
  rfl

theorem tensor_eq : (mon k).tensor = tensor k :=
  rfl

theorem tensorObj_eq (A B : Alg2.{u} k) :
    (mon k).tensorObj A B = of k (A.carrier ⊗[k] B.carrier) :=
  rfl

theorem unit_eq : (mon k).tensorUnit.unit = of k k :=
  rfl

theorem tensorHom_smul {A A' B B' : Alg2.{u} k} (M : A ⟶ A') (N : B ⟶ B') (a : A) (b : B)
    (a' : A') (b' : B') (m : M.carrier) (n : N.carrier) :
    ((mon k).tensorHom M N).str.lsmul (a ⊗ₜ[k] b)
        (((mon k).tensorHom M N).str.rsmul (op (a' ⊗ₜ[k] b')) (m ⊗ₜ[k] n)) =
      M.str.lsmul a (M.str.rsmul (op a') m) ⊗ₜ[k] N.str.lsmul b (N.str.rsmul (op b') n) :=
  rfl

theorem tensorHomIso_tmul {A A' B B' : Alg2.{u} k} {M M' : A ⟶ A'} {N N' : B ⟶ B'} (e : M ≅ M')
    (e' : N ≅ N') (m : M.carrier) (n : N.carrier) :
    ((mon k).tensorHomIso e e').hom (m ⊗ₜ[k] n) = e.hom m ⊗ₜ[k] e'.hom n :=
  rfl

attribute [local instance] Bimod.monBicategory in
/-- The tensor product of bimodules is the one of `CategoryTheory.MoritaAlg`, the bicategory of
algebras made from the monoid objects and the bimodule objects of Mathlib. -/
theorem tensorHom_toBimod {A A' B B' : Alg2.{u} k} (M : A ⟶ A') (N : B ⟶ B') :
    (MoritaAlg.tensorHom (A := AlgCat.of k A.carrier) (B := AlgCat.of k A'.carrier)
        (A' := AlgCat.of k B.carrier) (B' := AlgCat.of k B'.carrier)
        (InducedBicategory.mkHom (BimoduleCat.toBimod M))
        (InducedBicategory.mkHom (BimoduleCat.toBimod N))).hom =
      BimoduleCat.toBimod ((mon k).tensorHom M N) := by
  have ext {R S : Mon (ModuleCat.{u} k)} (P Q : Bimod R S) (h : P.X = Q.X)
      (hl : HEq P.actLeft Q.actLeft) (hr : HEq P.actRight Q.actRight) : P = Q := by
    cases P; cases Q; cases h; cases hl; cases hr; rfl
  refine ext _ _ rfl (heq_of_eq (ModuleCat.hom_ext ?_)) (heq_of_eq (ModuleCat.hom_ext ?_))
  · exact TensorProduct.ext_fourfold' fun a b m n => rfl
  · exact TensorProduct.ext_fourfold' fun m n a b => rfl

/-! ### The components -/

theorem lsmul_assocApp (A B C : Alg2.{u} k) (x : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier) :
    ((mon k).assocApp A B C).str.lsmul x
      (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier) = x :=
  mul_one x

theorem rsmul_assocApp (A B C : Alg2.{u} k) (x : A.carrier) (y : B.carrier) (z : C.carrier) :
    ((mon k).assocApp A B C).str.rsmul (op (x ⊗ₜ[k] (y ⊗ₜ[k] z)))
      (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier) = (x ⊗ₜ[k] y) ⊗ₜ[k] z :=
  one_mul ((x ⊗ₜ[k] y) ⊗ₜ[k] z)

theorem rsmul_lApp (A : Alg2.{u} k) (x : A.carrier) :
    ((mon k).tensorUnit.lApp A).str.rsmul (op x) (1 : k ⊗[k] A.carrier) = (1 : k) ⊗ₜ[k] x :=
  one_mul ((1 : k) ⊗ₜ[k] x)

theorem rsmul_rApp (A : Alg2.{u} k) (x : A.carrier) :
    ((mon k).tensorUnit.rApp A).str.rsmul (op x) (1 : A.carrier ⊗[k] k) = x ⊗ₜ[k] (1 : k) :=
  one_mul (x ⊗ₜ[k] (1 : k))

theorem lsmul_bApp (A B : Alg2.{u} k) (x : A.carrier ⊗[k] B.carrier) :
    ((sym k).braiding.bApp A B).str.lsmul x (1 : A.carrier ⊗[k] B.carrier) = x :=
  mul_one x

/-- The braiding exchanges the two factors: `1 · (y ⊗ x) = x ⊗ y`. -/
theorem rsmul_bApp (A B : Alg2.{u} k) (x : A.carrier) (y : B.carrier) :
    ((sym k).braiding.bApp A B).str.rsmul (op (y ⊗ₜ[k] x))
      (1 : A.carrier ⊗[k] B.carrier) = x ⊗ₜ[k] y :=
  one_mul (x ⊗ₜ[k] y)

/-- The braiding is not an identity. -/
theorem bApp_not_iso_id [Nontrivial k] :
    ¬ Nonempty ((sym k).braiding.bApp (of k (k × k)) (of k (k × k)) ≅
      𝟙 (tensorObj (of k (k × k)) (of k (k × k)))) := fun ⟨φ⟩ =>
  comm_prod_ne_refl (k := k) (eq_of_iso_companion
    (A := tensorObj (of k (k × k)) (of k (k × k))) (fun x y => mul_comm x y)
    (φ ≪≫ idIsoCompanionRefl _))

/-- The syllepsis trivialises the double braiding. -/
theorem fullTwistIso_one (A B : Alg2.{u} k) :
    ((sym k).syllepsis.fullTwistIso A B).hom
        (tmul ((sym k).braiding.bApp A B).str ((sym k).braiding.bApp B A).str
          (1 : A.carrier ⊗[k] B.carrier) (1 : B.carrier ⊗[k] A.carrier)) =
      (1 : A.carrier ⊗[k] B.carrier) :=
  (inferInstance : Preserves ((syllepsis k).fullTwistIso A B).hom).map_base

/-! ### The naturality squares -/

theorem assocNat_tmul {A A' B B' C C' : Alg2.{u} k} (M : A ⟶ A') (N : B ⟶ B') (P : C ⟶ C')
    (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    ((mon k).assocNat M N P).hom
        (tmul ((mon k).tensorHom ((mon k).tensorHom M N) P).str
          ((mon k).assocApp A' B' C').str ((m ⊗ₜ[k] n) ⊗ₜ[k] p)
          (1 : (A'.carrier ⊗[k] B'.carrier) ⊗[k] C'.carrier)) =
      tmul ((mon k).assocApp A B C).str
        ((mon k).tensorHom M ((mon k).tensorHom N P)).str
        (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier) (m ⊗ₜ[k] (n ⊗ₜ[k] p)) :=
  let : Based M := ⟨m⟩
  let : Based N := ⟨n⟩
  let : Based P := ⟨p⟩
  (inferInstance : Preserves ((tensorAssociator k).assocNat M N P).hom).map_base

theorem bNat_tmul {A A' B B' : Alg2.{u} k} (M : A ⟶ A') (N : B ⟶ B') (m : M.carrier)
    (n : N.carrier) :
    ((sym k).braiding.bNat M N).hom
        (tmul ((mon k).tensorHom M N).str ((sym k).braiding.bApp A' B').str
          (m ⊗ₜ[k] n) (1 : A'.carrier ⊗[k] B'.carrier)) =
      tmul ((sym k).braiding.bApp A B).str ((mon k).tensorHom N M).str
        (1 : A.carrier ⊗[k] B.carrier) (n ⊗ₜ[k] m) :=
  let : Based M := ⟨m⟩
  let : Based N := ⟨n⟩
  (inferInstance : Preserves ((braiding k).bNat M N).hom).map_base

theorem lNat_tmul {A A' : Alg2.{u} k} (M : A ⟶ A') (m : M.carrier) :
    ((mon k).tensorUnit.lNat M).hom
        (tmul ((mon k).tensorHom (𝟙 (mon k).tensorUnit.unit) M).str ((mon k).tensorUnit.lApp A').str
          ((1 : k) ⊗ₜ[k] m) (1 : k ⊗[k] A'.carrier)) =
      tmul ((mon k).tensorUnit.lApp A).str M.str (1 : k ⊗[k] A.carrier) m :=
  let : Based M := ⟨m⟩
  (inferInstance : Preserves ((tensorUnit k).lNat M).hom).map_base

theorem rNat_tmul {A A' : Alg2.{u} k} (M : A ⟶ A') (m : M.carrier) :
    ((mon k).tensorUnit.rNat M).hom
        (tmul ((mon k).tensorHom M (𝟙 (mon k).tensorUnit.unit)).str ((mon k).tensorUnit.rApp A').str
          (m ⊗ₜ[k] (1 : k)) (1 : A'.carrier ⊗[k] k)) =
      tmul ((mon k).tensorUnit.rApp A).str M.str (1 : A.carrier ⊗[k] k) m :=
  let : Based M := ⟨m⟩
  (inferInstance : Preserves ((tensorUnit k).rNat M).hom).map_base

/-! ### The structure 2-cells -/

theorem pentagonator_one (A B C D : Alg2.{u} k) :
    ((mon k).pentagonator.app A B C D).hom
        (tmul ((mon k).tensorHom ((mon k).assocApp A B C) (𝟙 D)).str
          ((mon k).assocApp A ((mon k).tensorObj B C) D ≫
            (mon k).tensorHom (𝟙 A) ((mon k).assocApp B C D)).str
          ((1 : ((A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier)) ⊗ₜ[k] (1 : D.carrier))
          (tmul ((mon k).assocApp A ((mon k).tensorObj B C) D).str
            ((mon k).tensorHom (𝟙 A) ((mon k).assocApp B C D)).str
            (1 : (A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier)) ⊗[k] D.carrier)
            ((1 : A.carrier) ⊗ₜ[k] (1 : ((B.carrier ⊗[k] C.carrier) ⊗[k] D.carrier))))) =
      tmul ((mon k).assocApp ((mon k).tensorObj A B) C D).str
        ((mon k).assocApp A B ((mon k).tensorObj C D)).str
        (1 : ((A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier) ⊗[k] D.carrier)
        (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] (C.carrier ⊗[k] D.carrier)) :=
  (inferInstance : Preserves ((pentagonator k).app A B C D).hom).map_base

theorem twoUnitor_left_one (A B : Alg2.{u} k) :
    ((mon k).twoUnitors.leftApp A B).hom
        (tmul ((mon k).assocApp (of k k) A B).str
          ((mon k).tensorUnit.lApp ((mon k).tensorObj A B)).str
          (1 : (k ⊗[k] A.carrier) ⊗[k] B.carrier) (1 : k ⊗[k] (A.carrier ⊗[k] B.carrier))) =
      (1 : k ⊗[k] A.carrier) ⊗ₜ[k] (1 : B.carrier) :=
  (inferInstance : Preserves ((twoUnitors k).leftApp A B).hom).map_base

theorem twoUnitor_middle_one (A B : Alg2.{u} k) :
    ((mon k).twoUnitors.middleApp A B).hom
        (tmul ((mon k).assocApp A (of k k) B).str
          ((mon k).tensorHom (𝟙 A) ((mon k).tensorUnit.lApp B)).str
          (1 : (A.carrier ⊗[k] k) ⊗[k] B.carrier)
          ((1 : A.carrier) ⊗ₜ[k] (1 : k ⊗[k] B.carrier))) =
      (1 : A.carrier ⊗[k] k) ⊗ₜ[k] (1 : B.carrier) :=
  (inferInstance : Preserves ((twoUnitors k).middleApp A B).hom).map_base

theorem twoUnitor_right_one (A B : Alg2.{u} k) :
    ((mon k).twoUnitors.rightApp A B).hom
        (tmul ((mon k).assocApp A B (of k k)).str
          ((mon k).tensorHom (𝟙 A) ((mon k).tensorUnit.rApp B)).str
          (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] k)
          ((1 : A.carrier) ⊗ₜ[k] (1 : B.carrier ⊗[k] k))) =
      (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] k) :=
  (inferInstance : Preserves ((twoUnitors k).rightApp A B).hom).map_base

theorem hexagonatorR_one (A B C : Alg2.{u} k) :
    ((sym k).hexagonators.hexR A B C).hom
        (tmul ((mon k).assocApp A B C).str
          ((sym k).braiding.bApp A ((mon k).tensorObj B C) ≫ (mon k).assocApp B C A).str
          (1 : ((A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier))
          (tmul ((sym k).braiding.bApp A ((mon k).tensorObj B C)).str ((mon k).assocApp B C A).str
            (1 : (A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier))) (1 : ((B.carrier ⊗[k] C.carrier) ⊗[k] A.carrier)))) =
      tmul ((mon k).tensorHom ((sym k).braiding.bApp A B) (𝟙 C)).str
        ((mon k).assocApp B A C ≫ (mon k).tensorHom (𝟙 B) ((sym k).braiding.bApp A C)).str
        ((1 : (A.carrier ⊗[k] B.carrier)) ⊗ₜ[k] (1 : C.carrier))
        (tmul ((mon k).assocApp B A C).str ((mon k).tensorHom (𝟙 B) ((sym k).braiding.bApp A C)).str
          (1 : ((B.carrier ⊗[k] A.carrier) ⊗[k] C.carrier)) ((1 : B.carrier) ⊗ₜ[k] (1 : (A.carrier ⊗[k] C.carrier)))) :=
  (inferInstance : Preserves ((hexagonators k).hexR A B C).hom).map_base

theorem hexagonatorS_one (A B C : Alg2.{u} k) :
    ((sym k).hexagonators.hexS A B C).hom
        (tmul ((mon k).assocInvApp A B C).str
          ((sym k).braiding.bApp ((mon k).tensorObj A B) C ≫ (mon k).assocInvApp C A B).str
          (1 : (A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier)))
          (tmul ((sym k).braiding.bApp ((mon k).tensorObj A B) C).str ((mon k).assocInvApp C A B).str
            (1 : ((A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier)) (1 : (C.carrier ⊗[k] (A.carrier ⊗[k] B.carrier))))) =
      tmul ((mon k).tensorHom (𝟙 A) ((sym k).braiding.bApp B C)).str
        ((mon k).assocInvApp A C B ≫ (mon k).tensorHom ((sym k).braiding.bApp A C) (𝟙 B)).str
        ((1 : A.carrier) ⊗ₜ[k] (1 : (B.carrier ⊗[k] C.carrier)))
        (tmul ((mon k).assocInvApp A C B).str ((mon k).tensorHom ((sym k).braiding.bApp A C) (𝟙 B)).str
          (1 : (A.carrier ⊗[k] (C.carrier ⊗[k] B.carrier))) ((1 : (A.carrier ⊗[k] C.carrier)) ⊗ₜ[k] (1 : B.carrier))) :=
  (inferInstance : Preserves ((hexagonators k).hexS A B C).hom).map_base

theorem syllepsis_one (A B : Alg2.{u} k) :
    ((sym k).syllepsis.app A B).hom (1 : A.carrier ⊗[k] B.carrier) =
      (1 : A.carrier ⊗[k] B.carrier) :=
  (inferInstance : Preserves ((syllepsis k).app A B).hom).map_base

/-- A map of bimodules with the value of the syllepsis at `1` is the syllepsis. -/
theorem syllepsis_unique (A B : Alg2.{u} k)
    (f : (sym k).braiding.bApp A B ⟶ (sym k).braiding.bInvApp B A)
    (h : f (1 : A.carrier ⊗[k] B.carrier) = (1 : A.carrier ⊗[k] B.carrier)) :
    f = ((sym k).syllepsis.app A B).hom :=
  have : Preserves (f := (braiding k).bApp A B) (g := (braiding k).bInvApp B A) f := ⟨h⟩
  eq_of_preserves (f := (braiding k).bApp A B) (g := (braiding k).bInvApp B A) f
    ((syllepsis k).app A B).hom

theorem assocUnitIso_one (A B C : Alg2.{u} k) :
    ((mon k).assocUnitIso A B C).hom (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier) =
      tmul ((mon k).assocApp A B C).str ((mon k).assocInvApp A B C).str
        (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier)
        (1 : A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier)) :=
  (inferInstance : Preserves ((tensorAssociator k).assocUnitIso A B C).hom).map_base

theorem assocCounitIso_one (A B C : Alg2.{u} k) :
    ((mon k).assocCounitIso A B C).hom
        (tmul ((mon k).assocInvApp A B C).str ((mon k).assocApp A B C).str
          (1 : A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier))
          (1 : (A.carrier ⊗[k] B.carrier) ⊗[k] C.carrier)) =
      (1 : A.carrier ⊗[k] (B.carrier ⊗[k] C.carrier)) :=
  (inferInstance : Preserves ((tensorAssociator k).assocCounitIso A B C).hom).map_base

theorem bCounitIso_one (A B : Alg2.{u} k) :
    ((sym k).braiding.bCounitIso A B).hom
        (tmul ((sym k).braiding.bInvApp A B).str ((sym k).braiding.bApp A B).str
          (1 : B.carrier ⊗[k] A.carrier) (1 : A.carrier ⊗[k] B.carrier)) =
      (1 : B.carrier ⊗[k] A.carrier) :=
  (inferInstance : Preserves ((braiding k).bCounitIso A B).hom).map_base

/-! ### An example -/

/-- Over the integers the braiding of `ℤ × ℤ` with itself sends `(0, 1) ⊗ (1, 0)` to
`(1, 0) ⊗ (0, 1)`, not to itself. -/
theorem rsmul_bApp_int :
    ((sym ℤ).braiding.bApp (of ℤ (ℤ × ℤ)) (of ℤ (ℤ × ℤ))).str.rsmul
        (op ((((0, 1) : ℤ × ℤ)) ⊗ₜ[ℤ] (((1, 0) : ℤ × ℤ))))
        (1 : (ℤ × ℤ) ⊗[ℤ] (ℤ × ℤ)) =
      ((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ) :=
  one_mul (((1, 0) : ℤ × ℤ) ⊗ₜ[ℤ] ((0, 1) : ℤ × ℤ))

/-- The row vectors are an invertible 1-cell from `ℚ` to the `2 × 2` rational matrices, with the
column vectors as inverse, and no isomorphism of algebras has it as companion: the two algebras
are not isomorphic. -/
theorem exists_invertible_not_companion :
    Nonempty (Context.rowCell ℚ (Fin 2) ≫ Context.columnCell ℚ (Fin 2) ≅ 𝟙 (of ℚ ℚ)) ∧
      Nonempty (Context.columnCell ℚ (Fin 2) ≫ Context.rowCell ℚ (Fin 2) ≅
        𝟙 (of ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ∧
      IsEmpty (ℚ ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨⟨Context.matrixCounit ℚ (Fin 2)⟩, ⟨Context.matrixUnitInv ℚ (Fin 2)⟩, ⟨fun e => ?_⟩⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_self, Module.finrank_matrix, Module.finrank_self] at h
  simp at h

/-- At the row vectors the naturality square of the braiding exchanges a row `v` with an
element of `B`, so the braiding is natural at 1-cells that come from no map of algebras. -/
theorem bNat_rowCell_tmul (B : Alg2.{u} k) (n : ℕ) (v : Fin (n + 1) → k) (b : B.carrier) :
    ((sym k).braiding.bNat (Context.rowCell k (Fin (n + 1))) (𝟙 B)).hom
        (tmul ((mon k).tensorHom (Context.rowCell k (Fin (n + 1))) (𝟙 B)).str
          ((sym k).braiding.bApp (of k (Matrix (Fin (n + 1)) (Fin (n + 1)) k)) B).str
          (v ⊗ₜ[k] b) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k ⊗[k] B.carrier)) =
      tmul ((sym k).braiding.bApp (of k k) B).str
        ((mon k).tensorHom (𝟙 B) (Context.rowCell k (Fin (n + 1)))).str
        (1 : k ⊗[k] B.carrier) (b ⊗ₜ[k] v) :=
  bNat_tmul k (Context.rowCell k (Fin (n + 1))) (𝟙 B) v b

/-! ### Properties that mention nothing but the symmetric monoidal bicategory -/

/-- The 2-endomorphisms of the identity of the unit object form the ground ring `k`, composition
being the multiplication: the unit is `k` and all bimodules are `k`-linear. -/
theorem unit_end_equiv :
    ∃ e : ((𝟙 (symMonBicat k).monoidal.tensorUnit.unit) ⟶ (𝟙 (symMonBicat k).monoidal.tensorUnit.unit)) ≃ k,
      ∀ f g, e (f ≫ g) = e f * e g := by
  let I : Alg2.{u} k := of k k
  let e : ((𝟙 I : I ⟶ I) ⟶ (𝟙 I : I ⟶ I)) ≃ k :=
    { toFun := fun f => f (1 : k)
      invFun := fun r => BimoduleCat.Hom.mk' (M := (𝟙 I : I ⟶ I)) (N := (𝟙 I : I ⟶ I))
        (LinearMap.lsmul k k r)
        ⟨fun (a x : k) => mul_left_comm r a x,
          fun (a : kᵐᵒᵖ) (x : k) => (mul_assoc r x a.unop).symm⟩
      left_inv := fun f => hom₂_ext_apply fun (x : k) => by
        have h : f (x * 1 : k) = (x * f (1 : k) : k) := map_lsmul f x (1 : k)
        exact (mul_comm (f (1 : k) : k) x).trans (h.symm.trans (congrArg f (mul_one x)))
      right_inv := fun r => mul_one r }
  refine ⟨e, fun (f g : (𝟙 I : I ⟶ I) ⟶ (𝟙 I : I ⟶ I)) => ?_⟩
  let a : k := f (1 : k)
  have h : g (a * 1 : k) = (a * g (1 : k) : k) := map_lsmul g a (1 : k)
  exact (congrArg g (mul_one a).symm).trans h

/-- Some object has a braiding with itself that is not isomorphic to an identity. -/
theorem exists_braiding_not_iso_id [Nontrivial k] :
    ∃ X : (symMonBicat k).carrier,
      IsEmpty ((sym k).braiding.bApp X X ≅ 𝟙 ((mon k).tensorObj X X)) :=
  ⟨of k (k × k), not_nonempty_iff.1 (bApp_not_iso_id k)⟩

/-! ### Naturality of the structure 2-cells at bimodules -/

/-- The elements of the syllepsis are natural in isomorphisms of algebras. -/
theorem syllepsis_natural {A B A' B' : Alg2.{u} k} (e : A.carrier ≃ₐ[k] A'.carrier)
    (e' : B.carrier ≃ₐ[k] B'.carrier) :
    Algebra.TensorProduct.congr e e'
        (((sym k).syllepsis.app A B).hom (1 : A.carrier ⊗[k] B.carrier)) =
      ((sym k).syllepsis.app A' B').hom (1 : A'.carrier ⊗[k] B'.carrier) :=
  syllepsis_app_natural (sym k).syllepsis e e'

/-- For `X = k × k` and `-1 ≠ 1`, some invertible 2-cell between the two braidings of `X` with
itself is the component of no syllepsis of this braiding. -/
theorem exists_iso_not_syllepsis (hk : (-1 : k) ≠ 1) :
    ∃ e : (sym k).braiding.bApp (of k (k × k)) (of k (k × k)) ≅
        (sym k).braiding.bInvApp (of k (k × k)) (of k (k × k)),
      ∀ σ : Syllepsis (sym k).braiding, σ.app (of k (k × k)) (of k (k × k)) ≠ e :=
  exists_iso_not_syllepsis_app hk

/-- For `X = k × k` and `-1 ≠ 1`, the pentagonator cannot be changed at `(X, X, X, X)` alone by
every automorphism of its target. -/
theorem exists_iso_not_pentagonator (hk : (-1 : k) ≠ 1) :
    let X : Alg2.{u} k := of k (k × k)
    let T := (mon k).toTensorAssociator
    ∃ e : T.assocApp (T.tensorObj X X) X X ≫ T.assocApp X X (T.tensorObj X X) ≅
        T.assocApp (T.tensorObj X X) X X ≫ T.assocApp X X (T.tensorObj X X),
      ∀ π : Pentagonator T, π.app X X X X ≠ (mon k).pentagonator.app X X X X ≪≫ e :=
  let ⟨e, he⟩ := exists_iso_not_pentagonator_app hk
  ⟨e, fun π => he π (Morita.Alg2.pentagonator k) inferInstance⟩

/-- The same for both hexagonators at `(X, X, X)`. -/
theorem exists_iso_not_hexagonators (hk : (-1 : k) ≠ 1) :
    let X : Alg2.{u} k := of k (k × k)
    let T := (mon k).toTensorAssociator
    let β := (sym k).braiding
    (∃ e : T.tensorHom (β.bApp X X) (𝟙 X) ≫ T.assocApp X X X ≫ T.tensorHom (𝟙 X) (β.bApp X X) ≅
          T.tensorHom (β.bApp X X) (𝟙 X) ≫ T.assocApp X X X ≫ T.tensorHom (𝟙 X) (β.bApp X X),
        ∀ H : Hexagonators β, H.hexR X X X ≠ (sym k).hexagonators.hexR X X X ≪≫ e) ∧
      ∃ e : T.tensorHom (𝟙 X) (β.bApp X X) ≫ T.assocInvApp X X X ≫ T.tensorHom (β.bApp X X) (𝟙 X) ≅
          T.tensorHom (𝟙 X) (β.bApp X X) ≫ T.assocInvApp X X X ≫ T.tensorHom (β.bApp X X) (𝟙 X),
        ∀ H : Hexagonators β, H.hexS X X X ≠ (sym k).hexagonators.hexS X X X ≪≫ e :=
  let ⟨e, he⟩ := exists_iso_not_hexR hk
  let ⟨e', he'⟩ := exists_iso_not_hexS hk
  ⟨⟨e, fun H => he H (hexagonators k) inferInstance⟩,
    e', fun H => he' H (hexagonators k) inferInstance⟩

end Morita.Alg2.SymMonBicatSanity
