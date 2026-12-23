/-
The Serre composite of a commutative algebra in the Morita bicategory.
-/
import Canon.Lemmas.Morita.Cospan
import Canon.Lemmas.Morita.SplitAlgebraDual
import Canon.CategoryTheory.Bicategory.Monoidal.SerreAutomorphism

/-!
# The Serre composite of a commutative algebra

A commutative `k`-algebra `A` is dual to itself in the Morita bicategory, by `A` as an
`(A ⊗ A, k)`-bimodule and as a `(k, A ⊗ A)`-bimodule
(`Morita.Alg2.SplitAlgebraDual.multPair`).  When these two are adjoint, the composite that
defines the Serre automorphism from them is the bimodule `A`.

## Main definitions

* `Morita.Alg2.commSerreIso A`: the composite that defines the Serre automorphism from the
  evaluation and the coevaluation is the identity.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita.Alg2

open Bimodule

section Abbreviations

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The multiplication of a commutative algebra, as a homomorphism of algebras. -/
abbrev mulHom : A ⊗[k] A →ₐ[k] A :=
  Algebra.TensorProduct.lmul' k (S := A)

/-- The associativity isomorphism of the tensor cube of an algebra. -/
abbrev assocA : (A ⊗[k] A) ⊗[k] A ≃ₐ[k] A ⊗[k] (A ⊗[k] A) :=
  Algebra.TensorProduct.assoc k k k A A A

/-- The algebra `A ⊗ A` as an object of the Morita bicategory. -/
abbrev tensorSq : Alg2.{u} k :=
  tensorObj (of k A) (of k A)

/-- The algebra `(A ⊗ A) ⊗ A` as an object of the Morita bicategory. -/
abbrev tensorCube : Alg2.{u} k :=
  tensorObj (tensorObj (of k A) (of k A)) (of k A)

/-- The algebra `A ⊗ (A ⊗ A)` as an object of the Morita bicategory. -/
abbrev tensorCube' : Alg2.{u} k :=
  tensorObj (of k A) (tensorObj (of k A) (of k A))

end Abbreviations

section Relations

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]

/-- Two factors of a composite of cospans, related by an element of the middle algebra. -/
theorem tmul_move {C D E : Alg2.{u} k} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : C.carrier →ₐ[k] R) (ψ : D.carrier →ₐ[k] R) (φ' : D.carrier →ₐ[k] R')
    (ψ' : E.carrier →ₐ[k] R') (d : D.carrier) {x x' : R} {y y' : R'} (hx : x * ψ d = x')
    (hy : φ' d * y = y') :
    tmul (cospan φ ψ).str (cospan φ' ψ').str x' y =
      tmul (cospan φ ψ).str (cospan φ' ψ').str x y' := by
  exact SplitAlgebraDual.tmul_pass (M := cospan φ ψ) (N := cospan φ' ψ') d hx.symm hy

/-- The map `a ↦ (a ⊗ 1) ⊗ (1 ⊗ 1)`, a section of the multiplication of four factors. -/
def fourSection : A →ₗ[k] (A ⊗[k] A) ⊗[k] (A ⊗[k] A) :=
  (TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A)).flip 1 ∘ₗ (TensorProduct.mk k A A).flip 1

/-- The section is a right inverse of the multiplication. -/
theorem lift_fourSection (q : A) :
    TensorProduct.lift ((LinearMap.mul k A).compl₁₂
      (AlgHom.toLinearMap (mulHom k A))
      (AlgHom.toLinearMap (mulHom k A))) (fourSection (k := k) q) = q := by
  show mulHom k A (q ⊗ₜ[k] 1) *
    mulHom k A 1 = q
  simp

/-- If every pure tensor has the class of the section of its product, so has every tensor. -/
theorem fourSection_mul {B D C : Alg2.{u} k} (φ : B.carrier →ₐ[k] A ⊗[k] A)
    (ψ : D.carrier →ₐ[k] A ⊗[k] A) (φ' : D.carrier →ₐ[k] A ⊗[k] A)
    (ψ' : C.carrier →ₐ[k] A ⊗[k] A)
    (h : ∀ a b c d : A,
      tmul (cospan φ ψ).str (cospan φ' ψ').str (a ⊗ₜ[k] b) (c ⊗ₜ[k] d) =
        tmul (cospan φ ψ).str (cospan φ' ψ').str ((a * b * c * d) ⊗ₜ[k] (1 : A))
          (1 : A ⊗[k] A))
    (x y : A ⊗[k] A) :
    Submodule.mkQ (balancing (cospan φ ψ).str (cospan φ' ψ').str)
        (fourSection (mulHom k A x * mulHom k A y)) =
      tmul (cospan φ ψ).str (cospan φ' ψ').str x y := by
  refine LinearMap.congr_fun₂ (f := ((LinearMap.mul k A).compl₁₂
      (AlgHom.toLinearMap (mulHom k A))
      (AlgHom.toLinearMap (mulHom k A))).compr₂
        ((Submodule.mkQ (balancing (cospan φ ψ).str (cospan φ' ψ').str)) ∘ₗ fourSection))
    (g := tmul (cospan φ ψ).str (cospan φ' ψ').str) ?_ x y
  refine TensorProduct.ext' fun a b => TensorProduct.ext' fun c d => ?_
  refine Eq.trans ?_ (h a b c d).symm
  show Submodule.mkQ _ (((a * b * (c * d)) ⊗ₜ[k] (1 : A)) ⊗ₜ[k] (1 : A ⊗[k] A)) = _
  rw [← mul_assoc]
  rfl

end Relations

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]

/-- The first three factors of the Serre composite are a cospan. -/
def serreLeft :
    ((tensorUnit k).rInvApp (of k A) ≫ (tensorAssociator k).tensorHom (𝟙 (of k A)) (SplitAlgebraDual.multCoev k A)) ≫
        (tensorAssociator k).assocInvApp (of k A) (of k A) (of k A) ≅
      cospan (C := of k A) (D := tensorCube k A)
        ((Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k A)).comp
            (Algebra.TensorProduct.rid k k A).symm.toAlgHom)
        ((Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A)).comp (assocA k A).toAlgHom) :=
  compIso
    (compIso (rightUnitorInvCospan A)
        (idTensorCospan A (X := of k k) (Y := tensorSq k A) (Algebra.ofId k A) (mulHom k A))
      (cospanCompLeft (C := of k A) (D := A ⊗[k] k) (E := tensorCube' k A) _ _ _))
    (associatorInvCospan A A A)
    (cospanCompRight (C := of k A) (D := A ⊗[k] (A ⊗[k] A)) (E := tensorCube k A) _ _ _)

/-- The last two factors of the Serre composite are a cospan. -/
def serreEnd :
    (tensorAssociator k).tensorHom (𝟙 (of k A)) (SplitAlgebraDual.multEv k A) ≫ (tensorUnit k).rApp (of k A) ≅
      cospan (C := tensorCube' k A) (D := of k A)
          (Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A))
        ((Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k A)).comp
            (Algebra.TensorProduct.rid k k A).symm.toAlgHom) :=
  compIso (idTensorCospan A (X := tensorSq k A) (Y := of k k) (mulHom k A) (Algebra.ofId k A))
      (rightUnitorCospan A)
    (cospanCompRight (C := tensorCube' k A) (D := A ⊗[k] k) (E := of k A) _ _ _)

/-- The braiding tensored with an identity is a cospan. -/
def braidTensorCospan :
    (tensorAssociator k).tensorHom ((braiding k).bApp (of k A) (of k A)) (𝟙 (of k A)) ≅
      cospan (C := tensorCube k A) (D := tensorCube k A) (AlgHom.id k ((A ⊗[k] A) ⊗[k] A))
        (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k A A).symm.toAlgHom
            (AlgHom.id k A)) :=
  (tensorAssociator k).tensorHomIso (braidingCospan A A) (Iso.refl (𝟙 (of k A))) ≪≫
    tensorIdCospan A (X := tensorSq k A) (Y := tensorSq k A) (AlgHom.id k (A ⊗[k] A))
        (Algebra.TensorProduct.comm k A A).symm.toAlgHom ≪≫
    cospanCongr (C := tensorCube k A) (D := tensorCube k A) Algebra.TensorProduct.map_id rfl

/-- The start of the Serre composite is a cospan. -/
def serreStart :
    ((((tensorUnit k).rInvApp (of k A) ≫ (tensorAssociator k).tensorHom (𝟙 (of k A)) (SplitAlgebraDual.multCoev k A))
        ≫
        (tensorAssociator k).assocInvApp (of k A) (of k A) (of k A)) ≫
        (tensorAssociator k).tensorHom ((braiding k).bApp (of k A) (of k A)) (𝟙 (of k A))) ≫
        (tensorAssociator k).assocApp (of k A) (of k A) (of k A) ≅
      cospan (C := of k A) (D := tensorCube' k A)
        ((Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k A)).comp
            (Algebra.TensorProduct.rid k k A).symm.toAlgHom)
        ((((Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A)).comp (assocA k A).toAlgHom).comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k A A).symm.toAlgHom
              (AlgHom.id k A))).comp (assocA k A).symm.toAlgHom) :=
  compIso
    (compIso (serreLeft k A) (braidTensorCospan k A)
      (cospanCompRight (C := of k A) (D := (A ⊗[k] A) ⊗[k] A) (E := tensorCube k A) _ _ _))
    (associatorCospan A A A)
    (cospanCompRight (C := of k A) (D := (A ⊗[k] A) ⊗[k] A) (E := tensorCube' k A) _ _ _)

/-- The two maps out of the middle of the Serre composite agree after multiplying. -/
theorem serre_square (d : A ⊗[k] (A ⊗[k] A)) :
    (mulHom k A) (((((Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A)).comp
        (assocA k A).toAlgHom).comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k A A).symm.toAlgHom
              (AlgHom.id k A))).comp (assocA k A).symm.toAlgHom) d) =
      (mulHom k A) (Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A) d) := by
  suffices h : (mulHom k A).toLinearMap ∘ₗ
      ((((Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A)).comp (assocA k A).toAlgHom).comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k A A).symm.toAlgHom
              (AlgHom.id k A))).comp
            (assocA k A).symm.toAlgHom).toLinearMap =
      (mulHom k A).toLinearMap ∘ₗ
          (Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A)).toLinearMap from
    LinearMap.congr_fun h d
  exact TensorProduct.ext <| LinearMap.ext fun x => TensorProduct.ext' fun y z => mul_left_comm y x
      z

/-- The composite of the two halves of the Serre composite is the identity. -/
def serreMiddle :
    cospan (C := of k A) (D := tensorCube' k A)
        ((Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k A)).comp
            (Algebra.TensorProduct.rid k k A).symm.toAlgHom)
        ((((Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A)).comp (assocA k A).toAlgHom).comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.comm k A A).symm.toAlgHom
              (AlgHom.id k A))).comp (assocA k A).symm.toAlgHom) ≫
      cospan (C := tensorCube' k A) (D := of k A)
          (Algebra.TensorProduct.map (AlgHom.id k A) (mulHom k A))
        ((Algebra.TensorProduct.map (AlgHom.id k A) (Algebra.ofId k A)).comp
            (Algebra.TensorProduct.rid k k A).symm.toAlgHom) ≅
      cospan (C := of k A) (D := of k A) (AlgHom.id k A) (AlgHom.id k A) :=
  cospanComp (f := (mulHom k A)) (g := (mulHom k A)) (serre_square k A) fourSection lift_fourSection
    (fourSection_mul _ _ _ _ fun a b c d => by
      refine Eq.trans (tmul_move _ _ _ _ (c ⊗ₜ[k] (d ⊗ₜ[k] (1 : A)))
        (x := a ⊗ₜ[k] b) (y := 1) (x' := (a * d) ⊗ₜ[k] (b * c)) ?_ ?_).symm ?_
      · simp
      · simp
      refine Eq.trans (tmul_move _ _ _ _ ((1 : A) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (b * c)))
        (x := (a * d) ⊗ₜ[k] 1) (y := 1) (x' := (a * d) ⊗ₜ[k] (b * c))
        (y' := 1 ⊗ₜ[k] (b * c)) ?_ ?_) ?_
      · simp
      · simp
      refine (tmul_move _ _ _ _ ((1 : A) ⊗ₜ[k] ((b * c) ⊗ₜ[k] (1 : A)))
        (x := (a * d) ⊗ₜ[k] 1) (x' := (a * b * c * d) ⊗ₜ[k] 1) (y := 1)
        (y' := 1 ⊗ₜ[k] (b * c)) ?_ ?_).symm
      · simp [mul_assoc, mul_left_comm, mul_comm d]
      · simp)
    (fun a => by simp) (fun a => by simp)

/-- The composite that defines the Serre automorphism from the evaluation and the coevaluation
of a commutative algebra is the identity. -/
def commSerreIso :
    (tensorUnit k).rInvApp (of k A) ≫ (tensorAssociator k).tensorHom (𝟙 (of k A)) (SplitAlgebraDual.multCoev k A) ≫
      (tensorAssociator k).assocInvApp (of k A) (of k A) (of k A) ≫
      (tensorAssociator k).tensorHom ((braiding k).bApp (of k A) (of k A)) (𝟙 (of k A)) ≫
      (tensorAssociator k).assocApp (of k A) (of k A) (of k A) ≫
      (tensorAssociator k).tensorHom (𝟙 (of k A)) (SplitAlgebraDual.multEv k A) ≫ (tensorUnit k).rApp (of k A) ≅ 𝟙
          (of k A) :=
  ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
    compIso (serreStart k A) (serreEnd k A) (serreMiddle k A) ≪≫ idCospan.symm

end Morita.Alg2
