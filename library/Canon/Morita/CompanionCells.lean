/-
The canonical isomorphisms between bimodules built from isomorphisms of algebras.
-/
import Canon.Lemmas.Morita.CompanionBase
import Canon.Lemmas.Morita.Companion
import Canon.Morita.Monoidal

/-!
# Cells between companions

The companion of an isomorphism of algebras `e : A ≃ₐ[k] B` is the algebra `A` as an
`(A, B)`-bimodule, with marked element `1`. Taking companions is compatible with composition
and with identities, so that two 1-cells built from companions that stand for the same
isomorphism of algebras are canonically isomorphic.

## Main definitions

* `Morita.Alg2.Marking f e`: an isomorphism of bimodules `f ≅ companion e`.
* `Morita.Alg2.Marking.id`, `Morita.Alg2.Marking.refl`, `Morita.Alg2.Marking.comp`: markings of
  identities, of companions and of composites.
* `Morita.Alg2.Marking.cell`: the isomorphism between two 1-cells marked by equal isomorphisms
  of algebras.
* `Morita.Alg2.squareIso`: a semilinear bijection `M ≃ N` along isomorphisms of algebras as an
  isomorphism `M ≫ companion eB ≅ companion eA ≫ N`.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C A' B' : Alg2.{u} k}

/-- The identity map is a map of bimodules between the companions of equal isomorphisms. -/
theorem companionCongr_isHom {e e' : A.carrier ≃ₐ[k] B.carrier}
    (h : e.toLinearMap = e'.toLinearMap) :
    IsHom (companion e).str (companion e').str (LinearEquiv.refl k A.carrier).toLinearMap := by
  obtain rfl : e = e' := AlgEquiv.ext fun a => LinearMap.congr_fun h a
  exact IsHom.id _

/-- The companions of two equal isomorphisms of algebras are isomorphic, by the identity. -/
def companionCongr {e e' : A.carrier ≃ₐ[k] B.carrier} (h : e.toLinearMap = e'.toLinearMap) :
    companion e ≅ companion e' :=
  BimoduleCat.isoMk (LinearEquiv.refl k A.carrier) (companionCongr_isHom h)

section Comp

variable (e : A.carrier ≃ₐ[k] B.carrier) (e' : B.carrier ≃ₐ[k] C.carrier)

/-- The pairing `n, m ↦ n * e⁻¹ m` is balanced over the middle algebra. -/
theorem companionComp_balanced (b : B.carrier) (n : A.carrier) (m : B.carrier) :
    (LinearMap.mul k A.carrier).compl₂ e.symm.toLinearMap
        ((companion e).str.rsmul (op b) n) m =
      (LinearMap.mul k A.carrier).compl₂ e.symm.toLinearMap n
        ((companion e').str.lsmul b m) := by
  show n * e.symm b * e.symm m = n * e.symm (b * m)
  rw [map_mul, mul_assoc]

/-- `a ↦ a ⊗ 1` is a right inverse of `n ⊗ m ↦ n * e⁻¹ m`. -/
theorem companionComp_right_inv :
    ((LinearMap.mul k A.carrier).compl₂ e.symm.toLinearMap).flip (1 : B.carrier) = LinearMap.id :=
  LinearMap.ext fun (a : A.carrier) => by
    show a * e.symm (1 : B.carrier) = a
    rw [map_one, mul_one]

/-- `a ↦ a ⊗ 1` is a left inverse of `n ⊗ m ↦ n * e⁻¹ m`. -/
theorem companionComp_left_inv (n : A.carrier) (m : B.carrier) :
    tmul (companion e).str (companion e').str (n * e.symm m) (1 : B.carrier) =
      tmul (companion e).str (companion e').str n m :=
  (tmul_rsmul (s := (companion e).str) (t := (companion e').str) m n (1 : B.carrier)).trans
    (congrArg _ (mul_one m))

/-- `n ⊗ m ↦ n * e⁻¹ m` commutes with the right actions. -/
theorem companionComp_map_rsmul (c : C.carrierᵐᵒᵖ) (n : A.carrier) (m : B.carrier) :
    n * e.symm (m * e'.symm c.unop) = n * e.symm m * e.symm (e'.symm c.unop) := by
  rw [map_mul, mul_assoc]

/-- The companion of a composite is the composite of the companions: `n ⊗ m ↦ n * e⁻¹ m`. -/
def companionComp : companion e ≫ companion e' ≅ companion (e.trans e') :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap
      (Tensor.lift (s := (companion e).str) (t := (companion e').str)
        ((LinearMap.mul k A.carrier).compl₂ e.symm.toLinearMap) (companionComp_balanced e e'))
      ((tmul (companion e).str (companion e').str).flip (1 : B.carrier))
      (companionComp_right_inv e)
      (Tensor.ext (LinearMap.ext₂ (companionComp_left_inv e e'))))
    (Tensor.isHom_of_tmul (fun a (n : A.carrier) (m : B.carrier) => mul_assoc a n _)
      (companionComp_map_rsmul e e'))

end Comp

/-- A marking of a 1-cell `f` by an isomorphism of algebras `e`: an isomorphism of bimodules
from `f` to the companion of `e`. -/
abbrev Marking (f : A ⟶ B) (e : A.carrier ≃ₐ[k] B.carrier) : Type u :=
  f ≅ companion e

namespace Marking

/-- The identity 1-cell is marked by the identity. -/
def id (A : Alg2.{u} k) : Marking (𝟙 A) (AlgEquiv.refl : A.carrier ≃ₐ[k] A.carrier) :=
  idIsoCompanionRefl A

/-- A 1-cell that is equal to the companion of `e` is marked by `e`. -/
def refl {f : A ⟶ B} (e : A.carrier ≃ₐ[k] B.carrier) (h : f = companion e := by rfl) :
    Marking f e :=
  eqToIso h

/-- A composite of marked 1-cells is marked by the composite. -/
def comp {f : A ⟶ B} {g : B ⟶ C} {e : A.carrier ≃ₐ[k] B.carrier}
    {e' : B.carrier ≃ₐ[k] C.carrier} (φ : Marking f e) (ψ : Marking g e') :
    Marking (f ≫ g) (e.trans e') :=
  whiskerRightIso φ g ≪≫ whiskerLeftIso (companion e) ψ ≪≫ companionComp e e'

/-- The isomorphism between two 1-cells marked by the same isomorphism of algebras. -/
def cell {f g : A ⟶ B} {e e' : A.carrier ≃ₐ[k] B.carrier} (φ : Marking f e) (ψ : Marking g e')
    (h : e.toLinearMap = e'.toLinearMap) : f ≅ g :=
  φ ≪≫ companionCongr h ≪≫ ψ.symm

end Marking

section Square

variable {M : A ⟶ B} {N : A' ⟶ B'} {eA : A.carrier ≃ₐ[k] A'.carrier}
  {eB : B.carrier ≃ₐ[k] B'.carrier} {φ : M.carrier ≃ₗ[k] N.carrier}
  (h : IsHom M.str (N.str.restrict eA.toAlgHom (AlgHom.op eB.toAlgHom)) φ.toLinearMap)

include h

/-- A semilinear bijection commutes with the left actions along `eA`. -/
theorem square_lsmul (a : A.carrier) (x : M.carrier) :
    φ (M.str.lsmul a x) = N.str.lsmul (eA a) (φ x) :=
  h.1 a x

/-- A semilinear bijection commutes with the right actions along `eB`. -/
theorem square_rsmul (b : B.carrier) (x : M.carrier) :
    φ (M.str.rsmul (op b) x) = N.str.rsmul (op (eB b)) (φ x) :=
  h.2 (op b) x

/-- The map `m, x ↦ 1 ⊗ φ m · eB x` is balanced over `B`. -/
theorem square_balanced (b : B.carrier) (m : M.carrier) (x : B.carrier) :
    ((N.str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ eB.toLinearMap).flip ∘ₗ
          φ.toLinearMap).compr₂ (tmul (companion eA).str N.str (1 : A.carrier))
        (M.str.rsmul (op b) m) x =
      ((N.str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ eB.toLinearMap).flip ∘ₗ
          φ.toLinearMap).compr₂ (tmul (companion eA).str N.str (1 : A.carrier))
        m ((companion eB).str.lsmul b x) := by
  show tmul (companion eA).str N.str (1 : A.carrier)
      (N.str.rsmul (op (eB x)) (φ (M.str.rsmul (op b) m))) =
    tmul (companion eA).str N.str (1 : A.carrier) (N.str.rsmul (op (eB (b * x))) (φ m))
  rw [square_rsmul h, map_mul, op_mul, map_mul]
  rfl

/-- The map `a, n ↦ a · φ⁻¹ n ⊗ 1` is balanced over `A'`. -/
theorem square_balanced' (a' : A'.carrier) (a : A.carrier) (n : N.carrier) :
    (M.str.lsmul.toLinearMap.compl₂ φ.symm.toLinearMap).compr₂
          ((tmul M.str (companion eB).str).flip (1 : B.carrier))
        ((companion eA).str.rsmul (op a') a) n =
      (M.str.lsmul.toLinearMap.compl₂ φ.symm.toLinearMap).compr₂
          ((tmul M.str (companion eB).str).flip (1 : B.carrier))
        a (N.str.lsmul a' n) := by
  show tmul M.str (companion eB).str (M.str.lsmul (a * eA.symm a') (φ.symm n)) (1 : B.carrier) =
    tmul M.str (companion eB).str (M.str.lsmul a (φ.symm (N.str.lsmul a' n))) (1 : B.carrier)
  have hn : φ.symm (N.str.lsmul a' n) = M.str.lsmul (eA.symm a') (φ.symm n) :=
    φ.injective (by rw [square_lsmul h, LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply])
  rw [hn, map_mul]
  rfl

/-- The map `a ⊗ n ↦ a · φ⁻¹ n ⊗ 1` is a right inverse of `m ⊗ x ↦ 1 ⊗ φ m · eB x`. -/
theorem square_right_inv (a : A.carrier) (n : N.carrier) :
    tmul (companion eA).str N.str (1 : A.carrier)
        (N.str.rsmul (op (eB 1)) (φ (M.str.lsmul a (φ.symm n)))) =
      tmul (companion eA).str N.str a n := by
  rw [map_one, op_one, map_one, Module.End.one_apply, square_lsmul h,
    LinearEquiv.apply_symm_apply]
  exact (tmul_rsmul (s := (companion eA).str) (t := N.str) (eA a) (1 : A.carrier) n).symm.trans
    (congrArg (fun y : A.carrier => tmul (companion eA).str N.str y n)
      (show (1 : A.carrier) * eA.symm (eA a) = a by rw [one_mul, eA.symm_apply_apply]))

/-- The map `a ⊗ n ↦ a · φ⁻¹ n ⊗ 1` is a left inverse of `m ⊗ x ↦ 1 ⊗ φ m · eB x`. -/
theorem square_left_inv (m : M.carrier) (x : B.carrier) :
    tmul M.str (companion eB).str
        (M.str.lsmul (1 : A.carrier) (φ.symm (N.str.rsmul (op (eB x)) (φ m)))) (1 : B.carrier) =
      tmul M.str (companion eB).str m x := by
  rw [map_one, Module.End.one_apply, ← square_rsmul h, LinearEquiv.symm_apply_apply]
  exact (tmul_rsmul (s := M.str) (t := (companion eB).str) x m (1 : B.carrier)).trans
    (congrArg _ (mul_one x))

/-- The map `m ⊗ x ↦ 1 ⊗ φ m · eB x` commutes with the left actions. -/
theorem square_map_lsmul (a : A.carrier) (m : M.carrier) (x : B.carrier) :
    tmul (companion eA).str N.str (1 : A.carrier)
        (N.str.rsmul (op (eB x)) (φ (M.str.lsmul a m))) =
      tmul (companion eA).str N.str (a * 1) (N.str.rsmul (op (eB x)) (φ m)) := by
  rw [square_lsmul h, ← N.str.lsmul_rsmul]
  exact (tmul_rsmul (s := (companion eA).str) (t := N.str) (eA a) (1 : A.carrier)
    (N.str.rsmul (op (eB x)) (φ m))).symm.trans
    (congrArg (fun y : A.carrier => tmul (companion eA).str N.str y _)
      (show (1 : A.carrier) * eA.symm (eA a) = a * 1 by
        rw [one_mul, mul_one, eA.symm_apply_apply]))

omit h in
/-- The map `m ⊗ x ↦ 1 ⊗ φ m · eB x` commutes with the right actions. -/
theorem square_map_rsmul (c : B'.carrierᵐᵒᵖ) (m : M.carrier) (x : B.carrier) :
    tmul (companion eA).str N.str (1 : A.carrier)
        (N.str.rsmul (op (eB (x * eB.symm c.unop))) (φ m)) =
      tmul (companion eA).str N.str (1 : A.carrier)
        (N.str.rsmul c (N.str.rsmul (op (eB x)) (φ m))) := by
  rw [map_mul, eB.apply_symm_apply, op_mul, op_unop, map_mul]
  rfl

/-- A bijection `φ : M ≃ N` that is linear along isomorphisms `eA : A ≃ A'` and `eB : B ≃ B'`
gives an isomorphism `M ≫ companion eB ≅ companion eA ≫ N`, `m ⊗ x ↦ 1 ⊗ φ m · eB x`. -/
def squareIso : M ≫ companion eB ≅ companion eA ≫ N :=
  BimoduleCat.isoMk
    (LinearEquiv.ofLinearMap
      (Tensor.lift (s := M.str) (t := (companion eB).str)
        (((N.str.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap ∘ₗ eB.toLinearMap).flip ∘ₗ
            φ.toLinearMap).compr₂ (tmul (companion eA).str N.str (1 : A.carrier)))
        (square_balanced h))
      (Tensor.lift (s := (companion eA).str) (t := N.str)
        ((M.str.lsmul.toLinearMap.compl₂ φ.symm.toLinearMap).compr₂
          ((tmul M.str (companion eB).str).flip (1 : B.carrier)))
        (square_balanced' h))
      (Tensor.ext (LinearMap.ext₂ (square_right_inv h)))
      (Tensor.ext (LinearMap.ext₂ (square_left_inv h))))
    (Tensor.isHom_of_tmul (square_map_lsmul h) square_map_rsmul)

end Square

end Alg2

end Morita
