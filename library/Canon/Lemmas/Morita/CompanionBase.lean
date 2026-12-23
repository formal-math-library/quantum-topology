/-
Generators of bimodules isomorphic to the companion of an isomorphism of algebras.
-/
import Canon.Lemmas.Morita.Alg2
import Canon.Morita.Companion

/-!
# Generators of companions

Let `e : A ≃ₐ[k] B` be an isomorphism of algebras and `P` an `(A, B)`-bimodule with an
isomorphism `θ` onto the companion of `e` (the algebra `A`, on which `B` acts from the right
through `e⁻¹`).  An element `g` of `P` with `θ g = 1` generates `P` freely as a left `A`-module,
the right action of `b` on it is the left action of `e⁻¹ b`, and a map of bimodules out of `P`
is determined by its value at `g`.  The unit of `A` generates the identity bimodule likewise.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k} {P : A ⟶ B}
  {e : A.carrier ≃ₐ[k] B.carrier}

theorem hom_lsmul_of_iso_companion (θ : P ≅ companion e) {g : P.carrier}
    (hg : θ.hom g = (1 : A.carrier)) (x : A.carrier) : θ.hom (P.str.lsmul x g) = x :=
  (map_lsmul θ.hom x g).trans
    ((congrArg ((companion e).str.lsmul x) hg).trans
      ((companion_lsmul_apply e x 1).trans (mul_one x)))

theorem hom_rsmul_of_iso_companion (θ : P ≅ companion e) {g : P.carrier}
    (hg : θ.hom g = (1 : A.carrier)) (b : B.carrier) : θ.hom (P.str.rsmul (op b) g) = e.symm b :=
  (map_rsmul θ.hom (op b) g).trans
    ((congrArg ((companion e).str.rsmul (op b)) hg).trans
      ((companion_rsmul_apply e (op b) 1).trans (one_mul (e.symm b))))

/-- Every element `y` of `P` is `θ y` times the generator. -/
theorem lsmul_of_iso_companion (θ : P ≅ companion e) {g : P.carrier}
    (hg : θ.hom g = (1 : A.carrier)) (y : P.carrier) :
    P.str.lsmul (θ.hom y : A.carrier) g = y :=
  ((hom_inv_apply θ _).symm.trans
    (congrArg θ.inv (hom_lsmul_of_iso_companion θ hg (θ.hom y : A.carrier)))).trans
      (hom_inv_apply θ y)

/-- The right action of `b` on the generator is the left action of `e⁻¹ b`. -/
theorem rsmul_of_iso_companion (θ : P ≅ companion e) {g : P.carrier}
    (hg : θ.hom g = (1 : A.carrier)) (b : B.carrier) :
    P.str.rsmul (op b) g = P.str.lsmul (e.symm b) g :=
  ((hom_inv_apply θ _).symm.trans
    (congrArg θ.inv ((hom_rsmul_of_iso_companion θ hg b).trans
      (hom_lsmul_of_iso_companion θ hg (e.symm b)).symm))).trans (hom_inv_apply θ _)

/-- Two maps of bimodules out of `P` that agree at the generator are equal. -/
theorem hom₂_ext_of_iso_companion (θ : P ≅ companion e) {g : P.carrier}
    (hg : θ.hom g = (1 : A.carrier)) {Q : A ⟶ B} {f f' : P ⟶ Q} (h : f g = f' g) : f = f' := by
  refine hom₂_ext (LinearMap.ext fun y => ?_)
  show f y = f' y
  have hy := lsmul_of_iso_companion θ hg y
  calc f y = f (P.str.lsmul (θ.hom y : A.carrier) g) := congrArg f hy.symm
    _ = Q.str.lsmul (θ.hom y : A.carrier) (f g) := map_lsmul f _ g
    _ = Q.str.lsmul (θ.hom y : A.carrier) (f' g) := congrArg _ h
    _ = f' (P.str.lsmul (θ.hom y : A.carrier) g) := (map_lsmul f' _ g).symm
    _ = f' y := congrArg f' hy

/-- Two maps of bimodules out of the identity bimodule of `A` that agree at `1` are equal. -/
theorem hom₂_ext_of_one {Q : A ⟶ A} {f f' : 𝟙 A ⟶ Q}
    (h : f (1 : A.carrier) = f' (1 : A.carrier)) : f = f' := by
  refine hom₂_ext (LinearMap.ext fun y => ?_)
  show f y = f' y
  have hy : (𝟙 A : A ⟶ A).str.lsmul y (1 : A.carrier) = y := @mul_one A.carrier _ y
  calc f y = f ((𝟙 A : A ⟶ A).str.lsmul y (1 : A.carrier)) := congrArg f hy.symm
    _ = Q.str.lsmul y (f (1 : A.carrier)) := map_lsmul f y _
    _ = Q.str.lsmul y (f' (1 : A.carrier)) := congrArg _ h
    _ = f' ((𝟙 A : A ⟶ A).str.lsmul y (1 : A.carrier)) := (map_lsmul f' y _).symm
    _ = f' y := congrArg f' hy

end Alg2

end Morita
