/-
Computation rules for the 2-cells of the Morita bicategory.
-/
import Canon.Morita.Bicategory

/-!
# Computing in the Morita bicategory

The 2-cells of `Morita.Alg2 k` are maps of bimodules; this file records how the whiskerings, the
associator and the unitors act on pure tensors, and the extensionality principles for 2-cells
out of a composite 1-cell.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C D : Alg2.{u} k}

/-- Two 2-cells of the Morita bicategory with the same underlying `k`-linear map are equal. -/
@[ext]
theorem hom₂_ext {M N : A ⟶ B} {f g : M ⟶ N}
    (h : BimoduleCat.Hom.toLinearMap f = BimoduleCat.Hom.toLinearMap g) : f = g :=
  BimoduleCat.Hom.ext h

/-- Two `k`-linear maps out of a composite 1-cell `M ≫ N = M ⊗_B N` that agree on the pure
tensors are equal. -/
@[ext high]
theorem linearMap_ext_comp {M : A ⟶ B} {N : B ⟶ C} {Q : Type*} [AddCommMonoid Q] [Module k Q]
    {f g : (M ≫ N).carrier →ₗ[k] Q}
    (h : (tmul M.str N.str).compr₂ f = (tmul M.str N.str).compr₂ g) : f = g :=
  Tensor.ext h

@[simp]
theorem toLinearMap_apply {M N : A ⟶ B} (f : M ⟶ N) (x : M.carrier) :
    BimoduleCat.Hom.toLinearMap f x = f x :=
  rfl

@[simp]
theorem id₂_apply {M : A ⟶ B} (x : M.carrier) : (𝟙 M : M ⟶ M) x = x :=
  rfl

@[simp]
theorem comp₂_apply {M N P : A ⟶ B} (f : M ⟶ N) (g : N ⟶ P) (x : M.carrier) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- A 2-cell of the Morita bicategory commutes with the left actions. -/
@[simp]
theorem map_lsmul {M N : A ⟶ B} (f : M ⟶ N) (a : A) (x : M.carrier) :
    f (M.str.lsmul a x) = N.str.lsmul a (f x) :=
  BimoduleCat.Hom.map_lsmul f a x

/-- A 2-cell of the Morita bicategory commutes with the right actions. -/
@[simp]
theorem map_rsmul {M N : A ⟶ B} (f : M ⟶ N) (b : Bᵐᵒᵖ) (x : M.carrier) :
    f (M.str.rsmul b x) = N.str.rsmul b (f x) :=
  BimoduleCat.Hom.map_rsmul f b x

@[simp]
theorem hom_inv_apply {M N : A ⟶ B} (e : M ≅ N) (x : M.carrier) : e.inv (e.hom x) = x :=
  BimoduleCat.hom_inv_apply e x

@[simp]
theorem inv_hom_apply {M N : A ⟶ B} (e : M ≅ N) (x : N.carrier) : e.hom (e.inv x) = x :=
  BimoduleCat.inv_hom_apply e x

@[simp]
theorem comp_lsmul_tmul (M : A ⟶ B) (N : B ⟶ C) (a : A) (x : M.carrier) (y : N.carrier) :
    (M ≫ N).str.lsmul a (tmul M.str N.str x y) = tmul M.str N.str (M.str.lsmul a x) y :=
  rfl

@[simp]
theorem comp_rsmul_tmul (M : A ⟶ B) (N : B ⟶ C) (c : Cᵐᵒᵖ) (x : M.carrier) (y : N.carrier) :
    (M ≫ N).str.rsmul c (tmul M.str N.str x y) = tmul M.str N.str x (N.str.rsmul c y) :=
  rfl

@[simp]
theorem id_lsmul_apply (a x : A) : (𝟙 A : A ⟶ A).str.lsmul a x = a * x :=
  rfl

@[simp]
theorem id_rsmul_apply (a : Aᵐᵒᵖ) (x : A) : (𝟙 A : A ⟶ A).str.rsmul a x = x * a.unop :=
  rfl

@[simp]
theorem whiskerLeft_tmul (M : A ⟶ B) {N N' : B ⟶ C} (f : N ⟶ N') (x : M.carrier)
    (y : N.carrier) : (M ◁ f) (tmul M.str N.str x y) = tmul M.str N'.str x (f y) :=
  rfl

@[simp]
theorem whiskerRight_tmul {M M' : A ⟶ B} (f : M ⟶ M') (N : B ⟶ C) (x : M.carrier)
    (y : N.carrier) : (f ▷ N) (tmul M.str N.str x y) = tmul M'.str N.str (f x) y :=
  rfl

@[simp]
theorem associator_hom_tmul (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D) (x : M.carrier)
    (y : N.carrier) (z : P.carrier) :
    (α_ M N P).hom (tmul (M ≫ N).str P.str (tmul M.str N.str x y) z) =
      tmul M.str (N ≫ P).str x (tmul N.str P.str y z) :=
  rfl

@[simp]
theorem associator_inv_tmul (M : A ⟶ B) (N : B ⟶ C) (P : C ⟶ D) (x : M.carrier)
    (y : N.carrier) (z : P.carrier) :
    (α_ M N P).inv (tmul M.str (N ≫ P).str x (tmul N.str P.str y z)) =
      tmul (M ≫ N).str P.str (tmul M.str N.str x y) z :=
  rfl

@[simp]
theorem leftUnitor_hom_tmul (M : A ⟶ B) (a : A) (x : M.carrier) :
    (λ_ M).hom (tmul (𝟙 A : A ⟶ A).str M.str a x) = M.str.lsmul a x :=
  rfl

@[simp]
theorem leftUnitor_inv_apply (M : A ⟶ B) (x : M.carrier) :
    (λ_ M).inv x = tmul (𝟙 A : A ⟶ A).str M.str (1 : A) x :=
  rfl

@[simp]
theorem rightUnitor_hom_tmul (M : A ⟶ B) (x : M.carrier) (b : B) :
    (ρ_ M).hom (tmul M.str (𝟙 B : B ⟶ B).str x b) = M.str.rsmul (op b) x :=
  rfl

@[simp]
theorem rightUnitor_inv_apply (M : A ⟶ B) (x : M.carrier) :
    (ρ_ M).inv x = tmul M.str (𝟙 B : B ⟶ B).str x (1 : B) :=
  rfl

end Alg2

end Morita
