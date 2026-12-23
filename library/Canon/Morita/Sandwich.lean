/-
Conjugates of bimodules of the form `X̲ ⊗ M ⊗ Y`.
-/
import Canon.Lemmas.Morita.TensorTriple
import Canon.Morita.Flip

/-!
# Conjugates of sandwiched bimodules

Let `A`, `B` be algebras over a commutative ring `k`. For `(A, B)`-bimodules `X`, `Y` and an
`(Aᵒᵖ, A)`-bimodule `M`, the `(Bᵒᵖ, B)`-bimodule `X̲ ⊗ (M̄ ⊗ Y)` is the conjugate of
`Y̲ ⊗ (M ⊗ X)`, by `x ⊗ (m ⊗ y) ↦ y ⊗ (m ⊗ x)`; here `X̲`, `Y̲` are flips and `M̄` is the
conjugate. Likewise for `(B, A)`-bimodules `X`, `Y` and an `(A, Aᵒᵖ)`-bimodule `N`, the
`(B, Bᵒᵖ)`-bimodule `(X ⊗ N̄) ⊗ Y̲` is the conjugate of `(Y ⊗ N) ⊗ X̲`.

## Main definitions

* `Morita.Alg2.conjOpSandwich X Y M : X̲ ⊗ (M̄ ⊗ Y) ≅ conjugate of Y̲ ⊗ (M ⊗ X)`.
* `Morita.Alg2.conjSandwich X Y N : (X ⊗ N̄) ⊗ Y̲ ≅ conjugate of (Y ⊗ N) ⊗ X̲`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {X Y M N : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- The `k`-linear map `X̲ ⊗ (M' ⊗ Y) → Y̲ ⊗ (M ⊗ X)`, `x ⊗ (m ⊗ y) ↦ y ⊗ (m ⊗ x)`, for
`(A, B)`-bimodules `X`, `Y` and two `(Aᵒᵖ, A)`-bimodule structures on `M`, each with the two
actions of the other exchanged. -/
def Tensor.sandwichHom (sX : Bimodule k A B X) (sY : Bimodule k A B Y) (u u' : Bimodule k Aᵐᵒᵖ A M)
    (hl : ∀ a m, u'.lsmul a m = u.rsmul a m) (hr : ∀ a m, u'.rsmul a m = u.lsmul a m) :
    Tensor sX.flip (u'.tensor sY) →ₗ[k] Tensor sY.flip (u.tensor sX) :=
  Tensor.lift₃ (s := sX.flip) (t := u') (u := sY)
    ((tmul u sX).flip.compr₂ (tmul sY.flip (u.tensor sX)).flip)
    (fun b x m y => by
      show tmul sY.flip (u.tensor sX) y (tmul u sX m (sX.lsmul b.unop x)) =
        tmul sY.flip (u.tensor sX) y (tmul u sX (u'.lsmul b m) x)
      rw [hl]
      exact congrArg _ (tmul_rsmul (unop b) m x).symm)
    (fun a x m y => by
      show tmul sY.flip (u.tensor sX) y (tmul u sX (u'.rsmul (op a) m) x) =
        tmul sY.flip (u.tensor sX) (sY.lsmul a y) (tmul u sX m x)
      rw [hr]
      exact (tmul_rsmul (s := sY.flip) (t := u.tensor sX) (op a) y (tmul u sX m x)).symm)

@[simp]
theorem Tensor.sandwichHom_tmul (sX : Bimodule k A B X) (sY : Bimodule k A B Y)
    (u u' : Bimodule k Aᵐᵒᵖ A M) (hl : ∀ a m, u'.lsmul a m = u.rsmul a m)
    (hr : ∀ a m, u'.rsmul a m = u.lsmul a m) (x : X) (m : M) (y : Y) :
    Tensor.sandwichHom sX sY u u' hl hr (tmul sX.flip (u'.tensor sY) x (tmul u' sY m y)) =
      tmul sY.flip (u.tensor sX) y (tmul u sX m x) :=
  rfl

/-- The `k`-linear equivalence `X̲ ⊗ (M' ⊗ Y) ≃ Y̲ ⊗ (M ⊗ X)`, `x ⊗ (m ⊗ y) ↦ y ⊗ (m ⊗ x)`. -/
def Tensor.sandwich (sX : Bimodule k A B X) (sY : Bimodule k A B Y) (u u' : Bimodule k Aᵐᵒᵖ A M)
    (hl : ∀ a m, u'.lsmul a m = u.rsmul a m) (hr : ∀ a m, u'.rsmul a m = u.lsmul a m) :
    Tensor sX.flip (u'.tensor sY) ≃ₗ[k] Tensor sY.flip (u.tensor sX) :=
  LinearEquiv.ofLinearMap (Tensor.sandwichHom sX sY u u' hl hr)
    (Tensor.sandwichHom sY sX u' u (fun a m => (hr a m).symm) fun a m => (hl a m).symm)
    (Tensor.ext₃ fun _ _ _ => rfl) (Tensor.ext₃ fun _ _ _ => rfl)

@[simp]
theorem Tensor.sandwich_tmul (sX : Bimodule k A B X) (sY : Bimodule k A B Y)
    (u u' : Bimodule k Aᵐᵒᵖ A M) (hl : ∀ a m, u'.lsmul a m = u.rsmul a m)
    (hr : ∀ a m, u'.rsmul a m = u.lsmul a m) (x : X) (m : M) (y : Y) :
    Tensor.sandwich sX sY u u' hl hr (tmul sX.flip (u'.tensor sY) x (tmul u' sY m y)) =
      tmul sY.flip (u.tensor sX) y (tmul u sX m x) :=
  rfl

/-- The equivalence `x ⊗ (m ⊗ y) ↦ y ⊗ (m ⊗ x)` is a map of `(Bᵒᵖ, B)`-bimodules from
`X̲ ⊗ (M' ⊗ Y)` to the conjugate of `Y̲ ⊗ (M ⊗ X)`. -/
theorem Tensor.sandwich_isHom (sX : Bimodule k A B X) (sY : Bimodule k A B Y)
    (u u' : Bimodule k Aᵐᵒᵖ A M) (hl : ∀ a m, u'.lsmul a m = u.rsmul a m)
    (hr : ∀ a m, u'.rsmul a m = u.lsmul a m) :
    IsHom (sX.flip.tensor (u'.tensor sY)) (sY.flip.tensor (u.tensor sX)).conjOp
      (Tensor.sandwich sX sY u u' hl hr).toLinearMap :=
  Tensor.isHom_of_tmul₃
    (fun b x m y => by
      simp only [LinearEquiv.coe_coe, flip_lsmul_apply, Tensor.sandwich_tmul, conjOp_lsmul_apply,
        tensor_rsmul_tmul])
    fun b x m y => by
      simp only [LinearEquiv.coe_coe, Tensor.sandwich_tmul, conjOp_rsmul_apply,
        tensor_lsmul_tmul, flip_lsmul_apply]

/-- The `k`-linear map `(X ⊗ N') ⊗ Y̲ → (Y ⊗ N) ⊗ X̲`, `(x ⊗ n) ⊗ y ↦ (y ⊗ n) ⊗ x`, for
`(B, A)`-bimodules `X`, `Y` and two `(A, Aᵒᵖ)`-bimodule structures on `N`, each with the two
actions of the other exchanged. -/
def Tensor.sandwichHom' (sX : Bimodule k B A X) (sY : Bimodule k B A Y)
    (v v' : Bimodule k A Aᵐᵒᵖ N) (hl : ∀ a n, v'.lsmul a n = v.rsmul (op (op a)) n)
    (hr : ∀ b n, v'.rsmul b n = v.lsmul b.unop.unop n) :
    Tensor (sX.tensor v') sY.flip →ₗ[k] Tensor (sY.tensor v) sX.flip :=
  Tensor.lift₃' (s := sX) (t := v') (u := sY.flip)
    (LinearMap.lflip.toLinearMap ∘ₗ
      ((tmul sY v).compr₂ (tmul (sY.tensor v) sX.flip)).flip).flip
    (fun a x n y => by
      show tmul (sY.tensor v) sX.flip (tmul sY v y n) (sX.rsmul (op a) x) =
        tmul (sY.tensor v) sX.flip (tmul sY v y (v'.lsmul a n)) x
      rw [hl]
      exact (tmul_rsmul (s := sY.tensor v) (t := sX.flip) (op a) (tmul sY v y n) x).symm)
    (fun c x n y => by
      show tmul (sY.tensor v) sX.flip (tmul sY v y (v'.rsmul (op c) n)) x =
        tmul (sY.tensor v) sX.flip (tmul sY v (sY.rsmul c y) n) x
      rw [hr]
      exact congrArg (fun w => tmul (sY.tensor v) sX.flip w x) (tmul_rsmul (unop c) y n).symm)

@[simp]
theorem Tensor.sandwichHom'_tmul (sX : Bimodule k B A X) (sY : Bimodule k B A Y)
    (v v' : Bimodule k A Aᵐᵒᵖ N) (hl : ∀ a n, v'.lsmul a n = v.rsmul (op (op a)) n)
    (hr : ∀ b n, v'.rsmul b n = v.lsmul b.unop.unop n) (x : X) (n : N) (y : Y) :
    Tensor.sandwichHom' sX sY v v' hl hr (tmul (sX.tensor v') sY.flip (tmul sX v' x n) y) =
      tmul (sY.tensor v) sX.flip (tmul sY v y n) x :=
  rfl

/-- The `k`-linear equivalence `(X ⊗ N') ⊗ Y̲ ≃ (Y ⊗ N) ⊗ X̲`, `(x ⊗ n) ⊗ y ↦ (y ⊗ n) ⊗ x`. -/
def Tensor.sandwich' (sX : Bimodule k B A X) (sY : Bimodule k B A Y)
    (v v' : Bimodule k A Aᵐᵒᵖ N) (hl : ∀ a n, v'.lsmul a n = v.rsmul (op (op a)) n)
    (hr : ∀ b n, v'.rsmul b n = v.lsmul b.unop.unop n) :
    Tensor (sX.tensor v') sY.flip ≃ₗ[k] Tensor (sY.tensor v) sX.flip :=
  LinearEquiv.ofLinearMap (Tensor.sandwichHom' sX sY v v' hl hr)
    (Tensor.sandwichHom' sY sX v' v (fun a n => (hr (op (op a)) n).symm)
      fun b n => (hl b.unop.unop n).symm)
    (Tensor.ext₃' fun _ _ _ => rfl) (Tensor.ext₃' fun _ _ _ => rfl)

@[simp]
theorem Tensor.sandwich'_tmul (sX : Bimodule k B A X) (sY : Bimodule k B A Y)
    (v v' : Bimodule k A Aᵐᵒᵖ N) (hl : ∀ a n, v'.lsmul a n = v.rsmul (op (op a)) n)
    (hr : ∀ b n, v'.rsmul b n = v.lsmul b.unop.unop n) (x : X) (n : N) (y : Y) :
    Tensor.sandwich' sX sY v v' hl hr (tmul (sX.tensor v') sY.flip (tmul sX v' x n) y) =
      tmul (sY.tensor v) sX.flip (tmul sY v y n) x :=
  rfl

/-- The equivalence `(x ⊗ n) ⊗ y ↦ (y ⊗ n) ⊗ x` is a map of `(B, Bᵒᵖ)`-bimodules from
`(X ⊗ N') ⊗ Y̲` to the conjugate of `(Y ⊗ N) ⊗ X̲`. -/
theorem Tensor.sandwich'_isHom (sX : Bimodule k B A X) (sY : Bimodule k B A Y)
    (v v' : Bimodule k A Aᵐᵒᵖ N) (hl : ∀ a n, v'.lsmul a n = v.rsmul (op (op a)) n)
    (hr : ∀ b n, v'.rsmul b n = v.lsmul b.unop.unop n) :
    IsHom ((sX.tensor v').tensor sY.flip) ((sY.tensor v).tensor sX.flip).conj
      (Tensor.sandwich' sX sY v v' hl hr).toLinearMap :=
  Tensor.isHom_of_tmul₃'
    (fun b x n y => by
      simp only [LinearEquiv.coe_coe, Tensor.sandwich'_tmul, conj_lsmul_apply,
        tensor_rsmul_tmul, flip_rsmul_apply, unop_op])
    fun b x n y => by
      simp only [LinearEquiv.coe_coe, Tensor.sandwich'_tmul, conj_rsmul_apply,
        tensor_lsmul_tmul, flip_rsmul_apply]

end Bimodule

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The `k`-linear equivalence `X̲ ⊗ (M̄ ⊗ Y) ≃ Y̲ ⊗ (M ⊗ X)`, `x ⊗ (m ⊗ y) ↦ y ⊗ (m ⊗ x)`. -/
def conjOpSandwichEquiv (X Y : A ⟶ B) (M : A.op ⟶ A) :
    (flip X ≫ conjOp M ≫ Y).carrier ≃ₗ[k] (conjOp (flip Y ≫ M ≫ X)).carrier :=
  Tensor.sandwich (A := A.carrier) (B := B.carrier) X.str Y.str M.str (conjOp M).str
    (fun _ _ => rfl) fun _ _ => rfl

@[simp]
theorem conjOpSandwichEquiv_tmul (X Y : A ⟶ B) (M : A.op ⟶ A) (x : X.carrier) (m : M.carrier)
    (y : Y.carrier) :
    conjOpSandwichEquiv X Y M
        (tmul (flip X).str (conjOp M ≫ Y).str x (tmul (conjOp M).str Y.str m y)) =
      tmul (flip Y).str (M ≫ X).str y (tmul M.str X.str m x) :=
  rfl

theorem conjOpSandwichEquiv_isHom (X Y : A ⟶ B) (M : A.op ⟶ A) :
    IsHom (flip X ≫ conjOp M ≫ Y).str (conjOp (flip Y ≫ M ≫ X)).str
      (conjOpSandwichEquiv X Y M).toLinearMap :=
  Tensor.sandwich_isHom (A := A.carrier) (B := B.carrier) X.str Y.str M.str (conjOp M).str
    (fun _ _ => rfl) fun _ _ => rfl

/-- The isomorphism `X̲ ⊗ (M̄ ⊗ Y) ≅ Y̲ ⊗ (M ⊗ X)‾` of `(Bᵒᵖ, B)`-bimodules,
`x ⊗ (m ⊗ y) ↦ y ⊗ (m ⊗ x)`, for `(A, B)`-bimodules `X`, `Y` and an `(Aᵒᵖ, A)`-bimodule `M`. -/
def conjOpSandwich (X Y : A ⟶ B) (M : A.op ⟶ A) :
    flip X ≫ conjOp M ≫ Y ≅ conjOp (flip Y ≫ M ≫ X) :=
  BimoduleCat.isoMk (conjOpSandwichEquiv X Y M) (conjOpSandwichEquiv_isHom X Y M)

/-- The `k`-linear equivalence `(X ⊗ N̄) ⊗ Y̲ ≃ (Y ⊗ N) ⊗ X̲`, `(x ⊗ n) ⊗ y ↦ (y ⊗ n) ⊗ x`. -/
def conjSandwichEquiv (X Y : B ⟶ A) (N : A ⟶ A.op) :
    ((X ≫ conj N) ≫ flip Y).carrier ≃ₗ[k] (conj ((Y ≫ N) ≫ flip X)).carrier :=
  Tensor.sandwich' (A := A.carrier) (B := B.carrier) X.str Y.str N.str (conj N).str
    (fun _ _ => rfl) fun _ _ => rfl

@[simp]
theorem conjSandwichEquiv_tmul (X Y : B ⟶ A) (N : A ⟶ A.op) (x : X.carrier) (n : N.carrier)
    (y : Y.carrier) :
    conjSandwichEquiv X Y N
        (tmul (X ≫ conj N).str (flip Y).str (tmul X.str (conj N).str x n) y) =
      tmul (Y ≫ N).str (flip X).str (tmul Y.str N.str y n) x :=
  rfl

theorem conjSandwichEquiv_isHom (X Y : B ⟶ A) (N : A ⟶ A.op) :
    IsHom ((X ≫ conj N) ≫ flip Y).str (conj ((Y ≫ N) ≫ flip X)).str
      (conjSandwichEquiv X Y N).toLinearMap :=
  Tensor.sandwich'_isHom (A := A.carrier) (B := B.carrier) X.str Y.str N.str (conj N).str
    (fun _ _ => rfl) fun _ _ => rfl

/-- The isomorphism `(X ⊗ N̄) ⊗ Y̲ ≅ (Y ⊗ N) ⊗ X̲‾` of `(B, Bᵒᵖ)`-bimodules,
`(x ⊗ n) ⊗ y ↦ (y ⊗ n) ⊗ x`, for `(B, A)`-bimodules `X`, `Y` and an `(A, Aᵒᵖ)`-bimodule `N`. -/
def conjSandwich (X Y : B ⟶ A) (N : A ⟶ A.op) :
    (X ≫ conj N) ≫ flip Y ≅ conj ((Y ≫ N) ≫ flip X) :=
  BimoduleCat.isoMk (conjSandwichEquiv X Y N) (conjSandwichEquiv_isHom X Y N)

end Alg2

end Morita
