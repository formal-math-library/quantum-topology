/-
Conjugates of bimodules between an algebra and its opposite, and of Morita contexts.
-/
import Canon.Lemmas.Morita.TensorHom
import Canon.Morita.ConjugateBimodule
import Canon.Morita.ContextOps

/-!
# Conjugate bimodules and conjugate Morita contexts

Let `A` be an algebra over a commutative ring `k` and `Aᵒᵖ` its opposite algebra.

## Main definitions

* `Morita.Bimodule.conjOp`: the conjugate of an `(Aᵒᵖ, A)`-bimodule: the same `k`-module with
  both actions reversed, again an `(Aᵒᵖ, A)`-bimodule (the conjugate `Morita.Bimodule.conj` of
  an `(A, Aᵒᵖ)`-bimodule has its own file).
* `Morita.Alg2.op`, `Morita.Alg2.conj`, `Morita.Alg2.conjOp`, `Morita.Alg2.conjMap`,
  `Morita.Alg2.conjOpMap`: the opposite algebra, the conjugate of a 1-cell `A ⟶ Aᵒᵖ` or
  `Aᵒᵖ ⟶ A` of the Morita bicategory, and the conjugate of a map of such bimodules, which is
  the same map.
* `Morita.Context.conj`: the conjugate of a Morita context `(M, N, ε, η)` between `A` and
  `Aᵒᵖ`, a Morita context between `A` and `Aᵒᵖ` with bimodules the conjugates of `M` and `N`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {X Y : Type*}
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- The conjugate of an `(Aᵒᵖ, A)`-bimodule `X`: the same `k`-module with both actions
reversed. The new left action of `b : Aᵒᵖ` is the given right action of the element `b` of
`A`, and the new right action of `a : A` is the given left action of `a` as an element of
`Aᵒᵖ`. It is again an `(Aᵒᵖ, A)`-bimodule. -/
def conjOp (s : Bimodule k Aᵐᵒᵖ A X) : Bimodule k Aᵐᵒᵖ A X where
  lsmul := s.rsmul
  rsmul := s.lsmul
  lsmul_rsmul a b x := (s.lsmul_rsmul b a x).symm

@[simp]
theorem conjOp_lsmul_apply (s : Bimodule k Aᵐᵒᵖ A X) (b : Aᵐᵒᵖ) (x : X) :
    s.conjOp.lsmul b x = s.rsmul b x :=
  rfl

@[simp]
theorem conjOp_rsmul_apply (s : Bimodule k Aᵐᵒᵖ A X) (a : Aᵐᵒᵖ) (x : X) :
    s.conjOp.rsmul a x = s.lsmul a x :=
  rfl

/-- The isomorphism `N̄ ⊗_{Aᵒᵖ} M̄ ≃ M ⊗_A N`, `n ⊗ m ↦ m ⊗ n`, for an `(A, Aᵒᵖ)`-bimodule `N`
and an `(Aᵒᵖ, A)`-bimodule `M`. -/
def Tensor.conjSwap (s : Bimodule k A Aᵐᵒᵖ Y) (t : Bimodule k Aᵐᵒᵖ A X) :
    Tensor s.conj t.conjOp ≃ₗ[k] Tensor t s :=
  LinearEquiv.ofLinearMap
    (Tensor.lift (tmul t s).flip fun b n m => (tmul_rsmul (unop b) m n).symm)
    (Tensor.lift (tmul s.conj t.conjOp).flip fun a m n =>
      (tmul_rsmul (s := s.conj) (t := t.conjOp) (op a) n m).symm)
    (by ext m n; rfl) (by ext n m; rfl)

/-- The isomorphism `M̄ ⊗_A N̄ ≃ N ⊗_{Aᵒᵖ} M`, `m ⊗ n ↦ n ⊗ m`, for an `(Aᵒᵖ, A)`-bimodule `M`
and an `(A, Aᵒᵖ)`-bimodule `N`. -/
def Tensor.conjOpSwap (t : Bimodule k Aᵐᵒᵖ A X) (s : Bimodule k A Aᵐᵒᵖ Y) :
    Tensor t.conjOp s.conj ≃ₗ[k] Tensor s t :=
  LinearEquiv.ofLinearMap
    (Tensor.lift (tmul s t).flip fun a m n => (tmul_rsmul (op a) n m).symm)
    (Tensor.lift (tmul t.conjOp s.conj).flip fun b n m =>
      (tmul_rsmul (s := t.conjOp) (t := s.conj) (unop b) m n).symm)
    (by ext n m; rfl) (by ext m n; rfl)

@[simp]
theorem Tensor.conjSwap_tmul (s : Bimodule k A Aᵐᵒᵖ Y) (t : Bimodule k Aᵐᵒᵖ A X) (n : Y)
    (m : X) : Tensor.conjSwap s t (tmul s.conj t.conjOp n m) = tmul t s m n :=
  rfl

@[simp]
theorem Tensor.conjOpSwap_tmul (t : Bimodule k Aᵐᵒᵖ A X) (s : Bimodule k A Aᵐᵒᵖ Y) (m : X)
    (n : Y) : Tensor.conjOpSwap t s (tmul t.conjOp s.conj m n) = tmul s t n m :=
  rfl

end Bimodule

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- The opposite algebra `Aᵒᵖ` of an algebra `A`. -/
def op (A : Alg2.{u} k) : Alg2.{u} k :=
  Alg2.of k A.carrierᵐᵒᵖ

/-- The `k`-linear bijection `a ↦ aᵒᵖ` from an algebra `A` to its opposite algebra; it reverses
products. -/
def opEquiv (A : Alg2.{u} k) : A.carrier ≃ₗ[k] A.op.carrier :=
  opLinearEquiv k

theorem opEquiv_mul (a b : A) : opEquiv A (a * b) = opEquiv A b * opEquiv A a :=
  rfl

theorem opEquiv_symm_mul (x y : A.op) :
    (opEquiv A).symm (x * y) = (opEquiv A).symm y * (opEquiv A).symm x :=
  rfl

/-- The conjugate `N̄` of an `(A, Aᵒᵖ)`-bimodule `N`: the same `k`-module with both actions
reversed, again an `(A, Aᵒᵖ)`-bimodule. -/
def conj (N : A ⟶ A.op) : A ⟶ A.op :=
  { carrier := N.carrier
    addCommGroup := N.addCommGroup
    module := N.module
    str := Bimodule.conj (A := A.carrier) N.str }

/-- The conjugate `M̄` of an `(Aᵒᵖ, A)`-bimodule `M`: the same `k`-module with both actions
reversed, again an `(Aᵒᵖ, A)`-bimodule. -/
def conjOp (M : A.op ⟶ A) : A.op ⟶ A :=
  { carrier := M.carrier
    addCommGroup := M.addCommGroup
    module := M.module
    str := Bimodule.conjOp (A := A.carrier) M.str }

@[simp]
theorem conj_lsmul_apply (N : A ⟶ A.op) (a : A) (x : (conj N).carrier) :
    (conj N).str.lsmul a x = N.str.rsmul (MulOpposite.op (opEquiv A a)) x :=
  rfl

@[simp]
theorem conj_rsmul_apply (N : A ⟶ A.op) (b : A.op.carrierᵐᵒᵖ) (x : (conj N).carrier) :
    (conj N).str.rsmul b x = N.str.lsmul ((opEquiv A).symm b.unop) x :=
  rfl

@[simp]
theorem conjOp_lsmul_apply (M : A.op ⟶ A) (b : A.op) (x : (conjOp M).carrier) :
    (conjOp M).str.lsmul b x = M.str.rsmul (MulOpposite.op ((opEquiv A).symm b)) x :=
  rfl

@[simp]
theorem conjOp_rsmul_apply (M : A.op ⟶ A) (a : A.carrierᵐᵒᵖ) (x : (conjOp M).carrier) :
    (conjOp M).str.rsmul a x = M.str.lsmul (opEquiv A a.unop) x :=
  rfl

/-- The conjugate of a map `f : N ⟶ N'` of `(A, Aᵒᵖ)`-bimodules: the same map, from `N̄` to
`N̄'`. -/
def conjMap {N N' : A ⟶ A.op} (f : N ⟶ N') : conj N ⟶ conj N' :=
  BimoduleCat.Hom.mk' (BimoduleCat.Hom.toLinearMap f : N.carrier →ₗ[k] N'.carrier)
    ⟨fun a x => map_rsmul f (MulOpposite.op (opEquiv A a)) x,
      fun b x => map_lsmul f ((opEquiv A).symm b.unop) x⟩

/-- The conjugate of a map `f : M ⟶ M'` of `(Aᵒᵖ, A)`-bimodules: the same map, from `M̄` to
`M̄'`. -/
def conjOpMap {M M' : A.op ⟶ A} (f : M ⟶ M') : conjOp M ⟶ conjOp M' :=
  BimoduleCat.Hom.mk' (BimoduleCat.Hom.toLinearMap f : M.carrier →ₗ[k] M'.carrier)
    ⟨fun b x => map_rsmul f (MulOpposite.op ((opEquiv A).symm b)) x,
      fun a x => map_lsmul f (opEquiv A a.unop) x⟩

@[simp]
theorem conjMap_apply {N N' : A ⟶ A.op} (f : N ⟶ N') (x : (conj N).carrier) :
    conjMap f x = f x :=
  rfl

@[simp]
theorem conjOpMap_apply {M M' : A.op ⟶ A} (f : M ⟶ M') (x : (conjOp M).carrier) :
    conjOpMap f x = f x :=
  rfl

/-- The isomorphism `N̄ ⊗_{Aᵒᵖ} M̄ ≃ M ⊗_A N`, `n ⊗ m ↦ m ⊗ n`. -/
def conjSwap (N : A ⟶ A.op) (M : A.op ⟶ A) :
    (conj N ≫ conjOp M).carrier ≃ₗ[k] (M ≫ N).carrier :=
  Tensor.conjSwap (A := A.carrier) N.str M.str

/-- The isomorphism `M̄ ⊗_A N̄ ≃ N ⊗_{Aᵒᵖ} M`, `m ⊗ n ↦ n ⊗ m`. -/
def conjOpSwap (M : A.op ⟶ A) (N : A ⟶ A.op) :
    (conjOp M ≫ conj N).carrier ≃ₗ[k] (N ≫ M).carrier :=
  Tensor.conjOpSwap (A := A.carrier) M.str N.str

@[simp]
theorem conjSwap_tmul (N : A ⟶ A.op) (M : A.op ⟶ A) (n : (conj N).carrier)
    (m : (conjOp M).carrier) :
    conjSwap N M (tmul (conj N).str (conjOp M).str n m) = tmul M.str N.str m n :=
  rfl

@[simp]
theorem conjOpSwap_tmul (M : A.op ⟶ A) (N : A ⟶ A.op) (m : (conjOp M).carrier)
    (n : (conj N).carrier) :
    conjOpSwap M N (tmul (conjOp M).str (conj N).str m n) = tmul N.str M.str n m :=
  rfl

/-- The `k`-linear equivalence underlying an isomorphism of bimodules. -/
def isoLinearEquiv {A B : Alg2.{u} k} {M N : A ⟶ B} (e : M ≅ N) : M.carrier ≃ₗ[k] N.carrier :=
  LinearEquiv.ofLinearMap (BimoduleCat.Hom.toLinearMap e.hom) (BimoduleCat.Hom.toLinearMap e.inv)
    (LinearMap.ext fun x => inv_hom_apply e x) (LinearMap.ext fun x => hom_inv_apply e x)

@[simp]
theorem isoLinearEquiv_apply {A B : Alg2.{u} k} {M N : A ⟶ B} (e : M ≅ N) (x : M.carrier) :
    isoLinearEquiv e x = e.hom x :=
  rfl

end Alg2

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- The counit `N̄ ⊗_{Aᵒᵖ} M̄ ≅ A` of the conjugate of a Morita context between `A` and `Aᵒᵖ`:
`n ⊗ m ↦ η⁻¹ (m ⊗ n)`, an element of `Aᵒᵖ` read in `A`. -/
def conjCounit (s : Context A A.op) : Alg2.conj s.N ≫ Alg2.conjOp s.M ≅ 𝟙 A :=
  BimoduleCat.isoMk
    ((Alg2.conjSwap s.N s.M).trans
      ((Alg2.isoLinearEquiv s.unit.symm).trans (Alg2.opEquiv A).symm))
    (Tensor.isHom_of_tmul
      (fun a (n : s.N.carrier) (m : s.M.carrier) => by
        show (Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m
            (s.N.str.rsmul (op (Alg2.opEquiv A a)) n))) =
          a * (Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m n))
        rw [Alg2.map_tmul_rsmul, Alg2.id_rsmul_apply]
        rfl)
      fun b (n : s.N.carrier) (m : s.M.carrier) => by
        show (Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str
            (s.M.str.lsmul (Alg2.opEquiv A b.unop) m) n)) =
          (Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m n)) * unop b
        rw [Alg2.map_lsmul_tmul, Alg2.id_lsmul_apply]
        rfl)

/-- The inverse `M̄ ⊗_A N̄ ≅ Aᵒᵖ` of the unit of the conjugate of a Morita context between `A`
and `Aᵒᵖ`: `m ⊗ n ↦ ε (n ⊗ m)`, an element of `A` read in `Aᵒᵖ`. -/
def conjUnitInv (s : Context A A.op) : Alg2.conjOp s.M ≫ Alg2.conj s.N ≅ 𝟙 A.op :=
  BimoduleCat.isoMk
    ((Alg2.conjOpSwap s.M s.N).trans
      ((Alg2.isoLinearEquiv s.counit).trans (Alg2.opEquiv A)))
    (Tensor.isHom_of_tmul
      (fun b (m : s.M.carrier) (n : s.N.carrier) => by
        show Alg2.opEquiv A (s.counit.hom (tmul s.N.str s.M.str n
            (s.M.str.rsmul (op ((Alg2.opEquiv A).symm b)) m))) =
          b * Alg2.opEquiv A (s.counit.hom (tmul s.N.str s.M.str n m))
        rw [Alg2.map_tmul_rsmul, Alg2.id_rsmul_apply]
        rfl)
      fun c (m : s.M.carrier) (n : s.N.carrier) => by
        show Alg2.opEquiv A (s.counit.hom (tmul s.N.str s.M.str
            (s.N.str.lsmul ((Alg2.opEquiv A).symm c.unop) n) m)) =
          Alg2.opEquiv A (s.counit.hom (tmul s.N.str s.M.str n m)) * c.unop
        rw [Alg2.map_lsmul_tmul, Alg2.id_lsmul_apply]
        rfl)

@[simp]
theorem conjCounit_hom_tmul (s : Context A A.op) (n : (Alg2.conj s.N).carrier)
    (m : (Alg2.conjOp s.M).carrier) :
    (conjCounit s).hom (tmul (Alg2.conj s.N).str (Alg2.conjOp s.M).str n m) =
      (Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m n)) :=
  rfl

@[simp]
theorem conjUnitInv_hom_tmul (s : Context A A.op) (m : (Alg2.conjOp s.M).carrier)
    (n : (Alg2.conj s.N).carrier) :
    (conjUnitInv s).hom (tmul (Alg2.conjOp s.M).str (Alg2.conj s.N).str m n) =
      Alg2.opEquiv A (s.counit.hom (tmul s.N.str s.M.str n m)) :=
  rfl

/-- The *conjugate* `s̄` of a Morita context `s = (M, N, ε, η)` between a `k`-algebra `A` and
its opposite algebra `Aᵒᵖ`: the Morita context between `A` and `Aᵒᵖ` whose bimodules are the
conjugates `M̄` and `N̄` (the same `k`-modules with both actions reversed), whose counit
`N̄ ⊗_{Aᵒᵖ} M̄ ≅ A` is `n ⊗ m ↦ η⁻¹ (m ⊗ n)` and whose unit is inverse to
`M̄ ⊗_A N̄ ≅ Aᵒᵖ`, `m ⊗ n ↦ ε (n ⊗ m)`; here an element of `Aᵒᵖ` is read as an element of `A`
and conversely.

Convention: a Morita context is written `(M, N, ε, η)` with `ε : N ⊗_{Aᵒᵖ} M ≅ A` and `η : Aᵒᵖ ≅ M ⊗_A N`; the source names the conjugate bimodules, and the pairings are those of `s` with the two tensor factors exchanged.

See more: schommer-pries-thesis-2d-extended-tqft p.270
See more: schommer-pries-thesis-2d-extended-tqft p.271 -/
def conj (s : Context A A.op) : Context A A.op :=
  ofPairing (Alg2.conjOp s.M) (Alg2.conj s.N) (conjCounit s) (conjUnitInv s)
    (Alg2.hom₂_ext₃ fun m n m' => (s.rsmul_counit m' n m).symm)
    (Alg2.hom₂_ext₃' fun n m n' => (s.lsmul_counit n' m n).symm)

end Context

end Morita
