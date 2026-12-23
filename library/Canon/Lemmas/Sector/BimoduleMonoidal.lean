import Canon.Lemmas.Sector.Monoidal
import Canon.Lemmas.Sector.Bimodule

/-!
# The bimodule functor of sectors is monoidal

For sectors `X = (J, λ)` and `Y = (K, κ)` of an algebra `N`, the bimodule of `X ⊗ Y` is the tensor
product over `N` of the bimodules of `X` and `Y`: the class of `v ⊗ w` goes to the column
`(j, l) ↦ (κ (v j) *ᵥ w) l`.
-/

universe w u

open CategoryTheory MonoidalCategory Matrix TensorProduct MulOpposite ModuleCat.Algebra

namespace Subfactor

variable {k : Type w} [CommRing k] {N : Type u} [Ring N] [Algebra k N]

namespace Sect

/-! ### Columns of elements of the bimodule of a sector -/

/-- The column of an element of the bimodule of a sector. -/
def vec (X : Sect k N) : (Sect.bim.obj X : Type u) →+ (X.J → N) :=
  (X.col.subtype : X.col →+ (X.J → N)).comp (X.bimEquiv.symm : X.bimObj →+ X.col)

/-- An element of the bimodule of a sector is determined by its column. -/
theorem vec_injective (X : Sect k N) : Function.Injective X.vec :=
  fun _ _ h => X.bimEquiv.symm.injective (Subtype.ext h)

/-- The column of an element of the bimodule of `X` is fixed by the matrix `X.toFun 1`. -/
theorem one_mulVec_vec (X : Sect k N) (x : (Sect.bim.obj X : Type u)) :
    X.toFun 1 *ᵥ X.vec x = X.vec x :=
  mem_col.mp (X.bimEquiv.symm x).2

/-- The element of the bimodule of a sector with a given column fixed by the idempotent. -/
def ofVec (X : Sect k N) (v : X.J → N) (hv : X.toFun 1 *ᵥ v = v) : (Sect.bim.obj X : Type u) :=
  X.bimEquiv ⟨v, mem_col.mpr hv⟩

/-- The column of the element `X.ofVec v hv` is `v`. -/
@[simp] theorem vec_ofVec (X : Sect k N) (v : X.J → N) (hv : X.toFun 1 *ᵥ v = v) :
    X.vec (X.ofVec v hv) = v :=
  congrArg Subtype.val (X.bimEquiv.symm_apply_apply _)

/-- An element of the bimodule of a sector is rebuilt from its column by `X.ofVec`. -/
theorem ofVec_vec (X : Sect k N) (x : (Sect.bim.obj X : Type u)) :
    X.ofVec (X.vec x) (X.one_mulVec_vec x) = x :=
  X.bimEquiv.apply_symm_apply x

/-- The column of `X.bimEquiv v` is the column `v`. -/
theorem vec_bimEquiv (X : Sect k N) (v : X.col) : X.vec (X.bimEquiv v) = v.1 :=
  congrArg Subtype.val (X.bimEquiv.symm_apply_apply v)

/-- The column of `(a ⊗ₜ b) • x`: the matrix `X.toFun a` is applied to the column of `x`, and the
entries are multiplied on the right by `b`. -/
theorem vec_smul (X : Sect k N) (a : N) (b : Nᵐᵒᵖ) (x : (Sect.bim.obj X : Type u)) :
    X.vec ((a ⊗ₜ[k] b) • x) = fun j => (X.toFun a *ᵥ X.vec x) j * unop b := by
  obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
  refine (congrArg X.vec (X.smul_bimEquiv a b v)).trans ((X.vec_bimEquiv _).trans ?_)
  rw [X.vec_bimEquiv v]
  show X.toFun a *ᵥ (b • (v : X.J → N)) = _
  rw [Matrix.mulVec_smul]
  rfl

/-- The functor `Sect.bim` sends a morphism `f` to the multiplication of columns by the matrix of
`f`. -/
theorem vec_map {X Y : Sect k N} (f : X ⟶ Y) (x : (Sect.bim.obj X : Type u)) :
    Y.vec ((Sect.bim.map f).hom x) = f.mat *ᵥ X.vec x := by
  obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
  refine (congrArg Y.vec (Sect.bim_map_apply f v)).trans ((Y.vec_bimEquiv _).trans ?_)
  exact congrArg (fun t : X.J → N => f.mat *ᵥ t) (X.vec_bimEquiv v).symm

/-- Two elements of the bimodule of a sector with the same column are equal. -/
theorem vec_ext {X : Sect k N} {x y : (Sect.bim.obj X : Type u)} (h : X.vec x = X.vec y) :
    x = y :=
  X.vec_injective h

/-- The left action of `a` on the bimodule of `X` applies the matrix `X.toFun a` to columns. -/
theorem vec_left_smul (X : Sect k N) (a : N) (x : (Sect.bim.obj X : Type u)) :
    X.vec ((a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x) = X.toFun a *ᵥ X.vec x := by
  rw [vec_smul]
  funext j
  rw [unop_one, mul_one]

/-- The right action of `b` on the bimodule of a sector multiplies the entries of columns on the
right by `b`. -/
theorem vec_right_smul (X : Sect k N) (b : N) (x : (Sect.bim.obj X : Type u)) :
    X.vec (((1 : N) ⊗ₜ[k] op b) • x) = fun j => X.vec x j * b := by
  rw [vec_smul, one_mulVec_vec]
  rfl

/-- The column of a scalar multiple is the scalar multiple of the column. -/
theorem vec_base_smul (X : Sect k N) (c : k) (x : (Sect.bim.obj X : Type u)) :
    X.vec (c • x) = c • X.vec x := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, vec_left_smul,
    Algebra.algebraMap_eq_smul_one, map_smul, Matrix.smul_mulVec, one_mulVec_vec]

/-- `X.toFun a` is fixed by left multiplication with `X.toFun 1`. -/
theorem toFun_one_mul (X : Sect k N) (a : N) : X.toFun 1 * X.toFun a = X.toFun a := by
  rw [← map_mul, one_mul]

/-! ### The column of a product -/

/-- The index `(j, l)` of the product sector. -/
def pair (X Y : Sect k N) (j : X.J) (l : Y.J) : (X ⊗ Y).J :=
  (j, l)

/-- The entries of `(X ⊗ Y).toFun a` at pairs of indices: `Y.toFun` applied to an entry of `X.toFun
a`. -/
theorem tensorObj_toFun_pair (X Y : Sect k N) (a : N) (j j' : X.J) (l l' : Y.J) :
    (X ⊗ Y).toFun a (X.pair Y j l) (X.pair Y j' l') = Y.toFun (X.toFun a j j') l l' := rfl

/-- A sum over the index type of `X ⊗ Y` is a double sum over the index types of `X` and `Y`. -/
theorem sum_tensorObj (X Y : Sect k N) {M : Type*} [AddCommMonoid M] (f : (X ⊗ Y).J → M) :
    ∑ p, f p = ∑ j : X.J, ∑ l : Y.J, f (X.pair Y j l) :=
  Fintype.sum_prod_type f

/-- Two functions on the index type of `X ⊗ Y` that agree at all pairs are equal. -/
theorem tensorObj_funext {X Y : Sect k N} {M : Type*} {f g : (X ⊗ Y).J → M}
    (h : ∀ (j : X.J) (l : Y.J), f (X.pair Y j l) = g (X.pair Y j l)) : f = g :=
  funext fun p : X.J × Y.J => h p.1 p.2

/-- The matrix `(X ⊗ Y).toFun a` applied to a column, at a pair of indices. -/
theorem tensorObj_mulVec (X Y : Sect k N) (a : N) (u : (X ⊗ Y).J → N) (j : X.J)
    (l : Y.J) :
    ((X ⊗ Y).toFun a *ᵥ u) (X.pair Y j l) =
      ∑ j', (Y.toFun (X.toFun a j j') *ᵥ fun l' => u (X.pair Y j' l')) l := by
  simp only [Matrix.mulVec, dotProduct, sum_tensorObj, tensorObj_toFun_pair]

/-- The column `(j, l) ↦ (κ (v j) *ᵥ w) l` of the product of a column `v` of `X = (J, λ)` and a
column `w` of `Y = (K, κ)`. -/
def mulCol (X Y : Sect k N) (v : X.J → N) (w : Y.J → N) : (X ⊗ Y).J → N :=
  fun p : X.J × Y.J => (Y.toFun (v p.1) *ᵥ w) p.2

/-- The entry of `mulCol X Y v w` at the pair of `j` and `l` is the `l`-th entry of `Y.toFun (v j)
*ᵥ w`. -/
theorem mulCol_apply (X Y : Sect k N) (v : X.J → N) (w : Y.J → N) (j : X.J) (l : Y.J) :
    mulCol X Y v w (X.pair Y j l) = (Y.toFun (v j) *ᵥ w) l := rfl

/-- `mulCol` is additive in its first column. -/
theorem mulCol_add_left (X Y : Sect k N) (v v' : X.J → N) (w : Y.J → N) :
    mulCol X Y (v + v') w = mulCol X Y v w + mulCol X Y v' w := by
  refine tensorObj_funext fun j l => ?_
  show (Y.toFun ((v + v') j) *ᵥ w) l = (Y.toFun (v j) *ᵥ w) l + (Y.toFun (v' j) *ᵥ w) l
  rw [Pi.add_apply, map_add, Matrix.add_mulVec, Pi.add_apply]

/-- `mulCol` is additive in its second column. -/
theorem mulCol_add_right (X Y : Sect k N) (v : X.J → N) (w w' : Y.J → N) :
    mulCol X Y v (w + w') = mulCol X Y v w + mulCol X Y v w' := by
  refine tensorObj_funext fun j l => ?_
  show (Y.toFun (v j) *ᵥ (w + w')) l = (Y.toFun (v j) *ᵥ w) l + (Y.toFun (v j) *ᵥ w') l
  rw [Matrix.mulVec_add, Pi.add_apply]

/-- `mulCol` commutes with scalar multiplication of its first column. -/
theorem mulCol_smul_left (X Y : Sect k N) (c : k) (v : X.J → N) (w : Y.J → N) :
    mulCol X Y (c • v) w = c • mulCol X Y v w := by
  refine tensorObj_funext fun j l => ?_
  show (Y.toFun ((c • v) j) *ᵥ w) l = c • (Y.toFun (v j) *ᵥ w) l
  rw [Pi.smul_apply, map_smul, Matrix.smul_mulVec, Pi.smul_apply]

/-- `mulCol` commutes with scalar multiplication of its second column. -/
theorem mulCol_smul_right (X Y : Sect k N) (c : k) (v : X.J → N) (w : Y.J → N) :
    mulCol X Y v (c • w) = c • mulCol X Y v w := by
  refine tensorObj_funext fun j l => ?_
  show (Y.toFun (v j) *ᵥ (c • w)) l = c • (Y.toFun (v j) *ᵥ w) l
  rw [Matrix.mulVec_smul, Pi.smul_apply]

/-- The balancing relation for product columns: `(v b) ⊗ w` and `v ⊗ (κ b *ᵥ w)` agree. -/
theorem mulCol_balanced (X Y : Sect k N) (v : X.J → N) (b : N) (w : Y.J → N) :
    mulCol X Y (fun j => v j * b) w = mulCol X Y v (Y.toFun b *ᵥ w) := by
  refine tensorObj_funext fun j l => ?_
  simp only [mulCol_apply, map_mul, Matrix.mulVec_mulVec]

/-- `mulCol` commutes with right multiplication of the entries of its second column. -/
theorem mulCol_mul_right (X Y : Sect k N) (v : X.J → N) (w : Y.J → N) (b : N) :
    mulCol X Y v (fun l => w l * b) = fun p => mulCol X Y v w p * b := by
  refine tensorObj_funext fun j l => ?_
  simp only [mulCol_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The product sector acts on product columns through the first factor. -/
theorem tensorObj_mulVec_mulCol (X Y : Sect k N) (a : N) (v : X.J → N) (w : Y.J → N) :
    (X ⊗ Y).toFun a *ᵥ mulCol X Y v w = mulCol X Y (X.toFun a *ᵥ v) w := by
  refine tensorObj_funext fun j l => ?_
  rw [tensorObj_mulVec, mulCol_apply]
  have h : ∀ j', (Y.toFun (X.toFun a j j') *ᵥ fun l' => mulCol X Y v w (X.pair Y j' l')) l =
      (Y.toFun (X.toFun a j j' * v j') *ᵥ w) l := fun j' => by
    rw [map_mul, ← Matrix.mulVec_mulVec]
    rfl
  rw [Finset.sum_congr rfl fun j' _ => h j']
  have h2 : (X.toFun a *ᵥ v) j = ∑ j', X.toFun a j j' * v j' := rfl
  rw [h2, map_sum, Matrix.sum_mulVec, Finset.sum_apply]

/-! ### The tensorator -/

/-- The bimodule of a sector, as a module over the enveloping algebra. -/
abbrev bimod (X : Sect k N) : ModuleCat.{u} (N ⊗[k] Nᵐᵒᵖ) :=
  (Sect.bim.obj X).toModuleCat

/-- The element of the bimodule of `X ⊗ Y` whose column is the product of the columns of `x`
and `y`. -/
def mulElt (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) : (X ⊗ Y).bimod :=
  (X ⊗ Y).ofVec (mulCol X Y (X.vec x) (Y.vec y)) (by
    rw [tensorObj_mulVec_mulCol, one_mulVec_vec])

/-- The column of `mulElt X Y x y` is `mulCol` of the columns of `x` and `y`. -/
@[simp] theorem vec_mulElt (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) :
    (X ⊗ Y).vec (mulElt X Y x y) = mulCol X Y (X.vec x) (Y.vec y) :=
  vec_ofVec _ _ _

/-- The product of elements of the bimodules of two sectors, as a biadditive map. -/
def mulEltHom (X Y : Sect k N) : X.bimod →+ Y.bimod →+ (X ⊗ Y).bimod :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => mulElt X Y x y) (fun y y' => vec_ext (by
      rw [map_add, vec_mulElt, vec_mulElt, vec_mulElt, map_add, mulCol_add_right])))
    (fun x x' => AddMonoidHom.ext fun y => vec_ext (by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, vec_mulElt,
        mulCol_add_left]))

/-- The bilinear map `mulEltHom X Y` is the function `mulElt X Y`. -/
@[simp] theorem mulEltHom_apply (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) :
    mulEltHom X Y x y = mulElt X Y x y := rfl

/-- The tensorator of the bimodule functor on elements, as an additive map. -/
def muAdd (X Y : Sect k N) : bimodTensor X.bimod Y.bimod →+ (X ⊗ Y).bimod :=
  bimodTensor.liftAddHom (mulEltHom X Y)
    (fun c x y => vec_ext (by
      rw [mulEltHom_apply, mulEltHom_apply, vec_mulElt, vec_mulElt, vec_base_smul, vec_base_smul,
        mulCol_smul_left, mulCol_smul_right]))
    (fun x b y => vec_ext (by
      rw [mulEltHom_apply, mulEltHom_apply, vec_mulElt, vec_mulElt, vec_right_smul, vec_left_smul,
        mulCol_balanced]))

/-- On a pure tensor of `x` and `y`, the additive map `muAdd X Y` is `mulElt X Y x y`. -/
@[simp] theorem muAdd_tmul (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) :
    muAdd X Y (bimodTensor.tmul x y) = mulElt X Y x y :=
  bimodTensor.liftAddHom_tmul _ _ _ x y

/-- The tensorator of the bimodule functor of sectors: the class of `x ⊗ y` goes to the element
with column `(j, l) ↦ (κ (x j) *ᵥ y) l`. -/
def mu (X Y : Sect k N) : bimodTensor X.bimod Y.bimod ⟶ (X ⊗ Y).bimod :=
  bimodTensor.homOfPure (muAdd X Y) (fun a b t => by
    induction t using bimodTensor.induction with
    | h x y =>
      refine vec_ext ?_
      rw [bimodTensor.smul_tmul, muAdd_tmul, muAdd_tmul, vec_smul, vec_mulElt, vec_mulElt,
        vec_left_smul, vec_smul, one_mulVec_vec, tensorObj_mulVec_mulCol]
      exact mulCol_mul_right X Y _ _ _
    | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add])

/-- On a pure tensor of `x` and `y`, the morphism `mu X Y` is `mulElt X Y x y`. -/
@[simp] theorem mu_hom_tmul (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) :
    (mu X Y).hom (bimodTensor.tmul x y) = mulElt X Y x y :=
  muAdd_tmul X Y x y

/-! ### The tensorator is bijective -/

/-- The `j`-th column of the idempotent `λ 1`, an element of the bimodule of `(J, λ)`. -/
def unitElt (X : Sect k N) (j : X.J) : X.bimod :=
  X.ofVec (fun j' => X.toFun 1 j' j) (by
    funext j'
    have h := congrFun (congrFun (X.toFun_one_mul 1) j') j
    rwa [Matrix.mul_apply] at h)

/-- The column of `unitElt X j` is the `j`-th column of the matrix `X.toFun 1`. -/
@[simp] theorem vec_unitElt (X : Sect k N) (j j' : X.J) :
    X.vec (unitElt X j) j' = X.toFun 1 j' j :=
  congrFun (vec_ofVec _ _ _) j'

/-- Every element of the bimodule of a sector is the combination of the columns of the idempotent
with its own entries as coefficients on the right. -/
theorem sum_smul_unitElt (X : Sect k N) (x : X.bimod) :
    ∑ j, ((1 : N) ⊗ₜ[k] op (X.vec x j)) • unitElt X j = x := by
  refine vec_ext ?_
  rw [map_sum]
  funext j'
  rw [Finset.sum_apply]
  simp only [vec_right_smul, vec_unitElt]
  exact congrFun (X.one_mulVec_vec x) j'

/-- The row at `j` of the column of an element of the bimodule of `X ⊗ Y`, rewritten with the matrix
`X.toFun 1`. -/
theorem rowVec_eq (X Y : Sect k N) (u : (X ⊗ Y).bimod) (j : X.J) :
    (fun l => (X ⊗ Y).vec u (X.pair Y j l)) =
      ∑ j', Y.toFun (X.toFun 1 j j') *ᵥ fun l' => (X ⊗ Y).vec u (X.pair Y j' l') := by
  funext l
  rw [Finset.sum_apply, ← tensorObj_mulVec, one_mulVec_vec]

/-- The `j`-th row of an element of the bimodule of `X ⊗ Y`, an element of the bimodule of
`Y`. -/
def rowElt (X Y : Sect k N) (u : (X ⊗ Y).bimod) (j : X.J) : Y.bimod :=
  Y.ofVec (fun l => (X ⊗ Y).vec u (X.pair Y j l)) (by
    rw [rowVec_eq, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [Matrix.mulVec_mulVec, toFun_one_mul])

/-- The column of `rowElt X Y u j` is the row at `j` of the column of `u`. -/
@[simp] theorem vec_rowElt (X Y : Sect k N) (u : (X ⊗ Y).bimod) (j : X.J) (l : Y.J) :
    Y.vec (rowElt X Y u j) l = (X ⊗ Y).vec u (X.pair Y j l) :=
  congrFun (vec_ofVec _ _ _) l

/-- `rowElt X Y` is additive in the element of the bimodule. -/
theorem rowElt_add (X Y : Sect k N) (u u' : (X ⊗ Y).bimod) (j : X.J) :
    rowElt X Y (u + u') j = rowElt X Y u j + rowElt X Y u' j := by
  refine vec_ext ?_
  funext l
  rw [map_add, Pi.add_apply, vec_rowElt, vec_rowElt, vec_rowElt, map_add]
  rfl

/-- The row at `j` of `mulElt X Y x y` is `y` acted on from the left by the `j`-th entry of the
column of `x`. -/
theorem rowElt_mulElt (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) (j : X.J) :
    rowElt X Y (mulElt X Y x y) j = (X.vec x j ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • y := by
  refine vec_ext ?_
  funext l
  rw [vec_rowElt, vec_mulElt, mulCol_apply, vec_left_smul]

/-- The inverse of the tensorator on elements: `u ↦ ∑ j, (column j of λ 1) ⊗ (row j of u)`. -/
def muInvFun (X Y : Sect k N) (u : (X ⊗ Y).bimod) : bimodTensor X.bimod Y.bimod :=
  ∑ j, bimodTensor.tmul (unitElt X j) (rowElt X Y u j)

/-- `muInvFun X Y` is additive. -/
theorem muInvFun_add (X Y : Sect k N) (u u' : (X ⊗ Y).bimod) :
    muInvFun X Y (u + u') = muInvFun X Y u + muInvFun X Y u' := by
  simp only [muInvFun, rowElt_add, bimodTensor.tmul_add, Finset.sum_add_distrib]

/-- A pure tensor is additive over finite sums in its first factor. -/
theorem sum_tmul {X Y : ModuleCat.{u} (N ⊗[k] Nᵐᵒᵖ)} {ι : Type*} (s : Finset ι) (f : ι → X)
    (y : Y) : bimodTensor.tmul (∑ i ∈ s, f i) y = ∑ i ∈ s, bimodTensor.tmul (f i) y :=
  map_sum ((bimodTensor.tmulₗ X Y).flip y) f s

/-- `muInvFun X Y` sends `mulElt X Y x y` to the pure tensor of `x` and `y`. -/
theorem muInvFun_mulElt (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) :
    muInvFun X Y (mulElt X Y x y) = bimodTensor.tmul x y := by
  simp only [muInvFun, rowElt_mulElt, ← bimodTensor.tmul_balanced]
  rw [← sum_tmul, sum_smul_unitElt]

/-- `muInvFun X Y` is a left inverse of the morphism `mu X Y`. -/
theorem muInvFun_mu (X Y : Sect k N) (t : bimodTensor X.bimod Y.bimod) :
    muInvFun X Y ((mu X Y).hom t) = t := by
  induction t using bimodTensor.induction with
  | h x y => rw [mu_hom_tmul, muInvFun_mulElt]
  | hadd s t hs ht => rw [map_add, muInvFun_add, hs, ht]

/-- `muInvFun X Y` is a right inverse of the morphism `mu X Y`. -/
theorem mu_muInvFun (X Y : Sect k N) (u : (X ⊗ Y).bimod) :
    (mu X Y).hom (muInvFun X Y u) = u := by
  refine vec_ext ?_
  rw [muInvFun, map_sum, map_sum]
  refine tensorObj_funext fun j l => ?_
  rw [Finset.sum_apply]
  simp only [mu_hom_tmul, vec_mulElt, mulCol_apply, vec_unitElt]
  have h := tensorObj_mulVec X Y 1 ((X ⊗ Y).vec u) j l
  rw [one_mulVec_vec] at h
  rw [h]
  refine Finset.sum_congr rfl fun j' _ => ?_
  have hrow : Y.vec (rowElt X Y u j') = fun l' => (X ⊗ Y).vec u (X.pair Y j' l') :=
    vec_ofVec _ _ _
  rw [hrow]

/-- The morphism `mu X Y` is bijective. -/
theorem mu_bijective (X Y : Sect k N) : Function.Bijective (mu X Y).hom :=
  ⟨Function.LeftInverse.injective (muInvFun_mu X Y),
    Function.RightInverse.surjective (mu_muInvFun X Y)⟩

/-- The morphism `mu X Y` is an isomorphism. -/
instance mu_isIso (X Y : Sect k N) : IsIso (mu X Y) :=
  (ConcreteCategory.isIso_iff_bijective (mu X Y)).mpr (mu_bijective X Y)

/-! ### The unit -/

/-- The index of the unit sector. -/
def unitIdx : (𝟙_ (Sect k N)).J :=
  ()

/-- Two functions on the index type of the unit sector that agree at `unitIdx` are equal. -/
theorem tensorUnit_funext {M : Type*} {f g : (𝟙_ (Sect k N)).J → M}
    (h : f unitIdx = g unitIdx) : f = g :=
  funext fun _ : Unit => h

/-- A sum over the index type of the unit sector has the single term at `unitIdx`. -/
theorem sum_tensorUnit {M : Type*} [AddCommMonoid M]
    (f : (𝟙_ (Sect k N)).J → M) : ∑ i, f i = f unitIdx :=
  Fintype.sum_unique (ι := Unit) f

/-- The only entry of the matrix of `a` in the unit sector is `a`. -/
theorem tensorUnit_toFun_unitIdx (a : N) :
    (𝟙_ (Sect k N)).toFun a unitIdx unitIdx = a :=
  Sect.tensorUnit_toFun_apply a () ()

/-- In the unit sector the matrix of `a` multiplies the entry of a column by `a` on the left. -/
theorem tensorUnit_mulVec (a : N) (v : (𝟙_ (Sect k N)).J → N) :
    ((𝟙_ (Sect k N)).toFun a *ᵥ v) unitIdx = a * v unitIdx := by
  simp only [Matrix.mulVec, dotProduct, sum_tensorUnit, tensorUnit_toFun_unitIdx]

/-- The element of the bimodule of the unit sector with entry `a`. -/
def unitElt₀ (a : N) : (𝟙_ (Sect k N)).bimod :=
  (𝟙_ (Sect k N)).ofVec (fun _ => a) (tensorUnit_funext (by rw [tensorUnit_mulVec, one_mul]))

/-- The column of `unitElt₀ a` has the entry `a`. -/
@[simp] theorem vec_unitElt₀ (a : N) :
    (𝟙_ (Sect k N)).vec (unitElt₀ a) unitIdx = a :=
  congrFun (vec_ofVec _ _ _) _

/-- An element of the bimodule of the unit sector is `unitElt₀` of the entry of its column. -/
theorem unitElt₀_vec (u : (𝟙_ (Sect k N)).bimod) :
    unitElt₀ ((𝟙_ (Sect k N)).vec u unitIdx) = u :=
  vec_ext (tensorUnit_funext (vec_unitElt₀ _))

/-- The unit of the bimodule functor on elements, as an additive map. -/
def epsAdd : regularBimod k N →+ (𝟙_ (Sect k N)).bimod :=
  AddMonoidHom.mk' (fun a => unitElt₀ ((regularBimod.equiv k N).symm a)) (fun a b =>
    vec_ext (tensorUnit_funext (by
      rw [map_add, map_add, Pi.add_apply, vec_unitElt₀, vec_unitElt₀, vec_unitElt₀])))

/-- The additive map `epsAdd` sends an element of the regular bimodule to `unitElt₀` of the
corresponding element of `N`. -/
@[simp] theorem epsAdd_apply (a : regularBimod k N) :
    epsAdd a = unitElt₀ ((regularBimod.equiv k N).symm a) := rfl

/-- The unit of the bimodule functor of sectors: `a ↦ (a)`, from `N` to the bimodule of the unit
sector. -/
def eps : regularBimod k N ⟶ (𝟙_ (Sect k N)).bimod :=
  bimodTensor.homOfPure epsAdd (fun a b x => vec_ext (tensorUnit_funext (by
    rw [epsAdd_apply, epsAdd_apply, vec_unitElt₀, regularBimod.equiv_symm_smul, vec_smul]
    show _ = ((𝟙_ (Sect k N)).toFun a *ᵥ _) unitIdx * unop b
    rw [tensorUnit_mulVec, vec_unitElt₀])))

/-- The morphism `eps` sends an element of the regular bimodule to `unitElt₀` of the corresponding
element of `N`. -/
@[simp] theorem eps_hom_apply (a : regularBimod k N) :
    (eps (k := k) (N := N)).hom a = unitElt₀ ((regularBimod.equiv k N).symm a) := rfl

/-- The morphism `eps` is bijective. -/
theorem eps_bijective : Function.Bijective (eps (k := k) (N := N)).hom := by
  refine ⟨fun a b h => (regularBimod.equiv k N).symm.injective ?_, fun u =>
    ⟨regularBimod.equiv k N ((𝟙_ (Sect k N)).vec u unitIdx), ?_⟩⟩
  · have h' := congrArg (fun t => (𝟙_ (Sect k N)).vec t unitIdx) h
    simpa only [eps_hom_apply, vec_unitElt₀] using h'
  · rw [eps_hom_apply, AddEquiv.symm_apply_apply, unitElt₀_vec]

/-- The morphism `eps` is an isomorphism. -/
instance eps_isIso : IsIso (eps (k := k) (N := N)) :=
  (ConcreteCategory.isIso_iff_bijective eps).mpr eps_bijective

/-! ### Matrices of the structure morphisms on product columns -/

/-- A matrix applied to a column indexed by the index type of `X ⊗ Y`, as a double sum over pairs.
-/
theorem mulVec_pair (X Y : Sect k N) {ι : Type*} (M : Matrix ι (X ⊗ Y).J N)
    (u : (X ⊗ Y).J → N) (i : ι) :
    (M *ᵥ u) i = ∑ j, ∑ l, M i (X.pair Y j l) * u (X.pair Y j l) :=
  sum_tensorObj X Y _

/-- The row at `j` of `mulCol X Y v w` is `Y.toFun (v j) *ᵥ w`. -/
theorem mulCol_row (X Y : Sect k N) (v : X.J → N) (w : Y.J → N) (j : X.J) :
    (fun l => mulCol X Y v w (X.pair Y j l)) = Y.toFun (v j) *ᵥ w := rfl

/-- A row of coefficients `S` acting through `κ` on a product column. -/
theorem sum_sum_toFun_mul_mulCol (X Y : Sect k N) (S v : X.J → N) (w : Y.J → N) (l' : Y.J) :
    ∑ j, ∑ l, Y.toFun (S j) l' l * mulCol X Y v w (X.pair Y j l) =
      (Y.toFun (∑ j, S j * v j) *ᵥ w) l' := by
  rw [map_sum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, ← Matrix.mulVec_mulVec, ← mulCol_row]
  rfl

/-- The entries of the matrix of `f ▷ Y` at pairs of indices: `Y.toFun` applied to an entry of the
matrix of `f`. -/
theorem whiskerRight_mat_pair {X X' : Sect k N} (f : X ⟶ X') (Y : Sect k N) (j' : X'.J)
    (l' : Y.J) (j : X.J) (l : Y.J) :
    (f ▷ Y).mat (X'.pair Y j' l') (X.pair Y j l) = Y.toFun (f.mat j' j) l' l :=
  Sect.whiskerRight_mat f Y (j', l') (j, l)

/-- The entries of the matrix of `X ◁ g` at pairs of indices: those of `Y'.toFun (X.toFun 1 j' j) *
g.mat`. -/
theorem whiskerLeft_mat_pair (X : Sect k N) {Y Y' : Sect k N} (g : Y ⟶ Y') (j' : X.J)
    (l' : Y'.J) (j : X.J) (l : Y.J) :
    (X ◁ g).mat (X.pair Y' j' l') (X.pair Y j l) = (Y'.toFun (X.toFun 1 j' j) * g.mat) l' l :=
  Sect.whiskerLeft_mat X g (j', l') (j, l)

/-- The entries of the matrix of the associator of sectors are entries of the matrix of `1` in `X ⊗
(Y ⊗ Z)`, with the indices regrouped. -/
theorem associator_hom_mat_pair (X Y Z : Sect k N) (p : (X ⊗ (Y ⊗ Z)).J)
    (j : X.J) (l : Y.J) (m : Z.J) :
    (α_ X Y Z).hom.mat p ((X ⊗ Y).pair Z (X.pair Y j l) m) =
      (X ⊗ (Y ⊗ Z)).toFun 1 p (X.pair (Y ⊗ Z) j (Y.pair Z l m)) :=
  Sect.associator_hom_mat X Y Z p ((j, l), m)

/-- The entries of the matrix of the left unitor of a sector `X` are those of `X.toFun 1`. -/
theorem leftUnitor_hom_mat_pair (X : Sect k N) (j j' : X.J) :
    (λ_ X).hom.mat j ((𝟙_ (Sect k N)).pair X unitIdx j') = X.toFun 1 j j' :=
  Sect.leftUnitor_hom_mat X j ((), j')

/-- The entries of the matrix of the right unitor of a sector `X` are those of `X.toFun 1`. -/
theorem rightUnitor_hom_mat_pair (X : Sect k N) (j j' : X.J) :
    (ρ_ X).hom.mat j (X.pair (𝟙_ (Sect k N)) j' unitIdx) = X.toFun 1 j j' :=
  Sect.rightUnitor_hom_mat X j (j', ())

/-- The matrix of `f ▷ Y` on a product column. -/
theorem whiskerRight_mulVec_mulCol {X X' : Sect k N} (f : X ⟶ X') (Y : Sect k N) (v : X.J → N)
    (w : Y.J → N) :
    (f ▷ Y).mat *ᵥ mulCol X Y v w =
      mulCol X' Y (f.mat *ᵥ v) w := by
  refine tensorObj_funext fun j' l' => ?_
  rw [mulVec_pair, mulCol_apply]
  simp only [whiskerRight_mat_pair]
  exact sum_sum_toFun_mul_mulCol X Y (fun j => f.mat j' j) v w l'

/-- The matrix of `X ◁ g` on a product column. -/
theorem whiskerLeft_mulVec_mulCol (X : Sect k N) {Y Y' : Sect k N} (g : Y ⟶ Y') (v : X.J → N)
    (hv : X.toFun 1 *ᵥ v = v) (w : Y.J → N) :
    (X ◁ g).mat *ᵥ mulCol X Y v w =
      mulCol X Y' v (g.mat *ᵥ w) := by
  refine tensorObj_funext fun j' l' => ?_
  rw [mulVec_pair]
  simp only [whiskerLeft_mat_pair]
  have h : ∀ j, ∑ l, (Y'.toFun (X.toFun 1 j' j) * g.mat) l' l * mulCol X Y v w (X.pair Y j l) =
      ∑ l, Y'.toFun (X.toFun 1 j' j) l' l * mulCol X Y' v (g.mat *ᵥ w) (X.pair Y' j l) := by
    intro j
    have h1 : ∑ l, (Y'.toFun (X.toFun 1 j' j) * g.mat) l' l * mulCol X Y v w (X.pair Y j l) =
        ((Y'.toFun (X.toFun 1 j' j) * g.mat) *ᵥ (Y.toFun (v j) *ᵥ w)) l' := rfl
    have h2 : ∑ l, Y'.toFun (X.toFun 1 j' j) l' l * mulCol X Y' v (g.mat *ᵥ w) (X.pair Y' j l) =
        (Y'.toFun (X.toFun 1 j' j) *ᵥ (Y'.toFun (v j) *ᵥ (g.mat *ᵥ w))) l' := rfl
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, g.comm]
  rw [Finset.sum_congr rfl fun j _ => h j, sum_sum_toFun_mul_mulCol, mulCol_apply]
  have h3 : ∑ j, X.toFun 1 j' j * v j = v j' := congrFun hv j'
  rw [h3]

/-- Product columns are associative: the entry at `((j, l), m)` of `(v ⊗ w) ⊗ z` is the entry
at `(j, (l, m))` of `v ⊗ (w ⊗ z)`. -/
theorem mulCol_assoc (X Y Z : Sect k N) (v : X.J → N) (w : Y.J → N) (z : Z.J → N) (j : X.J)
    (l : Y.J) (m : Z.J) :
    mulCol (X ⊗ Y) Z (mulCol X Y v w) z ((X ⊗ Y).pair Z (X.pair Y j l) m) =
      mulCol X (Y ⊗ Z) v (mulCol Y Z w z) (X.pair (Y ⊗ Z) j (Y.pair Z l m)) := by
  rw [mulCol_apply, mulCol_apply, mulCol_apply, tensorObj_mulVec_mulCol, mulCol_apply]

/-- The matrix of the associator on a product column. -/
theorem associator_mulVec_mulCol (X Y Z : Sect k N) (v : X.J → N) (hv : X.toFun 1 *ᵥ v = v)
    (w : Y.J → N) (z : Z.J → N) :
    (α_ X Y Z).hom.mat *ᵥ mulCol (X ⊗ Y) Z (mulCol X Y v w) z =
      mulCol X (Y ⊗ Z) v (mulCol Y Z w z) := by
  funext p
  rw [mulVec_pair]
  simp only [sum_tensorObj, associator_hom_mat_pair, mulCol_assoc]
  have h := congrFun (tensorObj_mulVec_mulCol X (Y ⊗ Z) 1 v (mulCol Y Z w z)) p
  rw [hv, mulVec_pair] at h
  simp only [sum_tensorObj] at h
  exact h

/-- The matrix of the left unitor on a product column. -/
theorem leftUnitor_mulVec_mulCol (X : Sect k N) (c : (𝟙_ (Sect k N)).J → N)
    (v : X.J → N) :
    (λ_ X).hom.mat *ᵥ mulCol (𝟙_ (Sect k N)) X c v = X.toFun (c unitIdx) *ᵥ v := by
  funext j
  rw [mulVec_pair, sum_tensorUnit]
  simp only [leftUnitor_hom_mat_pair, mulCol_apply]
  have h : ∑ l, X.toFun 1 j l * (X.toFun (c unitIdx) *ᵥ v) l =
      (X.toFun 1 *ᵥ (X.toFun (c unitIdx) *ᵥ v)) j := rfl
  rw [h, Matrix.mulVec_mulVec, toFun_one_mul]

/-- The matrix of the right unitor on a product column. -/
theorem rightUnitor_mulVec_mulCol (X : Sect k N) (v : X.J → N) (hv : X.toFun 1 *ᵥ v = v)
    (c : (𝟙_ (Sect k N)).J → N) :
    (ρ_ X).hom.mat *ᵥ mulCol X (𝟙_ (Sect k N)) v c = fun j => v j * c unitIdx := by
  funext j
  rw [mulVec_pair]
  simp only [sum_tensorUnit, rightUnitor_hom_mat_pair, mulCol_apply, tensorUnit_mulVec]
  rw [← congrFun hv j]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-! ### Naturality and coherence of the tensorator on elements -/

/-- The morphisms `mu` are natural in the first sector, on pure tensors. -/
theorem mu_natural_left {X Y : Sect k N} (f : X ⟶ Y) (X' : Sect k N) (x : X.bimod)
    (x' : X'.bimod) :
    (mu Y X').hom (bimodTensor.tmul ((Sect.bim.map f).hom x) x') =
      (Sect.bim.map (f ▷ X')).hom ((mu X X').hom (bimodTensor.tmul x x')) := by
  refine vec_ext ?_
  rw [mu_hom_tmul, mu_hom_tmul, vec_mulElt, vec_map, vec_map, vec_mulElt,
    whiskerRight_mulVec_mulCol]

/-- The morphisms `mu` are natural in the second sector, on pure tensors. -/
theorem mu_natural_right (X' : Sect k N) {X Y : Sect k N} (f : X ⟶ Y) (x' : X'.bimod)
    (x : X.bimod) :
    (mu X' Y).hom (bimodTensor.tmul x' ((Sect.bim.map f).hom x)) =
      (Sect.bim.map (X' ◁ f)).hom ((mu X' X).hom (bimodTensor.tmul x' x)) := by
  refine vec_ext ?_
  rw [mu_hom_tmul, mu_hom_tmul, vec_mulElt, vec_map, vec_map, vec_mulElt,
    whiskerLeft_mulVec_mulCol X' f _ (X'.one_mulVec_vec x')]

/-- The morphisms `mu` are compatible with the associators, on pure tensors. -/
theorem mu_associativity (X Y Z : Sect k N) (x : X.bimod) (y : Y.bimod) (z : Z.bimod) :
    (Sect.bim.map (α_ X Y Z).hom).hom
        ((mu (X ⊗ Y) Z).hom (bimodTensor.tmul ((mu X Y).hom (bimodTensor.tmul x y)) z)) =
      (mu X (Y ⊗ Z)).hom (bimodTensor.tmul x ((mu Y Z).hom (bimodTensor.tmul y z))) := by
  refine vec_ext ?_
  rw [vec_map, mu_hom_tmul, mu_hom_tmul, mu_hom_tmul, mu_hom_tmul, vec_mulElt, vec_mulElt,
    vec_mulElt, vec_mulElt, associator_mulVec_mulCol X Y Z _ (X.one_mulVec_vec x)]

/-- The morphisms `mu` are compatible with the left unitors, on pure tensors. -/
theorem mu_left_unitality (X : Sect k N) (a : N) (x : X.bimod) :
    (Sect.bim.map (λ_ X).hom).hom
        ((mu (𝟙_ (Sect k N)) X).hom (bimodTensor.tmul (unitElt₀ a) x)) =
      (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x := by
  refine vec_ext ?_
  rw [vec_map, mu_hom_tmul, vec_left_smul, vec_mulElt, leftUnitor_mulVec_mulCol, vec_unitElt₀]

/-- The morphisms `mu` are compatible with the right unitors, on pure tensors. -/
theorem mu_right_unitality (X : Sect k N) (x : X.bimod) (a : N) :
    (Sect.bim.map (ρ_ X).hom).hom
        ((mu X (𝟙_ (Sect k N))).hom (bimodTensor.tmul x (unitElt₀ a))) =
      ((1 : N) ⊗ₜ[k] op a) • x := by
  refine vec_ext ?_
  rw [vec_map, mu_hom_tmul, vec_right_smul, vec_mulElt,
    rightUnitor_mulVec_mulCol X _ (X.one_mulVec_vec x), vec_unitElt₀]

/-! ### The monoidal structure of the bimodule functor -/

/-- The tensorator of the bimodule functor of sectors, an isomorphism of bimodules. -/
noncomputable def muIso (X Y : Sect k N) :
    Sect.bim.obj X ⊗ Sect.bim.obj Y ≅ Sect.bim.obj (X ⊗ Y) :=
  show bimodTensor X.bimod Y.bimod ≅ (X ⊗ Y).bimod from asIso (mu X Y)

/-- The unit of the bimodule functor of sectors, an isomorphism of bimodules. -/
noncomputable def epsIso : 𝟙_ (BimodCatB k N) ≅ Sect.bim.obj (𝟙_ (Sect k N)) :=
  show regularBimod k N ≅ (𝟙_ (Sect k N)).bimod from asIso eps

/-- The isomorphism `epsIso` sends the element `a` of the regular bimodule to `unitElt₀ a`. -/
theorem epsIso_hom_hom_apply (a : N) :
    (epsIso (k := k) (N := N)).hom.hom (regularBimod.equiv k N a) = unitElt₀ a :=
  congrArg unitElt₀ ((regularBimod.equiv k N).symm_apply_apply a)

/-- The isomorphisms `muIso` are natural in the first sector. -/
theorem muIso_hom_natural_left {X Y : Sect k N} (f : X ⟶ Y) (X' : Sect k N) :
    Sect.bim.map f ▷ Sect.bim.obj X' ≫ (muIso Y X').hom =
      (muIso X X').hom ≫ Sect.bim.map (f ▷ X') :=
  bimodTensor.hom_ext fun x x' =>
    (congrArg (mu Y X').hom (BimodCatB.tensorHom_tmul (Sect.bim.map f) (𝟙 (Sect.bim.obj X')) x x')).trans
      (mu_natural_left f X' x x')

/-- The isomorphisms `muIso` are natural in the second sector. -/
theorem muIso_hom_natural_right (X' : Sect k N) {X Y : Sect k N} (f : X ⟶ Y) :
    Sect.bim.obj X' ◁ Sect.bim.map f ≫ (muIso X' Y).hom =
      (muIso X' X).hom ≫ Sect.bim.map (X' ◁ f) :=
  bimodTensor.hom_ext fun x' x =>
    (congrArg (mu X' Y).hom (BimodCatB.tensorHom_tmul (𝟙 (Sect.bim.obj X')) (Sect.bim.map f) x' x)).trans
      (mu_natural_right X' f x' x)

/-- The isomorphisms `muIso` are compatible with the associators. -/
theorem muIso_associativity (X Y Z : Sect k N) :
    (muIso X Y).hom ▷ Sect.bim.obj Z ≫ (muIso (X ⊗ Y) Z).hom ≫ Sect.bim.map (α_ X Y Z).hom =
      (α_ (Sect.bim.obj X) (Sect.bim.obj Y) (Sect.bim.obj Z)).hom ≫
        Sect.bim.obj X ◁ (muIso Y Z).hom ≫ (muIso X (Y ⊗ Z)).hom := by
  refine bimodTensor.hom_ext₃ (X := X.bimod) (Y := Y.bimod) (Z := Z.bimod) fun x y z => ?_
  have h1 : ((muIso X Y).hom ▷ Sect.bim.obj Z).hom (bimodTensor.tmul (bimodTensor.tmul x y) z) =
      bimodTensor.tmul ((mu X Y).hom (bimodTensor.tmul x y)) z :=
    BimodCatB.tensorHom_tmul (muIso X Y).hom (𝟙 (Sect.bim.obj Z)) _ z
  have h2 : (α_ (Sect.bim.obj X) (Sect.bim.obj Y) (Sect.bim.obj Z)).hom.hom
      (bimodTensor.tmul (bimodTensor.tmul x y) z) = bimodTensor.tmul x (bimodTensor.tmul y z) :=
    BimodCatB.associator_hom_tmul _ _ _ x y z
  have h3 : (Sect.bim.obj X ◁ (muIso Y Z).hom).hom (bimodTensor.tmul x (bimodTensor.tmul y z)) =
      bimodTensor.tmul x ((mu Y Z).hom (bimodTensor.tmul y z)) :=
    BimodCatB.tensorHom_tmul (𝟙 (Sect.bim.obj X)) (muIso Y Z).hom x _
  exact ((congrArg (fun t => (Sect.bim.map (α_ X Y Z).hom).hom ((mu (X ⊗ Y) Z).hom t)) h1).trans
    (mu_associativity X Y Z x y z)).trans
      (congrArg (mu X (Y ⊗ Z)).hom
        ((congrArg (Sect.bim.obj X ◁ (muIso Y Z).hom).hom h2).trans h3)).symm

/-- The isomorphisms `muIso` and `epsIso` are compatible with the left unitors. -/
theorem muIso_left_unitality (X : Sect k N) :
    (λ_ (Sect.bim.obj X)).hom =
      (epsIso (k := k) (N := N)).hom ▷ Sect.bim.obj X ≫ (muIso (𝟙_ (Sect k N)) X).hom ≫
        Sect.bim.map (λ_ X).hom := by
  refine bimodTensor.hom_ext fun a' x => ?_
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a'
  have h1 : ((epsIso (k := k) (N := N)).hom ▷ Sect.bim.obj X).hom
      (bimodTensor.tmul (regularBimod.equiv k N a) x) = bimodTensor.tmul (unitElt₀ a) x :=
    (BimodCatB.tensorHom_tmul (epsIso (k := k) (N := N)).hom (𝟙 (Sect.bim.obj X)) _ x).trans
      (congrArg (fun t => bimodTensor.tmul t x) (epsIso_hom_hom_apply a))
  exact (BimodCatB.leftUnitor_hom_tmul (Sect.bim.obj X) a x).trans
    ((congrArg (fun t => (Sect.bim.map (λ_ X).hom).hom ((mu (𝟙_ (Sect k N)) X).hom t)) h1).trans
      (mu_left_unitality X a x)).symm

/-- The isomorphisms `muIso` and `epsIso` are compatible with the right unitors. -/
theorem muIso_right_unitality (X : Sect k N) :
    (ρ_ (Sect.bim.obj X)).hom =
      Sect.bim.obj X ◁ (epsIso (k := k) (N := N)).hom ≫ (muIso X (𝟙_ (Sect k N))).hom ≫
        Sect.bim.map (ρ_ X).hom := by
  refine bimodTensor.hom_ext fun x a' => ?_
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a'
  have h1 : (Sect.bim.obj X ◁ (epsIso (k := k) (N := N)).hom).hom
      (bimodTensor.tmul x (regularBimod.equiv k N a)) = bimodTensor.tmul x (unitElt₀ a) :=
    (BimodCatB.tensorHom_tmul (𝟙 (Sect.bim.obj X)) (epsIso (k := k) (N := N)).hom x _).trans
      (congrArg (fun t => bimodTensor.tmul x t) (epsIso_hom_hom_apply a))
  exact (BimodCatB.rightUnitor_hom_tmul (Sect.bim.obj X) x a).trans
    ((congrArg (fun t => (Sect.bim.map (ρ_ X).hom).hom ((mu X (𝟙_ (Sect k N))).hom t)) h1).trans
      (mu_right_unitality X x a)).symm

end Sect

/-- The bimodule functor of sectors is monoidal: the tensorator sends the class of `v ⊗ w` to
the column `(j, l) ↦ (κ (v j) *ᵥ w) l`, and the unit sends `a` to the column `(a)`. -/
noncomputable instance : (Sect.bim (k := k) (N := N)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Sect.epsIso
      μIso := Sect.muIso
      μIso_hom_natural_left := Sect.muIso_hom_natural_left
      μIso_hom_natural_right := fun X' f => Sect.muIso_hom_natural_right X' f
      associativity := Sect.muIso_associativity
      left_unitality := Sect.muIso_left_unitality
      right_unitality := Sect.muIso_right_unitality }

namespace Sect

open Functor.LaxMonoidal

/-- The tensorator of the monoidal functor `Sect.bim` is `muIso`. -/
theorem bim_μ (X Y : Sect k N) : μ (Sect.bim (k := k) (N := N)) X Y = (muIso X Y).hom :=
  Functor.CoreMonoidal.toLaxMonoidal_μ _ X Y

/-- The unit comparison of the monoidal functor `Sect.bim` is `epsIso`. -/
theorem bim_ε : ε (Sect.bim (k := k) (N := N)) = epsIso.hom :=
  Functor.CoreMonoidal.toLaxMonoidal_ε _

/-- The tensorator of the bimodule functor on the class of a pure tensor. -/
theorem bim_μ_hom_tmul (X Y : Sect k N) (x : X.bimod) (y : Y.bimod) :
    (μ (Sect.bim (k := k) (N := N)) X Y).hom (bimodTensor.tmul x y) = mulElt X Y x y := by
  rw [bim_μ]
  exact mu_hom_tmul X Y x y

/-- The unit of the bimodule functor sends `a` to the column `(a)`. -/
theorem vec_bim_ε_hom_apply (a : N) :
    (𝟙_ (Sect k N)).vec ((ε (Sect.bim (k := k) (N := N))).hom (regularBimod.equiv k N a)) unitIdx =
      a := by
  rw [bim_ε, epsIso_hom_hom_apply, vec_unitElt₀]

/-- The product column of two columns fixed by the idempotents is fixed by the idempotent of
the product sector. -/
theorem mulCol_mem_col (X Y : Sect k N) (v : X.col) (w : Y.col) :
    mulCol X Y v.1 w.1 ∈ (X ⊗ Y).col :=
  mem_col.mpr (by rw [tensorObj_mulVec_mulCol, mem_col.mp v.2])

/-- The tensorator of the bimodule functor on the class of a pure tensor of columns: the column
`(j, l) ↦ (κ (v j) *ᵥ w) l`. -/
theorem bim_μ_tmul (X Y : Sect k N) (v : X.col) (w : Y.col) :
    (μ (Sect.bim (k := k) (N := N)) X Y).hom
        (bimodTensor.tmul (X.bimEquiv v) (Y.bimEquiv w)) =
      (X ⊗ Y).bimEquiv ⟨fun p : X.J × Y.J => (Y.toFun (v.1 p.1) *ᵥ w.1) p.2,
        mulCol_mem_col X Y v w⟩ := by
  refine (bim_μ_hom_tmul X Y (X.bimEquiv v) (Y.bimEquiv w)).trans (vec_ext ?_)
  refine (vec_mulElt X Y (X.bimEquiv v) (Y.bimEquiv w)).trans (Eq.trans ?_ (vec_bimEquiv _ _).symm)
  exact congrArg₂ (mulCol X Y) (X.vec_bimEquiv v) (Y.vec_bimEquiv w)

/-- The column `() ↦ a` of the unit sector. -/
theorem const_mem_col (a : N) : (fun _ => a) ∈ (𝟙_ (Sect k N)).col :=
  mem_col.mpr (tensorUnit_funext (by rw [tensorUnit_mulVec, one_mul]))

/-- The unit of the bimodule functor sends `a` to the column `() ↦ a` of the unit sector. -/
theorem bim_ε_apply (a : N) :
    (ε (Sect.bim (k := k) (N := N))).hom (regularBimod.equiv k N a) =
      (𝟙_ (Sect k N)).bimEquiv ⟨fun _ => a, const_mem_col a⟩ := by
  rw [bim_ε, epsIso_hom_hom_apply]
  rfl

end Sect

end Subfactor
