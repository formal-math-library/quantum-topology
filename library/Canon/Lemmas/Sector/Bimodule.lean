/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Basic
import Canon.Subfactor.BimodCat

/-!
# The bimodule of a sector

A sector `(J, λ)` of a `k`-algebra `N` has a bimodule: the columns `v : J → N` fixed by the
idempotent `λ 1`, on which `a ⊗ b` acts by `v ↦ (λ a) v b`.  A morphism of sectors acts on the
columns by its matrix.  This is a `k`-linear functor from the sectors of `N` to the bimodules over
`N`, and it is full and faithful: a map of bimodules is determined by its values on the columns of
the idempotent, which are the columns of its matrix.

## Main definitions

* `Subfactor.Sect.col X`: the `k`-module of columns fixed by the idempotent of the sector `X`.
* `Subfactor.Sect.bimObj X`, `Subfactor.Sect.bimEquiv X`: the bimodule on these columns.
* `Subfactor.Sect.bim`: the functor from sectors to bimodules; it is additive, `k`-linear, full
  and faithful.
-/

universe w u

open CategoryTheory TensorProduct MulOpposite Matrix ModuleCat.Algebra

namespace Subfactor

variable {k : Type w} [CommRing k] {N : Type u} [Ring N] [Algebra k N]

namespace Sect

/-- The columns of a sector: the vectors `v : J → N` fixed by the idempotent matrix `λ 1`. -/
def col (X : Sect k N) : Submodule k (X.J → N) where
  carrier := {v | X.toFun 1 *ᵥ v = v}
  add_mem' {v w} hv hw := (Matrix.mulVec_add _ v w).trans (congrArg₂ (· + ·) hv hw)
  zero_mem' := Matrix.mulVec_zero _
  smul_mem' c v hv := (Matrix.mulVec_smul _ c v).trans (congrArg (c • ·) hv)

/-- A vector is a column of a sector when the idempotent matrix of the sector fixes it. -/
theorem mem_col {X : Sect k N} {v : X.J → N} : v ∈ X.col ↔ X.toFun 1 *ᵥ v = v := Iff.rfl

/-- The vector `(λ a) v` is a column of the sector, for every vector `v`. -/
theorem mulVec_mem_col (X : Sect k N) (a : N) (v : X.J → N) : X.toFun a *ᵥ v ∈ X.col := by
  rw [mem_col, Matrix.mulVec_mulVec, ← map_mul, one_mul]

/-- The left action of `N` on the columns of a sector: `a` acts by the matrix `λ a`. -/
def leftAct (X : Sect k N) : N →ₐ[k] Module.End k X.col where
  toFun a :=
    { toFun := fun v => ⟨X.toFun a *ᵥ (v : X.J → N), X.mulVec_mem_col a v⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.mulVec_smul _ _ _) }
  map_one' := LinearMap.ext fun v => Subtype.ext v.2
  map_mul' a b := LinearMap.ext fun v => Subtype.ext <| by
    show X.toFun (a * b) *ᵥ (v : X.J → N) = X.toFun a *ᵥ (X.toFun b *ᵥ (v : X.J → N))
    rw [Matrix.mulVec_mulVec, map_mul]
  map_zero' := LinearMap.ext fun v => Subtype.ext <| by
    show X.toFun 0 *ᵥ (v : X.J → N) = 0
    rw [map_zero, Matrix.zero_mulVec]
  map_add' a b := LinearMap.ext fun v => Subtype.ext <| by
    show X.toFun (a + b) *ᵥ (v : X.J → N) =
      X.toFun a *ᵥ (v : X.J → N) + X.toFun b *ᵥ (v : X.J → N)
    rw [map_add, Matrix.add_mulVec]
  commutes' c := LinearMap.ext fun v => Subtype.ext <| by
    show X.toFun (algebraMap k N c) *ᵥ (v : X.J → N) = c • (v : X.J → N)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Matrix.smul_mulVec, v.2]

/-- The right action of `N` on the columns of a sector: `b` multiplies every entry on the
right. -/
def rightAct (X : Sect k N) : Nᵐᵒᵖ →ₐ[k] Module.End k X.col where
  toFun b :=
    { toFun := fun v => ⟨b • (v : X.J → N), by rw [mem_col, Matrix.mulVec_smul, v.2]⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (smul_comm _ _ _) }
  map_one' := LinearMap.ext fun _ => Subtype.ext (one_smul _ _)
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (mul_smul _ _ _)
  map_zero' := LinearMap.ext fun _ => Subtype.ext (zero_smul _ _)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (add_smul _ _ _)
  commutes' c := LinearMap.ext fun v => Subtype.ext <| funext fun j => by
    show (algebraMap k Nᵐᵒᵖ c) • (v : X.J → N) j = c • (v : X.J → N) j
    rw [MulOpposite.algebraMap_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      ← Algebra.commutes, Algebra.smul_def]

/-- The two actions on the columns of a sector commute. -/
theorem commute_leftAct_rightAct (X : Sect k N) (a : N) (b : Nᵐᵒᵖ) :
    Commute (X.leftAct a) (X.rightAct b) :=
  LinearMap.ext fun _ => Subtype.ext (Matrix.mulVec_smul _ _ _)

/-- The action of the enveloping algebra of `N` on the columns of a sector. -/
def act (X : Sect k N) : N ⊗[k] Nᵐᵒᵖ →ₐ[k] Module.End k X.col :=
  Algebra.TensorProduct.lift X.leftAct X.rightAct X.commute_leftAct_rightAct

/-- The bimodule of a sector: the columns fixed by its idempotent, on which `a ⊗ₜ op b` acts as
`v ↦ fun j => (λ a *ᵥ v) j * b`. -/
def bimObj (X : Sect k N) : BimodCatB k N :=
  @ModuleCat.of (N ⊗[k] Nᵐᵒᵖ) _ X.col _ (Module.compHom X.col X.act.toRingHom)

/-- The identification of the columns of a sector with the underlying additive group of its
bimodule. -/
def bimEquiv (X : Sect k N) : X.col ≃+ X.bimObj :=
  AddEquiv.refl _

/-- In the bimodule of a sector, `a ⊗ₜ b` acts on a column by the left action of `a` and the
right action of `b`. -/
theorem smul_bimEquiv (X : Sect k N) (a : N) (b : Nᵐᵒᵖ) (v : X.col) :
    (a ⊗ₜ[k] b) • X.bimEquiv v = X.bimEquiv (X.leftAct a (X.rightAct b v)) := by
  show X.act (a ⊗ₜ[k] b) v = _
  rw [act, Algebra.TensorProduct.lift_tmul]
  rfl

/-- In the bimodule of a sector, `a ⊗ₜ 1` acts on a column by the left action of `a`. -/
theorem tmul_one_smul_bimEquiv (X : Sect k N) (a : N) (v : X.col) :
    (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • X.bimEquiv v = X.bimEquiv (X.leftAct a v) := by
  rw [smul_bimEquiv, map_one, Module.End.one_apply]

/-- In the bimodule of a sector, `1 ⊗ₜ b` acts on a column by the right action of `b`. -/
theorem one_tmul_smul_bimEquiv (X : Sect k N) (b : Nᵐᵒᵖ) (v : X.col) :
    ((1 : N) ⊗ₜ[k] b) • X.bimEquiv v = X.bimEquiv (X.rightAct b v) := by
  rw [smul_bimEquiv, map_one, Module.End.one_apply]

/-- The identification of columns respects the action of the scalars. -/
theorem base_smul_bimEquiv (X : Sect k N) (c : k) (v : X.col) :
    c • X.bimEquiv v = X.bimEquiv (c • v) := by
  rw [bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply, tmul_one_smul_bimEquiv,
    AlgHom.commutes, Module.algebraMap_end_apply]

/-! ### Morphisms -/

/-- A morphism of sectors acts on the columns by its matrix. -/
def Hom.colMap {X Y : Sect k N} (f : X ⟶ Y) : X.col →+ Y.col where
  toFun v := ⟨f.mat *ᵥ (v : X.J → N), by rw [mem_col, Matrix.mulVec_mulVec, f.one_mul]⟩
  map_zero' := Subtype.ext (Matrix.mulVec_zero _)
  map_add' _ _ := Subtype.ext (Matrix.mulVec_add _ _ _)

/-- The action of a morphism of sectors on the columns commutes with the two actions of `N`. -/
theorem Hom.colMap_leftAct_rightAct {X Y : Sect k N} (f : X ⟶ Y) (a : N) (b : Nᵐᵒᵖ)
    (v : X.col) :
    f.colMap (X.leftAct a (X.rightAct b v)) = Y.leftAct a (Y.rightAct b (f.colMap v)) :=
  Subtype.ext <| by
    show f.mat *ᵥ (X.toFun a *ᵥ (b • (v : X.J → N))) =
      Y.toFun a *ᵥ (b • (f.mat *ᵥ (v : X.J → N)))
    rw [Matrix.mulVec_mulVec, f.comm, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]

/-- The map of bimodules of a morphism of sectors. -/
def bimMap {X Y : Sect k N} (f : X ⟶ Y) : X.bimObj ⟶ Y.bimObj :=
  bimodTensor.homOfPure (X := X.bimObj.toModuleCat) (Z := Y.bimObj.toModuleCat)
    ((Y.bimEquiv.toAddMonoidHom.comp f.colMap).comp X.bimEquiv.symm.toAddMonoidHom)
    (fun a b x => by
      obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
      rw [smul_bimEquiv]
      show Y.bimEquiv (f.colMap (X.bimEquiv.symm (X.bimEquiv _))) =
        (a ⊗ₜ[k] b) • Y.bimEquiv (f.colMap (X.bimEquiv.symm (X.bimEquiv v)))
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, smul_bimEquiv,
        Hom.colMap_leftAct_rightAct])

/-- The functor from the sectors of `N` to the bimodules over `N`: a sector goes to the columns
fixed by its idempotent, a morphism acts on them by its matrix. -/
def bim : Sect k N ⥤ BimodCatB k N where
  obj X := X.bimObj
  map f := bimMap f
  map_id X := ModuleCat.hom_ext (M := X.bimObj.toModuleCat) (N := X.bimObj.toModuleCat) <|
    LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
      exact congrArg X.bimEquiv (Subtype.ext v.2)
  map_comp {X Y Z} f g :=
    ModuleCat.hom_ext (M := X.bimObj.toModuleCat) (N := Z.bimObj.toModuleCat) <|
      LinearMap.ext fun x => by
        obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
        exact congrArg Z.bimEquiv (Subtype.ext (Matrix.mulVec_mulVec _ _ _).symm)

/-- The functor `Subfactor.Sect.bim` sends a morphism of sectors to the action of its matrix on
the columns. -/
theorem bim_map_apply {X Y : Sect k N} (f : X ⟶ Y) (v : X.col) :
    (bim.map f).hom (X.bimEquiv v) = Y.bimEquiv (f.colMap v) := rfl

/-- The functor from sectors to bimodules is additive. -/
instance : (bim (k := k) (N := N)).Additive where
  map_add {X Y f g} :=
    ModuleCat.hom_ext (M := X.bimObj.toModuleCat) (N := Y.bimObj.toModuleCat) <|
      LinearMap.ext fun x => by
        obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
        exact congrArg Y.bimEquiv (Subtype.ext (Matrix.add_mulVec f.mat g.mat v))

/-- The functor from sectors to bimodules is `k`-linear. -/
instance : (bim (k := k) (N := N)).Linear k where
  map_smul {X Y} f c :=
    ModuleCat.hom_ext (M := X.bimObj.toModuleCat) (N := Y.bimObj.toModuleCat) <|
      LinearMap.ext fun x => by
        obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
        show Y.bimEquiv ((c • f).colMap v) = c • Y.bimEquiv (f.colMap v)
        rw [base_smul_bimEquiv]
        exact congrArg Y.bimEquiv (Subtype.ext (Matrix.smul_mulVec c f.mat v))

/-! ### The columns of the idempotent -/

/-- The `l`-th column of the idempotent matrix of a sector. -/
def column (X : Sect k N) (l : X.J) : X.col :=
  ⟨fun j => X.toFun 1 j l, by
    rw [mem_col]
    funext i
    show ∑ j, X.toFun 1 i j * X.toFun 1 j l = X.toFun 1 i l
    rw [← Matrix.mul_apply, ← map_mul, one_mul]⟩

/-- A morphism of sectors sends the `l`-th column of the idempotent to the `l`-th column of its
matrix. -/
theorem Hom.colMap_column {X Y : Sect k N} (f : X ⟶ Y) (l : X.J) (i : Y.J) :
    (f.colMap (X.column l) : Y.J → N) i = f.mat i l := by
  show ∑ j, f.mat i j * X.toFun 1 j l = f.mat i l
  rw [← Matrix.mul_apply, f.mul_one]

/-- The functor from sectors to bimodules is faithful: the matrix of a morphism is read off from
its values on the columns of the idempotent. -/
instance : (bim (k := k) (N := N)).Faithful where
  map_injective {X Y f g} h := Sect.hom_ext <| Matrix.ext fun i l => by
    rw [← Hom.colMap_column f, ← Hom.colMap_column g]
    have h' := congrArg (fun φ : X.bimObj ⟶ Y.bimObj => φ.hom (X.bimEquiv (X.column l))) h
    exact congrFun (congrArg Subtype.val (Y.bimEquiv.injective h')) i

/-! ### Fullness -/

/-- A column of a sector is the sum of the columns of the idempotent, multiplied on the right by
its entries. -/
theorem col_eq_sum (X : Sect k N) (v : X.col) :
    v = ∑ l, X.rightAct (op ((v : X.J → N) l)) (X.column l) :=
  Subtype.ext <| funext fun j => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact (congrFun v.2 j).symm

/-- The map on columns of a map of bimodules. -/
def colMapOfBim {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) : X.col →+ Y.col :=
  (Y.bimEquiv.symm.toAddMonoidHom.comp
    (ModuleCat.Hom.hom (A := X.bimObj.toModuleCat) (B := Y.bimObj.toModuleCat)
      φ).toAddMonoidHom).comp X.bimEquiv.toAddMonoidHom

/-- The map on columns of a map of bimodules is that map, read through the identifications. -/
theorem bimEquiv_colMapOfBim {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) (v : X.col) :
    Y.bimEquiv (colMapOfBim φ v) = φ.hom (X.bimEquiv v) := rfl

/-- The map on columns of a map of bimodules commutes with the left action of `N`. -/
theorem colMapOfBim_leftAct {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) (a : N) (v : X.col) :
    colMapOfBim φ (X.leftAct a v) = Y.leftAct a (colMapOfBim φ v) := by
  apply Y.bimEquiv.injective
  rw [bimEquiv_colMapOfBim, ← tmul_one_smul_bimEquiv, ← tmul_one_smul_bimEquiv,
    bimEquiv_colMapOfBim]
  exact map_smul
    (ModuleCat.Hom.hom (A := X.bimObj.toModuleCat) (B := Y.bimObj.toModuleCat) φ) _ _

/-- The map on columns of a map of bimodules commutes with the right action of `N`. -/
theorem colMapOfBim_rightAct {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) (b : Nᵐᵒᵖ)
    (v : X.col) : colMapOfBim φ (X.rightAct b v) = Y.rightAct b (colMapOfBim φ v) := by
  apply Y.bimEquiv.injective
  rw [bimEquiv_colMapOfBim, ← one_tmul_smul_bimEquiv, ← one_tmul_smul_bimEquiv,
    bimEquiv_colMapOfBim]
  exact map_smul
    (ModuleCat.Hom.hom (A := X.bimObj.toModuleCat) (B := Y.bimObj.toModuleCat) φ) _ _

/-- The matrix of a map of bimodules: its columns are the images of the columns of the
idempotent. -/
def matOfBim {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) : Matrix Y.J X.J N :=
  Matrix.of fun i l => (colMapOfBim φ (X.column l) : Y.J → N) i

/-- A map of bimodules acts on the columns by its matrix. -/
theorem coe_colMapOfBim {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) (v : X.col) :
    (colMapOfBim φ v : Y.J → N) = matOfBim φ *ᵥ (v : X.J → N) := by
  conv_lhs => rw [X.col_eq_sum v, map_sum]
  funext i
  rw [Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [colMapOfBim_rightAct]
  rfl

/-- The morphism of sectors of a map of bimodules. -/
def homOfBim {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) : X ⟶ Y where
  mat := matOfBim φ
  comm x := Matrix.ext fun i l => by
    have h1 : (fun j => X.toFun x j l) = (X.leftAct x (X.column l) : X.J → N) := by
      funext j
      show X.toFun x j l = ∑ j', X.toFun x j j' * X.toFun 1 j' l
      rw [← Matrix.mul_apply, ← map_mul, mul_one]
    show (matOfBim φ *ᵥ fun j => X.toFun x j l) i = _
    rw [h1, ← coe_colMapOfBim, colMapOfBim_leftAct]
    rfl
  one_mul := Matrix.ext fun i l => congrFun (colMapOfBim φ (X.column l)).2 i

/-- A map of bimodules is the map of its morphism of sectors. -/
theorem bimMap_homOfBim {X Y : Sect k N} (φ : X.bimObj ⟶ Y.bimObj) : bimMap (homOfBim φ) = φ :=
  ModuleCat.hom_ext (M := X.bimObj.toModuleCat) (N := Y.bimObj.toModuleCat) <|
    LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
      rw [← bimEquiv_colMapOfBim]
      exact congrArg Y.bimEquiv (Subtype.ext (coe_colMapOfBim φ v).symm)

/-- The functor from sectors to bimodules is full: a map of bimodules is the action of the matrix
whose columns are the images of the columns of the idempotent. -/
instance : (bim (k := k) (N := N)).Full where
  map_surjective φ := ⟨homOfBim φ, bimMap_homOfBim φ⟩

end Sect

end Subfactor
