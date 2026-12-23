/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.BimoduleMonoidal
import Canon.Subfactor.EvenPartAlgebra

/-!
# An algebra as the bimodule of a sector

Let `N` be a subalgebra of an algebra `M` and `X = (J, λ)` a sector of `N`.  A family `q : J → M`
with coordinate maps `φ j : M → N`, additive and right `N`-linear, such that

* `r = ∑ j, q j * φ j r` for every `r`,
* `φ j (q l) = λ(1) j l`,
* `n * q l = ∑ j, q j * λ(n) j l` for every `n` in `N`,

identifies the bimodule of `X` with the bimodule `M` over `N`: a column `v` goes to
`∑ j, q j * v j`, and `r` comes back as the column of its coordinates.  If moreover the products
`q j * q l` and the unit of `M` are expanded by the matrices of morphisms `X ⊗ X ⟶ X` and
`𝟙 ⟶ X` of sectors, this identification carries the images of these two morphisms under the
bimodule functor to the multiplication and the unit of `M`.

## Main definitions

* `Subfactor.Sect.bimIsoInclusion`: the isomorphism of the bimodule of `X` with `M`.
* `Subfactor.Sect.bim_ε_map_bimIsoInclusion`, `Subfactor.Sect.bim_μ_map_bimIsoInclusion`: it
  carries the unit and the multiplication.
* `Subfactor.Sect.exists_iso_inclusionBimodule_comp_bim`: the same for the image of a monoid
  object under a lax monoidal functor into sectors.
-/

universe w u

open CategoryTheory MonoidalCategory Matrix TensorProduct MulOpposite ModuleCat.Algebra
open Functor.LaxMonoidal

namespace Subfactor

namespace Sect

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] {N : Subalgebra k M}

/-- Expanding the product of a matrix over `N` with a vector against a family of `M`: the matrix
is expanded first. -/
theorem sum_mul_coe_mulVec {J K : Type*} [Fintype J] [Fintype K] (q : J → M) (T : Matrix J K N)
    (u : K → N) :
    ∑ m, q m * ((T *ᵥ u) m : M) = ∑ p, (∑ m, q m * (T m p : M)) * (u p : M) := by
  have h : ∀ m, q m * ((T *ᵥ u) m : M) = ∑ p, q m * (T m p : M) * (u p : M) := fun m => by
    show q m * ((∑ p, T m p * u p : N) : M) = _
    rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [MulMemClass.coe_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm

variable (X : Sect k N) (q : X.J → M) (φ : X.J → M →+ N)

/-- The map `v ↦ ∑ j, q j * v j` from the columns of a sector of `N` to the algebra `M`. -/
def combine : X.col →+ M where
  toFun v := ∑ j, q j * ((v : X.J → N) j : M)
  map_zero' := by simp
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]

/-- The expansion of a column against the family `q`. -/
theorem combine_apply (v : X.col) : X.combine q v = ∑ j, q j * ((v : X.J → N) j : M) := rfl

variable {X q φ}

/-- The map `v ↦ ∑ j, q j * v j` respects the two actions of `N`. -/
theorem combine_leftAct_rightAct
    (hleft : ∀ (n : N) (l : X.J), (n : M) * q l = ∑ j, q j * (X.toFun n j l : M)) (a : N)
    (b : Nᵐᵒᵖ) (v : X.col) :
    X.combine q (X.leftAct a (X.rightAct b v)) = (a : M) * X.combine q v * (b.unop : M) := by
  rw [combine_apply, combine_apply]
  show ∑ j, q j * ((X.toFun a *ᵥ (X.rightAct b v : X.J → N)) j : M) = _
  rw [sum_mul_coe_mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hleft a l]
  show (a : M) * q l * (((v : X.J → N) l * b.unop : N) : M) = _
  rw [MulMemClass.coe_mul, mul_assoc, mul_assoc, mul_assoc]

/-- The coordinates of an element of `M` form a column of the sector. -/
theorem coord_mem_col (hφ : ∀ (j : X.J) (r : M) (n : N), φ j (r * n) = φ j r * n)
    (hexp : ∀ r : M, r = ∑ j, q j * (φ j r : M)) (hgram : ∀ j l, φ j (q l) = X.toFun 1 j l)
    (r : M) : (fun j => φ j r) ∈ X.col := by
  rw [mem_col]
  funext i
  show ∑ j, X.toFun 1 i j * φ j r = φ i r
  conv_rhs => rw [hexp r, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [hφ, hgram]

/-- The column of the coordinates of an element of `M`. -/
def coord (hφ : ∀ (j : X.J) (r : M) (n : N), φ j (r * n) = φ j r * n)
    (hexp : ∀ r : M, r = ∑ j, q j * (φ j r : M))
    (hgram : ∀ j l, φ j (q l) = X.toFun 1 j l) : M →+ X.col where
  toFun r := ⟨fun j => φ j r, coord_mem_col hφ hexp hgram r⟩
  map_zero' := Subtype.ext (funext fun j => map_zero (φ j))
  map_add' r s := Subtype.ext (funext fun j => map_add (φ j) r s)

section

variable (hφ : ∀ (j : X.J) (r : M) (n : N), φ j (r * n) = φ j r * n)
  (hexp : ∀ r : M, r = ∑ j, q j * (φ j r : M)) (hgram : ∀ j l, φ j (q l) = X.toFun 1 j l)

/-- An element of `M` is expanded by its coordinates. -/
theorem combine_coord (r : M) : X.combine q (coord hφ hexp hgram r) = r :=
  (hexp r).symm

/-- A column of the sector is the column of the coordinates of its expansion. -/
theorem coord_combine (v : X.col) : coord hφ hexp hgram (X.combine q v) = v :=
  Subtype.ext <| funext fun i => by
    show φ i (∑ j, q j * ((v : X.J → N) j : M)) = (v : X.J → N) i
    rw [map_sum]
    refine Eq.trans ?_ (congrFun v.2 i)
    exact Finset.sum_congr rfl fun j _ => by rw [hφ, hgram]

/-- The coordinates respect the two actions of `N`. -/
theorem coord_mul_mul
    (hleft : ∀ (n : N) (l : X.J), (n : M) * q l = ∑ j, q j * (X.toFun n j l : M)) (a : N)
    (b : Nᵐᵒᵖ) (r : M) :
    coord hφ hexp hgram ((a : M) * r * (b.unop : M)) =
      X.leftAct a (X.rightAct b (coord hφ hexp hgram r)) := by
  conv_lhs => rw [← combine_coord hφ hexp hgram r, ← combine_leftAct_rightAct hleft]
  exact coord_combine hφ hexp hgram _

variable (hleft : ∀ (n : N) (l : X.J), (n : M) * q l = ∑ j, q j * (X.toFun n j l : M))

/-- The map of bimodules `v ↦ ∑ j, q j * v j` from the bimodule of a sector of `N` to `M`. -/
noncomputable def toInclusion : X.bimObj ⟶ inclusionBimodule N :=
  bimodTensor.homOfPure (X := X.bimObj.toModuleCat) (Z := (inclusionBimodule N).toModuleCat)
    (((inclusionBimodule.equiv N).toAddMonoidHom.comp (X.combine q)).comp
      X.bimEquiv.symm.toAddMonoidHom)
    (fun a b x => by
      obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
      rw [smul_bimEquiv]
      show inclusionBimodule.equiv N (X.combine q (X.bimEquiv.symm (X.bimEquiv _))) =
        (a ⊗ₜ[k] b) • inclusionBimodule.equiv N (X.combine q (X.bimEquiv.symm (X.bimEquiv v)))
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, inclusionBimodule.smul_equiv,
        combine_leftAct_rightAct hleft])

/-- The map of bimodules from `M` to the bimodule of a sector of `N` given by the coordinates. -/
noncomputable def ofInclusion : inclusionBimodule N ⟶ X.bimObj :=
  bimodTensor.homOfPure (X := (inclusionBimodule N).toModuleCat) (Z := X.bimObj.toModuleCat)
    ((X.bimEquiv.toAddMonoidHom.comp (coord hφ hexp hgram)).comp
      (inclusionBimodule.equiv N).symm.toAddMonoidHom)
    (fun a b x => by
      obtain ⟨r, rfl⟩ := (inclusionBimodule.equiv N).surjective x
      rw [inclusionBimodule.smul_equiv]
      show X.bimEquiv (coord hφ hexp hgram
          ((inclusionBimodule.equiv N).symm (inclusionBimodule.equiv N _))) =
        (a ⊗ₜ[k] b) • X.bimEquiv (coord hφ hexp hgram
          ((inclusionBimodule.equiv N).symm (inclusionBimodule.equiv N r)))
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, smul_bimEquiv,
        coord_mul_mul hφ hexp hgram hleft])

/-- The bimodule of a sector `X` of `N` is the bimodule `M`, for a family `q` in `M` with
coordinates `φ` whose expansion, Gram matrix and left relation are those of `X`: a column `v` goes
to `∑ j, q j * v j`. -/
noncomputable def bimIsoInclusion : Sect.bim.obj X ≅ inclusionBimodule N where
  hom := toInclusion hleft
  inv := ofInclusion hφ hexp hgram hleft
  hom_inv_id := ModuleCat.hom_ext (M := X.bimObj.toModuleCat) (N := X.bimObj.toModuleCat) <|
    LinearMap.ext fun x => by
      obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
      exact congrArg X.bimEquiv (coord_combine hφ hexp hgram v)
  inv_hom_id := ModuleCat.hom_ext (M := (inclusionBimodule N).toModuleCat)
      (N := (inclusionBimodule N).toModuleCat) <|
    LinearMap.ext fun x => by
      obtain ⟨r, rfl⟩ := (inclusionBimodule.equiv N).surjective x
      exact congrArg (inclusionBimodule.equiv N) (combine_coord hφ hexp hgram r)

/-- The isomorphism of the bimodule of `X` with `M` sends a column `v` to `∑ j, q j * v j`. -/
theorem bimIsoInclusion_hom_apply (v : X.col) :
    (bimIsoInclusion hφ hexp hgram hleft).hom.hom (X.bimEquiv v) =
      inclusionBimodule.equiv N (∑ j, q j * ((v : X.J → N) j : M)) := rfl

/-! ### The unit and the multiplication -/

/-- The isomorphism of the bimodule of `X` with `M` carries the image of a morphism `𝟙 ⟶ X` of
sectors whose matrix expands the unit of `M` to the inclusion of `N` in `M`. -/
theorem bim_ε_map_bimIsoInclusion (unitHom : 𝟙_ (Sect k N) ⟶ X)
    (hunit : (1 : M) = ∑ m, q m * (unitHom.mat m unitIdx : M)) :
    ε (Sect.bim (k := k) (N := N)) ≫ Sect.bim.map unitHom ≫
        (bimIsoInclusion hφ hexp hgram hleft).hom = inclusionBimodule.unit N :=
  ModuleCat.hom_ext (M := regularBimod k N) (N := (inclusionBimodule N).toModuleCat) <|
    LinearMap.ext fun x => by
      obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective x
      show (bimIsoInclusion hφ hexp hgram hleft).hom.hom ((Sect.bim.map unitHom).hom
        ((ε (Sect.bim (k := k) (N := N))).hom (regularBimod.equiv k N a))) = _
      rw [bim_ε_apply, bim_map_apply, bimIsoInclusion_hom_apply, inclusionBimodule.unit_apply]
      refine congrArg (inclusionBimodule.equiv N) ?_
      show ∑ m, q m * ((unitHom.mat *ᵥ fun _ => a) m : M) = a
      rw [sum_mul_coe_mulVec, sum_tensorUnit, ← hunit, one_mul]

/-- The isomorphism of the bimodule of `X` with `M` carries the image of a morphism `X ⊗ X ⟶ X`
of sectors whose matrix expands the products `q j * q l` to the multiplication of `M`. -/
theorem bim_μ_map_bimIsoInclusion (mulHom : X ⊗ X ⟶ X)
    (hmul : ∀ j l, q j * q l = ∑ m, q m * (mulHom.mat m (X.pair X j l) : M)) :
    μ (Sect.bim (k := k) (N := N)) X X ≫ Sect.bim.map mulHom ≫
        (bimIsoInclusion hφ hexp hgram hleft).hom =
      ((bimIsoInclusion hφ hexp hgram hleft).hom ⊗ₘ
          (bimIsoInclusion hφ hexp hgram hleft).hom) ≫ inclusionBimodule.mul N := by
  refine bimodTensor.hom_ext (A := N) (B := N) (C := N) (fun x y => ?_)
  obtain ⟨v, rfl⟩ := X.bimEquiv.surjective x
  obtain ⟨w, rfl⟩ := X.bimEquiv.surjective y
  have hR : (inclusionBimodule.mul N).hom
      (((bimIsoInclusion hφ hexp hgram hleft).hom ⊗ₘ
        (bimIsoInclusion hφ hexp hgram hleft).hom).hom
          (bimodTensor.tmul (X.bimEquiv v) (X.bimEquiv w))) =
      inclusionBimodule.equiv N (X.combine q v * X.combine q w) :=
    (congrArg (inclusionBimodule.mul N).hom
      (BimodCatB.tensorHom_tmul (bimIsoInclusion hφ hexp hgram hleft).hom
        (bimIsoInclusion hφ hexp hgram hleft).hom (X.bimEquiv v) (X.bimEquiv w))).trans
      (inclusionBimodule.mul_tmul N (X.combine q v) (X.combine q w))
  show (bimIsoInclusion hφ hexp hgram hleft).hom.hom ((Sect.bim.map mulHom).hom
      ((μ (Sect.bim (k := k) (N := N)) X X).hom
        (bimodTensor.tmul (X.bimEquiv v) (X.bimEquiv w)))) = _
  rw [bim_μ_tmul, bim_map_apply, bimIsoInclusion_hom_apply]
  refine Eq.trans (congrArg (inclusionBimodule.equiv N) ?_) hR.symm
  rw [combine_apply]
  show ∑ m, q m * ((mulHom.mat *ᵥ fun p : X.J × X.J =>
      (X.toFun ((v : X.J → N) p.1) *ᵥ (w : X.J → N)) p.2) m : M) = _
  rw [sum_mul_coe_mulVec, sum_tensorObj, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := combine_leftAct_rightAct hleft ((v : X.J → N) j) 1 w
  rw [map_one, Module.End.one_apply, unop_one, OneMemClass.coe_one, mul_one] at h
  rw [mul_assoc, ← h, combine_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hmul, mul_assoc]
  rfl

end

/-! ### Monoidal functors into sectors -/

/-- A lax monoidal functor `F` into the sectors of `N`, followed by the bimodule functor, carries a
monoid object `a` to the algebra `M`: for a family `q` in `M` with coordinates `φ` whose
expansion, Gram matrix and left relation are those of the sector `F a`, and whose products and unit
are expanded by the matrices of the images of the multiplication and the unit of `a`, there is an
isomorphism of bimodules from the image of `a` to `M` that carries the images of the unit and of
the multiplication of `a` to those of `M`. -/
theorem exists_iso_inclusionBimodule_comp_bim {D : Type*} [Category D] [MonoidalCategory D]
    (F : D ⥤ Sect k N) [F.LaxMonoidal] (a : D) [MonObj a] (q : (F.obj a).J → M)
    (φ : (F.obj a).J → M →+ N)
    (hφ : ∀ (j : (F.obj a).J) (r : M) (n : N), φ j (r * n) = φ j r * n)
    (hexp : ∀ r : M, r = ∑ j, q j * (φ j r : M))
    (hgram : ∀ j l, φ j (q l) = (F.obj a).toFun 1 j l)
    (hleft : ∀ (n : N) (l : (F.obj a).J),
      (n : M) * q l = ∑ j, q j * ((F.obj a).toFun n j l : M))
    (hunit : (1 : M) =
      ∑ m, q m * ((ε F ≫ F.map (MonObj.one : 𝟙_ D ⟶ a)).mat m unitIdx : M))
    (hmul : ∀ j l, q j * q l = ∑ m, q m *
      ((μ F a a ≫ F.map (MonObj.mul : a ⊗ a ⟶ a)).mat m
        ((F.obj a).pair (F.obj a) j l) : M)) :
    ∃ e : (F ⋙ Sect.bim).obj a ≅ inclusionBimodule N,
      ε (F ⋙ Sect.bim) ≫ (F ⋙ Sect.bim).map (MonObj.one : 𝟙_ D ⟶ a) ≫ e.hom =
          inclusionBimodule.unit N ∧
        μ (F ⋙ Sect.bim) a a ≫ (F ⋙ Sect.bim).map (MonObj.mul : a ⊗ a ⟶ a) ≫ e.hom =
          (e.hom ⊗ₘ e.hom) ≫ inclusionBimodule.mul N := by
  refine ⟨bimIsoInclusion hφ hexp hgram hleft, ?_, ?_⟩
  · rw [comp_ε, Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc]
    exact bim_ε_map_bimIsoInclusion hφ hexp hgram hleft _ hunit
  · rw [comp_μ, Functor.comp_map, Category.assoc, ← Functor.map_comp_assoc]
    exact bim_μ_map_bimIsoInclusion hφ hexp hgram hleft _ hmul

end Sect

end Subfactor
