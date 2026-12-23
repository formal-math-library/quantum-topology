/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Sector.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Extension of a functor into sectors along an algebra homomorphism

Let `Φ : D ⥤ Sect k N₀` be a functor into the sectors of an algebra `N₀` and `j : N₀ →ₐ[k] N` an
algebra homomorphism (in the application: a dense subalgebra in its closure).  Suppose that for
every object `c` a homomorphism `ext c : N → Matrix J_c J_c N` is given which extends the
homomorphism of `Φ.obj c` along `j`, inside a class `Adm` of sectors of `N` which contains the
unit, is closed under the tensor product and in which an intertwining relation that holds on the
image of `j` holds on all of `N`.  Then `Φ` extends to a functor `D ⥤ Sect k N` with the same index
types, whose morphisms have the matrices of `Φ` with entries mapped through `j`.  The extended
functor is additive, linear and monoidal when `Φ` is, faithful when `Φ` is faithful and `j` is
injective, and full as soon as every intertwiner of two extended sectors comes from `D`.

## Main definitions

* `Subfactor.Sect.Extension Φ j`: the extension data.
* `Subfactor.Sect.Extension.functor`: the extended functor.
* `Subfactor.Sect.Extension.lift`: the morphism of admissible sectors of `N` whose matrix is the
  image under `j` of the matrix of a morphism of sectors of `N₀`.

## Main results

* `Subfactor.Sect.Extension.functor_faithful`, `Subfactor.Sect.Extension.functor_full`.
* The instance `E.functor.Monoidal`, with `Subfactor.Sect.Extension.functor_ε_mat` and
  `Subfactor.Sect.Extension.functor_μ_mat`.
-/

universe w u u' v₁ u₁

open CategoryTheory MonoidalCategory Matrix

namespace Subfactor

variable {k : Type w} [CommRing k] {N₀ : Type u} [Ring N₀] [Algebra k N₀] {N : Type u'} [Ring N]
  [Algebra k N] {D : Type u₁} [Category.{v₁} D]

/-- Extension data for a functor into the sectors of `N₀` along `j : N₀ → N`. -/
structure Sect.Extension (Φ : D ⥤ Sect k N₀) (j : N₀ →ₐ[k] N) where
  /-- The extended homomorphisms. -/
  ext : ∀ c : D, N →ₙₐ[k] Matrix (Φ.obj c).J (Φ.obj c).J N
  ext_apply : ∀ c x, ext c (j x) = ((Φ.obj c).toFun x).map j
  /-- The admissible sectors of `N`. -/
  Adm : ObjectProperty (Sect k N)
  adm_unit : Adm (𝟙_ (Sect k N))
  adm_tensor : ∀ X Y, Adm X → Adm Y → Adm (X ⊗ Y)
  adm_ext : ∀ c, Adm { J := (Φ.obj c).J, toFun := ext c }
  persist : ∀ X Y, Adm X → Adm Y → ∀ T : Matrix Y.J X.J N,
    (∀ x, T * X.toFun (j x) = Y.toFun (j x) * T) → ∀ y, T * X.toFun y = Y.toFun y * T

namespace Sect

/-! ### Sectors of `N` extending sectors of `N₀` -/

section ExtendBy

variable (j : N₀ →ₐ[k] N)

/-- Mapping the entries of a product of matrices through an algebra homomorphism gives the
product of the mapped matrices. -/
theorem map_algHom_mul {l m n : Type*} [Fintype m] (L : Matrix l m N₀) (M : Matrix m n N₀) :
    (L * M).map j = L.map j * M.map j :=
  Matrix.map_mul (f := (j : N₀ →+* N))

/-- The sector of `N` with the index type of a sector `X₀` of `N₀` and a given homomorphism. -/
abbrev extendBy (X₀ : Sect k N₀) (lam : N →ₙₐ[k] Matrix X₀.J X₀.J N) : Sect k N where
  J := X₀.J
  toFun := lam

/-- The homomorphism `lam` of `N` *extends* the sector `X₀` of `N₀` along `j`: its value at `j x`
is the matrix of `X₀` at `x` with entries mapped through `j`. -/
def Extends (X₀ : Sect k N₀) (lam : N →ₙₐ[k] Matrix X₀.J X₀.J N) : Prop :=
  ∀ x, lam (j x) = (X₀.toFun x).map j

variable {j}

/-- The idempotent of an extension is the image of the idempotent. -/
theorem Extends.apply_one {X₀ : Sect k N₀} {lam : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    (h : Extends j X₀ lam) : lam 1 = (X₀.toFun 1).map j :=
  (congrArg lam (map_one j).symm).trans (h 1)

/-- The unit sector of `N` extends the unit sector of `N₀`. -/
theorem extends_tensorUnit : Extends j (𝟙_ (Sect k N₀)) (𝟙_ (Sect k N)).toFun :=
  fun _ => rfl

/-- The tensor product of two extensions extends the tensor product. -/
theorem Extends.tensorObj {X₀ Y₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    {lamY : N →ₙₐ[k] Matrix Y₀.J Y₀.J N} (hX : Extends j X₀ lamX) (hY : Extends j Y₀ lamY) :
    Extends j (X₀ ⊗ Y₀) (X₀.extendBy lamX ⊗ Y₀.extendBy lamY).toFun := fun x =>
  Matrix.ext fun p q => by
    show lamY (lamX (j x) p.1 q.1) p.2 q.2 = j (Y₀.toFun (X₀.toFun x p.1 q.1) p.2 q.2)
    rw [hX x, Matrix.map_apply, hY, Matrix.map_apply]

/-- The matrix of a right whiskering of a morphism of extensions whose matrix is the image of
the matrix of a morphism of sectors of `N₀`. -/
theorem whiskerRight_mat_extendBy {X₀ X₀' Y₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    {lamX' : N →ₙₐ[k] Matrix X₀'.J X₀'.J N} {lamY : N →ₙₐ[k] Matrix Y₀.J Y₀.J N}
    (hY : Extends j Y₀ lamY) (f₀ : X₀ ⟶ X₀') (f : X₀.extendBy lamX ⟶ X₀'.extendBy lamX')
    (hf : f.mat = f₀.mat.map j) : (f ▷ Y₀.extendBy lamY).mat = (f₀ ▷ Y₀).mat.map j :=
  Matrix.ext fun p q => by
    rw [whiskerRight_mat, hf, Matrix.map_apply, Matrix.map_apply, whiskerRight_mat]
    exact congrFun (congrFun (hY _) p.2) q.2

/-- The matrix of a left whiskering of a morphism of extensions whose matrix is the image of the
matrix of a morphism of sectors of `N₀`. -/
theorem whiskerLeft_mat_extendBy {X₀ Y₀ Y₀' : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    {lamY : N →ₙₐ[k] Matrix Y₀.J Y₀.J N} {lamY' : N →ₙₐ[k] Matrix Y₀'.J Y₀'.J N}
    (hX : Extends j X₀ lamX) (hY' : Extends j Y₀' lamY') (g₀ : Y₀ ⟶ Y₀')
    (g : Y₀.extendBy lamY ⟶ Y₀'.extendBy lamY') (hg : g.mat = g₀.mat.map j) :
    (X₀.extendBy lamX ◁ g).mat = (X₀ ◁ g₀).mat.map j :=
  Matrix.ext fun p q => by
    rw [whiskerLeft_mat, hg, Matrix.map_apply, whiskerLeft_mat]
    show (lamY' (lamX 1 p.1 q.1) * g₀.mat.map j) p.2 q.2 = _
    rw [hX.apply_one, Matrix.map_apply, hY', ← map_algHom_mul, Matrix.map_apply]

/-- The matrix of the associator of three extensions is the image of the matrix of the
associator. -/
theorem associator_hom_mat_extendBy {X₀ Y₀ Z₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    {lamY : N →ₙₐ[k] Matrix Y₀.J Y₀.J N} {lamZ : N →ₙₐ[k] Matrix Z₀.J Z₀.J N}
    (hX : Extends j X₀ lamX) (hY : Extends j Y₀ lamY) (hZ : Extends j Z₀ lamZ) :
    (α_ (X₀.extendBy lamX) (Y₀.extendBy lamY) (Z₀.extendBy lamZ)).hom.mat =
      (α_ X₀ Y₀ Z₀).hom.mat.map j :=
  Matrix.ext fun p q => by
    rw [associator_hom_mat, Matrix.map_apply, associator_hom_mat]
    exact congrFun (congrFun (hX.tensorObj (hY.tensorObj hZ)).apply_one p) _

/-- The matrix of the left unitor of an extension is the image of the matrix of the left
unitor. -/
theorem leftUnitor_hom_mat_extendBy {X₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    (hX : Extends j X₀ lamX) : (λ_ (X₀.extendBy lamX)).hom.mat = (λ_ X₀).hom.mat.map j :=
  Matrix.ext fun p q => by
    rw [leftUnitor_hom_mat, Matrix.map_apply, leftUnitor_hom_mat]
    exact congrFun (congrFun hX.apply_one p) q.2

/-- The matrix of the right unitor of an extension is the image of the matrix of the right
unitor. -/
theorem rightUnitor_hom_mat_extendBy {X₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    (hX : Extends j X₀ lamX) : (ρ_ (X₀.extendBy lamX)).hom.mat = (ρ_ X₀).hom.mat.map j :=
  Matrix.ext fun p q => by
    rw [rightUnitor_hom_mat, Matrix.map_apply, rightUnitor_hom_mat]
    exact congrFun (congrFun hX.apply_one p) q.1

end ExtendBy

/-! ### The extended functor -/

namespace Extension

variable {Φ : D ⥤ Sect k N₀} {j : N₀ →ₐ[k] N} (E : Sect.Extension Φ j)

/-- The morphism between two admissible extensions whose matrix is the image under `j` of the
matrix of a morphism of sectors of `N₀`: it intertwines on the image of `j`, hence everywhere. -/
def lift {X₀ Y₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    {lamY : N →ₙₐ[k] Matrix Y₀.J Y₀.J N} (hX : Extends j X₀ lamX) (hY : Extends j Y₀ lamY)
    (aX : E.Adm (X₀.extendBy lamX)) (aY : E.Adm (Y₀.extendBy lamY)) (f₀ : X₀ ⟶ Y₀) :
    X₀.extendBy lamX ⟶ Y₀.extendBy lamY where
  mat := f₀.mat.map j
  comm := E.persist _ _ aX aY _ fun x => by
    show f₀.mat.map j * lamX (j x) = lamY (j x) * f₀.mat.map j
    rw [hX x, hY x, ← map_algHom_mul, ← map_algHom_mul, f₀.comm]
  one_mul := by
    show lamY 1 * f₀.mat.map j = f₀.mat.map j
    rw [hY.apply_one, ← map_algHom_mul, f₀.one_mul]

/-- The lift of a composition is the composition of the lifts. -/
theorem lift_comp {X₀ Y₀ Z₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N}
    {lamY : N →ₙₐ[k] Matrix Y₀.J Y₀.J N} {lamZ : N →ₙₐ[k] Matrix Z₀.J Z₀.J N}
    (hX : Extends j X₀ lamX) (hY : Extends j Y₀ lamY) (hZ : Extends j Z₀ lamZ)
    (aX : E.Adm (X₀.extendBy lamX)) (aY : E.Adm (Y₀.extendBy lamY))
    (aZ : E.Adm (Z₀.extendBy lamZ)) (f₀ : X₀ ⟶ Y₀) (g₀ : Y₀ ⟶ Z₀) :
    E.lift hX hY aX aY f₀ ≫ E.lift hY hZ aY aZ g₀ = E.lift hX hZ aX aZ (f₀ ≫ g₀) :=
  hom_ext (map_algHom_mul j _ _).symm

/-- The lift of an identity is the identity. -/
theorem lift_id {X₀ : Sect k N₀} {lamX : N →ₙₐ[k] Matrix X₀.J X₀.J N} (hX : Extends j X₀ lamX)
    (aX : E.Adm (X₀.extendBy lamX)) : E.lift hX hX aX aX (𝟙 X₀) = 𝟙 (X₀.extendBy lamX) :=
  hom_ext hX.apply_one.symm

/-- The extended functor: the index types of `Φ`, the extended homomorphisms, and the matrices
of `Φ` mapped through `j`. -/
def functor (E : Sect.Extension Φ j) : D ⥤ Sect k N where
  obj c := { J := (Φ.obj c).J, toFun := E.ext c }
  map {c d} g := E.lift (E.ext_apply c) (E.ext_apply d) (E.adm_ext c) (E.adm_ext d) (Φ.map g)
  map_id c := by
    rw [Φ.map_id]
    exact E.lift_id _ _
  map_comp f g := by
    rw [Φ.map_comp]
    exact (E.lift_comp _ _ _ _ _ _ _ _).symm

/-- The matrix of the image of a morphism under the extended functor. -/
@[simp]
theorem functor_map_mat {c d : D} (g : c ⟶ d) :
    (E.functor.map g).mat = ((Φ.map g).mat).map j :=
  rfl

/-- The extension of an additive functor is additive. -/
instance [Preadditive D] [Φ.Additive] : E.functor.Additive where
  map_add := hom_ext <| by
    rw [functor_map_mat, Φ.map_add]
    exact Matrix.map_add j (map_add j) _ _

/-- The extension of a linear functor is linear. -/
instance [Preadditive D] [Linear k D] [Φ.Additive] [Φ.Linear k] : E.functor.Linear k where
  map_smul f r := hom_ext <| by
    rw [functor_map_mat, Φ.map_smul]
    exact Matrix.map_smul j r (map_smul j r) _

/-- The extension of a faithful functor along an injective homomorphism is faithful. -/
theorem functor_faithful [Φ.Faithful] (hj : Function.Injective j) : E.functor.Faithful where
  map_injective h :=
    Φ.map_injective (hom_ext (Matrix.map_injective hj (congrArg Sect.Hom.mat h)))

/-- The extended functor is full as soon as every intertwiner over `N` between two extended
sectors is the image of a morphism. -/
theorem functor_full
    (h : ∀ (c d : D) (T : Matrix (Φ.obj d).J (Φ.obj c).J N),
      (∀ y, T * E.ext c y = E.ext d y * T) → E.ext d 1 * T = T →
        ∃ g : c ⟶ d, T = ((Φ.map g).mat).map j) :
    E.functor.Full where
  map_surjective {c d} f := by
    obtain ⟨g, hg⟩ := h c d f.mat f.comm f.one_mul
    exact ⟨g, hom_ext hg.symm⟩

/-- The extended homomorphism of an object extends the homomorphism of its sector. -/
theorem extends_ext (c : D) : Extends j (Φ.obj c) (E.ext c) :=
  E.ext_apply c

/-! ### The monoidal structure of the extended functor -/

section Monoidal

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable [MonoidalCategory D] [Φ.Monoidal]

/-- The unit isomorphism of the extended functor: the lifts of the unit morphism of `Φ` and of
its inverse. -/
def εIso : 𝟙_ (Sect k N) ≅ E.functor.obj (𝟙_ D) where
  hom := E.lift extends_tensorUnit (E.extends_ext _) E.adm_unit (E.adm_ext _) (ε Φ)
  inv := E.lift (E.extends_ext _) extends_tensorUnit (E.adm_ext _) E.adm_unit (η Φ)
  hom_inv_id := by
    refine (E.lift_comp _ _ _ _ _ _ _ _).trans ?_
    rw [Functor.Monoidal.ε_η]
    exact E.lift_id _ _
  inv_hom_id := by
    refine (E.lift_comp _ _ _ _ _ _ _ _).trans ?_
    rw [Functor.Monoidal.η_ε]
    exact E.lift_id _ _

/-- The tensorator of the extended functor: the lifts of the tensorator of `Φ` and of its
inverse. -/
def μIso (c d : D) : E.functor.obj c ⊗ E.functor.obj d ≅ E.functor.obj (c ⊗ d) where
  hom := E.lift ((E.extends_ext c).tensorObj (E.extends_ext d)) (E.extends_ext _)
    (E.adm_tensor _ _ (E.adm_ext c) (E.adm_ext d)) (E.adm_ext _) (μ Φ c d)
  inv := E.lift (E.extends_ext _) ((E.extends_ext c).tensorObj (E.extends_ext d)) (E.adm_ext _)
    (E.adm_tensor _ _ (E.adm_ext c) (E.adm_ext d)) (δ Φ c d)
  hom_inv_id := by
    refine (E.lift_comp _ _ _ _ _ _ _ _).trans ?_
    rw [Functor.Monoidal.μ_δ]
    exact E.lift_id _ _
  inv_hom_id := by
    refine (E.lift_comp _ _ _ _ _ _ _ _).trans ?_
    rw [Functor.Monoidal.δ_μ]
    exact E.lift_id _ _

/-- The monoidal structure of the extended functor: every coherence law is the image under `j`
of the corresponding law of `Φ`. -/
def coreMonoidal : E.functor.CoreMonoidal where
  εIso := E.εIso
  μIso := E.μIso
  μIso_hom_natural_left {X Y} f X' := hom_ext <| by
    have hw : (E.functor.map f ▷ E.functor.obj X').mat = (Φ.map f ▷ Φ.obj X').mat.map j :=
      whiskerRight_mat_extendBy (E.extends_ext X') (Φ.map f) (E.functor.map f) rfl
    have h := congrArg (fun g => g.mat.map j) (μ_natural_left Φ f X')
    simp only [comp_mat, map_algHom_mul] at h
    rw [comp_mat, comp_mat, hw]
    exact h
  μIso_hom_natural_right {X Y} X' f := hom_ext <| by
    have hw : (E.functor.obj X' ◁ E.functor.map f).mat = (Φ.obj X' ◁ Φ.map f).mat.map j :=
      whiskerLeft_mat_extendBy (E.extends_ext X') (E.extends_ext Y) (Φ.map f) (E.functor.map f)
        rfl
    have h := congrArg (fun g => g.mat.map j) (μ_natural_right Φ X' f)
    simp only [comp_mat, map_algHom_mul] at h
    rw [comp_mat, comp_mat, hw]
    exact h
  associativity X Y Z := hom_ext <| by
    have hw1 : ((E.μIso X Y).hom ▷ E.functor.obj Z).mat = (μ Φ X Y ▷ Φ.obj Z).mat.map j :=
      whiskerRight_mat_extendBy (E.extends_ext Z) (μ Φ X Y) (E.μIso X Y).hom rfl
    have hw2 : (E.functor.obj X ◁ (E.μIso Y Z).hom).mat = (Φ.obj X ◁ μ Φ Y Z).mat.map j :=
      whiskerLeft_mat_extendBy (E.extends_ext X) (E.extends_ext (Y ⊗ Z)) (μ Φ Y Z)
        (E.μIso Y Z).hom rfl
    have ha : (α_ (E.functor.obj X) (E.functor.obj Y) (E.functor.obj Z)).hom.mat =
        (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom.mat.map j :=
      associator_hom_mat_extendBy (E.extends_ext X) (E.extends_ext Y) (E.extends_ext Z)
    have h := congrArg (fun g => g.mat.map j) (Functor.LaxMonoidal.associativity Φ X Y Z)
    simp only [comp_mat, map_algHom_mul] at h
    rw [comp_mat, comp_mat, comp_mat, comp_mat, hw1, hw2, ha]
    exact h
  left_unitality X := hom_ext <| by
    have hl : (λ_ (E.functor.obj X)).hom.mat = (λ_ (Φ.obj X)).hom.mat.map j :=
      leftUnitor_hom_mat_extendBy (E.extends_ext X)
    have hw : (E.εIso.hom ▷ E.functor.obj X).mat = (ε Φ ▷ Φ.obj X).mat.map j :=
      whiskerRight_mat_extendBy (E.extends_ext X) (ε Φ) E.εIso.hom rfl
    have h := congrArg (fun g => g.mat.map j) (Functor.LaxMonoidal.left_unitality Φ X)
    simp only [comp_mat, map_algHom_mul] at h
    rw [comp_mat, comp_mat, hl, hw]
    exact h
  right_unitality X := hom_ext <| by
    have hr : (ρ_ (E.functor.obj X)).hom.mat = (ρ_ (Φ.obj X)).hom.mat.map j :=
      rightUnitor_hom_mat_extendBy (E.extends_ext X)
    have hw : (E.functor.obj X ◁ E.εIso.hom).mat = (Φ.obj X ◁ ε Φ).mat.map j :=
      whiskerLeft_mat_extendBy (E.extends_ext X) (E.extends_ext (𝟙_ D)) (ε Φ) E.εIso.hom rfl
    have h := congrArg (fun g => g.mat.map j) (Functor.LaxMonoidal.right_unitality Φ X)
    simp only [comp_mat, map_algHom_mul] at h
    rw [comp_mat, comp_mat, hr, hw]
    exact h

/-- The monoidal structure: `ε`, `μ` are the matrices of those of `Φ` mapped through `j`. -/
instance : E.functor.Monoidal :=
  E.coreMonoidal.toMonoidal

/-- The matrix of the unit morphism of the extended functor. -/
theorem functor_ε_mat : (ε E.functor).mat = ((ε Φ).mat).map j :=
  rfl

/-- The matrix of the tensorator of the extended functor. -/
theorem functor_μ_mat (c d : D) : (μ E.functor c d).mat = ((μ Φ c d).mat).map j :=
  rfl

end Monoidal

end Extension

end Sect

end Subfactor
