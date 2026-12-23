/-
Finite-dimensional Kreĭn spaces: a symmetric fusion category with an adjoint that is not
positive.
-/
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Finite-dimensional Kreĭn spaces

A finite-dimensional Kreĭn space is a complex inner product space `X` of finite dimension
with a fundamental symmetry: a self-adjoint involution `J`.  It carries the indefinite
Hermitian form `[x, y] = ⟪J x, y⟫`.  The category `TensorCat.KreinSpace` has these spaces as
objects and all linear maps as morphisms; the tensor product is the tensor product of inner
product spaces with the symmetry `J ⊗ J`, and the braiding exchanges the two factors.
Forgetting inner products and symmetries is a braided equivalence with the category of
finite-dimensional vector spaces, so `KreinSpace` is a fusion category over `ℂ`.

The adjoint for the indefinite forms, `TensorCat.KreinSpace.kreinAdjoint`, sends
`f : X ⟶ Y` to `J_X ∘ f† ∘ J_Y`.  It is conjugate-linear, reverses composition, is an
involution, commutes with tensor products, and turns the associator, the unitors and the
braiding into their inverses.  It is not positive: on the hyperbolic plane, `ℂ²` with the
exchange of the two coordinates, the first coordinate functional `f` is non-zero with
`f ∘ f† = 0`.  So every law of a unitary braided fusion category holds here except
positivity.

## Main definitions

* `TensorCat.KreinSpace`: the category of finite-dimensional Kreĭn spaces.
* `TensorCat.KreinSpace.kreinAdjoint`: the adjoint for the indefinite forms.
* `TensorCat.KreinSpace.hyperbolicPlane`: `ℂ²` with the exchange of coordinates.

## Main results

* `TensorCat.KreinSpace.isBraidedEquivalent_fgModuleCat` and the instance
  `IsFusion ℂ KreinSpace`.
* `TensorCat.KreinSpace.kreinAdjoint_comp`, `TensorCat.KreinSpace.kreinAdjoint_kreinAdjoint`,
  `TensorCat.KreinSpace.kreinAdjoint_tensorHom`,
  `TensorCat.KreinSpace.kreinAdjoint_associator_hom`,
  `TensorCat.KreinSpace.kreinAdjoint_leftUnitor_hom`,
  `TensorCat.KreinSpace.kreinAdjoint_rightUnitor_hom`,
  `TensorCat.KreinSpace.kreinAdjoint_braiding_hom`.
* `TensorCat.KreinSpace.exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero`: the adjoint is
  not positive.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-- A finite-dimensional Kreĭn space: a complex inner product space of finite dimension with
a fundamental symmetry, a self-adjoint involution `J`.  Its indefinite form is
`[x, y] = ⟪J x, y⟫`.  These are the objects of a category whose morphisms are all linear
maps. -/
structure KreinSpace where
  /-- The underlying type of vectors. -/
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]
  /-- The fundamental symmetry `J`. -/
  symmetry : carrier →ₗ[ℂ] carrier
  symmetry_comp_symmetry : symmetry ∘ₗ symmetry = LinearMap.id
  adjoint_symmetry : LinearMap.adjoint symmetry = symmetry

namespace KreinSpace

instance : CoeSort KreinSpace Type :=
  ⟨carrier⟩

instance (X : KreinSpace) : NormedAddCommGroup X :=
  X.normedAddCommGroup

instance (X : KreinSpace) : InnerProductSpace ℂ X :=
  X.innerProductSpace

instance (X : KreinSpace) : FiniteDimensional ℂ X :=
  X.finiteDimensional

/-- The morphisms of Kreĭn spaces are all the linear maps, whether or not they respect the
symmetries. -/
instance : Category KreinSpace where
  Hom X Y := X →ₗ[ℂ] Y
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

instance : Preadditive KreinSpace where
  homGroup X Y := inferInstanceAs (AddCommGroup (X →ₗ[ℂ] Y))
  add_comp _ _ _ f f' g := LinearMap.comp_add f f' g
  comp_add _ _ _ f g g' := LinearMap.add_comp f g' g

instance : Linear ℂ KreinSpace where
  homModule X Y := inferInstanceAs (Module ℂ (X →ₗ[ℂ] Y))
  smul_comp _ _ _ r f g := LinearMap.comp_smul g r f
  comp_smul _ _ _ f r g := LinearMap.smul_comp r g f

/-- A linear equivalence of Kreĭn spaces is an isomorphism in the category. -/
def isoOfLinearEquiv {X Y : KreinSpace} (e : X ≃ₗ[ℂ] Y) : X ≅ Y where
  hom := e.toLinearMap
  inv := e.symm.toLinearMap
  hom_inv_id := e.symm_comp
  inv_hom_id := e.comp_symm

/-- The tensor product of two Kreĭn spaces: the tensor product of inner product spaces with
the symmetry `J ⊗ J`. -/
def tensorObj (X Y : KreinSpace) : KreinSpace where
  carrier := X ⊗[ℂ] Y
  symmetry := TensorProduct.map X.symmetry Y.symmetry
  symmetry_comp_symmetry := by
    rw [← TensorProduct.map_comp, X.symmetry_comp_symmetry, Y.symmetry_comp_symmetry,
      TensorProduct.map_id]
  adjoint_symmetry := by
    rw [TensorProduct.adjoint_map, X.adjoint_symmetry, Y.adjoint_symmetry]

/-- The unit Kreĭn space: `ℂ` with the identity as symmetry. -/
def tensorUnit : KreinSpace where
  carrier := ℂ
  symmetry := LinearMap.id
  symmetry_comp_symmetry := LinearMap.id_comp _
  adjoint_symmetry := LinearMap.adjoint_id

/-- The tensor product of Kreĭn spaces, with the associator and the unitors of the tensor
product of vector spaces. -/
instance : MonoidalCategoryStruct KreinSpace where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := f.lTensor X
  whiskerRight f Y := f.rTensor Y
  tensorHom f g := TensorProduct.map f g
  tensorUnit := tensorUnit
  associator X Y Z := isoOfLinearEquiv (TensorProduct.assoc ℂ X Y Z)
  leftUnitor X := isoOfLinearEquiv (TensorProduct.lid ℂ X)
  rightUnitor X := isoOfLinearEquiv (TensorProduct.rid ℂ X)

/-- The functor from Kreĭn spaces to finite-dimensional vector spaces that forgets the inner
product and the symmetry. -/
def forget : KreinSpace ⥤ FGModuleCat.{0} ℂ where
  obj X := FGModuleCat.of ℂ X
  map f := FGModuleCat.ofHom f

instance : forget.Faithful where
  map_injective h := congrArg (fun f => f.hom.hom) h

instance : forget.Full where
  map_surjective f := ⟨f.hom.hom, rfl⟩

instance : forget.Additive where

instance : forget.Linear ℂ where

/-- Every finite-dimensional vector space underlies a Kreĭn space: a basis identifies it with
a Euclidean space, and the identity is a symmetry. -/
instance : forget.EssSurj where
  mem_essImage V := by
    let e : EuclideanSpace ℂ (Fin (Module.finrank ℂ V)) ≃ₗ[ℂ] V :=
      (WithLp.linearEquiv 2 ℂ (Fin (Module.finrank ℂ V) → ℂ)).trans
        (Module.finBasis ℂ V).equivFun.symm
    exact ⟨⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ V)), LinearMap.id, LinearMap.id_comp _,
      LinearMap.adjoint_id⟩, ⟨e.toFGModuleCatIso⟩⟩

instance : forget.IsEquivalence where

/-- The forgetful functor commutes with tensor products on the nose: the comparison
isomorphisms are identities. -/
def forgetInducingData : Monoidal.InducingFunctorData forget where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq _ _ _ := FGModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_eq _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  rightUnitor_eq _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Kreĭn spaces form a monoidal category: the axioms hold because they hold for vector
spaces. -/
instance : MonoidalCategory KreinSpace :=
  Monoidal.induced forget forgetInducingData

instance : forget.Monoidal :=
  Monoidal.fromInducedMonoidal forget forgetInducingData

/-- The braiding of Kreĭn spaces exchanges the two tensor factors. -/
instance : BraidedCategory KreinSpace :=
  .ofFaithful forget (fun X Y => isoOfLinearEquiv (TensorProduct.comm ℂ X Y))
    (fun _ _ => FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl))

instance : forget.Braided where
  braided _ _ := FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : SymmetricCategory KreinSpace :=
  .ofFaithful forget

/-- Forgetting inner products and symmetries is a braided equivalence of the category of
Kreĭn spaces with the category of finite-dimensional vector spaces. -/
theorem isBraidedEquivalent_fgModuleCat :
    IsBraidedEquivalent ℂ KreinSpace (FGModuleCat.{0} ℂ) :=
  ⟨forget, inferInstance, IsTensorFunctor.of_isEquivalence forget, inferInstance⟩

/-- Kreĭn spaces form a fusion category over `ℂ`, because finite-dimensional vector spaces
do. -/
instance : IsFusion ℂ KreinSpace :=
  isBraidedEquivalent_fgModuleCat.isTensorEquivalent.isFusion_iff.2 fgModuleCat_isFusion

/-- The adjoint of a morphism `f : X ⟶ Y` of Kreĭn spaces for the indefinite forms, as a
conjugate-linear map of morphism spaces: `J_X ∘ f† ∘ J_Y`, where `f†` is the adjoint for the
inner products. -/
def kreinAdjoint {X Y : KreinSpace} : (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun f := X.symmetry ∘ₗ LinearMap.adjoint f ∘ₗ Y.symmetry
  map_add' f g := by
    change X.symmetry ∘ₗ LinearMap.adjoint (f + g) ∘ₗ Y.symmetry = _
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c f := by
    change X.symmetry ∘ₗ LinearMap.adjoint (c • f) ∘ₗ Y.symmetry = _
    rw [map_smulₛₗ, LinearMap.smul_comp, LinearMap.comp_smul]

/-- The adjoint for the indefinite forms is `J_X ∘ f† ∘ J_Y`. -/
theorem kreinAdjoint_apply {X Y : KreinSpace} (f : X ⟶ Y) :
    kreinAdjoint f = X.symmetry ∘ₗ LinearMap.adjoint f ∘ₗ Y.symmetry :=
  rfl

/-- The adjoint for the indefinite forms reverses composition. -/
theorem kreinAdjoint_comp {X Y Z : KreinSpace} (f : X ⟶ Y) (g : Y ⟶ Z) :
    kreinAdjoint (f ≫ g) = kreinAdjoint g ≫ kreinAdjoint f := by
  change X.symmetry ∘ₗ LinearMap.adjoint (g ∘ₗ f) ∘ₗ Z.symmetry =
    (X.symmetry ∘ₗ LinearMap.adjoint f ∘ₗ Y.symmetry) ∘ₗ
      (Y.symmetry ∘ₗ LinearMap.adjoint g ∘ₗ Z.symmetry)
  rw [LinearMap.adjoint_comp]
  have h := Y.symmetry_comp_symmetry
  calc X.symmetry ∘ₗ (LinearMap.adjoint f ∘ₗ LinearMap.adjoint g) ∘ₗ Z.symmetry
      = X.symmetry ∘ₗ LinearMap.adjoint f ∘ₗ LinearMap.id ∘ₗ LinearMap.adjoint g ∘ₗ
          Z.symmetry := rfl
    _ = X.symmetry ∘ₗ LinearMap.adjoint f ∘ₗ (Y.symmetry ∘ₗ Y.symmetry) ∘ₗ
          LinearMap.adjoint g ∘ₗ Z.symmetry := by rw [h]
    _ = _ := rfl

/-- The adjoint for the indefinite forms is an involution. -/
theorem kreinAdjoint_kreinAdjoint {X Y : KreinSpace} (f : X ⟶ Y) :
    kreinAdjoint (kreinAdjoint f) = f := by
  change Y.symmetry ∘ₗ LinearMap.adjoint (X.symmetry ∘ₗ LinearMap.adjoint f ∘ₗ Y.symmetry) ∘ₗ
    X.symmetry = f
  rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint,
    X.adjoint_symmetry, Y.adjoint_symmetry]
  have hX := X.symmetry_comp_symmetry
  have hY := Y.symmetry_comp_symmetry
  calc Y.symmetry ∘ₗ ((Y.symmetry ∘ₗ f) ∘ₗ X.symmetry) ∘ₗ X.symmetry
      = (Y.symmetry ∘ₗ Y.symmetry) ∘ₗ f ∘ₗ (X.symmetry ∘ₗ X.symmetry) := rfl
    _ = f := by rw [hX, hY]; rfl

/-- A linear isometry that intertwines the symmetries is unitary for the indefinite forms:
its adjoint is its inverse. -/
theorem kreinAdjoint_of_isometry {X Y : KreinSpace} (e : X ≃ₗᵢ[ℂ] Y)
    (h : e.toLinearEquiv.toLinearMap ∘ₗ X.symmetry = Y.symmetry ∘ₗ e.toLinearEquiv.toLinearMap) :
    kreinAdjoint (X := X) (Y := Y) e.toLinearEquiv.toLinearMap =
      e.symm.toLinearEquiv.toLinearMap := by
  change X.symmetry ∘ₗ LinearMap.adjoint e.toLinearEquiv.toLinearMap ∘ₗ Y.symmetry = _
  rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  refine LinearMap.ext fun y => ?_
  have h1 : ∀ x, e (X.symmetry x) = Y.symmetry (e x) := fun x => LinearMap.congr_fun h x
  change X.symmetry (e.symm (Y.symmetry y)) = e.symm y
  apply e.injective
  rw [h1, e.apply_symm_apply, e.apply_symm_apply]
  exact LinearMap.congr_fun Y.symmetry_comp_symmetry y

/-- The adjoint of a tensor product of morphisms is the tensor product of the adjoints. -/
theorem kreinAdjoint_tensorHom {W X Y Z : KreinSpace} (f : W ⟶ X) (g : Y ⟶ Z) :
    kreinAdjoint (f ⊗ₘ g) = kreinAdjoint f ⊗ₘ kreinAdjoint g := by
  change TensorProduct.map W.symmetry Y.symmetry ∘ₗ
      LinearMap.adjoint (TensorProduct.map f g) ∘ₗ TensorProduct.map X.symmetry Z.symmetry =
    TensorProduct.map (W.symmetry ∘ₗ LinearMap.adjoint f ∘ₗ X.symmetry)
      (Y.symmetry ∘ₗ LinearMap.adjoint g ∘ₗ Z.symmetry)
  rw [TensorProduct.adjoint_map, TensorProduct.map_comp, TensorProduct.map_comp]

/-- The associator is unitary for the indefinite forms. -/
theorem kreinAdjoint_associator_hom (X Y Z : KreinSpace) :
    kreinAdjoint (α_ X Y Z).hom = (α_ X Y Z).inv :=
  kreinAdjoint_of_isometry (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ (Y ⊗ Z))
    (TensorProduct.assocIsometry ℂ X Y Z) (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- The left unitor is unitary for the indefinite forms. -/
theorem kreinAdjoint_leftUnitor_hom (X : KreinSpace) :
    kreinAdjoint (λ_ X).hom = (λ_ X).inv :=
  kreinAdjoint_of_isometry (X := 𝟙_ KreinSpace ⊗ X) (Y := X) (TensorProduct.lidIsometry ℂ X)
    (TensorProduct.ext' fun (c : ℂ) x => (map_smul X.symmetry c x).symm)

/-- The right unitor is unitary for the indefinite forms. -/
theorem kreinAdjoint_rightUnitor_hom (X : KreinSpace) :
    kreinAdjoint (ρ_ X).hom = (ρ_ X).inv :=
  kreinAdjoint_of_isometry (X := X ⊗ 𝟙_ KreinSpace) (Y := X) (TensorProduct.ridIsometry ℂ X)
    (TensorProduct.ext' fun x (c : ℂ) => (map_smul X.symmetry c x).symm)

/-- The braiding is unitary for the indefinite forms. -/
theorem kreinAdjoint_braiding_hom (X Y : KreinSpace) :
    kreinAdjoint (β_ X Y).hom = (β_ X Y).inv :=
  kreinAdjoint_of_isometry (X := X ⊗ Y) (Y := Y ⊗ X) (TensorProduct.commIsometry ℂ X Y)
    (TensorProduct.ext' fun _ _ => rfl)

/-- A non-zero neutral vector `v` of a Kreĭn space `H`, one with `[v, v] = 0`, gives a
non-zero morphism `f : H ⟶ 𝟙` with `f ∘ f† = 0`: the adjoint of `c ↦ c • v`. -/
theorem exists_kreinAdjoint_comp_self_eq_zero (H : KreinSpace) (v : H) (hv : v ≠ 0)
    (h : inner ℂ (H.symmetry v) v = 0) :
    ∃ f : H ⟶ 𝟙_ KreinSpace, kreinAdjoint f ≫ f = 0 ∧ f ≠ 0 := by
  let g : 𝟙_ KreinSpace ⟶ H := LinearMap.toSpanSingleton ℂ H v
  have hg : g ≠ 0 := by
    intro h0
    apply hv
    have h1 : LinearMap.toSpanSingleton ℂ H v (1 : ℂ) = (0 : ℂ →ₗ[ℂ] H) 1 :=
      LinearMap.congr_fun h0 (1 : ℂ)
    simpa using h1
  refine ⟨kreinAdjoint g, ?_, ?_⟩
  · rw [kreinAdjoint_kreinAdjoint]
    have key : LinearMap.adjoint (LinearMap.toSpanSingleton ℂ H v) (H.symmetry v) = 0 := by
      have h2 := LinearMap.adjoint_inner_left (LinearMap.toSpanSingleton ℂ H v) (1 : ℂ)
        (H.symmetry v)
      rw [LinearMap.toSpanSingleton_apply, one_smul, h] at h2
      simpa using h2
    refine LinearMap.ext_ring ?_
    change LinearMap.adjoint (LinearMap.toSpanSingleton ℂ H v)
      (H.symmetry (LinearMap.toSpanSingleton ℂ H v (1 : ℂ))) = 0
    rw [LinearMap.toSpanSingleton_apply, one_smul]
    exact key
  · intro h0
    apply hg
    rw [← kreinAdjoint_kreinAdjoint g, h0, map_zero]

/-- The exchange of the two coordinates of `ℂ²` is its own inverse. -/
theorem piLpCongrLeft_swap_symm :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)).symm =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1) := by
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, Equiv.symm_swap]

/-- The hyperbolic plane: the Euclidean space `ℂ²` with the exchange of the two coordinates
as symmetry.  Its form is `[x, y] = x₁ * conj y₀ + x₀ * conj y₁`, up to the order of
conjugation, so both basis vectors are neutral. -/
def hyperbolicPlane : KreinSpace where
  carrier := EuclideanSpace ℂ (Fin 2)
  symmetry :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)).toLinearEquiv.toLinearMap
  symmetry_comp_symmetry := by
    refine LinearMap.ext fun x => ?_
    change LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1) x) = x
    nth_rewrite 1 [← piLpCongrLeft_swap_symm]
    exact LinearIsometryEquiv.symm_apply_apply _ x
  adjoint_symmetry := by
    rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, piLpCongrLeft_swap_symm]

/-- The first basis vector of the hyperbolic plane is neutral: the symmetry sends it to the
second basis vector, which is orthogonal to it. -/
theorem hyperbolicPlane_inner_symmetry_single :
    inner ℂ (hyperbolicPlane.symmetry (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0 := by
  change inner ℂ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
    (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))) (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) = 0
  rw [LinearIsometryEquiv.piLpCongrLeft_single, Equiv.swap_apply_left,
    EuclideanSpace.inner_single_left]
  simp

/-- The adjoint for the indefinite forms is not positive: some non-zero morphism `f` of
Kreĭn spaces has `f ∘ f† = 0`. -/
theorem exists_kreinAdjoint_comp_self_eq_zero_and_ne_zero :
    ∃ (X Y : KreinSpace) (f : X ⟶ Y), kreinAdjoint f ≫ f = 0 ∧ f ≠ 0 := by
  have hv : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) : hyperbolicPlane) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) h0
    simp at h1
  obtain ⟨f, hf⟩ := exists_kreinAdjoint_comp_self_eq_zero hyperbolicPlane _ hv
    hyperbolicPlane_inner_symmetry_single
  exact ⟨_, _, f, hf⟩

end KreinSpace

end TensorCat
