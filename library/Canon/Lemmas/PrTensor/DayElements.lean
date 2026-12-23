/-
Day convolution of functors with values in vector spaces, on vectors: whiskerings,
associator and unitors on the images of pure tensors.
-/
import Canon.Lemmas.PrTensor.DayRepresentable

/-!
# Vectors of Day convolutions

For Day functors `F`, `G` with values in vector spaces and vectors `a : F x`, `b : G y`,
`PrTensorLemmas.dayTmul a b` is the image of `a ⊗ b` in `(F ⊗ G) (x ⊗ y)` under the unit of
the Day convolution; `PrTensorLemmas.dayUnitElt k C` is the image of `1` in the value of the
monoidal unit at the unit object. The whiskerings, the associator and the unitors of Day
convolution are computed on these vectors, from the laws of Mathlib's
`LawfulDayConvolutionMonoidalCategoryStruct`.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory DayFunctor TensorProduct
open scoped MonoidalCategory.ExternalProduct

attribute [local instance] preservesColimitsOfSize_tensorRight_moduleCat dayPreadditive dayLinear

variable {k : Type u} [Field k] {C : Type} [Category.{0} C] [MonoidalCategory C]

/-! ### Elements of Day convolutions -/

/-- The image of `a ⊗ b` in the Day convolution of two functors. -/
noncomputable def dayTmul {F G : C ⊛⥤ ModuleCat.{u} k} {x y : C} (a : F.functor.obj x)
    (b : G.functor.obj y) : (F ⊗ G).functor.obj (x ⊗ y) :=
  ((η F G).app (x, y)).hom (a ⊗ₜ[k] b)

variable (k C) in
/-- The canonical vector of the unit of Day convolution at the unit object. -/
noncomputable def dayUnitElt : (𝟙_ (C ⊛⥤ ModuleCat.{u} k)).functor.obj (𝟙_ C) :=
  (ν C (ModuleCat.{u} k)).hom (1 : k)

/-- A left whiskering acts on the second factor of a pure tensor. -/
theorem whiskerLeft_dayTmul (F : C ⊛⥤ ModuleCat.{u} k) {G G' : C ⊛⥤ ModuleCat.{u} k}
    (g : G ⟶ G') {x y : C} (a : F.functor.obj x) (b : G.functor.obj y) :
    ((F ◁ g).natTrans.app (x ⊗ y)).hom (dayTmul a b) = dayTmul a ((g.natTrans.app y).hom b) :=
  congrArg (fun m => m.hom (a ⊗ₜ[k] b)) (day_η_whiskerLeft F g x y)

/-- A right whiskering acts on the first factor of a pure tensor. -/
theorem whiskerRight_dayTmul {F F' : C ⊛⥤ ModuleCat.{u} k} (f : F ⟶ F')
    (G : C ⊛⥤ ModuleCat.{u} k) {x y : C} (a : F.functor.obj x) (b : G.functor.obj y) :
    ((f ▷ G).natTrans.app (x ⊗ y)).hom (dayTmul a b) = dayTmul ((f.natTrans.app x).hom a) b :=
  congrArg (fun m => m.hom (a ⊗ₜ[k] b)) (day_η_whiskerRight f G x y)

/-- The Day convolution sends a pair of maps to their action on the two factors of a pure
tensor. -/
theorem dayTmul_map {F G : C ⊛⥤ ModuleCat.{u} k} {x x' y y' : C} (f : x ⟶ x') (g : y ⟶ y')
    (a : F.functor.obj x) (b : G.functor.obj y) :
    dayTmul ((F.functor.map f).hom a) ((G.functor.map g).hom b) =
      ((F ⊗ G).functor.map (f ⊗ₘ g)).hom (dayTmul a b) :=
  congrArg (fun m => m.hom (a ⊗ₜ[k] b)) ((η F G).naturality ((f, g) : (x, y) ⟶ (x', y')))

/-- The associator of Day convolution rebrackets pure tensors, up to the associator of `C`. -/
theorem associator_hom_dayTmul (F G H : C ⊛⥤ ModuleCat.{u} k) {x y z : C}
    (a : F.functor.obj x) (b : G.functor.obj y) (c : H.functor.obj z) :
    ((α_ F G H).hom.natTrans.app ((x ⊗ y) ⊗ z)).hom (dayTmul (dayTmul a b) c) =
      ((F ⊗ G ⊗ H).functor.map (α_ x y z).inv).hom (dayTmul a (dayTmul b c)) :=
  congrArg (fun m => m.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] c))
    (LawfulDayConvolutionMonoidalCategoryStruct.associator_hom_unit_unit
      (ModuleCat.{u} k) F G H x y z)

/-- The left unitor of Day convolution on the pure tensor of the canonical vector with `a`. -/
theorem leftUnitor_hom_dayTmul (F : C ⊛⥤ ModuleCat.{u} k) {y : C} (a : F.functor.obj y) :
    ((λ_ F).hom.natTrans.app (𝟙_ C ⊗ y)).hom (dayTmul (dayUnitElt k C) a) =
      (F.functor.map (λ_ y).inv).hom a := by
  have h := congrArg (fun m => m.hom ((1 : k) ⊗ₜ[k] a))
    (LawfulDayConvolutionMonoidalCategoryStruct.leftUnitor_hom_unit_app (ModuleCat.{u} k) F y)
  refine h.trans ?_
  change (F.functor.map (λ_ y).inv).hom ((1 : k) • a) = _
  rw [one_smul]

/-- The right unitor of Day convolution on the pure tensor of `a` with the canonical
vector. -/
theorem rightUnitor_hom_dayTmul (F : C ⊛⥤ ModuleCat.{u} k) {y : C} (a : F.functor.obj y) :
    ((ρ_ F).hom.natTrans.app (y ⊗ 𝟙_ C)).hom (dayTmul a (dayUnitElt k C)) =
      (F.functor.map (ρ_ y).inv).hom a := by
  have h := congrArg (fun m => m.hom (a ⊗ₜ[k] (1 : k)))
    (LawfulDayConvolutionMonoidalCategoryStruct.rightUnitor_hom_unit_app (ModuleCat.{u} k) F y)
  refine h.trans ?_
  change (F.functor.map (ρ_ y).inv).hom ((1 : k) • a) = _
  rw [one_smul]

/-- The map out of a Day convolution induced by a natural family, on a pure tensor. -/
theorem tensorDesc_dayTmul {F G H : C ⊛⥤ ModuleCat.{u} k}
    (α : F.functor ⊠ G.functor ⟶ tensor C ⋙ H.functor) {x y : C} (a : F.functor.obj x)
    (b : G.functor.obj y) :
    ((tensorDesc α).natTrans.app (x ⊗ y)).hom (dayTmul a b) = (α.app (x, y)).hom (a ⊗ₜ[k] b) :=
  congrArg (fun m => m.hom (a ⊗ₜ[k] b)) (η_comp_tensorDesc_app α x y)

/-- The map out of the unit of Day convolution induced by a linear map, on the canonical
vector. -/
theorem unitDesc_dayUnitElt {F : C ⊛⥤ ModuleCat.{u} k}
    (φ : 𝟙_ (ModuleCat.{u} k) ⟶ F.functor.obj (𝟙_ C)) :
    ((unitDesc φ).natTrans.app (𝟙_ C)).hom (dayUnitElt k C) = φ.hom (1 : k) :=
  congrArg (fun m => m.hom (1 : k)) (ν_comp_unitDesc φ)

/-- The map out of the unit of Day convolution that sends the canonical vector to `v`. -/
noncomputable def dayUnitDesc {F : C ⊛⥤ ModuleCat.{u} k} (v : F.functor.obj (𝟙_ C)) :
    𝟙_ (C ⊛⥤ ModuleCat.{u} k) ⟶ F :=
  unitDesc (ModuleCat.ofHom (LinearMap.toSpanSingleton k (F.functor.obj (𝟙_ C)) v))

/-- The map out of the unit that sends the canonical vector to `v` does so. -/
theorem dayUnitDesc_apply {F : C ⊛⥤ ModuleCat.{u} k} (v : F.functor.obj (𝟙_ C)) :
    ((dayUnitDesc v).natTrans.app (𝟙_ C)).hom (dayUnitElt k C) = v := by
  rw [dayUnitDesc, unitDesc_dayUnitElt]
  exact one_smul k v

/-- A map out of the unit of Day convolution is determined by its value on the canonical
vector. -/
theorem dayUnit_hom_ext {F : C ⊛⥤ ModuleCat.{u} k} {φ ψ : 𝟙_ (C ⊛⥤ ModuleCat.{u} k) ⟶ F}
    (h : (φ.natTrans.app (𝟙_ C)).hom (dayUnitElt k C) =
      (ψ.natTrans.app (𝟙_ C)).hom (dayUnitElt k C)) : φ = ψ :=
  unit_hom_ext (ModuleCat.hom_ext (LinearMap.ext_ring h))

/-- Functoriality of a Day functor, on vectors. -/
theorem day_map_map_apply (F : C ⊛⥤ ModuleCat.{u} k) {x y z : C} (f : x ⟶ y) (g : y ⟶ z)
    (a : F.functor.obj x) :
    (F.functor.map g).hom ((F.functor.map f).hom a) = (F.functor.map (f ≫ g)).hom a := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- A Day functor sends identities to identities, on vectors. -/
theorem day_map_id_apply (F : C ⊛⥤ ModuleCat.{u} k) {x : C} (a : F.functor.obj x) :
    (F.functor.map (𝟙 x)).hom a = a := by
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- A map in the first variable of a pure tensor acts through the Day convolution. -/
theorem dayTmul_map_left {F G : C ⊛⥤ ModuleCat.{u} k} {x x' y : C} (f : x ⟶ x')
    (a : F.functor.obj x) (b : G.functor.obj y) :
    dayTmul ((F.functor.map f).hom a) b = ((F ⊗ G).functor.map (f ▷ y)).hom (dayTmul a b) := by
  have h := dayTmul_map f (𝟙 y) a b
  rwa [day_map_id_apply, tensorHom_id] at h

/-- A map in the second variable of a pure tensor acts through the Day convolution. -/
theorem dayTmul_map_right {F G : C ⊛⥤ ModuleCat.{u} k} {x y y' : C} (g : y ⟶ y')
    (a : F.functor.obj x) (b : G.functor.obj y) :
    dayTmul a ((G.functor.map g).hom b) = ((F ⊗ G).functor.map (x ◁ g)).hom (dayTmul a b) := by
  have h := dayTmul_map (𝟙 x) g a b
  rwa [day_map_id_apply, id_tensorHom] at h

/-- An isomorphism of Day functors, on elements: the inverse undoes the map. -/
theorem day_inv_hom_apply {F G : C ⊛⥤ ModuleCat.{u} k} (e : F ≅ G) {x : C}
    (a : F.functor.obj x) :
    (e.inv.natTrans.app x).hom ((e.hom.natTrans.app x).hom a) = a :=
  congrArg (fun φ => (φ.natTrans.app x).hom a) e.hom_inv_id

/-- The inverse of the left unitor of Day convolution, on vectors. -/
theorem leftUnitor_inv_apply (F : C ⊛⥤ ModuleCat.{u} k) {y : C} (a : F.functor.obj y) :
    ((λ_ F).inv.natTrans.app y).hom a =
      ((𝟙_ (C ⊛⥤ ModuleCat.{u} k) ⊗ F).functor.map (λ_ y).hom).hom
        (dayTmul (dayUnitElt k C) a) := by
  have h1 := day_naturality_apply (λ_ F).hom (λ_ y).hom (dayTmul (dayUnitElt k C) a)
  rw [leftUnitor_hom_dayTmul, day_map_map_apply, Iso.inv_hom_id, day_map_id_apply] at h1
  exact (congrArg (fun v => ((λ_ F).inv.natTrans.app y).hom v) h1).symm.trans
    (day_inv_hom_apply (λ_ F) _)

/-- The inverse of the right unitor of Day convolution, on vectors. -/
theorem rightUnitor_inv_apply (F : C ⊛⥤ ModuleCat.{u} k) {y : C} (a : F.functor.obj y) :
    ((ρ_ F).inv.natTrans.app y).hom a =
      ((F ⊗ 𝟙_ (C ⊛⥤ ModuleCat.{u} k)).functor.map (ρ_ y).hom).hom
        (dayTmul a (dayUnitElt k C)) := by
  have h1 := day_naturality_apply (ρ_ F).hom (ρ_ y).hom (dayTmul a (dayUnitElt k C))
  rw [rightUnitor_hom_dayTmul, day_map_map_apply, Iso.inv_hom_id, day_map_id_apply] at h1
  exact (congrArg (fun v => ((ρ_ F).inv.natTrans.app y).hom v) h1).symm.trans
    (day_inv_hom_apply (ρ_ F) _)

/-- The inverse of the associator of Day convolution rebrackets pure tensors, up to the
associator of `C`. -/
theorem associator_inv_dayTmul (F G H : C ⊛⥤ ModuleCat.{u} k) {x y z : C}
    (a : F.functor.obj x) (b : G.functor.obj y) (c : H.functor.obj z) :
    ((α_ F G H).inv.natTrans.app (x ⊗ y ⊗ z)).hom (dayTmul a (dayTmul b c)) =
      (((F ⊗ G) ⊗ H).functor.map (α_ x y z).hom).hom (dayTmul (dayTmul a b) c) := by
  have h1 := day_naturality_apply (α_ F G H).hom (α_ x y z).hom (dayTmul (dayTmul a b) c)
  rw [associator_hom_dayTmul, day_map_map_apply, Iso.inv_hom_id, day_map_id_apply] at h1
  exact (congrArg (fun v => ((α_ F G H).inv.natTrans.app (x ⊗ y ⊗ z)).hom v) h1).symm.trans
    (day_inv_hom_apply (α_ F G H) _)

end PrTensorLemmas
