/-
Day convolution of functors from a small monoidal category to vector spaces: additivity,
linearity and cocontinuity in each variable.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.DayConvolution.DayFunctor
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Day convolution of functors with values in vector spaces

For a small monoidal category `C` and a field `k`, Mathlib's `C ⊛⥤ ModuleCat k` is the
category of functors `C ⥤ ModuleCat k` with Day convolution as tensor product: `F ⊗ G` is the
left Kan extension of `(x, y) ↦ F x ⊗ G y` along the tensor product of `C`, with unit
`DayFunctor.η F G`.

* Maps of Day functors are added and rescaled as natural transformations
  (`PrTensorLemmas.dayPreadditive`, `PrTensorLemmas.dayLinear`; not global instances), and
  Day convolution is additive and linear in each variable.
* The category has small colimits, computed objectwise, and Day convolution with a fixed
  functor on either side preserves them: a cocone over the convolutions `F ⊗ D j` induces
  maps `F x ⊗ colim D y ⟶ s (x ⊗ y)`, because tensoring with the vector space `F x`
  preserves colimits, and these descend to the convolution.
-/

universe v w u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory DayFunctor
open scoped MonoidalCategory.ExternalProduct

variable (k : Type u) [Field k]

/-- Tensoring on the right with a vector space preserves colimits of every size. -/
theorem preservesColimitsOfSize_tensorRight_moduleCat (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{v, w} (tensorRight X) :=
  preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

attribute [local instance] preservesColimitsOfSize_tensorRight_moduleCat

variable {C : Type} [Category.{0} C] [MonoidalCategory C]

/-! ### The linear structure -/

/-- Maps of Day functors are the natural transformations of the underlying functors. -/
def dayHomEquiv (F G : C ⊛⥤ ModuleCat.{u} k) : (F ⟶ G) ≃ (F.functor ⟶ G.functor) :=
  ⟨fun α => α.natTrans, fun α => ⟨α⟩, fun _ => rfl, fun _ => rfl⟩

/-- The additive structure on the category of Day functors with values in vector spaces:
maps are added as natural transformations. Not a global instance. -/
@[instance_reducible]
noncomputable def dayPreadditive : Preadditive (C ⊛⥤ ModuleCat.{u} k) where
  homGroup F G := (dayHomEquiv k F G).addCommGroup
  add_comp := by
    intro P Q R f f' g
    apply DayFunctor.hom_ext
    exact Preadditive.add_comp _ _ _ f.natTrans f'.natTrans g.natTrans
  comp_add := by
    intro P Q R f g g'
    apply DayFunctor.hom_ext
    exact Preadditive.comp_add _ _ _ f.natTrans g.natTrans g'.natTrans

attribute [local instance] dayPreadditive

/-- The linear structure on the category of Day functors with values in vector spaces:
maps are rescaled as natural transformations. Not a global instance. -/
@[instance_reducible]
noncomputable def dayLinear : Linear k (C ⊛⥤ ModuleCat.{u} k) where
  homModule F G := (dayHomEquiv k F G).module k
  smul_comp := by
    intro P Q R r f g
    apply DayFunctor.hom_ext
    exact Linear.smul_comp _ _ _ r f.natTrans g.natTrans
  comp_smul := by
    intro P Q R f r g
    apply DayFunctor.hom_ext
    exact Linear.comp_smul _ _ _ f.natTrans r g.natTrans

attribute [local instance] dayLinear

variable {k}

/-- The natural transformation of a sum of maps of Day functors is the sum. -/
theorem day_add_natTrans {F G : C ⊛⥤ ModuleCat.{u} k} (α β : F ⟶ G) :
    (α + β).natTrans = α.natTrans + β.natTrans := rfl

/-- The natural transformation of the zero map of Day functors is zero. -/
theorem day_zero_natTrans {F G : C ⊛⥤ ModuleCat.{u} k} :
    (0 : F ⟶ G).natTrans = 0 := rfl

/-- The natural transformation of a multiple of a map of Day functors is the multiple. -/
theorem day_smul_natTrans {F G : C ⊛⥤ ModuleCat.{u} k} (r : k) (α : F ⟶ G) :
    (r • α).natTrans = r • α.natTrans := rfl

/-- The unit of a Day convolution followed by a left whiskering. -/
theorem day_η_whiskerLeft (F : C ⊛⥤ ModuleCat.{u} k) {G G' : C ⊛⥤ ModuleCat.{u} k}
    (g : G ⟶ G') (x y : C) :
    (η F G).app (x, y) ≫ (F ◁ g).natTrans.app (x ⊗ y) =
      (F.functor.obj x ◁ g.natTrans.app y) ≫ (η F G').app (x, y) :=
  LawfulDayConvolutionMonoidalCategoryStruct.convolutionExtensionUnit_comp_ι_map_whiskerLeft_app
    (ModuleCat.{u} k) F g x y

/-- The unit of a Day convolution followed by a right whiskering. -/
theorem day_η_whiskerRight {F F' : C ⊛⥤ ModuleCat.{u} k} (f : F ⟶ F')
    (G : C ⊛⥤ ModuleCat.{u} k) (x y : C) :
    (η F G).app (x, y) ≫ (f ▷ G).natTrans.app (x ⊗ y) =
      (f.natTrans.app x ▷ G.functor.obj y) ≫ (η F' G).app (x, y) :=
  LawfulDayConvolutionMonoidalCategoryStruct.convolutionExtensionUnit_comp_ι_map_whiskerRight_app
    C (ModuleCat.{u} k) f G x y

/-- Day convolution of functors with values in vector spaces is additive in each variable. -/
theorem day_monoidalPreadditive : MonoidalPreadditive (C ⊛⥤ ModuleCat.{u} k) where
  whiskerLeft_zero := by
    intro X Y Z
    apply tensor_hom_ext
    intro x y
    rw [day_η_whiskerLeft]
    simp [day_zero_natTrans]
  zero_whiskerRight := by
    intro X Y Z
    apply tensor_hom_ext
    intro x y
    rw [day_η_whiskerRight]
    simp [day_zero_natTrans]
  whiskerLeft_add := by
    intro X Y Z f g
    apply tensor_hom_ext
    intro x y
    rw [day_η_whiskerLeft]
    simp [day_add_natTrans, day_η_whiskerLeft]
  add_whiskerRight := by
    intro X Y Z f g
    apply tensor_hom_ext
    intro x y
    rw [day_η_whiskerRight]
    simp [day_add_natTrans, day_η_whiskerRight]

attribute [local instance] day_monoidalPreadditive

/-- Day convolution of functors with values in vector spaces is linear in each variable. -/
theorem day_monoidalLinear : MonoidalLinear k (C ⊛⥤ ModuleCat.{u} k) where
  whiskerLeft_smul := by
    intro X Y Z r f
    apply tensor_hom_ext
    intro x y
    rw [day_η_whiskerLeft]
    simp [day_smul_natTrans, day_η_whiskerLeft]
  smul_whiskerRight := by
    intro r Y Z f X
    apply tensor_hom_ext
    intro x y
    rw [day_η_whiskerRight]
    simp [day_smul_natTrans, day_η_whiskerRight]

/-! ### Colimits -/

variable (k C) in
/-- The category of Day functors with values in vector spaces has small colimits. -/
theorem day_hasColimitsOfSize : HasColimitsOfSize.{u, u} (C ⊛⥤ ModuleCat.{u} k) :=
  Adjunction.has_colimits_of_equivalence (equiv C (ModuleCat.{u} k)).functor

variable (k) in
/-- Evaluation of Day functors at an object. -/
abbrev dayEval (y : C) : (C ⊛⥤ ModuleCat.{u} k) ⥤ ModuleCat.{u} k where
  obj G := G.functor.obj y
  map φ := φ.natTrans.app y

/-- Evaluation of Day functors at an object preserves small colimits. -/
theorem preservesColimitsOfSize_dayEval (y : C) :
    PreservesColimitsOfSize.{u, u} (dayEval k y) :=
  preservesColimits_of_natIso (F := (equiv C (ModuleCat.{u} k)).functor ⋙
    (evaluation C (ModuleCat.{u} k)).obj y) (NatIso.ofComponents (fun _ => Iso.refl _))

attribute [local instance] preservesColimitsOfSize_dayEval

/-! ### Day convolution preserves colimits in each variable -/

section Cocontinuity

variable {J : Type u} [Category.{u} J] {D : J ⥤ (C ⊛⥤ ModuleCat.{u} k)}
  (F : C ⊛⥤ ModuleCat.{u} k)

/-- The cocone of the `F x ⊗ D j y` over `s.pt (x ⊗ y)` that a cocone `s` over the Day
convolutions `F ⊗ D j` induces. -/
noncomputable def dayTensorLeftCocone (s : Cocone (D ⋙ tensorLeft F)) (x y : C) :
    Cocone ((D ⋙ dayEval k y) ⋙ tensorLeft (F.functor.obj x)) where
  pt := s.pt.functor.obj (x ⊗ y)
  ι :=
    { app := fun j => (η F (D.obj j)).app (x, y) ≫ (s.ι.app j).natTrans.app (x ⊗ y)
      naturality := by
        intro j j' u
        have h1 := day_η_whiskerLeft F (D.map u) x y
        have h2 := congrArg (fun φ => φ.natTrans.app (x ⊗ y)) (s.w u)
        dsimp at h2 ⊢
        rw [Category.comp_id, ← reassoc_of% h1, h2] }

variable {c : Cocone D}

/-- The colimit cocone of the `F x ⊗ D j y`. -/
noncomputable def dayTensorLeftPointwise (hc : IsColimit c) (x y : C) :
    IsColimit ((tensorLeft (F.functor.obj x)).mapCocone ((dayEval k y).mapCocone c)) :=
  isColimitOfPreserves _ (isColimitOfPreserves _ hc)

/-- The map `F x ⊗ c.pt y ⟶ s.pt (x ⊗ y)` induced by a cocone `s` over the Day convolutions
`F ⊗ D j`. -/
noncomputable def dayTensorLeftDescApp (hc : IsColimit c) (s : Cocone (D ⋙ tensorLeft F))
    (x y : C) : F.functor.obj x ⊗ c.pt.functor.obj y ⟶ s.pt.functor.obj (x ⊗ y) :=
  (dayTensorLeftPointwise F hc x y).desc (dayTensorLeftCocone F s x y)

/-- The induced map restricts on `F x ⊗ D j y` to the leg of the cocone `s`. -/
theorem dayTensorLeftDescApp_fac (hc : IsColimit c) (s : Cocone (D ⋙ tensorLeft F)) (x y : C)
    (j : J) :
    F.functor.obj x ◁ (c.ι.app j).natTrans.app y ≫ dayTensorLeftDescApp F hc s x y =
      (η F (D.obj j)).app (x, y) ≫ (s.ι.app j).natTrans.app (x ⊗ y) :=
  (dayTensorLeftPointwise F hc x y).fac (dayTensorLeftCocone F s x y) j

/-- Maps out of `F x ⊗ c.pt y` that agree on every `F x ⊗ D j y` are equal. -/
theorem dayTensorLeftPointwise_hom_ext (hc : IsColimit c) {x y : C} {Z : ModuleCat.{u} k}
    {a b : F.functor.obj x ⊗ c.pt.functor.obj y ⟶ Z}
    (h : ∀ j, F.functor.obj x ◁ (c.ι.app j).natTrans.app y ≫ a =
      F.functor.obj x ◁ (c.ι.app j).natTrans.app y ≫ b) : a = b :=
  (dayTensorLeftPointwise F hc x y).hom_ext h

/-- The natural family `F x ⊗ c.pt y ⟶ s.pt (x ⊗ y)` induced by a cocone `s` over the Day
convolutions `F ⊗ D j`. -/
noncomputable def dayTensorLeftDescNatTrans (hc : IsColimit c) (s : Cocone (D ⋙ tensorLeft F)) :
    F.functor ⊠ c.pt.functor ⟶ tensor C ⋙ s.pt.functor where
  app p := dayTensorLeftDescApp F hc s p.1 p.2
  naturality := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨f, g⟩
    apply dayTensorLeftPointwise_hom_ext F hc
    intro j
    have h1 := dayTensorLeftDescApp_fac F hc s x y j
    have h2 := dayTensorLeftDescApp_fac F hc s x' y' j
    have h3 := (s.ι.app j).natTrans.naturality (f ⊗ₘ g)
    have h4 := (η F (D.obj j)).naturality ((f, g) : (x, y) ⟶ (x', y'))
    have h5 := (c.ι.app j).natTrans.naturality g
    dsimp at h3 h4 h5 ⊢
    rw [reassoc_of% h1, ← h3, ← reassoc_of% h4, ← h2]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h5,
      MonoidalCategory.whiskerLeft_comp_assoc]

/-- Day convolution with a fixed functor on the left preserves the colimit of `D`. -/
noncomputable def isColimitDayTensorLeftMapCocone (hc : IsColimit c) :
    IsColimit ((tensorLeft F).mapCocone c) where
  desc s := tensorDesc (dayTensorLeftDescNatTrans F hc s)
  fac s j := by
    apply tensor_hom_ext
    intro x y
    have h1 := day_η_whiskerLeft F (c.ι.app j) x y
    have h2 := η_comp_tensorDesc_app (dayTensorLeftDescNatTrans F hc s) x y
    have h3 := dayTensorLeftDescApp_fac F hc s x y j
    dsimp at h1 h2 h3 ⊢
    rw [reassoc_of% h1, h2]
    exact h3
  uniq s m hm := by
    apply tensor_hom_ext
    intro x y
    rw [η_comp_tensorDesc_app]
    apply dayTensorLeftPointwise_hom_ext F hc
    intro j
    have h1 := day_η_whiskerLeft F (c.ι.app j) x y
    have h3 := dayTensorLeftDescApp_fac F hc s x y j
    have h4 := congrArg (fun φ => φ.natTrans.app (x ⊗ y)) (hm j)
    dsimp at h1 h3 h4 ⊢
    rw [← reassoc_of% h1, h4]
    exact h3.symm

/-- Day convolution with a fixed functor on the left preserves small colimits. -/
theorem preservesColimitsOfSize_tensorLeft_day :
    PreservesColimitsOfSize.{u, u} (tensorLeft F) :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} hc => ⟨isColimitDayTensorLeftMapCocone F hc⟩⟩⟩⟩

variable (G : C ⊛⥤ ModuleCat.{u} k)

/-- The cocone of the `D j x ⊗ G y` over `s.pt (x ⊗ y)` that a cocone `s` over the Day
convolutions `D j ⊗ G` induces. -/
noncomputable def dayTensorRightCocone (s : Cocone (D ⋙ tensorRight G)) (x y : C) :
    Cocone ((D ⋙ dayEval k x) ⋙ tensorRight (G.functor.obj y)) where
  pt := s.pt.functor.obj (x ⊗ y)
  ι :=
    { app := fun j => (η (D.obj j) G).app (x, y) ≫ (s.ι.app j).natTrans.app (x ⊗ y)
      naturality := by
        intro j j' u
        have h1 := day_η_whiskerRight (D.map u) G x y
        have h2 := congrArg (fun φ => φ.natTrans.app (x ⊗ y)) (s.w u)
        dsimp at h2 ⊢
        rw [Category.comp_id, ← reassoc_of% h1, h2] }

/-- The colimit cocone of the `D j x ⊗ G y`. -/
noncomputable def dayTensorRightPointwise (hc : IsColimit c) (x y : C) :
    IsColimit ((tensorRight (G.functor.obj y)).mapCocone ((dayEval k x).mapCocone c)) :=
  isColimitOfPreserves _ (isColimitOfPreserves _ hc)

/-- The map `c.pt x ⊗ G y ⟶ s.pt (x ⊗ y)` induced by a cocone `s` over the Day convolutions
`D j ⊗ G`. -/
noncomputable def dayTensorRightDescApp (hc : IsColimit c) (s : Cocone (D ⋙ tensorRight G))
    (x y : C) : c.pt.functor.obj x ⊗ G.functor.obj y ⟶ s.pt.functor.obj (x ⊗ y) :=
  (dayTensorRightPointwise G hc x y).desc (dayTensorRightCocone G s x y)

/-- The induced map restricts on `D j x ⊗ G y` to the leg of the cocone `s`. -/
theorem dayTensorRightDescApp_fac (hc : IsColimit c) (s : Cocone (D ⋙ tensorRight G)) (x y : C)
    (j : J) :
    (c.ι.app j).natTrans.app x ▷ G.functor.obj y ≫ dayTensorRightDescApp G hc s x y =
      (η (D.obj j) G).app (x, y) ≫ (s.ι.app j).natTrans.app (x ⊗ y) :=
  (dayTensorRightPointwise G hc x y).fac (dayTensorRightCocone G s x y) j

/-- Maps out of `c.pt x ⊗ G y` that agree on every `D j x ⊗ G y` are equal. -/
theorem dayTensorRightPointwise_hom_ext (hc : IsColimit c) {x y : C} {Z : ModuleCat.{u} k}
    {a b : c.pt.functor.obj x ⊗ G.functor.obj y ⟶ Z}
    (h : ∀ j, (c.ι.app j).natTrans.app x ▷ G.functor.obj y ≫ a =
      (c.ι.app j).natTrans.app x ▷ G.functor.obj y ≫ b) : a = b :=
  (dayTensorRightPointwise G hc x y).hom_ext h

/-- The natural family `c.pt x ⊗ G y ⟶ s.pt (x ⊗ y)` induced by a cocone `s` over the Day
convolutions `D j ⊗ G`. -/
noncomputable def dayTensorRightDescNatTrans (hc : IsColimit c) (s : Cocone (D ⋙ tensorRight G)) :
    c.pt.functor ⊠ G.functor ⟶ tensor C ⋙ s.pt.functor where
  app p := dayTensorRightDescApp G hc s p.1 p.2
  naturality := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨f, g⟩
    apply dayTensorRightPointwise_hom_ext G hc
    intro j
    have h1 := dayTensorRightDescApp_fac G hc s x y j
    have h2 := dayTensorRightDescApp_fac G hc s x' y' j
    have h3 := (s.ι.app j).natTrans.naturality (f ⊗ₘ g)
    have h4 := (η (D.obj j) G).naturality ((f, g) : (x, y) ⟶ (x', y'))
    have h5 := (c.ι.app j).natTrans.naturality f
    dsimp at h3 h4 h5 ⊢
    rw [reassoc_of% h1, ← h3, ← reassoc_of% h4, ← h2]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, ← h5, comp_whiskerRight_assoc, ← whisker_exchange_assoc]

/-- Day convolution with a fixed functor on the right preserves the colimit of `D`. -/
noncomputable def isColimitDayTensorRightMapCocone (hc : IsColimit c) :
    IsColimit ((tensorRight G).mapCocone c) where
  desc s := tensorDesc (dayTensorRightDescNatTrans G hc s)
  fac s j := by
    apply tensor_hom_ext
    intro x y
    have h1 := day_η_whiskerRight (c.ι.app j) G x y
    have h2 := η_comp_tensorDesc_app (dayTensorRightDescNatTrans G hc s) x y
    have h3 := dayTensorRightDescApp_fac G hc s x y j
    dsimp at h1 h2 h3 ⊢
    rw [reassoc_of% h1, h2]
    exact h3
  uniq s m hm := by
    apply tensor_hom_ext
    intro x y
    rw [η_comp_tensorDesc_app]
    apply dayTensorRightPointwise_hom_ext G hc
    intro j
    have h1 := day_η_whiskerRight (c.ι.app j) G x y
    have h3 := dayTensorRightDescApp_fac G hc s x y j
    have h4 := congrArg (fun φ => φ.natTrans.app (x ⊗ y)) (hm j)
    dsimp at h1 h3 h4 ⊢
    rw [← reassoc_of% h1, h4]
    exact h3.symm

/-- Day convolution with a fixed functor on the right preserves small colimits. -/
theorem preservesColimitsOfSize_tensorRight_day :
    PreservesColimitsOfSize.{u, u} (tensorRight G) :=
  ⟨fun {_} _ => ⟨fun {_} => ⟨fun {_} hc => ⟨isColimitDayTensorRightMapCocone G hc⟩⟩⟩⟩

end Cocontinuity

end PrTensorLemmas
