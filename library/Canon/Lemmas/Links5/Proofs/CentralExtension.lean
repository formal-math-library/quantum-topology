/-
Central structures of extensions and their extension data are the ones of the proofs.
-/
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionModel
import Canon.Published5.CentralExtension

/-!
# Extensions of braided categories with a central structure

A central structure on the embedding of a braided category `C` in an extension gives isomorphisms
`ι c ⊗ x ≅ x ⊗ ι c`. In the proofs these are half-braidings of all objects with the objects of the
trivial component.

* `Links5.ofRelative`, `Links5.toRelative`: either kind of structure gives the other, with the same
  isomorphisms (`Links5.halfBraiding_ofRelative`, `Links5.move_toRelative`).
* `Links5.extensionData_product`, `Links5.extensionData_assoc`: the extension data made from them
  are the same.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Published5

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

namespace Links5

universe w t

/-- A right linear structure is determined by its lineators. -/
theorem rightLinearOfLineator_congr {A M N : Type*} [Category A] [MonoidalCategory A] [Category M]
    [Category N] [MonoidalRightAction A M] [MonoidalRightAction A N] {F : M ⥤ N}
    {e e' : ∀ (m : M) (c : A), F.obj (m ⊙ᵣ c) ≅ F.obj m ⊙ᵣ c} (h : e = e')
    (h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄') :
    rightLinearOfLineator F e h₁ h₂ h₃ h₄ = rightLinearOfLineator F e' h₁' h₂' h₃' h₄' := by
  subst h
  rfl

/-- A product of module categories is determined by the balanced functor and its left lineators. -/
theorem productOfPreComposite_congr {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
    [BraidedCategory C.carrier] {M N P : SemisimpleModuleCat k C}
    {q q' : SemisimpleModuleCat.PreComposite M N P} (h : q = q')
    (hq : IsRelativeDeligneProduct k q.functor) (hq' : IsRelativeDeligneProduct k q'.functor) :
    FurtherTheory.PicardClosure.productOfPreComposite q hq =
      FurtherTheory.PicardClosure.productOfPreComposite q' hq' := by
  subst h
  rfl

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G} [BraidedCategory C.carrier]

section OfRelative

variable (κ : E.CentralStructure)

theorem ε_move (x : E.total.carrier) : ε E.incl ▷ x ≫ (κ.move (𝟙_ C.carrier) x).hom =
    ((λ_ x).hom ≫ (ρ_ x).inv) ≫ x ◁ ε E.incl := by
  rw [← cancel_epi (η E.incl ▷ x), ← cancel_mono (x ◁ η E.incl ≫ (ρ_ x).hom)]
  simp only [Category.assoc]
  rw [κ.move_unit, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight,
    Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.ε_η]
  simp

theorem μ_move (c d : C.carrier) (x : E.total.carrier) :
    μ E.incl c d ▷ x ≫ (κ.move (c ⊗ d) x).hom =
      ((α_ (E.incl.obj c) (E.incl.obj d) x).hom ≫ E.incl.obj c ◁ (κ.move d x).hom ≫
        (α_ (E.incl.obj c) x (E.incl.obj d)).inv ≫ (κ.move c x).hom ▷ E.incl.obj d ≫
          (α_ x (E.incl.obj c) (E.incl.obj d)).hom) ≫ x ◁ μ E.incl c d := by
  rw [← cancel_epi (δ E.incl c d ▷ x), ← cancel_mono (x ◁ δ E.incl c d ≫ (α_ x _ _).inv)]
  simp only [Category.assoc]
  rw [κ.move_tensorObj, ← comp_whiskerRight_assoc, Functor.Monoidal.δ_μ, id_whiskerRight,
    Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ]
  simp

theorem μ_map_braiding (c d : C.carrier) : μ E.incl c d ≫ E.incl.map (β_ c d).hom =
    (κ.move c (E.incl.obj d)).hom ≫ μ E.incl d c := by
  rw [κ.move_incl, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]

/-- The half-braiding of the image of an object of `C`. -/
def imageHalfBraiding (c : C.carrier) : HalfBraiding (E.incl.obj c) where
  β x := κ.move c x
  monoidal x y := κ.move_tensor c x y
  naturality f := κ.move_naturality_right c f

/-- Half-braidings with the trivial component as a central functor. -/
def centralFunctor : BraidedCategory.CentralFunctor C.carrier E.total.carrier where
  toCenter := Center.liftFunctor E.incl (imageHalfBraiding κ) fun f x =>
    κ.move_naturality_left f x
  braided := Center.liftFunctorBraided E.incl (imageHalfBraiding κ) _ (ε_move κ) (μ_move κ)
    (μ_map_braiding κ)

attribute [local instance] BraidedCategory.CentralFunctor.braided

/-- The functor underlying the central functor. -/
def forgetIso : (centralFunctor κ).toCenter ⋙ Center.forget E.total.carrier ≅ E.incl :=
  Iso.refl _

theorem isMonoidal_forgetIso : NatTrans.IsMonoidal (forgetIso κ).hom where
  unit := (Category.comp_id _).trans (Category.id_comp _)
  tensor c d := (Category.comp_id _).trans ((Category.id_comp _).trans
    ((congrArg (· ≫ μ E.incl c d) (id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)

/-- Half-braidings with the trivial component as a central structure. -/
def ofRelative : CentralStructure E.incl where
  centralFunctor := centralFunctor κ
  iso := forgetIso κ
  isMonoidal_iso := isMonoidal_forgetIso κ

theorem halfBraiding_ofRelative (c : C.carrier) (x : E.total.carrier) :
    (ofRelative κ).halfBraiding c x = κ.move c x := by
  ext
  change 𝟙 (E.incl.obj c) ▷ x ≫ (κ.move c x).hom ≫ x ◁ 𝟙 (E.incl.obj c) = _
  simp

end OfRelative

section ToRelative

variable (s : CentralStructure E.incl)

omit [BraidedCategory C.carrier] in
theorem incl_map_surjective {c d : C.carrier} (f : E.incl.obj c ⟶ E.incl.obj d) :
    ∃ g, E.incl.map g = f :=
  have := E.ι_isEquivalence
  E.incl.map_surjective f

/-- An object of the trivial component is the image of an object of `C`. -/
def trivialIso {x : E.total.carrier} (hx : E.grading.component 1 x) :
    haveI := E.ι_isEquivalence
    E.incl.obj (E.ι.objPreimage ⟨x, hx⟩) ≅ x :=
  haveI := E.ι_isEquivalence
  (E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso ⟨x, hx⟩)

/-- The exchange of an object with one of the trivial component. -/
def trivialExchange (x : E.total.carrier) {y : E.total.carrier} (hy : E.grading.component 1 y) :
    x ⊗ y ≅ y ⊗ x :=
  whiskerLeftIso x (trivialIso hy).symm ≪≫ (s.halfBraiding _ x).symm ≪≫
    whiskerRightIso (trivialIso hy) x

theorem halfBraiding_inv_naturality {c d : C.carrier} (g : c ⟶ d) (x : E.total.carrier) :
    x ◁ E.incl.map g ≫ (s.halfBraiding d x).inv = (s.halfBraiding c x).inv ≫ E.incl.map g ▷ x := by
  rw [Iso.comp_inv_eq, Category.assoc, s.halfBraiding_naturality_left, Iso.inv_hom_id_assoc]

/-- The exchange is determined by the half-braidings. -/
theorem trivialExchange_comp (x : E.total.carrier) {y : E.total.carrier}
    (hy : E.grading.component 1 y) {c : C.carrier} (f : E.incl.obj c ⟶ y) :
    x ◁ f ≫ (trivialExchange s x hy).hom = (s.halfBraiding c x).inv ≫ f ▷ x := by
  obtain ⟨g, hg⟩ := incl_map_surjective (f ≫ (trivialIso hy).inv)
  have hf : f = E.incl.map g ≫ (trivialIso hy).hom := by
    rw [hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : (trivialExchange s x hy).hom = x ◁ (trivialIso hy).inv ≫ (s.halfBraiding _ x).inv ≫
      (trivialIso hy).hom ▷ x := rfl
  rw [h, ← MonoidalCategory.whiskerLeft_comp_assoc, ← hg, ← Category.assoc,
    halfBraiding_inv_naturality, Category.assoc, ← comp_whiskerRight, ← hf]

theorem halfBraiding_inv_tensor (c d : C.carrier) (x : E.total.carrier) :
    (s.halfBraiding (c ⊗ d) x).inv ≫ δ E.incl c d ▷ x =
      x ◁ δ E.incl c d ≫ (α_ _ _ _).inv ≫ (s.halfBraiding c x).inv ▷ E.incl.obj d ≫
        (α_ _ _ _).hom ≫ E.incl.obj c ◁ (s.halfBraiding d x).inv ≫ (α_ _ _ _).inv := by
  rw [Iso.inv_comp_eq, ← cancel_epi (μ E.incl c d ▷ x), s.μ_halfBraiding_assoc,
    ← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ]
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Iso.hom_inv_id_assoc]
  simp

omit [BraidedCategory C.carrier] in
/-- Exchanges with two objects, one after the other, carried along morphisms. -/
theorem exchange_tensorHom {x y z a b : E.total.carrier} (i : a ⟶ y) (j : b ⟶ z)
    {A : x ⊗ a ⟶ a ⊗ x} {A' : x ⊗ y ⟶ y ⊗ x} (hA : x ◁ i ≫ A' = A ≫ i ▷ x)
    {B : x ⊗ b ⟶ b ⊗ x} {B' : x ⊗ z ⟶ z ⊗ x} (hB : x ◁ j ≫ B' = B ≫ j ▷ x) :
    x ◁ (i ⊗ₘ j) ≫ (α_ x y z).inv ≫ A' ▷ z ≫ (α_ y x z).hom ≫ y ◁ B' ≫ (α_ y z x).inv =
      ((α_ x a b).inv ≫ A ▷ b ≫ (α_ a x b).hom ≫ a ◁ B ≫ (α_ a b x).inv) ≫ (i ⊗ₘ j) ▷ x := by
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight,
    Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hA,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc y, hB]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp

/-- A central structure as half-braidings with the trivial component. -/
def toRelative : E.CentralStructure where
  σ x :=
    { β := fun _ hy => trivialExchange s x hy
      monoidal := fun y z hy hz h => by
        rw [← cancel_epi (x ◁ (δ E.incl _ _ ≫ ((trivialIso hy).hom ⊗ₘ (trivialIso hz).hom))),
          trivialExchange_comp, comp_whiskerRight, ← Category.assoc, halfBraiding_inv_tensor,
          MonoidalCategory.whiskerLeft_comp, Category.assoc (x ◁ _) (x ◁ _), exchange_tensorHom _ _
            (trivialExchange_comp s x hy _) (trivialExchange_comp s x hz _), Category.assoc]
      naturality := fun {y z} hy hz f => by
        rw [← cancel_epi (x ◁ (trivialIso hy).hom), ← MonoidalCategory.whiskerLeft_comp_assoc,
          trivialExchange_comp, ← Category.assoc, trivialExchange_comp, Category.assoc,
          comp_whiskerRight] }
  naturality {x x'} f y hy := by
    change f ▷ y ≫ (trivialExchange s x' hy).hom = (trivialExchange s x hy).hom ≫ y ◁ f
    rw [← cancel_epi (x ◁ (trivialIso hy).hom), whisker_exchange_assoc, trivialExchange_comp,
      ← Category.assoc (x ◁ _), trivialExchange_comp, Category.assoc, ← whisker_exchange,
      Iso.eq_inv_comp, ← s.halfBraiding_naturality_right_assoc]
    simp
  tensor x x' y hy := by
    change (trivialExchange s (x ⊗ x') hy).hom = (α_ _ _ _).hom ≫
      x ◁ (trivialExchange s x' hy).hom ≫ (α_ _ _ _).inv ≫ (trivialExchange s x hy).hom ▷ x' ≫
        (α_ _ _ _).hom
    have h := trivialExchange_comp s x hy (trivialIso hy).hom
    have h' := trivialExchange_comp s x' hy (trivialIso hy).hom
    rw [← cancel_epi ((x ⊗ x') ◁ (trivialIso hy).hom), trivialExchange_comp,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc x, h',
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, h, Iso.inv_comp_eq, s.halfBraiding_tensor]
    simp
  braiding a b := by
    have h := trivialExchange_comp s (E.incl.obj a) (E.incl_obj_mem b) (𝟙 _)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id] at h
    refine h.trans (Iso.inv_ext ?_)
    rw [s.halfBraiding_obj]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ]

theorem move_toRelative (c : C.carrier) (x : E.total.carrier) :
    (toRelative s).move c x = s.halfBraiding c x := by
  have h := trivialExchange_comp s x (E.incl_obj_mem c) (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id] at h
  exact Iso.symm_eq_iff.1 (Iso.ext h)

end ToRelative

section Product

variable {κ : E.CentralStructure} {s : CentralStructure E.incl}
  (h : ∀ c x, κ.move c x = s.halfBraiding c x) {f g m : G}

include h in
theorem toComponentRightLinear_eq (g : G) :
    κ.toComponentRightLinear g = s.toComponentRightLinear g :=
  rightLinearOfLineator_congr (M := (moduleComponent E g).revBimod.carrier)
    (N := (E.component g).carrier) (F := CentralStructure.toComponentFunctor E g)
    (funext fun (x : (E.grading.component g).FullSubcategory) =>
      funext fun c => congrArg (ObjectProperty.isoMk _) (h c x.obj)) _ _ _ _ _ _ _
          fun (x : (E.grading.component g).FullSubcategory) =>
            ObjectProperty.hom_ext _ (s.halfBraiding_unit x.obj)

include h in
theorem balanced_eq (p : f * g = m) : κ.balanced p = s.centralBalanced p :=
  congrArg (fun i : (CentralStructure.toComponentFunctor E f).RightLinear C.carrier => letI := i
    (E.tensorBalanced p).restrictFirst (CentralStructure.toComponentFunctor E f)
      isRightExactLinear_id)
      (toComponentRightLinear_eq h f)

include h in
theorem preComposite_eq (p : f * g = m) : κ.preComposite p = s.centralPreComposite p :=
  (@SemisimpleModuleCat.PreComposite.mk.injEq k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _
    _ _).mpr ⟨balanced_eq h p, HEq.rfl⟩

include h in
theorem product_eq (p : f * g = m) : κ.product p = s.componentProduct p :=
  congrArg Subtype.val (@productOfPreComposite_congr k _ C (reverseBraiding C.carrier) _ _ _ _ _
    (preComposite_eq h p) (κ.isRelativeDeligneProduct_balanced p)
      (s.isRelativeDeligneProduct_centralBalanced p))

variable {l a b n : G}

theorem assocIso_eq (p : f * g = a) (q : g * l = b) (p' : a * l = n) (q' : f * b = n)
    (x : (E.grading.component f).FullSubcategory) (y : (E.grading.component g).FullSubcategory)
    (z : (E.grading.component l).FullSubcategory) :
    ((GradedExtension.Comparison.assocIso (κ.comparison p) (κ.comparison p') (κ.comparison q)
      (κ.comparison q')).iso x y z).hom = ((s.componentAssoc p p' q q').iso x y z).hom :=
  ObjectProperty.hom_ext _ (by
    have h := GradedExtension.Comparison.map_assocMap (κ.comparison p) (κ.comparison p')
      (κ.comparison q) (κ.comparison q') x y z
    change _ ≫ 𝟙 (x.obj ⊗ y.obj ⊗ z.obj) ≫ x.obj ◁ 𝟙 (y.obj ⊗ z.obj) =
      𝟙 ((x.obj ⊗ y.obj) ⊗ z.obj) ≫ 𝟙 (x.obj ⊗ y.obj) ▷ z.obj ≫ (α_ x.obj y.obj z.obj).hom at h
    rw [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
      Category.id_comp] at h
    exact (Category.comp_id _).symm.trans h)

end Product

section ExtensionData

variable {H : Type w} [Group H] {E : GradedExtension C H} {κ : E.CentralStructure}
  {s : CentralStructure E.incl} [IsSemisimple C.carrier]

/-- **The extension data of a central extension are the gluing data of the proofs**: the components
are the same, and so are the products. -/
theorem extensionData_product (h : ∀ c x, κ.move c x = s.halfBraiding c x) {f g m : H}
    (p : f * g = m) : s.extensionData.product p = κ.gluingData.product p :=
  (product_eq h p).symm

/-- The associativity isomorphisms are the same as well. -/
theorem extensionData_assoc {f g l a b n : H} (p : f * g = a) (q : g * l = b) (p' : a * l = n)
    (q' : f * b = n) (x : (E.grading.component f).FullSubcategory)
    (y : (E.grading.component g).FullSubcategory) (z : (E.grading.component l).FullSubcategory) :
    ((s.extensionData.assoc p p' q q').iso x y z).hom =
      ((κ.gluingData.assoc p q p' q').iso x y z).hom :=
  ObjectProperty.hom_ext _ (congrArg (fun t => t.hom)
    (assocIso_eq (κ := κ) (s := s) p q p' q' x y z)).symm

end ExtensionData

end Links5
