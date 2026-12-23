import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Copower
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Level

/-!
# Comparisons of copowers

Any two copowers by the same space agree, a copower by a tensor product is an iterated one, and a
bilinear bifunctor carries two copowers to a copower by the tensor product. Each comparison is the
one respecting the universal families, so equations between composites of comparisons are checked
on those families; `Canon.IsSpanningFamily` is the notion used to cancel them under bifunctors.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

/-- A family of morphisms into an object spans it if the identity is a sum of composites through
the members. -/
def IsSpanningFamily {C : Type u} [Category.{v} C] [Preadditive C] {I : Type*} {X Z : C}
    (j : I → (X ⟶ Z)) : Prop :=
  ∃ (n : ℕ) (i : Fin n → I) (p : Fin n → (Z ⟶ X)), ∑ s, p s ≫ j (i s) = 𝟙 Z

namespace IsSpanningFamily

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Morphisms out of a spanned object are known on the family. -/
theorem hom_ext {I : Type*} {X Z Y : C} {j : I → (X ⟶ Z)} (hj : IsSpanningFamily j) {g g' : Z ⟶ Y}
    (h : ∀ i, j i ≫ g = j i ≫ g') : g = g' := by
  obtain ⟨n, i, p, hp⟩ := hj
  rw [← Category.id_comp g, ← Category.id_comp g', ← hp, Preadditive.sum_comp,
    Preadditive.sum_comp]
  simp only [Category.assoc, h]

/-- An identity spans. -/
theorem id (X : C) : IsSpanningFamily fun _ : Unit ↦ 𝟙 X :=
  ⟨1, fun _ ↦ (), fun _ ↦ 𝟙 X, by simp⟩

variable {D : Type u} [Category.{v} D] [Preadditive D]
  {E : Type u} [Category.{v} E] [Preadditive E]

/-- A biadditive bifunctor preserves spanning families. -/
theorem bimap (Φ : C ⥤ D ⥤ E) (hl : ∀ X, (Φ.obj X).Additive) (hr : ∀ Y, (Φ.flip.obj Y).Additive)
    {I J : Type*} {X Z : C} {j : I → (X ⟶ Z)} (hj : IsSpanningFamily j) {Y W : D} {l : J → (Y ⟶ W)}
    (hl' : IsSpanningFamily l) : IsSpanningFamily fun i : I × J ↦
        Canon.bimap Φ (j i.1) (l i.2) := by
  obtain ⟨n, i, p, hp⟩ := hj
  obtain ⟨m, i', q, hq⟩ := hl'
  refine ⟨n * m, fun s ↦ (i (finProdFinEquiv.symm s).1, i' (finProdFinEquiv.symm s).2),
    fun s ↦ Canon.bimap Φ (p (finProdFinEquiv.symm s).1) (q (finProdFinEquiv.symm s).2), ?_⟩
  simp only [bimap_comp]
  rw [finProdFinEquiv.symm.sum_comp fun t : Fin n × Fin m ↦
    Canon.bimap Φ (p t.1 ≫ j (i t.1)) (q t.2 ≫ l (i' t.2)), Fintype.sum_prod_type]
  simp only [Canon.bimap]
  have := hl Z
  have := hr W
  simp only [← Preadditive.comp_sum, ← Functor.map_sum, hq, CategoryTheory.Functor.map_id,
    Category.comp_id]
  calc ∑ s, (Φ.map (p s ≫ j (i s))).app W
      = ∑ s, (Φ.flip.obj W).map (p s ≫ j (i s)) := rfl
    _ = 𝟙 _ := by rw [← Functor.map_sum, hp]; exact (Φ.flip.obj W).map_id Z

end IsSpanningFamily

namespace UnitVect.Copower

variable {k : Type w} [Field k]
  {C : Type w} [Category.{w} C] [Abelian C] [Linear k C]
  {D : Type w} [Category.{w} D] [Abelian D] [Linear k D]
  {E : Type w} [Category.{w} E] [Abelian E] [Linear k E]

/-- The projections of a copower for a basis of the space. -/
def proj (c : Copower k C) (V : (code k).Obj) (X : C)
    (s : Fin (Module.finrank k (Elem V))) : c.obj V X ⟶ X :=
  c.desc ((LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X)) ∘ₗ
    (Module.finBasis k (Elem V)).coord s)

/-- A projection on a member of the family. -/
@[reassoc (attr := simp)]
theorem ι_proj (c : Copower k C) (V : (code k).Obj) (X : C) (v : Elem V)
    (s : Fin (Module.finrank k (Elem V))) :
    c.ι V X v ≫ c.proj V X s = (Module.finBasis k (Elem V)).repr v s • 𝟙 X := by
  simp [proj]

/-- The projections of a copower sum to its identity. -/
theorem sum_proj (c : Copower k C) (V : (code k).Obj) (X : C) :
    ∑ s, c.proj V X s ≫ c.ι V X (Module.finBasis k (Elem V) s) = 𝟙 _ :=
  c.hom_ext fun v ↦ by
    rw [Preadditive.comp_sum, Category.comp_id]
    simp only [ι_proj_assoc, Linear.smul_comp, Category.id_comp, ← map_smul, ← map_sum,
      Module.Basis.sum_repr]

/-- The family of a copower spans it. -/
theorem isSpanning (c : Copower k C) (V : (code k).Obj) (X : C) :
    IsSpanningFamily fun v : Elem V ↦ c.ι V X v :=
  ⟨_, _, _, c.sum_proj V X⟩

/-- The morphism out of a copower by a tensor product given by a bilinear family. -/
def desc₂ (c : Copower k C) {V W : (code k).Obj} {X Z : C}
    (l : Elem V →ₗ[k] Elem W →ₗ[k] (X ⟶ Z)) : c.obj (V ⊗ W) X ⟶ Z :=
  c.desc (TensorProduct.lift l ∘ₗ
    (LinearEquiv.ofBijective _ (bijective_pair V W)).symm.toLinearMap)

/-- The defining property of a morphism given by a bilinear family. -/
@[reassoc (attr := simp)]
theorem ι_pair_desc₂ (c : Copower k C) {V W : (code k).Obj} {X Z : C}
    (l : Elem V →ₗ[k] Elem W →ₗ[k] (X ⟶ Z)) (v : Elem V) (w : Elem W) :
    c.ι (V ⊗ W) X (pair v w) ≫ c.desc₂ l = l v w := by
  rw [desc₂, ι_desc, LinearMap.comp_apply]
  change TensorProduct.lift l ((LinearEquiv.ofBijective _ (bijective_pair V W)).symm
    (LinearEquiv.ofBijective _ (bijective_pair V W) (v ⊗ₜ w))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul]

/-- Morphisms out of a copower by a tensor product are known on products of elements. -/
theorem hom_ext₂ (c : Copower k C) {V W : (code k).Obj} {X Z : C}
    {g g' : c.obj (V ⊗ W) X ⟶ Z}
    (h : ∀ (v : Elem V) (w : Elem W),
      c.ι (V ⊗ W) X (pair v w) ≫ g = c.ι (V ⊗ W) X (pair v w) ≫ g') : g = g' := by
  refine c.hom_ext fun u ↦ ?_
  obtain ⟨t, rfl⟩ := (bijective_pair V W).2 u
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul x y => exact h x y

/-- Morphisms out of a copower by the unit are known on its identity. -/
theorem hom_ext_unit (c : Copower k C) {X Z : C} {g g' : c.obj (𝟙_ (code k).Obj) X ⟶ Z}
    (h : c.ι _ X (𝟙 _) ≫ g = c.ι _ X (𝟙 _) ≫ g') : g = g' := by
  refine c.hom_ext fun v ↦ ?_
  obtain ⟨r, rfl⟩ := bijective_smul_id.2 v
  simp [h]

/-- A member of the family followed by a map of both arguments. -/
@[reassoc (attr := simp)]
theorem ι_bimap (c : Copower k C) {V W : (code k).Obj} {X Y : C} (f : V ⟶ W) (g : X ⟶ Y)
    (v : Elem V) : c.ι V X v ≫ Canon.bimap c.act f g = g ≫ c.ι W Y (v ≫ f) := by
  rw [Canon.bimap, c.ι_left_assoc, c.ι_right]

/-- A member of the family followed by a map of both arguments, in the other order. -/
@[reassoc (attr := simp)]
theorem ι_bimap_flip (c : Copower k C) {V W : (code k).Obj} {X Y : C} (f : V ⟶ W) (g : X ⟶ Y)
    (v : Elem V) : c.ι V X v ≫ Canon.bimap c.act.flip g f = g ≫ c.ι W Y (v ≫ f) := by
  change c.ι V X v ≫ (c.act.obj V).map g ≫ (c.act.map f).app Y = _
  rw [c.ι_right_assoc, c.ι_left]

/-- The copower by the unit is the object itself. -/
def unitIso (c : Copower k C) (X : C) : c.obj (𝟙_ (code k).Obj) X ≅ X where
  hom := c.desc (LinearMap.toSpanSingleton k (X ⟶ X) (𝟙 X) ∘ₗ
    (unitScalar k (code k).Obj bijective_smul_id).toLinearMap)
  inv := c.ι _ X (𝟙 _)
  hom_inv_id := c.hom_ext fun v ↦ by
    conv_rhs => rw [← unitScalar_smul_id bijective_smul_id v]
    simp
  inv_hom_id := by
    obtain h : unitScalar k (code k).Obj bijective_smul_id (𝟙 _) = 1 :=
      bijective_smul_id.1 ((unitScalar_smul_id bijective_smul_id _).trans (one_smul k _).symm)
    simp [h]

/-- The copower by the unit on the identity element. -/
@[reassoc (attr := simp)]
theorem ι_unitIso_hom (c : Copower k C) (X : C) :
    c.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ (c.unitIso X).hom = 𝟙 X :=
  (c.unitIso X).inv_hom_id

/-- Any two copowers by a space agree. -/
def compareIso (c d : Copower k C) (V : (code k).Obj) (X : C) : c.obj V X ≅ d.obj V X where
  hom := c.desc (d.ι V X)
  inv := d.desc (c.ι V X)
  hom_inv_id := c.hom_ext fun v ↦ by simp
  inv_hom_id := d.hom_ext fun v ↦ by simp

/-- The comparison on a member of the family. -/
@[reassoc (attr := simp)]
theorem ι_compareIso_hom (c d : Copower k C) (V : (code k).Obj) (X : C) (v : Elem V) :
    c.ι V X v ≫ (c.compareIso d V X).hom = d.ι V X v :=
  c.ι_desc _ v

/-- A copower by a tensor product is an iterated copower. -/
def assocIso (c d e : Copower k C) (V W : (code k).Obj) (X : C) :
    c.obj (V ⊗ W) X ≅ d.obj V (e.obj W X) where
  hom := c.desc₂ (LinearMap.mk₂ k (fun v w ↦ e.ι W X w ≫ d.ι V _ v)
    (fun v v' w ↦ by simp) (fun r v w ↦ by simp) (fun v w w' ↦ by simp) (fun r v w ↦ by simp))
  inv := d.desc
    { toFun := fun v ↦ e.desc
        { toFun := fun w ↦ c.ι (V ⊗ W) X (pair v w)
          map_add' := fun w w' ↦ by simp
          map_smul' := fun r w ↦ by simp }
      map_add' := fun v v' ↦ e.hom_ext fun w ↦ by simp
      map_smul' := fun r v ↦ e.hom_ext fun w ↦ by simp }
  hom_inv_id := c.hom_ext₂ fun v w ↦ by simp
  inv_hom_id := d.hom_ext fun v ↦ by
    refine e.hom_ext fun w ↦ ?_
    simp

/-- The associator of copowers on the families. -/
@[reassoc (attr := simp)]
theorem ι_assocIso_hom (c d e : Copower k C) {V W : (code k).Obj} (X : C) (v : Elem V)
    (w : Elem W) :
    c.ι (V ⊗ W) X (pair v w) ≫ (assocIso c d e V W X).hom = e.ι W X w ≫ d.ι V _ v := by
  simp [assocIso]

/-- An iterated copower is a copower by the tensor product in the opposite order. -/
def revAssocIso (c d e : Copower k C) (V W : (code k).Obj) (X : C) :
    d.obj W (e.obj V X) ≅ c.obj (V ⊗ W) X :=
  (assocIso c d e W V X).symm ≪≫ (c.act.mapIso (β_ W V)).app X

/-- The reversing associator of copowers on the families. -/
@[reassoc (attr := simp)]
theorem ι_revAssocIso_hom (c d e : Copower k C) {V W : (code k).Obj} (X : C) (v : Elem V)
    (w : Elem W) :
    e.ι V X v ≫ d.ι W _ w ≫ (revAssocIso c d e V W X).hom = c.ι (V ⊗ W) X (pair v w) := by
  rw [← ι_assocIso_hom_assoc c d e]
  simp [revAssocIso, c.ι_left]

/-- Two iterated copowers commute. -/
def commIso (c d e f : Copower k C) (V W : (code k).Obj) (X : C) :
    d.obj W (e.obj V X) ≅ c.obj V (f.obj W X) :=
  revAssocIso c d e V W X ≪≫ assocIso c c f V W X

/-- The commutation of copowers on the families. -/
@[reassoc (attr := simp)]
theorem ι_commIso_hom (c d e f : Copower k C) {V W : (code k).Obj} (X : C) (v : Elem V)
    (w : Elem W) :
    e.ι V X v ≫ d.ι W _ w ≫ (commIso c d e f V W X).hom = f.ι W X w ≫ c.ι V _ v := by
  simp [commIso]

section Pair

variable (Φ : C ⥤ D ⥤ E) (hl : ∀ X, IsRightExactLinear k (Φ.obj X))
  (hr : ∀ Y, IsRightExactLinear k (Φ.flip.obj Y))

include hl hr in
/-- A linear bifunctor maps the members of two copowers bilinearly. -/
theorem bimap_bilinear (c : Copower k C) (d : Copower k D) (V W : (code k).Obj) (X : C) (Y : D) :
    ∃ l : Elem V →ₗ[k] Elem W →ₗ[k] ((Φ.obj X).obj Y ⟶ (Φ.obj (c.obj V X)).obj (d.obj W Y)),
      ∀ v w, l v w = Canon.bimap Φ (c.ι V X v) (d.ι W Y w) := by
  have := (hl (c.obj V X)).additive
  have := (hl (c.obj V X)).linear
  have := (hr Y).additive
  have := (hr Y).linear
  refine ⟨LinearMap.mk₂ k (fun v w ↦ Canon.bimap Φ (c.ι V X v) (d.ι W Y w))
    (fun v v' w ↦ ?_) (fun r v w ↦ ?_) (fun v w w' ↦ ?_) (fun r v w ↦ ?_), fun v w ↦ rfl⟩
  · change (Φ.flip.obj Y).map _ ≫ _ = (Φ.flip.obj Y).map _ ≫ _ + (Φ.flip.obj Y).map _ ≫ _
    rw [map_add, Functor.map_add, Preadditive.add_comp]
  · change (Φ.flip.obj Y).map _ ≫ _ = r • ((Φ.flip.obj Y).map _ ≫ _)
    rw [map_smul, Functor.map_smul, Linear.smul_comp]
  · simp [Canon.bimap, Functor.map_add]
  · simp [Canon.bimap, Functor.map_smul]

variable (c : Copower k C) (d : Copower k D) (e : Copower k E)

include hl hr in
/-- The forward map on the members of the families. -/
theorem bimap_ι_sum {V W : (code k).Obj} {X : C} {Y : D} (v : Elem V) (w : Elem W) :
    Canon.bimap Φ (c.ι V X v) (d.ι W Y w) ≫ (∑ s, ∑ t,
        Canon.bimap Φ (c.proj V X s) (d.proj W Y t) ≫
          e.ι _ _ (pair (Module.finBasis k (Elem V) s) (Module.finBasis k (Elem W) t))) =
      e.ι (V ⊗ W) _ (pair v w) := by
  have := (hl X).additive
  have := (hl X).linear
  have := (hr Y).additive
  have := (hr Y).linear
  have key : ∀ r r' : k, Canon.bimap Φ (r • 𝟙 X) (r' • 𝟙 Y) =
      (r * r') • 𝟙 ((Φ.obj X).obj Y) := fun r r' ↦ by
    change (Φ.flip.obj Y).map (r • 𝟙 X) ≫ (Φ.obj X).map (r' • 𝟙 Y) = _
    rw [Functor.map_smul, Functor.map_smul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul, smul_smul]
    exact congrArg ((r * r') • ·) (Category.id_comp _)
  simp only [Preadditive.comp_sum, bimap_comp_assoc, ι_proj, key, Linear.smul_comp,
    Category.id_comp]
  conv_rhs => rw [← (Module.finBasis k (Elem V)).sum_repr v,
    ← (Module.finBasis k (Elem W)).sum_repr w, ← pair_eq]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, pair_eq]
  exact Finset.sum_comm

/-- A linear bifunctor carries two copowers to the copower by the tensor product. -/
def pairIso (V W : (code k).Obj) (X : C) (Y : D) :
    (Φ.obj (c.obj V X)).obj (d.obj W Y) ≅ e.obj (V ⊗ W) ((Φ.obj X).obj Y) where
  hom := ∑ s, ∑ t, Canon.bimap Φ (c.proj V X s) (d.proj W Y t) ≫
    e.ι _ _ (pair (Module.finBasis k (Elem V) s) (Module.finBasis k (Elem W) t))
  inv := e.desc₂ (bimap_bilinear Φ hl hr c d V W X Y).choose
  hom_inv_id := by
    refine ((c.isSpanning V X).bimap Φ (fun X ↦ (hl X).additive) (fun Y ↦ (hr Y).additive)
      (d.isSpanning W Y)).hom_ext fun i ↦ ?_
    rw [← Category.assoc, bimap_ι_sum Φ hl hr c d e, ι_pair_desc₂,
      (bimap_bilinear Φ hl hr c d V W X Y).choose_spec, Category.comp_id]
  inv_hom_id := e.hom_ext₂ fun v w ↦ by
    rw [ι_pair_desc₂_assoc, (bimap_bilinear Φ hl hr c d V W X Y).choose_spec,
      bimap_ι_sum Φ hl hr c d e, Category.comp_id]

/-- The comparison for a bifunctor on the families. -/
@[reassoc (attr := simp)]
theorem bimap_ι_pairIso_hom {V W : (code k).Obj} {X : C} {Y : D} (v : Elem V) (w : Elem W) :
    Canon.bimap Φ (c.ι V X v) (d.ι W Y w) ≫ (pairIso Φ hl hr c d e V W X Y).hom =
      e.ι (V ⊗ W) _ (pair v w) :=
  bimap_ι_sum Φ hl hr c d e v w

end Pair

end UnitVect.Copower

end Canon

end
