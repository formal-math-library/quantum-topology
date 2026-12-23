import Canon.Lemmas.MainEquivalence.Kernels.LargestParts
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Products of maps between values of composites and opposites

Let the maps between values of `K` have products.  Then those between the values of `K` at the
values of a monoidal functor have products, and so have the opposite maps.

## Main definitions

* `CategoryTheory.ValueTensor.comap`, `CategoryTheory.ValueTensor.CrossTensor.comap`
* `CategoryTheory.ValueTensor.op`, `CategoryTheory.ValueTensor.Comparison.op`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.ValueTensor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]

/-- The products of the maps between values of a monoidal functor. -/
def ofMonoidal [MonoidalCategory D] (G : C ⥤ D) [G.Monoidal] : ValueTensor G where
  tensor f g := δ G _ _ ≫ (f ⊗ₘ g) ≫ μ G _ _
  tensor_map a b := by simp
  tensor_comp f g f' g' := by simp
  associator_natural {A B A' B' A'' B''} f g h := by
    have h₁ : (δ G A A' ≫ (f ⊗ₘ g) ≫ μ G B B') ⊗ₘ h =
        δ G A A' ▷ _ ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ μ G B B' ▷ _ := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    have h₂ : f ⊗ₘ (δ G A' A'' ≫ (g ⊗ₘ h) ≫ μ G B' B'') =
        _ ◁ δ G A' A'' ≫ (f ⊗ₘ g ⊗ₘ h) ≫ _ ◁ μ G B' B'' := by
      rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        Category.comp_id, Category.id_comp]
    simp only [h₁, h₂, Category.assoc, Functor.LaxMonoidal.associativity]
    rw [associator_naturality_assoc, Functor.OplaxMonoidal.associativity_assoc]
  leftUnitor_natural {A B} f := by
    rw [Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor, id_tensorHom]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
  rightUnitor_natural {A B} f := by
    rw [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_rightUnitor, tensorHom_id]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]

variable {K : C ⥤ D} (m : ValueTensor K)

section Composites

variable {C' : Type*} [Category* C'] [MonoidalCategory C'] (V : C' ⥤ C) [V.Monoidal]

/-- **The products of the maps between values of a composite.** -/
def comap : ValueTensor (V ⋙ K) :=
  let t := ofMonoidal (V ⋙ m.toValues)
  { tensor := t.tensor
    tensor_map := t.tensor_map
    tensor_comp := t.tensor_comp
    associator_natural := t.associator_natural
    leftUnitor_natural := t.leftUnitor_natural
    rightUnitor_natural := t.rightUnitor_natural }

theorem comap_tensor {A B A' B' : C'} (f : K.obj (V.obj A) ⟶ K.obj (V.obj B))
    (g : K.obj (V.obj A') ⟶ K.obj (V.obj B')) : (m.comap V).tensor f g =
      K.map (δ V A A') ≫ m.tensor f g ≫ K.map (μ V B B') := by
  have h₁ : δ (V ⋙ m.toValues) A A' = m.toValues.map (δ V A A') := Category.comp_id _
  have h₂ : μ (V ⋙ m.toValues) B B' = m.toValues.map (μ V B B') := Category.id_comp _
  exact congrArg₂ (fun x y => x ≫ m.tensor f g ≫ y) h₁ h₂

variable {𝒱 𝒱' : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒱'] [MonoidalCategory 𝒱']
  {K' : 𝒱 ⥤ D} {m} (p : m.CrossTensor K') (W : 𝒱' ⥤ 𝒱) [W.Monoidal]

/-- The products of the maps from values of a composite to values of another one. -/
def CrossTensor.comap : (m.comap V).CrossTensor (W ⋙ K') where
  tensor f g := K.map (δ V _ _) ≫ p.tensor f g ≫ K'.map (μ W _ _)
  comp_tensor f g f' g' := by
    rw [comap_tensor, ← p.comp_tensor f g f' g']
    simp only [Category.assoc]
    rw [← K.map_comp_assoc (μ V _ _), Functor.Monoidal.μ_δ, K.map_id, Category.id_comp]
  tensor_comp_map {_ _ V₁ V₂ V₁' V₂'} f g v w := by
    refine Eq.trans ?_ (congrArg (fun x => K.map (δ V _ _) ≫ x ≫ K'.map (μ W V₁' V₂'))
      (p.tensor_comp_map f g (W.map v) (W.map w)))
    simp only [Category.assoc]
    rw [← K'.map_comp, μ_natural, K'.map_comp]
    rfl
  assoc {A B E V₁ V₂ V₃} f g h := by
    have h₁ : p.tensor (K.map (δ V A B) ≫ p.tensor f g ≫ K'.map (μ W V₁ V₂)) h =
        K.map (δ V A B ▷ _) ≫ p.tensor (p.tensor f g) h ≫ K'.map (μ W V₁ V₂ ▷ _) := by
      rw [← tensorHom_id, ← tensorHom_id, p.tensor_comp_map, ← m.tensor_map, p.comp_tensor,
        K.map_id, K'.map_id, Category.comp_id, Category.id_comp]
    have h₂ : p.tensor f (K.map (δ V B E) ≫ p.tensor g h ≫ K'.map (μ W V₂ V₃)) =
        K.map (_ ◁ δ V B E) ≫ p.tensor f (p.tensor g h) ≫ K'.map (_ ◁ μ W V₂ V₃) := by
      rw [← id_tensorHom, ← id_tensorHom, p.tensor_comp_map, ← m.tensor_map, p.comp_tensor,
        K.map_id, K'.map_id, Category.comp_id, Category.id_comp]
    change (_ ≫ p.tensor (_ ≫ _ ≫ _) _ ≫ _) ≫ K'.map (W.map _) =
      K.map (V.map _) ≫ _ ≫ p.tensor _ (_ ≫ _ ≫ _) ≫ _
    rw [h₁, h₂]
    simp only [Category.assoc, ← K'.map_comp, Functor.LaxMonoidal.associativity]
    rw [K'.map_comp, reassoc_of% p.assoc, ← K.map_comp_assoc, ← K.map_comp_assoc,
      ← K.map_comp_assoc, ← K.map_comp_assoc, Category.assoc, Functor.OplaxMonoidal.associativity,
      Category.assoc]

end Composites

section Opposites

variable {K : Cᵒᵖ ⥤ D} (m : ValueTensor K)

/-- **The products of the opposite maps.** -/
def op : ValueTensor K.rightOp where
  tensor f g := (m.tensor f.unop g.unop).op
  tensor_map a b := congrArg Quiver.Hom.op (m.tensor_map a.op b.op)
  tensor_comp f g f' g' := congrArg Quiver.Hom.op (m.tensor_comp f'.unop g'.unop f.unop g.unop)
  associator_natural f g h := congrArg Quiver.Hom.op (CommSq.vert_inv
    (g := K.mapIso (α_ _ _ _)) (h := K.mapIso (α_ _ _ _))
      ⟨m.associator_natural f.unop g.unop h.unop⟩).w.symm
  leftUnitor_natural f := congrArg Quiver.Hom.op (CommSq.vert_inv (g := K.mapIso (λ_ _))
    (h := K.mapIso (λ_ _)) ⟨m.leftUnitor_natural f.unop⟩).w.symm
  rightUnitor_natural f := congrArg Quiver.Hom.op (CommSq.vert_inv (g := K.mapIso (ρ_ _))
    (h := K.mapIso (ρ_ _)) ⟨m.rightUnitor_natural f.unop⟩).w.symm

variable {m} {𝒱 : Type u₃} [Category.{v₃} 𝒱] [MonoidalCategory 𝒱] {K' : 𝒱ᵒᵖ ⥤ D}

/-- The products of the opposites of isomorphisms. -/
def Comparison.op (p : m.Comparison K') : m.op.Comparison K'.rightOp where
  tensor f g := (p.tensor f.unop.symm g.unop.symm).symm.op
  natural {_ _ _ _ _ _ _ _ f g f' g' x y v w} h h' := by
    have key {A A' : C} {V V' : 𝒱} {f : K.rightOp.obj A ≅ K'.rightOp.obj V}
        {f' : K.rightOp.obj A' ≅ K'.rightOp.obj V'} {x : K.rightOp.obj A ⟶ K.rightOp.obj A'}
        {v : V ⟶ V'} (h : x ≫ f'.hom = f.hom ≫ K'.rightOp.map v) :
        x.unop ≫ f.unop.symm.hom = f'.unop.symm.hom ≫ K'.map v.op :=
      (CommSq.horiz_inv (f := f'.unop) (i := f.unop) ⟨congrArg Quiver.Hom.unop h⟩).w.symm
    exact congrArg Quiver.Hom.op (CommSq.horiz_inv (f := p.tensor f'.unop.symm g'.unop.symm)
      (i := p.tensor f.unop.symm g.unop.symm) ⟨(p.natural (key h) (key h')).symm⟩).w
  assoc f g h :=
    have e : p.tensor (p.tensor f.unop.symm g.unop.symm) h.unop.symm ≪≫ K'.mapIso (α_ _ _ _) =
        K.mapIso (α_ _ _ _) ≪≫ p.tensor f.unop.symm (p.tensor g.unop.symm h.unop.symm) :=
      Iso.ext (p.assoc _ _ _)
    congrArg Quiver.Hom.op (congrArg Iso.inv e)

end Opposites

end CategoryTheory.ValueTensor
