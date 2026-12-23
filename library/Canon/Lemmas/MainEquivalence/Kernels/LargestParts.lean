import Canon.Lemmas.MainEquivalence.Kernels.ComparedValues

/-!
# Values with a largest part

Let `K` and `K'` be functors on monoidal categories `C` and `𝒱` to one category, such that the maps
between values of `K` and those from values of `K` to values of `K'` have products.  Let each value
`K' V` have a largest part, the value of `K` at an object `N V`, which is kept by maps and products.
Then the largest parts are a functor on `𝒱`, and isomorphisms to them have products.

## Main definitions and results

* `CategoryTheory.ValueTensor.CrossTensor`: products of maps from values of `K` to those of `K'`.
* `CategoryTheory.ValueTensor.LargestParts`: the largest parts, with their functor and
  `CategoryTheory.ValueTensor.LargestParts.comparison`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ValueTensor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  {𝒱 : Type u₃} [Category.{v₃} 𝒱] [MonoidalCategory 𝒱] {K : C ⥤ D}

/-- The products of two isomorphisms of values. -/
@[simps]
def tensorIso (m : ValueTensor K) {A B A' B' : C}
    (f : K.obj A ≅ K.obj B) (g : K.obj A' ≅ K.obj B') : K.obj (A ⊗ A') ≅ K.obj (B ⊗ B') where
  hom := m.tensor f.hom g.hom
  inv := m.tensor f.inv g.inv
  hom_inv_id := by rw [m.tensor_comp, f.hom_inv_id, g.hom_inv_id, m.tensor_id]
  inv_hom_id := by rw [m.tensor_comp, f.inv_hom_id, g.inv_hom_id, m.tensor_id]

/-- **Products of the maps from values of `K` to values of `K'`**, compatible with those of the maps
between values of `K`. -/
structure CrossTensor (m : ValueTensor K) (K' : 𝒱 ⥤ D) where
  /-- The product of two maps. -/
  tensor {A B : C} {V W : 𝒱} (f : K.obj A ⟶ K'.obj V) (g : K.obj B ⟶ K'.obj W) :
    K.obj (A ⊗ B) ⟶ K'.obj (V ⊗ W)
  comp_tensor {A B A' B' : C} {V W : 𝒱} (f : K.obj A ⟶ K.obj A') (g : K.obj B ⟶ K.obj B')
    (f' : K.obj A' ⟶ K'.obj V) (g' : K.obj B' ⟶ K'.obj W) :
    m.tensor f g ≫ tensor f' g' = tensor (f ≫ f') (g ≫ g')
  tensor_comp_map {A B : C} {V W V' W' : 𝒱} (f : K.obj A ⟶ K'.obj V) (g : K.obj B ⟶ K'.obj W)
    (v : V ⟶ V') (w : W ⟶ W') :
    tensor f g ≫ K'.map (v ⊗ₘ w) = tensor (f ≫ K'.map v) (g ≫ K'.map w)
  assoc {A B E : C} {V W Z : 𝒱} (f : K.obj A ⟶ K'.obj V) (g : K.obj B ⟶ K'.obj W)
    (h : K.obj E ⟶ K'.obj Z) : tensor (tensor f g) h ≫ K'.map (α_ V W Z).hom =
      K.map (α_ A B E).hom ≫ tensor f (tensor g h)

variable {m : ValueTensor K} {K' : 𝒱 ⥤ D}

/-- **Largest parts** of the values of `K'`, which are values of `K`.  Maps and products keep
them.  The fields say what the proofs use of such parts; that they are the largest is not among
them, so smaller parts that maps and products keep are allowed too. -/
structure LargestParts (p : m.CrossTensor K') where
  /-- The object whose value is the largest part. -/
  part : 𝒱 → C
  /-- The inclusion. -/
  incl (V : 𝒱) : K.obj (part V) ⟶ K'.obj V
  mono (V : 𝒱) : Mono (incl V)
  exists_map {V W : 𝒱} (v : V ⟶ W) : ∃ x, x ≫ incl W = incl V ≫ K'.map v
  exists_tensor (V W : 𝒱) : ∃ x : K.obj (part V ⊗ part W) ≅ K.obj (part (V ⊗ W)),
    x.hom ≫ incl (V ⊗ W) = p.tensor (incl V) (incl W)

namespace LargestParts

variable {p : m.CrossTensor K'} (t : LargestParts p)

instance (V : 𝒱) : Mono (t.incl V) := t.mono V

/-- **The functor of largest parts.** -/
noncomputable def functor : 𝒱 ⥤ D where
  obj V := K.obj (t.part V)
  map v := (t.exists_map v).choose
  map_id V := by
    rw [← cancel_mono (t.incl V), (t.exists_map (𝟙 V)).choose_spec]
    simp
  map_comp {U V W} v w := by
    rw [← cancel_mono (t.incl W), (t.exists_map (v ≫ w)).choose_spec, Category.assoc,
      (t.exists_map w).choose_spec, reassoc_of% (t.exists_map v).choose_spec, K'.map_comp]

/-- Their inclusions are natural. -/
@[simps]
noncomputable def inclusion : t.functor ⟶ K' where
  app := t.incl
  naturality _ _ v := (t.exists_map v).choose_spec

/-- The products of the largest parts. -/
noncomputable def tensorator (V W : 𝒱) :
    K.obj (t.part V ⊗ t.part W) ≅ K.obj (t.part (V ⊗ W)) :=
  (t.exists_tensor V W).choose

theorem tensorator_comp_incl (V W : 𝒱) :
    (t.tensorator V W).hom ≫ t.incl (V ⊗ W) = p.tensor (t.incl V) (t.incl W) :=
  (t.exists_tensor V W).choose_spec

/-- Products with the largest parts. -/
theorem tensor_comp_tensorator {A B : C} {V W : 𝒱} (f : K.obj A ⟶ K.obj (t.part V))
    (g : K.obj B ⟶ K.obj (t.part W)) : m.tensor f g ≫ (t.tensorator V W).hom ≫ t.incl (V ⊗ W) =
      p.tensor (f ≫ t.incl V) (g ≫ t.incl W) := by
  rw [tensorator_comp_incl, p.comp_tensor]

theorem tensorator_naturality {A B A' B' : C} {V W V' W' : 𝒱} {f : K.obj A ⟶ K.obj (t.part V)}
    {g : K.obj B ⟶ K.obj (t.part W)} {f' : K.obj A' ⟶ K.obj (t.part V')}
    {g' : K.obj B' ⟶ K.obj (t.part W')} {x : K.obj A ⟶ K.obj A'} {y : K.obj B ⟶ K.obj B'}
    {v : V ⟶ V'} {w : W ⟶ W'} (h : x ≫ f' = f ≫ (t.exists_map v).choose)
    (h' : y ≫ g' = g ≫ (t.exists_map w).choose) :
    m.tensor x y ≫ m.tensor f' g' ≫ (t.tensorator V' W').hom =
      (m.tensor f g ≫ (t.tensorator V W).hom) ≫ (t.exists_map (v ⊗ₘ w)).choose := by
  have h₁ := congrArg (· ≫ t.incl V') h
  have h₂ := congrArg (· ≫ t.incl W') h'
  simp only [Category.assoc, (t.exists_map _).choose_spec] at h₁ h₂
  rw [← cancel_mono (t.incl (V' ⊗ W'))]
  simp only [Category.assoc, (t.exists_map _).choose_spec, tensor_comp_tensorator, p.comp_tensor]
  rw [h₁, h₂, ← Category.assoc f, ← Category.assoc g, ← p.tensor_comp_map,
    ← tensor_comp_tensorator]
  simp only [Category.assoc]

theorem tensorator_assoc {A B E : C} {V W Z : 𝒱} (f : K.obj A ⟶ K.obj (t.part V))
    (g : K.obj B ⟶ K.obj (t.part W)) (h : K.obj E ⟶ K.obj (t.part Z)) :
    (m.tensor (m.tensor f g ≫ (t.tensorator V W).hom) h ≫ (t.tensorator (V ⊗ W) Z).hom) ≫
        (t.exists_map (α_ V W Z).hom).choose =
      K.map (α_ A B E).hom ≫ m.tensor f (m.tensor g h ≫ (t.tensorator W Z).hom) ≫
        (t.tensorator V (W ⊗ Z)).hom := by
  rw [← cancel_mono (t.incl (V ⊗ W ⊗ Z))]
  simp only [Category.assoc, (t.exists_map _).choose_spec, tensor_comp_tensorator]
  rw [← p.assoc, ← t.tensor_comp_tensorator f g, ← Category.assoc (m.tensor f g),
    ← tensor_comp_tensorator]
  simp only [Category.assoc]

/-- **Isomorphisms to the largest parts have products.** -/
noncomputable def comparison : m.Comparison t.functor where
  tensor {_ _ V W} f g := m.tensorIso f g ≪≫ t.tensorator V W
  natural h h' := t.tensorator_naturality h h'
  assoc f g h := t.tensorator_assoc f.hom g.hom h.hom

end LargestParts

end CategoryTheory.ValueTensor
