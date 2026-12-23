import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Maps to direct images along a section

Let `G` be the inverse image along a map `d`, with the direct image `R`, and let `F` be the inverse
image along a retraction of `d`.  Then `F N` maps to `R N`.  We compare the values of a functor `K`
at `F N` and at `F' N` for two retractions, through their images at `R N`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toImage`: the map that belongs to a map `N ⟶ N'`.
* `SatakeTheory.MainEquivalence.exists_eq_comp_toImage`: values that come from one retraction come
  from the other one, if this is so for another functor whose equalities carry over.
-/

noncomputable section

open CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {A B : Type*} [Category* A] [Category* B] {F : A ⥤ B} {G : B ⥤ A} {R : A ⥤ B} (a : G ⊣ R)
  (i : F ⋙ G ≅ 𝟭 A) {N N' N₁ : A}

/-- The map to a direct image along `d` that a map gives, if `d` is a section. -/
def toImage (g : N ⟶ N') : F.obj N ⟶ R.obj N' :=
  a.homEquiv _ _ (i.hom.app N ≫ g)

theorem toImage_comp (g : N ⟶ N') (h : N' ⟶ N₁) :
    toImage a i (g ≫ h) = toImage a i g ≫ R.map h := by
  rw [toImage, ← Category.assoc, a.homEquiv_naturality_right]
  rfl

theorem map_comp_toImage (g : N ⟶ N') (h : N' ⟶ N₁) :
    F.map g ≫ toImage a i h = toImage a i (g ≫ h) := by
  rw [toImage, toImage, ← a.homEquiv_naturality_left, ← Category.assoc (i.hom.app N)]
  exact congrArg _ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ h) (i.hom.naturality g)))

theorem map_comp_toImage_id (g : N ⟶ N') : F.map g ≫ toImage a i (𝟙 N') = toImage a i g := by
  rw [map_comp_toImage, Category.comp_id]

theorem exists_toImage_eq (t : F.obj N ⟶ R.obj N') : ∃ g, toImage a i g = t :=
  ⟨i.inv.app N ≫ (a.homEquiv _ _).symm t, by simp [toImage]⟩

/-- Another isomorphism `i'` gives the same maps up to an automorphism of the source. -/
theorem map_comp_toImage_of_iso (i' : F ⋙ G ≅ 𝟭 A) (g : N ⟶ N') :
    F.map ((i.symm ≪≫ i').hom.app N) ≫ toImage a i g = toImage a i' g := by
  rw [map_comp_toImage, toImage, toImage]
  simp

variable {F' : A ⥤ B} {i} {i' j' : F' ⋙ G ≅ 𝟭 A} {j : F ⋙ G ≅ 𝟭 A} {C : Type*} [Category* C]
  {K : B ⥤ C} {v : C}

/-- If two sections have the same values at direct images for some isomorphisms, they have them for
all. -/
theorem exists_comp_toImage_eq (h : ∀ N (x : v ⟶ K.obj (F.obj N)), ∃ y : v ⟶ K.obj (F'.obj N),
      x ≫ K.map (toImage a j (𝟙 N)) = y ≫ K.map (toImage a j' (𝟙 N)))
    (x : v ⟶ K.obj (F.obj N)) : ∃ y : v ⟶ K.obj (F'.obj N),
      x ≫ K.map (toImage a i (𝟙 N)) = y ≫ K.map (toImage a i' (𝟙 N)) := by
  obtain ⟨y, hy⟩ := h N (x ≫ K.map (F.map ((j.symm ≪≫ i).hom.app N)))
  refine ⟨y ≫ K.map (F'.map ((i'.symm ≪≫ j').hom.app N)), ?_⟩
  rw [← map_comp_toImage_of_iso a j i, Category.assoc, ← K.map_comp (F'.map _),
    map_comp_toImage_of_iso a i' j']
  simpa using hy

variable [Preadditive C] {C₂ : Type*} [Category* C₂] {K₂ : B ⥤ C₂} {v₂ : C₂} {S : ObjectProperty A}

/-- **The exchange**: what comes from one section comes from the other one, if this is so for `K₂`,
if it carries over to `K` at the objects of `S`, and if the maps to the images are sums of maps
through images of objects of `S`. -/
theorem exists_eq_comp_toImage {x : v ⟶ K.obj (R.obj N)}
    (hx : ∃ (N' : A) (y : v ⟶ K.obj (F.obj N')) (t : F.obj N' ⟶ R.obj N), x = y ≫ K.map t)
    (hS : ∀ y : v ⟶ K.obj (F.obj N), y ∈ AddSubgroup.closure {b | ∃ (N' : A) (_ : S N')
      (b' : v ⟶ K.obj (F.obj N')) (g : N' ⟶ N), b = b' ≫ K.map (F.map g)})
    (h₂ : ∀ (N : A) (y : v₂ ⟶ K₂.obj (F.obj N)), ∃ y' : v₂ ⟶ K₂.obj (F'.obj N),
      y ≫ K₂.map (toImage a j (𝟙 N)) = y' ≫ K₂.map (toImage a j' (𝟙 N)))
    (h : ∀ N, S N → ∀ y : v ⟶ K.obj (F.obj N), ∃ b : v₂ ⟶ K₂.obj (F.obj N),
      ∀ b' : v₂ ⟶ K₂.obj (F'.obj N),
        b ≫ K₂.map (toImage a i (𝟙 N)) = b' ≫ K₂.map (toImage a i' (𝟙 N)) →
          ∃ y' : v ⟶ K.obj (F'.obj N),
            y ≫ K.map (toImage a i (𝟙 N)) = y' ≫ K.map (toImage a i' (𝟙 N))) :
    ∃ b : v ⟶ K.obj (F'.obj N), x = b ≫ K.map (toImage a i' (𝟙 N)) := by
  obtain ⟨N', y, t, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := exists_toImage_eq a i t
  rw [← map_comp_toImage_id, K.map_comp, ← Category.assoc]
  refine AddSubgroup.closure_induction (p := fun y _ => ∃ b : v ⟶ K.obj (F'.obj N),
    y ≫ K.map (toImage a i (𝟙 N)) = b ≫ K.map (toImage a i' (𝟙 N))) ?_ ?_ ?_ ?_ (hS _)
  · rintro _ ⟨N', hN', b, g, rfl⟩
    obtain ⟨c, hc⟩ := h N' hN' b
    obtain ⟨c', hc'⟩ := exists_comp_toImage_eq a (i := i) (i' := i') h₂ c
    obtain ⟨y, hy⟩ := hc c' hc'
    refine ⟨y ≫ K.map (F'.map g), ?_⟩
    rw [Category.assoc, Category.assoc, ← K.map_comp, ← K.map_comp, map_comp_toImage_id,
      map_comp_toImage_id, ← Category.id_comp g, toImage_comp, toImage_comp]
    simpa using hy =≫ K.map (R.map g)
  · exact ⟨0, by simp⟩
  · rintro _ _ - - ⟨b, hb⟩ ⟨b', hb'⟩
    exact ⟨b + b', by simp [hb, hb']⟩
  · rintro _ - ⟨b, hb⟩
    exact ⟨-b, by simp [hb]⟩

end SatakeTheory.MainEquivalence

end
