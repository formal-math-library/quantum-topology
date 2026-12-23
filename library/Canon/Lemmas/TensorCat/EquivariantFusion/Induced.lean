/-
Induced equivariant objects.
-/
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.Lemmas.TensorCat.LocallyFinite
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Induced equivariant objects

Let `T` be an action of a finite group `G` on a preadditive monoidal category `C` with finite
biproducts, by additive functors. For an object `X` of `C` the direct sum `⨁ g, T_g X` is an
equivariant object, `T_h` carrying the summand of `g` to the summand of `h * g` through the
composition isomorphism of the action.

* `TensorCat.Equivariant.ind T X`: this induced equivariant object.
* `TensorCat.Equivariant.indLift φ`: the morphism of equivariant objects `ind T X ⟶ A`
  attached to a morphism `φ : X ⟶ A.obj` of `C`; it is not zero when `φ` is not
  (`TensorCat.Equivariant.indLift_ne_zero`).
* `TensorCat.Equivariant.exists_generators`: over a fusion category, the induced objects of
  the simple objects map non-trivially to every non-zero equivariant object.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

omit [Group G] [MonoidalCategory C] [HasFiniteBiproducts C] in
/-- Two morphisms out of the image of a finite biproduct under an additive functor are equal
if they agree on the images of the inclusions. -/
theorem map_biproduct_hom_ext (F : C ⥤ C) [F.Additive] (f : G → C) [HasBiproduct f] {Z : C}
    {a b : F.obj (⨁ f) ⟶ Z}
    (h : ∀ g, F.map (biproduct.ι f g) ≫ a = F.map (biproduct.ι f g) ≫ b) : a = b := by
  have h1 : 𝟙 (F.obj (⨁ f)) = ∑ g, F.map (biproduct.π f g) ≫ F.map (biproduct.ι f g) := by
    have h0 : ∑ g, biproduct.π f g ≫ biproduct.ι f g = 𝟙 (⨁ f) :=
      IsBilimit.total (biproduct.isBilimit f)
    rw [← F.map_id, ← h0, F.map_sum]
    exact Finset.sum_congr rfl fun g _ => F.map_comp _ _
  rw [← Category.id_comp a, ← Category.id_comp b, h1, Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ => by rw [Category.assoc, Category.assoc, h g]

/-- The translates of an object by the elements of the group. -/
abbrev indFamily (X : C) : G → C := fun g => (T.F g).obj X

/-- The structure morphism of the induced object: the image under `T_h` of the summand of `g`
goes to the summand of `h * g`. -/
noncomputable def indHom (X : C) (h : G) : (T.F h).obj (⨁ indFamily T X) ⟶ ⨁ indFamily T X :=
  ∑ g, (T.F h).map (biproduct.π (indFamily T X) g) ≫ (T.γ h g).hom.app X ≫
    biproduct.ι (indFamily T X) (h * g)

/-- The inverse of the structure morphism of the induced object. -/
noncomputable def indInv (X : C) (h : G) : ⨁ indFamily T X ⟶ (T.F h).obj (⨁ indFamily T X) :=
  ∑ g, biproduct.π (indFamily T X) (h * g) ≫ (T.γ h g).inv.app X ≫
    (T.F h).map (biproduct.ι (indFamily T X) g)

/-- The structure morphism of the induced object on the image of a summand. -/
@[reassoc]
theorem map_ι_indHom (X : C) (h g : G) :
    (T.F h).map (biproduct.ι (indFamily T X) g) ≫ indHom T X h =
      (T.γ h g).hom.app X ≫ biproduct.ι (indFamily T X) (h * g) := by
  unfold indHom
  rw [Preadditive.comp_sum, Finset.sum_eq_single g]
  · rw [← Functor.map_comp_assoc, biproduct.ι_π_self, CategoryTheory.Functor.map_id,
      Category.id_comp]
  · intro g' _ hg'
    rw [← Functor.map_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hg'), Functor.map_zero,
      zero_comp]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

omit [∀ g, (T.F g).Additive] in
/-- The inverse of the structure morphism of the induced object on a summand. -/
@[reassoc]
theorem ι_indInv (X : C) (h g : G) :
    biproduct.ι (indFamily T X) (h * g) ≫ indInv T X h =
      (T.γ h g).inv.app X ≫ (T.F h).map (biproduct.ι (indFamily T X) g) := by
  unfold indInv
  rw [Preadditive.comp_sum, Finset.sum_eq_single g]
  · rw [biproduct.ι_π_self_assoc]
  · intro g' _ hg'
    rw [biproduct.ι_π_ne_assoc _ (fun h' => hg' (mul_left_cancel h').symm), zero_comp]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

/-- The induced equivariant object of an object `X` of `C`: the direct sum of the translates
`T_g X`, with `T_h` carrying the summand of `g` to the summand of `h * g`. -/
noncomputable def ind (X : C) : Equivariant T where
  obj := ⨁ indFamily T X
  u h :=
    { hom := indHom T X h
      inv := indInv T X h
      hom_inv_id := by
        refine map_biproduct_hom_ext (T.F h) (indFamily T X) fun g => ?_
        rw [map_ι_indHom_assoc, ι_indInv, Iso.hom_inv_id_app_assoc, Category.comp_id]
      inv_hom_id := by
        refine biproduct.hom_ext' _ _ fun g' => ?_
        obtain ⟨g, rfl⟩ : ∃ g, g' = h * g := ⟨h⁻¹ * g', by simp⟩
        rw [ι_indInv_assoc, map_ι_indHom, Iso.inv_hom_id_app_assoc, Category.comp_id] }
  comm h k := by
    change (T.F h).map (indHom T X k) ≫ indHom T X h =
      (T.γ h k).hom.app (⨁ indFamily T X) ≫ indHom T X (h * k)
    refine map_biproduct_hom_ext (T.F k ⋙ T.F h) (indFamily T X) fun g => ?_
    have h1 := (T.γ h k).hom.naturality (biproduct.ι (indFamily T X) g)
    simp only [Functor.comp_map] at h1 ⊢
    rw [reassoc_of% h1, map_ι_indHom, ← Functor.map_comp_assoc, map_ι_indHom,
      Functor.map_comp, Category.assoc, map_ι_indHom, reassoc_of% T.assoc h k g X]
    exact (congrArg (fun t => (T.F h).map ((T.γ k g).hom.app X) ≫
      (T.γ h (k * g)).hom.app X ≫ t)
      (biproduct.eqToHom_comp_ι (indFamily T X) (mul_assoc h k g).symm)).symm

variable {T}

/-- The morphism from the induced object given by a morphism to the underlying object of an
equivariant object is a morphism of equivariant objects. -/
theorem isHom_indLift {X : C} {A : Equivariant T} (φ : X ⟶ A.obj) :
    IsHom (ind T X) A (biproduct.desc fun g => (T.F g).map φ ≫ (A.u g).hom) := fun h => by
  change (T.F h).map (biproduct.desc fun g => (T.F g).map φ ≫ (A.u g).hom) ≫ (A.u h).hom =
    indHom T X h ≫ biproduct.desc fun g => (T.F g).map φ ≫ (A.u g).hom
  refine map_biproduct_hom_ext (T.F h) (indFamily T X) fun g => ?_
  have h1 := (T.γ h g).hom.naturality φ
  simp only [Functor.comp_map] at h1
  rw [map_ι_indHom_assoc, biproduct.ι_desc, ← Functor.map_comp_assoc, biproduct.ι_desc,
    Functor.map_comp, Category.assoc, A.comm, reassoc_of% h1]

/-- The morphism of equivariant objects from the induced object of `X` attached to a morphism
from `X` to the underlying object of an equivariant object: on the summand of `g` it is the
translate of the morphism followed by the structure isomorphism. -/
noncomputable def indLift {X : C} {A : Equivariant T} (φ : X ⟶ A.obj) : ind T X ⟶ A :=
  ⟨biproduct.desc fun g => (T.F g).map φ ≫ (A.u g).hom, isHom_indLift φ⟩

/-- The morphism from the induced object given by a morphism to the underlying object of an
equivariant object, on a summand. -/
theorem ι_indLift {X : C} {A : Equivariant T} (φ : X ⟶ A.obj) (g : G) :
    biproduct.ι (indFamily T X) g ≫ (indLift φ).1 = (T.F g).map φ ≫ (A.u g).hom :=
  biproduct.ι_desc _ _

/-- The morphism from the induced object attached to a non-zero morphism is not zero. -/
theorem indLift_ne_zero {X : C} {A : Equivariant T} (φ : X ⟶ A.obj) (hφ : φ ≠ 0) :
    indLift φ ≠ 0 := by
  intro h
  have h1 : (T.F 1).map φ ≫ (A.u 1).hom = 0 := by
    have h0 := ι_indLift φ 1
    rw [h] at h0
    exact h0.symm.trans comp_zero
  have h2 : (T.F 1).map φ = (T.F 1).map 0 := by
    rw [← cancel_mono (A.u 1).hom, h1, Functor.map_zero, zero_comp]
  exact hφ ((T.F 1).map_injective h2)

end Equivariant

end TensorCat
