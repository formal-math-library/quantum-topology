/-
Equivariant objects glued from a finite family: biproducts and split idempotents.
-/
import Canon.Lemmas.TensorCat.Equivariantization
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Biproducts and split idempotents of equivariant objects

Let `T` be an action of a group `G` on a preadditive monoidal category `C` by additive
functors. If an object `Y` of `C` is covered by finitely many equivariant objects `X j`,
through morphisms `ι j : (X j).obj ⟶ Y` and `π j : Y ⟶ (X j).obj` with
`∑ j, π j ≫ ι j = 𝟙 Y` such that all the composites `ι i ≫ π j` are morphisms of equivariant
objects, then `Y` carries a unique equivariant structure for which the `ι j` and the `π j` are
morphisms of equivariant objects.

* `TensorCat.Equivariant.ofSplit`: this equivariant object.
* `TensorCat.Equivariant.hasFiniteBiproducts`: the equivariantization has finite biproducts,
  computed in `C`.
* `TensorCat.Equivariant.isIdempotentComplete`: idempotents of the equivariantization split as
  soon as those of `C` do.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] {T : GroupAction G C} [∀ g, (T.F g).Additive]

section Split

variable {J : Type*} [Fintype J] (X : J → Equivariant T) {Y : C}
  (ι : ∀ j, (X j).obj ⟶ Y) (π : ∀ j, Y ⟶ (X j).obj)

omit [Fintype J] [∀ g, (T.F g).Additive] [Preadditive C] in
/-- The translates of the morphisms `ι i ≫ π j` in terms of the structure isomorphisms. -/
theorem split_map_comp (hom : ∀ i j, IsHom (X i) (X j) (ι i ≫ π j)) (i j : J) (g : G) :
    (T.F g).map (ι i) ≫ (T.F g).map (π j) ≫ ((X j).u g).hom = ((X i).u g).hom ≫ ι i ≫ π j := by
  rw [← Functor.map_comp_assoc]
  exact hom i j g

omit [Fintype J] [∀ g, (T.F g).Additive] [Preadditive C] in
/-- The morphisms `ι i ≫ π j` conjugated by the structure isomorphisms. -/
theorem split_u_comp (hom : ∀ i j, IsHom (X i) (X j) (ι i ≫ π j)) (i j : J) (g : G) :
    ((X i).u g).hom ≫ ι i ≫ π j ≫ ((X j).u g).inv = (T.F g).map (ι i) ≫ (T.F g).map (π j) := by
  rw [← cancel_mono ((X j).u g).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (split_map_comp X ι π hom i j g).symm

omit [∀ g, (T.F g).Additive] in
/-- The double sum of the products of the idempotents `π j ≫ ι j` is the identity. -/
theorem split_sum_sum (total : ∑ j, π j ≫ ι j = 𝟙 Y) :
    ∑ i, ∑ j, (π i ≫ ι i) ≫ π j ≫ ι j = 𝟙 Y := by
  simp_rw [← Preadditive.comp_sum, total, Category.comp_id, total]

/-- The equivariant structure on an object covered by finitely many equivariant objects. -/
def ofSplit (total : ∑ j, π j ≫ ι j = 𝟙 Y) (hom : ∀ i j, IsHom (X i) (X j) (ι i ≫ π j)) :
    Equivariant T where
  obj := Y
  u g :=
    { hom := ∑ j, (T.F g).map (π j) ≫ ((X j).u g).hom ≫ ι j
      inv := ∑ j, π j ≫ ((X j).u g).inv ≫ (T.F g).map (ι j)
      hom_inv_id := by
        rw [Preadditive.sum_comp]
        simp_rw [Preadditive.comp_sum, Category.assoc]
        have h : ∀ i j, (T.F g).map (π i) ≫ ((X i).u g).hom ≫ ι i ≫ π j ≫ ((X j).u g).inv ≫
            (T.F g).map (ι j) = (T.F g).map ((π i ≫ ι i) ≫ π j ≫ ι j) := fun i j => by
          rw [reassoc_of% split_u_comp X ι π hom i j g]
          simp
        simp_rw [h, ← Functor.map_sum, split_sum_sum X ι π total]
        exact (T.F g).map_id Y
      inv_hom_id := by
        rw [Preadditive.sum_comp]
        simp_rw [Preadditive.comp_sum, Category.assoc]
        have h : ∀ i j, π i ≫ ((X i).u g).inv ≫ (T.F g).map (ι i) ≫ (T.F g).map (π j) ≫
            ((X j).u g).hom ≫ ι j = (π i ≫ ι i) ≫ π j ≫ ι j := fun i j => by
          rw [reassoc_of% split_map_comp X ι π hom i j g]
          simp
        simp_rw [h, split_sum_sum X ι π total] }
  comm g h := by
    change (T.F g).map (∑ j, (T.F h).map (π j) ≫ ((X j).u h).hom ≫ ι j) ≫
        ∑ j, (T.F g).map (π j) ≫ ((X j).u g).hom ≫ ι j =
      (T.γ g h).hom.app Y ≫ ∑ j, (T.F (g * h)).map (π j) ≫ ((X j).u (g * h)).hom ≫ ι j
    rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum]
    have h1 : ∀ i, (T.F g).map ((T.F h).map (π j) ≫ ((X j).u h).hom ≫ ι j) ≫
        (T.F g).map (π i) ≫ ((X i).u g).hom ≫ ι i =
        ((T.F g).map ((T.F h).map (π j)) ≫ (T.F g).map ((X j).u h).hom ≫ ((X j).u g).hom ≫
          ι j) ≫ π i ≫ ι i := fun i => by
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% split_map_comp X ι π hom j i g]
    simp_rw [h1, ← Preadditive.comp_sum, total, Category.comp_id]
    have h2 := (T.γ g h).hom.naturality (π j)
    simp only [Functor.comp_map] at h2
    rw [reassoc_of% (X j).comm g h, reassoc_of% h2]

variable (total : ∑ j, π j ≫ ι j = 𝟙 Y) (hom : ∀ i j, IsHom (X i) (X j) (ι i ≫ π j))

/-- The morphisms `ι j` are morphisms of equivariant objects to the glued object. -/
theorem isHom_ofSplit_ι (j : J) : IsHom (X j) (ofSplit X ι π total hom) (ι j) := fun g => by
  change (T.F g).map (ι j) ≫ ∑ i, (T.F g).map (π i) ≫ ((X i).u g).hom ≫ ι i =
    ((X j).u g).hom ≫ ι j
  rw [Preadditive.comp_sum]
  have h1 : ∀ i, (T.F g).map (ι j) ≫ (T.F g).map (π i) ≫ ((X i).u g).hom ≫ ι i =
      (((X j).u g).hom ≫ ι j) ≫ π i ≫ ι i := fun i => by
    rw [reassoc_of% split_map_comp X ι π hom j i g]
    simp
  simp_rw [h1, ← Preadditive.comp_sum, total, Category.comp_id]

/-- The morphisms `π j` are morphisms of equivariant objects from the glued object. -/
theorem isHom_ofSplit_π (j : J) : IsHom (ofSplit X ι π total hom) (X j) (π j) := fun g => by
  change (T.F g).map (π j) ≫ ((X j).u g).hom =
    (∑ i, (T.F g).map (π i) ≫ ((X i).u g).hom ≫ ι i) ≫ π j
  rw [Preadditive.sum_comp]
  have h1 : ∀ i, ((T.F g).map (π i) ≫ ((X i).u g).hom ≫ ι i) ≫ π j =
      (T.F g).map ((π i ≫ ι i) ≫ π j) ≫ ((X j).u g).hom := fun i => by
    simp only [Functor.map_comp, Category.assoc]
    rw [split_map_comp X ι π hom i j g]
  simp_rw [h1, ← Preadditive.sum_comp, ← Functor.map_sum, ← Preadditive.sum_comp, total,
    Category.id_comp]

end Split

section Biproduct

variable {J : Type} [Fintype J] (X : J → Equivariant T) [HasBiproduct fun j => (X j).obj]

omit [Fintype J] in
/-- The components of the identity of a biproduct of underlying objects are morphisms of
equivariant objects. -/
theorem isHom_biproduct_ι_π (i j : J) : IsHom (X i) (X j)
    (biproduct.ι (fun j => (X j).obj) i ≫ biproduct.π (fun j => (X j).obj) j) := by
  classical
  rw [biproduct.ι_π]
  split_ifs with h
  · subst h
    exact isHom_id _
  · exact isHom_zero _ _

/-- The biproduct of the underlying objects of a finite family of equivariant objects, as an
equivariant object. -/
noncomputable def biproductObj : Equivariant T :=
  ofSplit X (biproduct.ι fun j => (X j).obj) (biproduct.π fun j => (X j).obj) biproduct.total
    (isHom_biproduct_ι_π X)

/-- The bicone of equivariant objects on the biproduct of the underlying objects. -/
noncomputable def biproductBicone : Bicone X where
  pt := biproductObj X
  π j := ⟨biproduct.π (fun j => (X j).obj) j, isHom_ofSplit_π X _ _ _ _ j⟩
  ι j := ⟨biproduct.ι (fun j => (X j).obj) j, isHom_ofSplit_ι X _ _ _ _ j⟩
  ι_π j j' := by
    classical
    apply hom_ext
    rw [comp_val]
    change biproduct.ι (fun j => (X j).obj) j ≫ biproduct.π (fun j => (X j).obj) j' = _
    rw [biproduct.ι_π]
    split_ifs with h
    · subst h
      rfl
    · rfl

end Biproduct

/-- The equivariantization has finite biproducts, computed on the underlying objects. -/
theorem hasFiniteBiproducts [HasFiniteBiproducts C] : HasFiniteBiproducts (Equivariant T) :=
  ⟨fun _ => ⟨fun X => hasBiproduct_of_total (biproductBicone X) <| hom_ext <| by
    have h := (forget T).map_sum
      (fun j => (biproductBicone X).π j ≫ (biproductBicone X).ι j) Finset.univ
    exact h.trans biproduct.total⟩⟩

/-- Idempotents of the equivariantization split as soon as those of `C` do: the image in `C`
of an idempotent endomorphism of an equivariant object is an equivariant object. -/
theorem isIdempotentComplete [IsIdempotentComplete C] : IsIdempotentComplete (Equivariant T) where
  idempotents_split X p hp := by
    obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X.obj p.1
      (congrArg Subtype.val hp)
    have total : ∑ _j : Unit, i ≫ e = 𝟙 Y := by simpa using hie
    have hom : ∀ _i _j : Unit, IsHom X X (e ≫ i) := fun _ _ => hei ▸ p.2
    refine ⟨ofSplit (fun _ : Unit => X) (fun _ => e) (fun _ => i) total hom,
      ⟨i, isHom_ofSplit_π _ _ _ total hom ()⟩, ⟨e, isHom_ofSplit_ι _ _ _ total hom ()⟩,
      hom_ext hie, hom_ext hei⟩

end Equivariant

end TensorCat
