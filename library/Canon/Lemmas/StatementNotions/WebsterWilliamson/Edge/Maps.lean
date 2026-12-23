import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Tower

/-!
# Maps from a finite sum in the derived category

The maps from an object of an abelian category to an object of its derived category, with
coefficients in a ring, are additive in the first object.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.Maps.map_sum_left`: composition is additive in the map.
* `StatementNotions.WebsterWilliamson.Edge.Maps.biproductEquiv`: the maps from a finite sum.
-/

universe w v u

open CategoryTheory Limits TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge.Maps

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {R : Type}
  [CommRing R] [Linear R A] {K : Type} [CommRing K] [Algebra R K] {X Y : A} {E : DerivedCategory A}
  {a : ℤ}

theorem map_id (x : Maps R K X E a) : map (𝟙 X) (𝟙 E) a x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul c x => simp [map]

/-- Composition with a map from the left, as an additive map. -/
def leftHom (x : Maps R K Y E a) : (X ⟶ Y) →+ Maps R K X E a where
  toFun f := map f (𝟙 E) a x
  map_zero' := by
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | tmul c x => simp [map]
  map_add' f g := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, add_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_add_add_comm]
    | tmul c x => simp [map, tmul_add]

theorem map_zero_left (x : Maps R K Y E a) : map (0 : X ⟶ Y) (𝟙 E) a x = 0 :=
  map_zero (leftHom x)

theorem map_zsmul_left (n : ℤ) (f : X ⟶ Y) (x : Maps R K Y E a) :
    map (n • f) (𝟙 E) a x = n • map f (𝟙 E) a x :=
  map_zsmul (leftHom x) n f

theorem map_sum_left {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) (x : Maps R K Y E a) :
    map (∑ i ∈ s, f i) (𝟙 E) a x = ∑ i ∈ s, map (f i) (𝟙 E) a x :=
  map_sum (leftHom x) f s

theorem map_comp_left {Z : A} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Maps R K Z E a) :
    map (f ≫ g) (𝟙 E) a x = map f (𝟙 E) a (map g (𝟙 E) a x) := by
  rw [map_map, Category.comp_id]

variable [HasFiniteBiproducts A] {J : Type} [Fintype J] (f : J → A)

variable (R K E a) in
/-- The maps from a finite sum are the families of maps from the summands. -/
def biproductEquiv : Maps R K (⨁ f) E a ≃ₗ[K] ∀ j, Maps R K (f j) E a where
  __ := LinearMap.pi fun j => map (biproduct.ι f j) (𝟙 E) a
  invFun y := ∑ j, map (biproduct.π f j) (𝟙 E) a (y j)
  left_inv x := by
    refine (Finset.sum_congr rfl fun j _ => (map_comp_left _ _ x).symm).trans ?_
    rw [← map_sum_left, biproduct.total, map_id]
  right_inv y := by
    classical
    funext i
    refine (map_sum (map (biproduct.ι f i) (𝟙 E) a) _ _).trans ?_
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_).trans ?_
    · rw [← map_comp_left, biproduct.ι_π_ne _ hj.symm, map_zero_left]
    · rw [← map_comp_left, biproduct.ι_π_self, map_id]

end StatementNotions.WebsterWilliamson.Edge.Maps
