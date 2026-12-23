import Canon.Lemmas.MainEquivalence.Kernels.PointValues
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.Lemmas.TensorCat.TensorFactorScalar

/-!
# Simple objects permute points

Let the maps between values of a monoidal functor on a semisimple category be families of maps over
a set of points.  Products with a simple object on the left permute the points, if objects have
duals: the map with the value `1` at one point and `0` at all others goes to a map of the same kind.
In a braided category these permutations commute.

## Main definitions and results

* `CategoryTheory.PointValues.productValues`: the values of products.
* `CategoryTheory.PointValues.exists_moves`: simple objects permute the points.
* `CategoryTheory.PointValues.mul_comm_of_moves`: the permutations commute.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TensorCat

namespace CategoryTheory.PointValues

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] {𝒜 : Type u₂}
  [Category.{v₂} 𝒜] [MonoidalCategory 𝒜] [Preadditive 𝒜] {G : C ⥤ 𝒜} [G.Monoidal] {B : Type*}
  (v : PointValues G B)

/-- The map with one value. -/
theorem symm_const {Y Z : C} (a : Y ⟶ Z) : (v.values Y Z).symm (fun _ => a) = G.map a :=
  (AddEquiv.symm_apply_eq _).2 (funext fun b => (v.values_map a b).symm)

/-- The map with composites as values. -/
theorem symm_comp {Y Z W : C} (f : B → (Y ⟶ Z)) (g : B → (Z ⟶ W)) :
    (v.values Y W).symm (fun b => f b ≫ g b) = (v.values Y Z).symm f ≫ (v.values Z W).symm g :=
  (AddEquiv.symm_apply_eq _).2 (funext fun b => by simp [v.values_comp])

/-- The map with products as values. -/
theorem symm_whiskerRight {Y Z : C} (f : B → (Y ⟶ Z)) (W : C) :
    (v.values (Y ⊗ W) (Z ⊗ W)).symm (fun b => f b ▷ W) =
      δ G Y W ≫ (v.values Y Z).symm f ▷ G.obj W ≫ μ G Z W :=
  (AddEquiv.symm_apply_eq _).2 (funext fun b => by simp [v.values_whiskerRight])

/-- The values of the product of `X` with the map that has the values `f`. -/
def productValues (X : C) {Y Z : C} (f : B → (Y ⟶ Z)) : B → (X ⊗ Y ⟶ X ⊗ Z) :=
  v.values _ _ (δ G X Y ≫ G.obj X ◁ (v.values Y Z).symm f ≫ μ G X Z)

variable (X : C) {Y Z W : C} (b : B)

/-- Products with maps of `C`. -/
theorem productValues_const (a : Y ⟶ Z) : v.productValues X (fun _ => a) b = X ◁ a := by
  rw [productValues, symm_const, ← v.values_map (X ◁ a) b, Functor.Monoidal.map_whiskerLeft]

/-- Products with composites. -/
theorem productValues_comp (f : B → (Y ⟶ Z)) (g : B → (Z ⟶ W)) :
    v.productValues X (fun b => f b ≫ g b) b = v.productValues X f b ≫ v.productValues X g b := by
  rw [productValues, productValues, productValues, ← v.values_comp, symm_comp]
  simp

/-- Products on both sides. -/
theorem productValues_whiskerRight (f : B → (Y ⟶ Z)) :
    v.productValues X (fun b => f b ▷ W) b =
      (α_ X Y W).inv ≫ v.productValues X f b ▷ W ≫ (α_ X Z W).hom := by
  rw [productValues, productValues, ← v.values_whiskerRight, ← v.values_map (α_ X Y W).inv b,
    ← v.values_map (α_ X Z W).hom b, ← v.values_comp, ← v.values_comp, symm_whiskerRight]
  refine congrFun (congrArg _ ?_) b
  simp

/-- Two products in turn. -/
theorem productValues_tensor (X' : C) (f : B → (Y ⟶ Z)) :
    v.productValues (X ⊗ X') f b =
      (α_ X X' Y).hom ≫ v.productValues X (v.productValues X' f) b ≫ (α_ X X' Z).inv := by
  rw [productValues, productValues, productValues, ← v.values_map (α_ X X' Y).hom b,
    ← v.values_map (α_ X X' Z).inv b, ← v.values_comp, ← v.values_comp, AddEquiv.symm_apply_apply]
  refine congrFun (congrArg _ ?_) b
  have h : (δ G X X' ▷ G.obj Y ≫ (α_ _ _ _).hom) ≫ G.obj X ◁ G.obj X' ◁ (v.values Y Z).symm f ≫
      (α_ _ _ _).inv ≫ μ G X X' ▷ G.obj Z = G.obj (X ⊗ X') ◁ (v.values Y Z).symm f := by
    rw [Category.assoc, ← associator_naturality_right_assoc, Iso.hom_inv_id_assoc,
      ← whisker_exchange_assoc, Functor.Monoidal.whiskerRight_δ_μ, Category.comp_id]
  rw [← h]
  simp [← Functor.OplaxMonoidal.associativity_assoc]

/-- Products with the unit. -/
theorem productValues_unit (f : B → (Y ⟶ Z)) :
    v.productValues (𝟙_ C) f b = (λ_ Y).hom ≫ f b ≫ (λ_ Z).inv := by
  rw [productValues, ← v.values_map (λ_ Y).hom b, ← v.values_map (λ_ Z).inv b]
  conv_rhs => rw [← (v.values Y Z).apply_symm_apply f, ← v.values_comp, ← v.values_comp]
  refine congrFun (congrArg _ ?_) b
  have h : η G ▷ G.obj Y ≫ ((λ_ _).hom ≫ (v.values Y Z).symm f ≫ (λ_ _).inv) ≫ ε G ▷ G.obj Z =
      G.obj (𝟙_ C) ◁ (v.values Y Z).symm f := by
    rw [← id_whiskerLeft, ← whisker_exchange_assoc, Functor.Monoidal.whiskerRight_η_ε,
      Category.comp_id]
  rw [← h, Functor.Monoidal.map_leftUnitor, Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc]

/-- Products are natural in the object. -/
@[reassoc]
theorem productValues_naturality {X X' : C} (h : X ⟶ X') (f : B → (Y ⟶ Z)) :
    v.productValues X f b ≫ h ▷ Z = h ▷ Y ≫ v.productValues X' f b := by
  rw [productValues, productValues, ← v.values_map (h ▷ Z) b, ← v.values_map (h ▷ Y) b,
    ← v.values_comp, ← v.values_comp]
  refine congrFun (congrArg _ ?_) b
  simp [← μ_natural_left, ← δ_natural_left_assoc, whisker_exchange_assoc]

/-- The values of products with an object that permutes the points. -/
theorem moves.productValues {v : PointValues G B} {X : C} {γ : Equiv.Perm B} (h : v.moves γ X)
    (f : B → (Y ⟶ Z)) (b : B) : v.productValues X f b = X ◁ f (γ b) :=
  (h _ b).trans (congrArg (X ◁ ·) (congrFun ((v.values Y Z).apply_symm_apply f) (γ b)))

/-- The permutation by a product. -/
theorem moves.tensor {v : PointValues G B} {X X' : C} {γ γ' : Equiv.Perm B} (h : v.moves γ X)
    (h' : v.moves γ' X') : v.moves (γ' * γ) (X ⊗ X') := fun {Y Z} f b => by
  have h₁ := v.productValues_tensor X b X' (v.values Y Z f)
  rw [h.productValues, h'.productValues] at h₁
  rw [CategoryTheory.PointValues.productValues, AddEquiv.symm_apply_apply] at h₁
  simpa using h₁

open Classical in
/-- Maps that are not zero at one point alone. -/
theorem productValues_single [MonoidalPreadditive C] (b c : B) (Y : C) :
    v.productValues X (Pi.single c (𝟙 Y)) b = X ◁ (λ_ Y).inv ≫ ((α_ X (𝟙_ C) Y).inv ≫
      v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b ▷ Y ≫ (α_ X (𝟙_ C) Y).hom) ≫
        X ◁ (λ_ Y).hom := by
  rw [← productValues_whiskerRight, ← v.productValues_const X b (λ_ Y).inv,
    ← v.productValues_const X b (λ_ Y).hom, ← productValues_comp, ← productValues_comp]
  refine congrFun (congrArg _ (funext fun a => ?_)) b
  by_cases h : a = c
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

open Classical in
/-- If the map that is `1` at `c` alone goes to one that is `1` at `b`, then all products have the
product with the value at `c` there. -/
theorem productValues_eq [MonoidalPreadditive C] {b c : B}
    (h : v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b = 𝟙 _) (f : B → (Y ⟶ Z)) :
    v.productValues X f b = X ◁ f c := by
  have h₁ : v.productValues X (Pi.single c (𝟙 Y)) b = 𝟙 _ := by
    rw [productValues_single, h]
    simp
  rw [← Category.id_comp (v.productValues X f b), ← h₁, ← productValues_comp,
    ← v.productValues_const X b (f c)]
  conv_rhs => rw [← Category.id_comp (v.productValues X _ b), ← h₁, ← productValues_comp]
  refine congrFun (congrArg _ (funext fun a => ?_)) b
  by_cases h : a = c
  · rw [h]
  · simp [Pi.single_eq_of_ne h]

open Classical in
/-- Products with a simple object have the value `1` at a point if their value is not zero. -/
theorem productValues_eq_id [MonoidalPreadditive C] [HasKernels C] [Simple X] {b c : B}
    (h : v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b ≠ 0) :
    v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b = 𝟙 _ := by
  have := Simple.of_iso (ρ_ X)
  have := isIso_of_hom_simple h
  rw [← cancel_epi (v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b), ← productValues_comp,
    Category.comp_id]
  refine congrFun (congrArg _ (funext fun a => ?_)) b
  by_cases h : a = c
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

section Retracts

variable {X} {X' : C} {i : 𝟙_ C ⟶ X ⊗ X'} {p : X ⊗ X' ⟶ 𝟙_ C} (h : i ≫ p = 𝟙 _)

include h in
/-- Two products in turn have the values of the map as a part, if the unit is a part of their
product. -/
theorem comp_productValues_comp (f : B → (Y ⟶ Z)) :
    i ▷ Y ≫ ((α_ X X' Y).hom ≫ v.productValues X (v.productValues X' f) b ≫ (α_ X X' Z).inv) ≫
      p ▷ Z = (λ_ Y).hom ≫ f b ≫ (λ_ Z).inv := by
  rw [← productValues_tensor, ← productValues_naturality_assoc, ← comp_whiskerRight, h,
    id_whiskerRight, Category.comp_id, productValues_unit]

variable [Simple (𝟙_ C)]

include h in
open Classical in
/-- Each point is the place of another one. -/
theorem exists_productValues_ne_zero [MonoidalPreadditive 𝒜] (c : B) :
    ∃ b, v.productValues X' (Pi.single c (𝟙 (𝟙_ C))) b ≠ 0 := by
  by_contra! hn
  have h₁ := v.comp_productValues_comp c h (Pi.single c (𝟙 (𝟙_ C)))
  have h₂ : v.productValues X' (Pi.single c (𝟙 (𝟙_ C))) = 0 := funext hn
  have h₃ : v.productValues X (0 : B → (X' ⊗ 𝟙_ C ⟶ X' ⊗ 𝟙_ C)) = 0 := by simp [productValues]
  rw [h₂, h₃] at h₁
  refine id_nonzero (𝟙_ C) ?_
  rw [← cancel_epi (λ_ (𝟙_ C)).hom, ← cancel_mono (λ_ (𝟙_ C)).inv]
  simpa using h₁.symm

variable [MonoidalPreadditive C] [HasKernels C] [Simple X]

include h in
open Classical in
/-- Two points do not have the same place. -/
theorem eq_of_productValues_ne_zero {b b' c : B}
    (hb : v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b ≠ 0)
    (hb' : v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b' ≠ 0) : b = b' := by
  have h₁ := v.comp_productValues_comp b h (Pi.single b (𝟙 (𝟙_ C)))
  rw [v.productValues_eq X (v.productValues_eq_id X hb),
    ← v.productValues_eq X (v.productValues_eq_id X hb'), v.comp_productValues_comp b' h,
    cancel_epi, cancel_mono, Pi.single_eq_same] at h₁
  by_contra hn
  rw [Pi.single_eq_of_ne (Ne.symm hn)] at h₁
  exact id_nonzero _ h₁.symm

include h in
/-- Simple objects permute the points if the unit is a part of products with another one. -/
theorem exists_moves_of_retracts [MonoidalPreadditive 𝒜] [Simple X'] {i' : 𝟙_ C ⟶ X' ⊗ X}
    {p' : X' ⊗ X ⟶ 𝟙_ C} (h' : i' ≫ p' = 𝟙 _) : ∃ γ, v.moves γ X := by
  classical
  have key (b : B) : ∃ c, v.productValues X (Pi.single c (𝟙 (𝟙_ C))) b ≠ 0 := by
    obtain ⟨c, hc⟩ := v.exists_productValues_ne_zero h b
    have h₁ : v.productValues X' (Pi.single b (𝟙 (𝟙_ C))) =
        Pi.single c (𝟙 (X' ⊗ 𝟙_ C)) := funext fun a => by
      by_cases ha : a = c
      · rw [ha, Pi.single_eq_same, v.productValues_eq_id X' hc]
      · rw [Pi.single_eq_of_ne ha]
        by_contra hn
        exact ha (v.eq_of_productValues_ne_zero h' hn hc)
    refine ⟨c, fun hn => id_nonzero (𝟙_ C) ?_⟩
    have h₂ := v.comp_productValues_comp b h (Pi.single b (𝟙 (𝟙_ C)))
    rw [h₁, productValues_single, hn] at h₂
    rw [← cancel_epi (λ_ (𝟙_ C)).hom, ← cancel_mono (λ_ (𝟙_ C)).inv]
    simpa using h₂.symm
  choose g hg using key
  have hg' (b : B) {Y Z : C} (f : B → (Y ⟶ Z)) : v.productValues X f b = X ◁ f (g b) :=
    v.productValues_eq X (v.productValues_eq_id X (hg b)) f
  refine ⟨Equiv.ofBijective g ⟨fun b b' hb => v.eq_of_productValues_ne_zero h (hg b) (hb ▸ hg b'),
    fun c => ?_⟩, fun {Y Z} f b => ?_⟩
  · obtain ⟨b, hb⟩ := v.exists_productValues_ne_zero h' c
    refine ⟨b, by_contra fun hn => hb ?_⟩
    rw [hg', Pi.single_eq_of_ne hn, MonoidalPreadditive.whiskerLeft_zero]
  · have h₁ := hg' b (v.values Y Z f)
    rw [productValues, AddEquiv.symm_apply_apply] at h₁
    exact h₁

end Retracts

variable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C] [Simple (𝟙_ C)]

include k in
/-- The unit is a part of the products of a simple object with its dual. -/
theorem exists_simple_retracts (hC : ∀ X : C, ∃ X' : C, Nonempty (ExactPairing X X')) (X : C)
    [Simple X] : ∃ (X' : C) (_ : Simple X') (i : 𝟙_ C ⟶ X ⊗ X') (p : X ⊗ X' ⟶ 𝟙_ C)
      (i' : 𝟙_ C ⟶ X' ⊗ X) (p' : X' ⊗ X ⟶ 𝟙_ C), i ≫ p = 𝟙 _ ∧ i' ≫ p' = 𝟙 _ := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨X', ⟨hX⟩⟩ := hC X
  obtain ⟨n, S, _, _, ⟨e⟩⟩ := IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k X')
  have h := ExactPairing.evaluation_coevaluation X X'
  have h₀ : (λ_ X).hom ≫ (ρ_ X).inv ≠ 0 := fun h => id_nonzero X (by
    rw [← cancel_epi (λ_ X).hom, ← cancel_mono (ρ_ X).inv]
    simpa using h)
  have h₁ : η_ X X' ≠ 0 := fun h₁ => h₀ (by rw [← h, h₁]; simp)
  have h₂ : ε_ X X' ≠ 0 := fun h₂ => h₀ (by rw [← h, h₂]; simp)
  obtain ⟨p, hp⟩ := IsSemisimpleObject.exists_retraction (exists_bicone_simple k _) h₁
  have := epi_of_nonzero_to_simple h₂
  have := IsSemisimple.isSplitEpi_of_epi (ε_ X X')
  exact ⟨X', Semisimple.simple_of_exactPairing_left k X X' e, _, p, _, _, hp,
    IsSplitEpi.id (ε_ X X')⟩

include k in
/-- **Simple objects permute the points.** -/
theorem exists_moves [MonoidalPreadditive 𝒜]
    (hC : ∀ X : C, ∃ X' : C, Nonempty (ExactPairing X X')) (X : C) [Simple X] :
    ∃ γ, v.moves γ X := by
  obtain ⟨X', _, _, _, _, _, h, h'⟩ := exists_simple_retracts k hC X
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  exact v.exists_moves_of_retracts h h'

include k in
/-- **The permutations by simple objects commute** in a braided category. -/
theorem mul_comm_of_moves [BraidedCategory C]
    (hC : ∀ X : C, ∃ X' : C, Nonempty (ExactPairing X X')) {X Y : C} [Simple X] [Simple Y]
    {γ γ' : Equiv.Perm B} (hX : v.moves γ X) (hY : v.moves γ' Y) : γ * γ' = γ' * γ := by
  classical
  refine Equiv.ext fun b => by_contra fun hn => id_nonzero Y ?_
  obtain ⟨X', _, _, _, i, p, -, h⟩ := exists_simple_retracts k hC X
  have h₁ := v.productValues_naturality b (β_ X Y).hom (Pi.single ((γ * γ') b) (𝟙 (𝟙_ C)))
  rw [moves.productValues (hX.tensor hY), moves.productValues (hY.tensor hX), Pi.single_eq_same,
    Pi.single_eq_of_ne (Ne.symm hn)] at h₁
  have h₂ : 𝟙 (X ⊗ Y) = 0 := by
    rw [← cancel_epi (ρ_ (X ⊗ Y)).hom, ← cancel_mono (β_ X Y).hom]
    simpa using h₁.symm =≫ (ρ_ (Y ⊗ X)).hom
  have h₃ : i ▷ Y ≫ (α_ X' X Y).hom ≫ X' ◁ 𝟙 (X ⊗ Y) ≫ (α_ X' X Y).inv ≫ p ▷ Y = 𝟙 _ := by
    simp [← comp_whiskerRight, h]
  rw [← cancel_epi (λ_ Y).hom, ← Category.id_comp ((λ_ Y).hom ≫ 𝟙 Y), ← h₃, h₂]
  simp

end CategoryTheory.PointValues
