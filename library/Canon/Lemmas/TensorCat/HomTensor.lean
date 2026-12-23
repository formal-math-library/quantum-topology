import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Functors of two variables that are isomorphisms on tensor products of morphism spaces

For `k`-linear categories `C`, `D`, `E`, a functor `T : C × D ⥤ E` may induce linear
isomorphisms `Hom(X, X') ⊗ₖ Hom(Y, Y') ≃ Hom(T (X, Y), T (X', Y'))`, `f ⊗ g ↦ T (f, g)`.
This file collects consequences of that property and ways to produce it, stated over Mathlib
alone: such a functor is bilinear on morphisms, and the property passes to full subcategories
of the two sources and of the target.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- A pure tensor of two non-zero vectors over a field is non-zero. -/
theorem tmul_ne_zero_of_ne_zero {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[k] y ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hx
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero k hy
  intro h0
  have h1 := congrArg (fun t => TensorProduct.lid k k (TensorProduct.map φ ψ t)) h0
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, map_zero, smul_eq_mul] at h1
  exact mul_ne_zero hφ hψ h1

/-- A pure tensor over a field vanishes exactly when one of its factors does. -/
theorem tmul_eq_zero_iff {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (x : V) (y : W) :
    x ⊗ₜ[k] y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact tmul_ne_zero_of_ne_zero (fun hx => hne (Or.inl hx)) (fun hy => hne (Or.inr hy)) h0
  · rintro (rfl | rfl)
    · exact TensorProduct.zero_tmul _ _
    · exact TensorProduct.tmul_zero _ _

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces is additive in its first variable. -/
theorem map_add_left_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f f' : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (f + f') g) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f' g) := by
  rw [← he, ← he, ← he, TensorProduct.add_tmul, map_add]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces is additive in its second variable. -/
theorem map_add_right_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f : X ⟶ X') (g g' : Y ⟶ Y') :
    T.map (Prod.mkHom f (g + g')) = T.map (Prod.mkHom f g) + T.map (Prod.mkHom f g') := by
  rw [← he, ← he, ← he, TensorProduct.tmul_add, map_add]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces commutes with scalars in its first variable. -/
theorem map_smul_left_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (a • f) g) = a • T.map (Prod.mkHom f g) := by
  rw [← he, ← he, ← TensorProduct.smul_tmul', map_smul]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces commutes with scalars in its second variable. -/
theorem map_smul_right_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f (a • g)) = a • T.map (Prod.mkHom f g) := by
  rw [← he, ← he, TensorProduct.tmul_smul, map_smul]

/-- A functor of two variables that factors through a linear map on the tensor product of
morphism spaces sends a pair with zero second component to zero. -/
theorem map_zero_right_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f : X ⟶ X') : T.map (Prod.mkHom f (0 : Y ⟶ Y')) = 0 := by
  rw [← he, TensorProduct.tmul_zero, map_zero]

/-- If `f ⊗ g ↦ T (f, g)` is an isomorphism on the tensor product of two morphism spaces,
then `T (f, g)` vanishes exactly when `f` or `g` does. -/
theorem map_eq_zero_iff_of_tmul {T : C × D ⥤ E} {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom f g) = 0 ↔ f = 0 ∨ g = 0 := by
  rw [← he, e.map_eq_zero_iff, tmul_eq_zero_iff]

/-- If `f ⊗ g ↦ T (f, g)` is an isomorphism on the tensor product of the endomorphism spaces
of `X` and `Y`, and all endomorphisms of `X` and of `Y` are scalar multiples of the identity,
then so are all endomorphisms of `T (X, Y)`. -/
theorem end_eq_smul_id_of_tmul {T : C × D ⥤ E} {X : C} {Y : D}
    (e : ((X ⟶ X) ⊗[k] (Y ⟶ Y)) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X, Y)))
    (he : ∀ (f : X ⟶ X) (g : Y ⟶ Y), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (hX : ∀ f : X ⟶ X, ∃ a : k, f = a • 𝟙 X) (hY : ∀ g : Y ⟶ Y, ∃ a : k, g = a • 𝟙 Y)
    (φ : T.obj (X, Y) ⟶ T.obj (X, Y)) : ∃ a : k, φ = a • 𝟙 (T.obj (X, Y)) := by
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul f g =>
    obtain ⟨a, rfl⟩ := hX f
    obtain ⟨c, rfl⟩ := hY g
    refine ⟨a * c, ?_⟩
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, he, smul_smul]
    congr 1
    exact T.map_id (X, Y)
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨c, hc⟩ := ht
    exact ⟨a + c, by rw [map_add, ha, hc, add_smul]⟩

/-- Isomorphisms on tensor products of morphism spaces pass to an isomorphic functor. -/
theorem exists_homEquiv_of_iso {T T' : C × D ⥤ E} (i : T ≅ T') {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g)) :
    ∃ e' : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T'.obj (X, Y) ⟶ T'.obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e' (f ⊗ₜ[k] g) = T'.map (Prod.mkHom f g) := by
  let c : (T.obj (X, Y) ⟶ T.obj (X', Y')) ≃ₗ[k] (T'.obj (X, Y) ⟶ T'.obj (X', Y')) :=
    { toFun := fun φ => (i.app (X, Y)).inv ≫ φ ≫ (i.app (X', Y')).hom
      invFun := fun ψ => (i.app (X, Y)).hom ≫ ψ ≫ (i.app (X', Y')).inv
      map_add' := fun φ ψ => by simp
      map_smul' := fun a φ => by simp
      left_inv := fun φ => by simp
      right_inv := fun ψ => by simp }
  refine ⟨e.trans c, fun f g => ?_⟩
  change (i.app (X, Y)).inv ≫ e (f ⊗ₜ[k] g) ≫ (i.app (X', Y')).hom = _
  rw [he]
  simp

/-- Isomorphisms on tensor products of morphism spaces pass to full subcategories of the two
source categories. -/
theorem exists_homEquiv_restrict (T : C × D ⥤ E)
    (h : ∀ (X X' : C) (Y Y' : D),
      ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
        ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (P : ObjectProperty C) (Q : ObjectProperty D)
    (X X' : P.FullSubcategory) (Y Y' : Q.FullSubcategory) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
        (((P.ι.prod Q.ι) ⋙ T).obj (X, Y) ⟶ ((P.ι.prod Q.ι) ⋙ T).obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'),
        e (f ⊗ₜ[k] g) = ((P.ι.prod Q.ι) ⋙ T).map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h X.obj X'.obj Y.obj Y'.obj
  refine ⟨(TensorProduct.congr (InducedCategory.homLinearEquiv (R := k))
    (InducedCategory.homLinearEquiv (R := k))).trans e, fun f g => ?_⟩
  exact (congrArg e (TensorProduct.congr_tmul _ _ f g)).trans (he f.hom g.hom)

/-- Isomorphisms on tensor products of morphism spaces pass to a full subcategory of the
target that contains the image. -/
theorem exists_homEquiv_lift (T : C × D ⥤ E)
    (h : ∀ (X X' : C) (Y Y' : D),
      ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
        ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (R : ObjectProperty E) (hR : ∀ Z, R (T.obj Z)) (X X' : C) (Y Y' : D) :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
        ((R.lift T hR).obj (X, Y) ⟶ (R.lift T hR).obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = (R.lift T hR).map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h X X' Y Y'
  let φ : ((R.lift T hR).obj (X, Y) ⟶ (R.lift T hR).obj (X', Y')) ≃ₗ[k]
      (T.obj (X, Y) ⟶ T.obj (X', Y')) := InducedCategory.homLinearEquiv (R := k)
  refine ⟨e.trans φ.symm, fun f g => ?_⟩
  apply φ.injective
  exact (φ.apply_symm_apply _).trans (he f g)

/-- Any object of a preadditive category is the biproduct of the one-member family
consisting of itself. -/
theorem exists_bicone_fin_one (A : E) :
    ∃ b : Bicone (fun _ : Fin 1 => A), Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ A) := by
  refine ⟨{ pt := A, π := fun _ => 𝟙 A, ι := fun _ => 𝟙 A, ι_π := fun i j => ?_ }, ⟨?_⟩,
    ⟨Iso.refl _⟩⟩
  · have : i = j := Subsingleton.elim i j
    subst this
    simp
  · exact isBilimitOfTotal _ (by simp)

/-- A biproduct of a finite family is also a biproduct of any family that is isomorphic to
it member by member. -/
theorem exists_bicone_of_iso {J : Type*} [Fintype J] {F G : J → E} (i : ∀ j, F j ≅ G j)
    (b : Bicone F) (hb : b.IsBilimit) :
    ∃ b' : Bicone G, Nonempty b'.IsBilimit ∧ b'.pt = b.pt := by
  classical
  let b' : Bicone G :=
    { pt := b.pt
      π := fun j => b.π j ≫ (i j).hom
      ι := fun j => (i j).inv ≫ b.ι j
      ι_π := fun j j' => by
        by_cases hj : j = j'
        · subst hj
          simp
        · simp [hj, bicone_ι_π_ne_assoc b hj] }
  refine ⟨b', ⟨isBilimitOfTotal b' ?_⟩, rfl⟩
  simpa [b'] using IsBilimit.total hb

/-- If every member of a finite family `F` is a retract of the corresponding member of a
family `G`, then a biproduct of `F` is a retract of the point of any bicone over `G`. -/
theorem exists_retract_of_bicone {J : Type*} [Fintype J] {F G : J → E}
    (s : ∀ j, F j ⟶ G j) (r : ∀ j, G j ⟶ F j) (hsr : ∀ j, s j ≫ r j = 𝟙 (F j))
    (c : Bicone F) (hc : c.IsBilimit) (b : Bicone G) :
    ∃ (i : c.pt ⟶ b.pt) (p : b.pt ⟶ c.pt), i ≫ p = 𝟙 c.pt := by
  classical
  refine ⟨∑ j, c.π j ≫ s j ≫ b.ι j, ∑ j, b.π j ≫ r j ≫ c.ι j, ?_⟩
  rw [Preadditive.sum_comp, ← IsBilimit.total hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · rw [Category.assoc, Category.assoc, bicone_ι_π_self_assoc, reassoc_of% (hsr j)]
  · intro j' _ hj'
    rw [Category.assoc, Category.assoc, bicone_ι_π_ne_assoc b (Ne.symm hj'), zero_comp,
      comp_zero, comp_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end TensorCat

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u₁ u₂ u₃

end TensorCat
