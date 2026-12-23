/-
The centralizer of the equivariant sums of unit objects in an equivariantization.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.EquivariantFusion.Induced
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitSum
import Canon.Lemmas.TensorCat.GradingDual

/-!
# Centralizers in the equivariantization of a braided `G`-crossed category

Let `S` be a braided `G`-crossed structure on a fusion category `C`, and let `C^G` carry a
braiding `β` which on a homogeneous piece `j : W ⟶ X` of degree `g` is
`(u_g ⊗ W) ∘ c_{W,Y}`; this is the hypothesis `BraidingRule`.

* `TensorCat.BraidedGCrossed.component_one_of_centralize_isUnitSum`: an equivariant
  object that centralizes all equivariant sums of unit objects has degree `1`;
* `TensorCat.BraidedGCrossed.centralize_induced`: the induced object of an object that is
  transparent in the component of degree `1` centralizes the equivariant objects of degree `1`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace Grading

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- An object into which the homogeneous objects of degrees other than `g` map only by zero is
homogeneous of degree `g`. -/
theorem of_forall_hom_to_eq_zero {g : G} {X : C}
    (h : ∀ (a : G) (Z : C), a ≠ g → γ.component a Z → ∀ f : Z ⟶ X, f = 0) :
    γ.component g X := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine γ.of_isZero g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : b.ι j ≫ e.inv = 0 := h (d j) (Y j) hj (hY j) _
    calc 𝟙 (Y j) = (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j := by simp
      _ = 0 := by rw [h0, zero_comp]

/-- A finite sum of objects of degree `g` has degree `g`. -/
theorem of_total {g : G} {X : C} {J : Type*} [Fintype J] {Y : J → C} (ι : ∀ j, Y j ⟶ X)
    (π : ∀ j, X ⟶ Y j) (total : ∑ j, π j ≫ ι j = 𝟙 X) (hY : ∀ j, γ.component g (Y j)) :
    γ.component g X :=
  γ.of_forall_hom_eq_zero fun a Z ha hZ f => by
    rw [← Category.id_comp f, ← total, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Category.assoc, γ.eq_zero_of_ne (Ne.symm ha) (hY j) hZ (ι j ≫ f), comp_zero]

end Grading

namespace Equivariant

variable {G : Type w'} [Group G] [Fintype G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- For every object `X` some equivariant object is the direct sum of the translates `T_g X`,
with `T_h` carrying the summand of `g` to the summand of `h * g`. -/
theorem exists_induced (X : C) :
    ∃ (A : Equivariant T) (ι : ∀ g, (T.F g).obj X ⟶ A.obj) (π : ∀ g, A.obj ⟶ (T.F g).obj X),
      (∀ g, ι g ≫ π g = 𝟙 _) ∧ (∀ g g', g ≠ g' → ι g ≫ π g' = 0) ∧
        ∑ g, π g ≫ ι g = 𝟙 A.obj ∧
        ∀ h g, (T.F h).map (ι g) ≫ (A.u h).hom = (T.γ h g).hom.app X ≫ ι (h * g) :=
  ⟨ind T X, biproduct.ι (indFamily T X), biproduct.π (indFamily T X),
    fun _ => biproduct.ι_π_self _ _, fun _ _ h => biproduct.ι_π_ne _ h,
    IsBilimit.total (biproduct.isBilimit _), map_ι_indHom T X⟩

end Equivariant

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) [BraidedCategory (Equivariant S.action)]

/-- The rule that determines the braiding of the equivariantization: on a homogeneous piece
`j : W ⟶ X` of degree `g` it is the crossed braiding followed by the structure morphism of the
second factor. -/
def BraidingRule : Prop :=
  ∀ (X Y : Equivariant S.action) (g : G) (W : C) (hW : S.grading.component g W) (j : W ⟶ X.obj),
    j ▷ Y.obj ≫ (β_ X Y).hom.1 =
      (S.braiding g W hW Y.obj).hom ≫ (Y.u g).hom ▷ W ≫ Y.obj ◁ j

/-- Two equivariant objects centralize each other when the composite of the underlying
morphisms of the two braidings is the identity. -/
theorem centralize_iff_val (X Y : Equivariant S.action) :
    Centralize X Y ↔ (β_ X Y).hom.1 ≫ (β_ Y X).hom.1 = 𝟙 (X.obj ⊗ Y.obj) :=
  ⟨fun h => congrArg Subtype.val h, fun h => Equivariant.hom_ext h⟩

/-- The braiding of an equivariant object of degree `1` with any equivariant object is the
braiding of the component of degree `1`. -/
theorem braiding_val_of_component_one (hβ : S.BraidingRule) (X Y : Equivariant S.action)
    (hX : S.grading.component 1 X.obj) :
    (β_ X Y).hom.1 = (S.trivialBraiding X.obj hX Y.obj).hom := by
  have h := hβ X Y 1 X.obj hX (𝟙 _)
  erw [id_whiskerRight, Category.id_comp, Equivariant.u_one_hom] at h
  rw [trivialBraiding_hom]
  refine h.trans ?_
  simp

omit [BraidedCategory (Equivariant S.action)] in
/-- The double braiding of objects of degree `1` is natural in its first argument. -/
theorem monodromy_naturality_left {V V' W : C} (hV : S.grading.component 1 V)
    (hV' : S.grading.component 1 V') (hW : S.grading.component 1 W) (f : V ⟶ V') :
    f ▷ W ≫ (S.trivialBraiding V' hV' W).hom ≫ (S.trivialBraiding W hW V').hom =
      (S.trivialBraiding V hV W).hom ≫ (S.trivialBraiding W hW V).hom ≫ f ▷ W := by
  rw [reassoc_of% S.trivialBraiding_naturality_left hV hV' f W,
    S.trivialBraiding_naturality_right W hW f]

omit [BraidedCategory (Equivariant S.action)] in
/-- The double braiding of objects of degree `1` is natural in its second argument. -/
theorem monodromy_naturality_right {V W W' : C} (hV : S.grading.component 1 V)
    (hW : S.grading.component 1 W) (hW' : S.grading.component 1 W') (f : W ⟶ W') :
    V ◁ f ≫ (S.trivialBraiding V hV W').hom ≫ (S.trivialBraiding W' hW' V).hom =
      (S.trivialBraiding V hV W).hom ≫ (S.trivialBraiding W hW V).hom ≫ V ◁ f := by
  rw [reassoc_of% S.trivialBraiding_naturality_right V hV f,
    S.trivialBraiding_naturality_left hW hW' f]

omit [BraidedCategory (Equivariant S.action)] in
include k in
/-- A sum of copies of the unit object has degree `1`. -/
theorem component_one_of_isUnitSum [IsFusion k C] {X : C} (hX : IsUnitSum X) :
    S.grading.component 1 X := by
  obtain ⟨D⟩ := hX.nonempty_decomposition k
  exact S.grading.of_total D.ι D.π D.total fun _ => S.grading.unit_mem

omit [BraidedCategory (Equivariant S.action)] in
include k in
/-- The translates of the unit object are sums of copies of the unit object. -/
theorem isUnitSum_map_unit [IsFusion k C] (g : G) :
    IsUnitSum ((S.action.F g).obj (𝟙_ C)) :=
  (isUnitSum_tensorUnit k).of_iso (Functor.Monoidal.εIso (S.action.F g))

include k in
/-- An equivariant object that centralizes all equivariant sums of unit objects has degree
`1`. -/
theorem component_one_of_centralize_isUnitSum [Finite G] [IsFusion k C] (hβ : S.BraidingRule)
    (Z : Equivariant S.action)
    (hZ : ∀ Y : Equivariant S.action, IsUnitSum Y.obj → Centralize Z Y) :
    S.grading.component 1 Z.obj := by
  have := Fintype.ofFinite G
  have := S.grading.monoidalPreadditive
  have : ∀ g, (S.action.F g).Additive := fun g => ⟨fun {_ _ f f'} => S.map_add g f f'⟩
  have := IsLocallyFinite.hasFiniteBiproducts k C
  obtain ⟨A, ι, π, hself, hne, htot, hmap⟩ := Equivariant.exists_induced S.action (𝟙_ C)
  have hAU : IsUnitSum A.obj := IsUnitSum.of_total ι π htot S.isUnitSum_map_unit
  have hA1 := S.component_one_of_isUnitSum hAU
  refine S.grading.of_forall_hom_to_eq_zero fun g W hg hW f => ?_
  have hm := (centralize_iff_val S Z A).mp (hZ A hAU)
  rw [braiding_val_of_component_one S hβ A Z hA1] at hm
  have hg1 := S.component_one_of_isUnitSum (S.isUnitSum_map_unit (g * 1))
  have key : f ▷ (S.action.F 1).obj (𝟙_ C) = 0 := by
    calc f ▷ (S.action.F 1).obj (𝟙_ C)
        = W ◁ ι 1 ≫ (f ▷ A.obj ≫ 𝟙 (Z.obj ⊗ A.obj)) ≫ Z.obj ◁ π 1 := by
          rw [Category.comp_id, ← Category.assoc, whisker_exchange, Category.assoc,
            ← MonoidalCategory.whiskerLeft_comp]
          rw [hself, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = (S.braiding g W hW ((S.action.F 1).obj (𝟙_ C))).hom ≫
            ((S.action.F g).map (ι 1) ≫ (A.u g).hom) ▷ W ≫ A.obj ◁ f ≫
              (S.trivialBraiding A.obj hA1 Z.obj).hom ≫ Z.obj ◁ π 1 := by
          rw [← hm, reassoc_of% hβ Z A g W hW f]
          simp only [Category.assoc, comp_whiskerRight]
          rw [reassoc_of% S.braiding_naturality_right g W hW (ι 1)]
      _ = (S.braiding g W hW ((S.action.F 1).obj (𝟙_ C))).hom ≫
            (S.action.γ g 1).hom.app (𝟙_ C) ▷ W ≫ (S.action.F (g * 1)).obj (𝟙_ C) ◁ f ≫
              (S.trivialBraiding _ hg1 Z.obj).hom ≫ Z.obj ◁ (ι (g * 1) ≫ π 1) := by
          rw [hmap]
          simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
          rw [← whisker_exchange_assoc]
          rw [reassoc_of% S.trivialBraiding_naturality_left hg1 hA1 (ι (g * 1)) Z.obj]
      _ = 0 := by
          rw [hne _ _ (by simpa using hg : g * 1 ≠ 1)]
          simp
  have : W ◁ Functor.LaxMonoidal.ε (S.action.F 1) ≫ f ▷ (S.action.F 1).obj (𝟙_ C) = 0 := by
    rw [key, comp_zero]
  rw [whisker_exchange] at this
  have hf : f ▷ 𝟙_ C = 0 := by
    rw [← cancel_mono (Z.obj ◁ Functor.LaxMonoidal.ε (S.action.F 1)), this, zero_comp]
  rw [← cancel_epi (ρ_ W).hom, ← rightUnitor_naturality, hf, zero_comp, comp_zero]

omit [BraidedCategory (Equivariant S.action)] in
/-- The translates of an object of degree `1` have degree `1`. -/
theorem component_one_map (g : G) {Z : C} (hZ : S.grading.component 1 Z) :
    S.grading.component 1 ((S.action.F g).obj Z) := by
  simpa using S.map_component g 1 Z hZ

omit [BraidedCategory (Equivariant S.action)] in
/-- If an object of degree `1` is transparent in the component of degree `1`, then so is its
translate by the unit element. -/
theorem monodromy_map_one_eq_id {Z : C} (hZ : S.grading.component 1 Z)
    (h : ∀ (W : C) (hW : S.grading.component 1 W),
      (S.trivialBraiding Z hZ W).hom ≫ (S.trivialBraiding W hW Z).hom = 𝟙 (Z ⊗ W))
    (W : C) (hW : S.grading.component 1 W) :
    (S.trivialBraiding _ (S.component_one_map 1 hZ) W).hom ≫
      (S.trivialBraiding W hW ((S.action.F 1).obj Z)).hom =
      𝟙 ((S.action.F 1).obj Z ⊗ W) := by
  have h1 := S.monodromy_naturality_left (S.component_one_map 1 hZ) hZ hW
    (S.action.unitIso.app Z).hom
  rw [h W hW, Category.comp_id] at h1
  rw [← cancel_mono ((S.action.unitIso.app Z).hom ▷ W), Category.assoc, Category.id_comp]
  exact h1.symm

/-- The induced object of an object that is transparent in the component of degree `1`
centralizes every equivariant object of degree `1`. -/
theorem centralize_induced [Fintype G] (hβ : S.BraidingRule) (Z : C)
    (hZ : S.grading.component 1 Z) {A : Equivariant S.action}
    (ι : ∀ g, (S.action.F g).obj Z ⟶ A.obj) (π : ∀ g, A.obj ⟶ (S.action.F g).obj Z)
    (htot : ∑ g, π g ≫ ι g = 𝟙 A.obj)
    (hmap : ∀ h g, (S.action.F h).map (ι g) ≫ (A.u h).hom =
      (S.action.γ h g).hom.app Z ≫ ι (h * g))
    (h : ∀ (W : C) (hW : S.grading.component 1 W),
      (S.trivialBraiding Z hZ W).hom ≫ (S.trivialBraiding W hW Z).hom = 𝟙 (Z ⊗ W))
    (W : Equivariant S.action) (hW : S.grading.component 1 W.obj) :
    Centralize A W := by
  have := S.grading.monoidalPreadditive
  have hA1 : S.grading.component 1 A.obj :=
    S.grading.of_total ι π htot
      fun g => S.component_one_map g hZ
  rw [centralize_iff_val]
  set m : A.obj ⊗ W.obj ⟶ A.obj ⊗ W.obj := (β_ A W).hom.1 ≫ (β_ W A).hom.1 with hm
  have hone : ι 1 ▷ W.obj ≫ m = ι 1 ▷ W.obj := by
    rw [hm, braiding_val_of_component_one S hβ A W hA1,
      braiding_val_of_component_one S hβ W A hW,
      S.monodromy_naturality_left (S.component_one_map 1 hZ) hA1 hW (ι 1),
      reassoc_of% S.monodromy_map_one_eq_id hZ h W.obj hW]
  have hall : ∀ g, ι g ▷ W.obj ≫ m = ι g ▷ W.obj := by
    intro g
    have hequ : (S.action.F g).map m ≫ ((A ⊗ W).u g).hom = ((A ⊗ W).u g).hom ≫ m :=
      ((β_ A W).hom ≫ (β_ W A).hom).2 g
    have hu : (S.action.F g).map (ι 1 ▷ W.obj) ≫ ((A ⊗ W).u g).hom =
        δ (S.action.F g) _ W.obj ≫ ((S.action.γ g 1).hom.app Z ⊗ₘ (W.u g).hom) ≫
          ι (g * 1) ▷ W.obj := by
      change (S.action.F g).map (ι 1 ▷ W.obj) ≫ δ (S.action.F g) A.obj W.obj ≫
        ((A.u g).hom ⊗ₘ (W.u g).hom) = _
      rw [← δ_natural_left_assoc, ← tensorHom_id ((S.action.F g).map (ι 1)),
        tensorHom_comp_tensorHom, Category.id_comp, hmap,
        ← tensorHom_id (ι (g * 1)), tensorHom_comp_tensorHom, Category.comp_id]
    have h2 := congrArg (fun p => (S.action.F g).map p ≫ ((A ⊗ W).u g).hom) hone
    simp only [Functor.map_comp, Category.assoc] at h2
    rw [hequ, reassoc_of% hu, hu] at h2
    rw [cancel_epi, cancel_epi] at h2
    have h3 : ∀ g', g' = g → ι g' ▷ W.obj ≫ m = ι g' ▷ W.obj → ι g ▷ W.obj ≫ m = ι g ▷ W.obj := by
      rintro g' rfl h'
      exact h'
    exact h3 _ (mul_one g) h2
  change m = 𝟙 (A.obj ⊗ W.obj)
  rw [← Category.id_comp m]
  rw [show 𝟙 (A.obj ⊗ W.obj) = (∑ g, π g ≫ ι g) ▷ W.obj by
    rw [htot, id_whiskerRight]]
  rw [sum_whiskerRight, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun g _ => by rw [comp_whiskerRight, Category.assoc, hall g]

end BraidedGCrossed

end TensorCat
