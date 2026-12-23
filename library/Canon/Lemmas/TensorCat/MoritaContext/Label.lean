/-
The objects of the Morita context that belong to the module category.
-/
import Canon.Lemmas.TensorCat.MoritaContext.Solution

/-!
# The objects of the Morita context that belong to the module category

An object `X` of the Morita context `B` belongs to `M` when it vanishes on `M` and takes values in
`M`. It is then, by a unitary isomorphism, the label `m` that is its value at the unit object.

* `TensorCat.MoritaContext.compareHom`: this isomorphism.
* `TensorCat.MoritaContext.exists_isStandardSolution_of_exactPairing`: a spherical duality of `X`
  gives a standard solution of the conjugate equations of `m`.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

noncomputable section

namespace TensorCat.MoritaContext

open DaggerCategory Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

attribute [local instance] DirectSum.preadditive DirectSum.linear DirectSum.daggerCategory
  TensorCat.oppositeUnitaryModuleEndDagger MonoidalCategory.selfLeftAction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [hC : IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u} [Category.{v} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [hM : IsCStarModuleCategory C M]

attribute [local instance] isCStarModuleCategory_prod_self

variable {w : C} (hw : IsZero w) {z : M} (hz : IsZero z)
  (X : (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory)

/-- The part of `compare` that changes the first component. -/
abbrev start (x : C) (q : C × M) : ((w, x ⊙ₗ q.2) : C × M) ⟶ x ⊙ₗ q := (hw.to_ _, 𝟙 _)

/-- The part of `compare` that removes the unit object. -/
abbrev finish (p : C × M) : p.1 ⊙ₗ ((𝟙_ C, z) : C × M) ⟶ p :=
  ((ρ_ p.1).hom, (isZero_actionObj hz p.1).to_ p.2)

/-- The label `m` compared with an object of `B` with the value `m` at the unit object. -/
def compare (p : C × M) :
    (functor (label hw ((functor X).obj (𝟙_ C, z)).2)).obj p ⟶ (functor X).obj p :=
  start hw p.1 ((functor X).obj (𝟙_ C, z)) ≫ μₗ (functor X) p.1 (𝟙_ C, z) ≫
    (functor X).map (finish hz p)

theorem compare_naturality {p q : C × M} (f : p ⟶ q) :
    (functor (label hw ((functor X).obj (𝟙_ C, z)).2)).map f ≫ compare hw hz X q =
      compare hw hz X p ≫ (functor X).map f := by
  have h1 : ((𝟙 w, f.1 ⊵ₗ ((functor X).obj (𝟙_ C, z)).2) :
        ((w, p.1 ⊙ₗ ((functor X).obj (𝟙_ C, z)).2) : C × M) ⟶ (w, _)) ≫
      start hw q.1 ((functor X).obj (𝟙_ C, z)) =
        start hw p.1 ((functor X).obj (𝟙_ C, z)) ≫ f.1 ⊵ₗ (functor X).obj (𝟙_ C, z) :=
    Prod.ext (hw.eq_of_src _ _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h2 : f.1 ⊵ₗ ((𝟙_ C, z) : C × M) ≫ finish hz q = finish hz p ≫ f :=
    Prod.ext (rightUnitor_naturality f.1) ((isZero_actionObj hz p.1).eq_of_src _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  rw [Category.assoc, μₗ_naturality_left_assoc, ← Functor.map_comp, h2, Functor.map_comp]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

theorem compare_action (c : C) (p : C × M) :
    δₗ (functor (label hw ((functor X).obj (𝟙_ C, z)).2)) c p ≫ c ⊴ₗ compare hw hz X p =
      compare hw hz X (c ⊙ₗ p) ≫ δₗ (functor X) c p := by
  have h1 : ((hw.to_ _, (αₗ c p.1 _).hom) : ((w, (c ⊗ p.1) ⊙ₗ ((functor X).obj (𝟙_ C, z)).2) :
        C × M) ⟶ c ⊙ₗ ((w, p.1 ⊙ₗ ((functor X).obj (𝟙_ C, z)).2) : C × M)) ≫
      c ⊴ₗ start hw p.1 ((functor X).obj (𝟙_ C, z)) =
      start hw (c ⊗ p.1) ((functor X).obj (𝟙_ C, z)) ≫ (αₗ c p.1 _).hom :=
    Prod.ext (hw.eq_of_src _ _) (by
      change (αₗ c p.1 _).hom ≫ c ⊴ₗ 𝟙 _ = 𝟙 _ ≫ (αₗ c p.1 _).hom
      simp)
  have h2 : (αₗ c p.1 ((𝟙_ C, z) : C × M)).hom ≫ c ⊴ₗ finish hz p = finish hz (c ⊙ₗ p) :=
    Prod.ext (rightUnitor_tensor_hom c p.1).symm ((isZero_actionObj hz _).eq_of_src _ _)
  have h3 : c ⊴ₗ (μₗ (functor X) p.1 (𝟙_ C, z) ≫ (functor X).map (finish hz p)) =
      (αₗ c p.1 _).inv ≫ μₗ (functor X) (c ⊗ p.1) (𝟙_ C, z) ≫
        (functor X).map (finish hz (c ⊙ₗ p)) ≫ δₗ (functor X) c p := by
    rw [← cancel_mono (μₗ (functor X) c p)]
    simp only [Category.assoc, δₗ_comp_μₗ, actionHomRight_comp, μₗ_naturality_right]
    rw [Iso.eq_inv_comp, ← h2, Functor.map_comp, Category.comp_id, μₗ_associativity_assoc]
  refine (congrArg (_ ≫ ·) (actionHomRight_comp c _ _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans ?_
  rw [h3, Category.assoc, Iso.hom_inv_id_assoc]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

theorem compare_comp_dagger (p : C × M) :
    compare hw hz X p ≫ dagger (compare hw hz X p) = 𝟙 _ := by
  have h1 : start hw p.1 ((functor X).obj (𝟙_ C, z)) ≫ dagger (start hw p.1 _) = 𝟙 _ :=
    Prod.ext (hw.eq_of_src _ _) (by
      change 𝟙 _ ≫ dagger (𝟙 _) = 𝟙 _
      rw [dagger_id, Category.comp_id])
  have h2 : finish hz p ≫ dagger (finish hz p) = 𝟙 _ :=
    Prod.ext (by
      change (ρ_ p.1).hom ≫ dagger (ρ_ p.1).hom = 𝟙 _
      rw [IsUnitaryFusion.dagger_rightUnitor, Iso.hom_inv_id])
      ((isZero_actionObj hz _).eq_of_src _ _)
  have h3 : (μₗ (functor X) p.1 (𝟙_ C, z) ≫ (functor X).map (finish hz p)) ≫
      dagger (μₗ (functor X) p.1 (𝟙_ C, z) ≫ (functor X).map (finish hz p)) = 𝟙 _ := by
    rw [dagger_comp, ← X.property.1, X.property.2, Category.assoc, ← Functor.map_comp_assoc, h2,
      CategoryTheory.Functor.map_id, Category.id_comp, μₗ_comp_δₗ]
  refine (congrArg (compare hw hz X p ≫ ·) (dagger_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h3).trans (Category.id_comp _)))).trans h1)

omit hC [IsCStarFusion C] hM in
/-- A functor that vanishes on `M` does not see the second component of a morphism. -/
theorem map_eq_id (h0 : ∀ n, IsZero ((functor X).obj (w, n))) (p : C × M) (e : p.2 ⟶ p.2) :
    (functor X).map ((𝟙 p.1, e) : p ⟶ p) = 𝟙 _ := by
  have h : (functor X).map ((0, 𝟙 p.2 - e) : p ⟶ p) = 0 := by
    have h' : @Eq (p ⟶ p) (0, 𝟙 p.2 - e) (((0, 𝟙 p.2 - e) : p ⟶ (w, p.2)) ≫
        ((0, 𝟙 p.2) : ((w, p.2) : C × M) ⟶ p)) := by
      refine Prod.ext ?_ (Category.comp_id (𝟙 p.2 - e)).symm
      exact (zero_comp (f := (0 : w ⟶ p.1))).symm
    rw [h', CategoryTheory.Functor.map_comp, (h0 p.2).eq_zero_of_tgt ((functor X).map _), zero_comp]
  have h2 : ((𝟙 p.1, e) : p ⟶ p) = 𝟙 p - ((0, 𝟙 p.2 - e) : p ⟶ p) :=
    Prod.ext (sub_zero _).symm (sub_sub_cancel _ _).symm
  rw [h2, Functor.map_sub, h, sub_zero, CategoryTheory.Functor.map_id]

theorem dagger_comp_compare (h0 : ∀ n, IsZero ((functor X).obj (w, n)))
    (h1 : IsZero ((functor X).obj (𝟙_ C, z)).1) (p : C × M) :
    dagger (compare hw hz X p) ≫ compare hw hz X p = 𝟙 _ := by
  have h2 : dagger (start hw p.1 ((functor X).obj (𝟙_ C, z))) ≫ start hw p.1 _ = 𝟙 _ :=
    Prod.ext ((isZero_tensor_right h1 p.1).eq_of_src _ _) (by
      change dagger (𝟙 _) ≫ 𝟙 _ = 𝟙 _
      rw [dagger_id, Category.comp_id])
  have h3 : (functor X).map (dagger (finish hz p)) ≫ (functor X).map (finish hz p) = 𝟙 _ := by
    have h : dagger (finish hz p) ≫ finish hz p =
        ((𝟙 p.1, dagger ((isZero_actionObj hz p.1).to_ p.2) ≫ (isZero_actionObj hz p.1).to_ p.2) :
          p ⟶ p) :=
      Prod.ext (by
        change dagger (ρ_ p.1).hom ≫ (ρ_ p.1).hom = 𝟙 _
        rw [IsUnitaryFusion.dagger_rightUnitor, Iso.inv_hom_id]) rfl
    rw [← CategoryTheory.Functor.map_comp, h, map_eq_id X h0]
  have h4 : dagger (μₗ (functor X) p.1 (𝟙_ C, z) ≫ (functor X).map (finish hz p)) ≫
      (μₗ (functor X) p.1 (𝟙_ C, z) ≫ (functor X).map (finish hz p)) = 𝟙 _ := by
    rw [dagger_comp, ← X.property.1, X.property.2, Category.assoc, δₗ_comp_μₗ_assoc, h3]
  refine (congrArg (· ≫ compare hw hz X p) (dagger_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h2).trans (Category.id_comp _)))).trans h4)

/-- An object of `B` that vanishes on `M` and takes values in `M` is a label. -/
def compareHom : label hw ((functor X).obj (𝟙_ C, z)).2 ⟶ X :=
  ObjectProperty.homMk (Quiver.Hom.mop
    ⟨{  app := compare hw hz X
        naturality := fun _ _ f => compare_naturality hw hz X f }, compare_action hw hz X⟩)

theorem compareHom_comp_dagger :
    compareHom hw hz X ≫ dagger (compareHom hw hz X) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext (compare_comp_dagger hw hz X)))

theorem dagger_comp_compareHom (h0 : ∀ n, IsZero ((functor X).obj (w, n)))
    (h1 : IsZero ((functor X).obj (𝟙_ C, z)).1) :
    dagger (compareHom hw hz X) ≫ compareHom hw hz X = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext
    (dagger_comp_compare hw hz X h0 h1)))

variable {X} {Y : (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory}

theorem dagger_whiskerRight {X' : (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory}
    (f : X ⟶ X') : dagger (f ▷ Y) = dagger f ▷ Y :=
  ObjectProperty.hom_ext _ (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun p =>
    (Y.property.1 (app f p)).symm))

theorem dagger_whiskerLeft {X' : (oppositeUnitaryModuleEnd C (C × M)).FullSubcategory}
    (f : X ⟶ X') : dagger (Y ◁ f) = Y ◁ dagger f :=
  rfl

include hw hz in
/-- A spherical duality of an object of `B` that belongs to `M` gives a standard solution. -/
theorem exists_isStandardSolution_of_exactPairing [ExactPairing X Y]
    (h0 : ∀ n, IsZero ((functor X).obj (w, n))) (h1 : IsZero ((functor X).obj (𝟙_ C, z)).1) {d : ℝ}
    (hd : ∀ p : C × M, app (η_ X Y ≫ dagger (η_ X Y)) p = ((d : ℂ) • 𝟙 p.1, 0))
    (hs : ∀ f : X ⟶ X, ∃ t : ℂ, ∀ p : C × M,
      app (η_ X Y ≫ f ▷ Y ≫ dagger (η_ X Y)) p = (t • 𝟙 p.1, 0) ∧
      app (dagger (ε_ X Y) ≫ Y ◁ f ≫ ε_ X Y) p = (0, t • 𝟙 p.2)) :
    ∃ (conj : M ⥤ C) (_ : conj.LeftLinear C)
      (rbar : 𝟭 C ⟶ actionRight C ((functor X).obj (𝟙_ C, z)).2 ⋙ conj)
      (r : 𝟭 M ⟶ conj ⋙ actionRight C ((functor X).obj (𝟙_ C, z)).2),
      IsStandardSolution C ((functor X).obj (𝟙_ C, z)).2 conj rbar r d := by
  let i : label hw ((functor X).obj (𝟙_ C, z)).2 ≅ X :=
    ⟨compareHom hw hz X, dagger (compareHom hw hz X), compareHom_comp_dagger hw hz X,
      dagger_comp_compareHom hw hz X h0 h1⟩
  let := exactPairingCongrLeft (Y := Y) i
  have hη : η_ (label hw ((functor X).obj (𝟙_ C, z)).2) Y = η_ X Y ≫ i.inv ▷ Y := rfl
  have hε : ε_ (label hw ((functor X).obj (𝟙_ C, z)).2) Y = Y ◁ i.hom ≫ ε_ X Y := rfl
  have hi : dagger i.inv = i.hom := dagger_dagger _
  have hi' : dagger i.hom = i.inv := rfl
  refine ⟨_, _, _, _, isStandardSolution hw Y hz (fun p => ?_) (fun f => ?_)⟩
  · rw [hη, dagger_comp, dagger_whiskerRight, hi, Category.assoc, ← comp_whiskerRight_assoc,
      i.inv_hom_id, id_whiskerRight, Category.id_comp]
    exact hd p
  · obtain ⟨t, ht⟩ := hs (i.inv ≫ f ≫ i.hom)
    refine ⟨t, fun p => ?_⟩
    rw [hη, hε, dagger_comp, dagger_comp, dagger_whiskerRight, dagger_whiskerLeft, hi, hi']
    simpa using ht p

end TensorCat.MoritaContext
