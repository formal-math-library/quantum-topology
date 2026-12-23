/-
First examples and consequences of the definitions of right module categories.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.TransitiveIndecomposable
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.DualNumberModules
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.GroupTheoretical.GeneratedIndecomposable
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.Lemmas.TensorCat.VecFusion
import Canon.TensorCat.RightModuleCategory

/-!
# Examples of right module categories

* `TensorCat.isRightModuleCategory_self`: a multitensor category is a right module category
  over itself; a tensor category is moreover indecomposable
  (`TensorCat.isIndecomposableRightModuleCategory_self`).
* `TensorCat.isRightModuleEquivalent_refl`, `TensorCat.IsRightModuleEquivalent.trans`.
* `TensorCat.not_isRightModuleEquivalent_trivialRightAction`: the regular and the trivial right
  action are not equivalent, whatever the underlying categories.
* `TensorCat.not_isIndecomposableRightModuleCategory_prod`: a direct sum of two non-zero right
  module categories is not indecomposable.
* `TensorCat.not_isLinearRightAction_trivialRightAction`,
  `TensorCat.not_isRightModuleCategory_dualNumber`: actions that give no right module category.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction MonoidalOpposite

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ u

section Regular

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The tensor product of a linear monoidal category is a bilinear right action on itself. -/
theorem isLinearRightAction_self [MonoidalPreadditive C] [MonoidalLinear k C] :
    IsLinearRightAction k C C where
  add_actionHomLeft f g a := MonoidalPreadditive.add_whiskerRight (f := f) (g := g) (X := a)
  smul_actionHomLeft c _ _ f a := MonoidalLinear.smul_whiskerRight c f a
  actionHomRight_add m _ _ f g := MonoidalPreadditive.whiskerLeft_add (f := f) (g := g) (X := m)
  actionHomRight_smul c m _ _ f := MonoidalLinear.whiskerLeft_smul m c f

/-- A multitensor category is a right module category over itself. -/
theorem isRightModuleCategory_self [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsMultitensor k C] : IsRightModuleCategory k C C := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  exact
    { toIsLocallyFinite := inferInstance
      toIsLinearRightAction := isLinearRightAction_self k C
      preservesFiniteLimits_actionLeft := fun m =>
        preservesFiniteLimits_tensorLeft_of_hasRightDual m
      preservesFiniteColimits_actionLeft := fun m =>
        preservesFiniteColimits_tensorLeft_of_hasLeftDual m }

/-- A tensor category is indecomposable as a right module category over itself. -/
theorem isIndecomposableRightModuleCategory_self [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsTensor k C] : IsIndecomposableRightModuleCategory C C := by
  obtain ⟨aC, haC⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst haC
  let := MonoidalLeftAction.monoidalOppositeLeftAction C C
  open ZeroObject in
  refine GroupTheoretical.isIndecomposableModuleCategory_of_generated (𝟙_ C) (0 : C)
    (isZero_zero C) (id_ne_zero_of_bijective_algebraMap (IsTensor.unit_end (k := k) (C := C)))
    (fun p hp => ?_) (fun c => ?_) (fun n => ?_)
  · obtain ⟨r, hr⟩ := (IsTensor.unit_end (k := k) (C := C)).2 p
    have hr' : p = r • 𝟙 (𝟙_ C) := hr.symm.trans (Algebra.algebraMap_eq_smul_one r)
    subst hr'
    have h1 : (r * r - r) • 𝟙 (𝟙_ C) = 0 := by
      rw [sub_smul, sub_eq_zero]
      simpa [smul_smul] using hp
    rcases smul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 (show r * (r - 1) = 0 by rw [← h2]; ring) with h3 | h3
      · exact Or.inl (by rw [h3, zero_smul])
      · exact Or.inr (by rw [sub_eq_zero.1 h3, one_smul])
    · exact Or.inl (by rw [h2, smul_zero])
  · exact Functor.map_isZero (tensorRight (unmop c)) (isZero_zero C)
  · exact ⟨mop n, (λ_ n).inv, (λ_ n).hom, (λ_ n).inv_hom_id⟩

end Regular

section Equivalence

variable {k : Type w} [Semiring k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalRightAction C N]
  {P : Type u₄} [Category.{v₄} P] [Preadditive P] [Linear k P] [MonoidalRightAction C P]

variable (k C M) in
/-- A right module category is equivalent to itself. -/
theorem isRightModuleEquivalent_refl : IsRightModuleEquivalent k C M M :=
  ⟨𝟭 M, rightLinearOfLaxLineator (𝟭 M) (fun _ _ => Iso.refl _)
    (fun _ _ _ _ => by simp) (fun _ _ => by simp) (fun _ _ _ => by simp) (fun _ => by simp),
    inferInstance, inferInstance, inferInstance⟩

open Functor.LaxRightLinear in
/-- Equivalence of right module categories is transitive. -/
theorem IsRightModuleEquivalent.trans (h : IsRightModuleEquivalent k C M N)
    (h' : IsRightModuleEquivalent k C N P) : IsRightModuleEquivalent k C M P := by
  obtain ⟨F, _, _, _, _⟩ := h
  obtain ⟨G, _, _, _, _⟩ := h'
  refine ⟨F ⋙ G, rightLinearOfLaxLineator (F ⋙ G)
    (fun m c => Functor.RightLinear.μᵣIso G (F.obj m) c ≪≫
      G.mapIso (Functor.RightLinear.μᵣIso F m c))
    (fun m c c' f => ?_) (fun {m m'} f c => ?_) (fun m c c' => ?_) (fun m => ?_),
    inferInstance, inferInstance, inferInstance⟩
  · simp only [Iso.trans_hom, Functor.mapIso_hom,
      Functor.comp_obj, Functor.comp_map, Category.assoc, μᵣ_naturality_right_assoc,
      ← G.map_comp, μᵣ_naturality_right]
  · simp only [Iso.trans_hom, Functor.mapIso_hom,
      Functor.comp_obj, Functor.comp_map, Category.assoc, μᵣ_naturality_left_assoc,
      ← G.map_comp, μᵣ_naturality_left]
  · simp only [Iso.trans_hom, Functor.mapIso_hom,
      Functor.comp_obj, Functor.comp_map, Category.assoc, comp_actionHomLeft,
      μᵣ_naturality_left_assoc, ← G.map_comp, μᵣ_associativity]
    simp only [G.map_comp, μᵣ_associativity_assoc]
  · simp only [Iso.trans_hom, Functor.mapIso_hom,
      Functor.comp_obj, Functor.comp_map, Category.assoc, ← G.map_comp, ← μᵣ_unitality]

end Equivalence

/-- Regular and trivial actions are never equivalent: an equivalence would send every object to
a zero object, as the zero object acts as zero on the one side and as the identity on the
other. -/
theorem not_isRightModuleEquivalent_trivialRightAction (k : Type w) [Semiring k] (C : Type u₁)
    [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear k C] (D : Type u₂) [Category.{v₂} D] [Preadditive D]
    [Linear k D] (m : C) (hm : ¬ IsZero m) :
    letI := trivialRightAction C D
    ¬ IsRightModuleEquivalent k C C D := by
  let := trivialRightAction C D
  rintro ⟨F, _, _, _, _⟩
  open ZeroObject in
  exact hm (IsZero.of_full_of_faithful_of_isZero F m
    ((isZero_map_of_isEquivalence F (Functor.map_isZero (tensorLeft m) (isZero_zero C))).of_iso
      (Functor.RightLinear.μᵣIso F m (0 : C))))

/-- A direct sum of two right module categories that are both non-zero, acted on componentwise,
is not indecomposable. -/
theorem not_isIndecomposableRightModuleCategory_prod (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M₁ M₂ : Type u₂) [Category.{v₂} M₁] [Category.{v₂} M₂]
    [MonoidalRightAction C M₁] [MonoidalRightAction C M₂] (h₁ : ∃ m : M₁, ¬ IsZero m)
    (h₂ : ∃ m : M₂, ¬ IsZero m) :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction C M₁
    letI := MonoidalLeftAction.monoidalOppositeLeftAction C M₂
    letI := rightActionOfMonoidalOppositeLeftAction C (M₁ × M₂)
    ¬ IsIndecomposableRightModuleCategory C (M₁ × M₂) := by
  let := MonoidalLeftAction.monoidalOppositeLeftAction C M₁
  let := MonoidalLeftAction.monoidalOppositeLeftAction C M₂
  intro h
  obtain ⟨m₁, hm₁⟩ := h₁
  obtain ⟨m₂, hm₂⟩ := h₂
  let this : (𝟭 (M₁ × M₂)).LeftLinear Cᴹᵒᵖ :=
    leftLinearOfLaxLineator (𝟭 _) (fun _ _ => Iso.refl _)
    (fun _ _ => by simp) (fun _ _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ => by simp)
  rcases @h.2 M₁ M₂ _ _ _ _ (𝟭 _) inferInstance this with h' | h'
  · exact hm₁ (h' m₁)
  · exact hm₂ (h' m₂)

/-- The trivial right action of a category is not bilinear when some identity is not zero. -/
theorem not_isLinearRightAction_trivialRightAction (k : Type w) [CommRing k] (C : Type u₁)
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] (m : M)
    (hm : 𝟙 m ≠ 0) :
    letI := trivialRightAction C M
    ¬ IsLinearRightAction k C M := by
  let := trivialRightAction C M
  intro h
  have h0 := h.actionHomRight_add m (0 : 𝟙_ C ⟶ 𝟙_ C) 0
  change 𝟙 m = 𝟙 m + 𝟙 m at h0
  exact hm (left_eq_add.mp h0)

/-- In a braided category a morphism that stays a monomorphism when tensored on one side stays
one when tensored on the other. -/
theorem mono_whiskerRight_of_mono_whiskerLeft {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [BraidedCategory C] (X : C) {Y Z : C} (f : Y ⟶ Z) (h : Mono (X ◁ f)) :
    Mono (f ▷ X) := by
  rw [show f ▷ X = (β_ Y X).hom ≫ X ◁ f ≫ (β_ Z X).inv by
    rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]]
  infer_instance

/-- The finitely generated modules over the dual numbers, acting on themselves by the tensor
product, are not a right module category: `(ε) ⊗ -` is not exact. -/
theorem not_isRightModuleCategory_dualNumber (k : Type u) [Field k] :
    haveI := fgModuleCat_monoidalLinear_of_commRing k (DualNumber k)
    ¬ IsRightModuleCategory k (FGModuleCat.{u} (DualNumber k))
      (FGModuleCat.{u} (DualNumber k)) := by
  have := fgModuleCat_monoidalLinear_of_commRing k (DualNumber k)
  intro h
  have := h.preservesFiniteLimits_actionLeft (epsObj k)
  have := mono_epsIncl k
  have hm : Mono (epsObj k ◁ epsIncl k) :=
    inferInstanceAs (Mono ((actionLeft (FGModuleCat.{u} (DualNumber k)) (epsObj k)).map
      (epsIncl k)))
  exact not_mono_epsIncl_whiskerRight k
    (mono_whiskerRight_of_mono_whiskerLeft (epsObj k) (epsIncl k) hm)

end TensorCat
