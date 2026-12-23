/-
The two comparisons of the Serre objects with the value at the unit.
-/
import Canon.Lemmas.TensorCat.RadfordFourth.InducedMaps
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Serre objects as tensor products with the value at the unit

A projective presentation `P₁ ⟶ P₀ ⟶ 𝟙` with Serre traces gives the object `D`, the cokernel of
the induced morphism `Z₁ ⟶ Z₀`. For a projective `Q` with Serre object `Z` there are
isomorphisms `D ⊗ Q'' ≅ Z`, and `W ⊗ D ≅ Z` when `Q = W''`.

* `TensorCat.Presentation`, `TensorCat.Presentation.obj`: the data and the object `D`.
* `TensorCat.Presentation.right`, `TensorCat.Presentation.left`: the two comparisons.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

namespace IsSerreTrace

variable {P Z P' Z' : C} {t : (P ⟶ Z) →ₗ[k] k} {t' : (P' ⟶ Z') →ₗ[k] k}
  (ht : IsSerreTrace t) (ht' : IsSerreTrace t')

/-- The induced morphism is compatible with subtraction. -/
theorem map_sub (f g : P ⟶ P') : ht.map ht' (f - g) = ht.map ht' f - ht.map ht' g := by
  rw [eq_sub_iff_add_eq, ← map_add, sub_add_cancel]

/-- A morphism out of a quotient of a Serre object that lifts the morphism induced by a split
cokernel is an isomorphism. -/
theorem isIso_of_split {P₁ Z₁ : C} {t₁ : (P₁ ⟶ Z₁) →ₗ[k] k} (ht₁ : IsSerreTrace t₁)
    (f : P₁ ⟶ P) (π : P ⟶ P') (s : P' ⟶ P) (h : P ⟶ P₁) (hs : s ≫ π = 𝟙 P')
    (hh : h ≫ f = 𝟙 P - π ≫ s) {E : C} (c : Z ⟶ E) [Epi c] (hc : ht₁.map ht f ≫ c = 0)
    (r : E ⟶ Z') (hr : c ≫ r = ht.map ht' π) : IsIso r := by
  refine ⟨ht'.map ht s ≫ c, ?_, ?_⟩
  · rw [← cancel_epi c, ← Category.assoc, hr, ← Category.assoc, ← map_comp,
      show π ≫ s = 𝟙 P - h ≫ f by rw [hh]; abel, map_sub, map_id, map_comp ht ht₁ ht,
      Preadditive.sub_comp, Category.assoc, hc, comp_zero, sub_zero, Category.id_comp,
      Category.comp_id]
  · rw [Category.assoc, hr, ← map_comp, hs, map_id]

end IsSerreTrace

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k C) in
/-- A projective presentation of the unit together with Serre traces of its two objects. -/
structure Presentation where
  /-- The relations. -/
  P₁ : C
  /-- The generators. -/
  P₀ : C
  /-- The Serre object of the relations. -/
  Z₁ : C
  /-- The Serre object of the generators. -/
  Z₀ : C
  /-- The Serre trace of the relations. -/
  t₁ : (P₁ ⟶ Z₁) →ₗ[k] k
  /-- The Serre trace of the generators. -/
  t₀ : (P₀ ⟶ Z₀) →ₗ[k] k
  /-- `t₁` is a Serre trace. -/
  ht₁ : IsSerreTrace t₁
  /-- `t₀` is a Serre trace. -/
  ht₀ : IsSerreTrace t₀
  /-- The relation morphism. -/
  f : P₁ ⟶ P₀
  /-- The augmentation. -/
  p : P₀ ⟶ 𝟙_ C
  /-- The composite vanishes. -/
  w : f ≫ p = 0
  /-- The presentation is exact. -/
  exact : (ShortComplex.mk f p w).Exact
  /-- The augmentation is an epimorphism. -/
  epi : Epi p
  /-- The generators are projective. -/
  projective : Projective P₀

namespace Presentation

variable (A : Presentation k C)

/-- The value at the unit of the Serre functor, as a cokernel. -/
noncomputable def obj : C := cokernel (A.ht₁.map A.ht₀ A.f)

/-- The projection to the value at the unit. -/
noncomputable def proj : A.Z₀ ⟶ A.obj := cokernel.π _

instance : Epi A.proj := inferInstanceAs (Epi (cokernel.π _))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The relations die in the cokernel. -/
theorem map_comp_proj : A.ht₁.map A.ht₀ A.f ≫ A.proj = 0 := cokernel.condition _

variable [RigidCategory C]

instance (X : C) : (tensorRight X).IsLeftAdjoint := (tensorRightAdjunction X Xᘁ).isLeftAdjoint
instance (X : C) : (tensorLeft X).IsLeftAdjoint :=
  (tensorLeftAdjunction (ᘁX : C) X).isLeftAdjoint
instance (X : C) : (tensorRight X).IsRightAdjoint :=
  (tensorRightAdjunction (ᘁX : C) X).isRightAdjoint
instance (X : C) : (tensorLeft X).IsRightAdjoint := (tensorLeftAdjunction X Xᘁ).isRightAdjoint

section Right

variable (Q Q' Q'' : C) [ExactPairing Q Q'] [ExactPairing Q' Q''] {Z : C}
  {t : (Q ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)

omit [RigidCategory C] in
/-- The relations die under the right comparison. -/
theorem right_condition :
    A.ht₁.map A.ht₀ A.f ▷ Q'' ≫
      (A.ht₀.traceRight Q Q' Q'').map ht (A.p ▷ Q ≫ (λ_ Q).hom) = 0 := by
  rw [← IsSerreTrace.map_whiskerRight A.ht₁ A.ht₀ Q Q' Q'', ← IsSerreTrace.map_comp,
    ← comp_whiskerRight_assoc, A.w,
    MonoidalPreadditive.zero_whiskerRight, zero_comp, IsSerreTrace.map_zero]

/-- The right comparison `D ⊗ Q'' ⟶ Z`. -/
noncomputable def right : A.obj ⊗ Q'' ⟶ Z :=
  (tensorRightHomEquiv _ Q'' Q''ᘁ _).symm (cokernel.desc _
    (tensorRightHomEquiv _ Q'' Q''ᘁ _
      ((A.ht₀.traceRight Q Q' Q'').map ht (A.p ▷ Q ≫ (λ_ Q).hom)))
    (by
      apply (tensorRightHomEquiv _ Q'' Q''ᘁ _).symm.injective
      rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, A.right_condition]
      simp [tensorRightHomEquiv]))

/-- The defining equation of the right comparison. -/
@[reassoc]
theorem proj_right :
    A.proj ▷ Q'' ≫ A.right Q Q' Q'' ht =
      (A.ht₀.traceRight Q Q' Q'').map ht (A.p ▷ Q ≫ (λ_ Q).hom) := by
  rw [right]
  erw [← tensorRightHomEquiv_symm_naturality, cokernel.π_desc]
  exact Equiv.symm_apply_apply _ _

instance : Epi (A.proj ▷ Q'') := (tensorRight Q'').map_epi A.proj

/-- The right comparison is an isomorphism at a projective object. -/
theorem isIso_right [Projective Q] : IsIso (A.right Q Q' Q'' ht) := by
  have : Projective (A.P₀ ⊗ Q) :=
    (tensorRightAdjunction Q Q').map_projective A.P₀ A.projective
  have := A.epi
  have : Epi (A.p ▷ Q) := (tensorRight Q).map_epi A.p
  have hsplit : ∃ s, s ≫ (A.p ▷ Q ≫ (λ_ Q).hom) = 𝟙 Q := Projective.factors (𝟙 Q) _
  obtain ⟨s, hs⟩ := hsplit
  have hE : ((ShortComplex.mk A.f A.p A.w).map (tensorRight Q)).Exact :=
    A.exact.map (tensorRight Q)
  obtain ⟨h, hh⟩ : ∃ h : A.P₀ ⊗ Q ⟶ A.P₁ ⊗ Q,
      h ≫ A.f ▷ Q = 𝟙 _ - (A.p ▷ Q ≫ (λ_ Q).hom) ≫ s := by
    have hz : (𝟙 (A.P₀ ⊗ Q) - (A.p ▷ Q ≫ (λ_ Q).hom) ≫ s) ≫ A.p ▷ Q = 0 := by
      rw [← cancel_mono (λ_ Q).hom]
      simp only [Preadditive.sub_comp, Category.assoc, hs, Category.id_comp, Category.comp_id,
        sub_self, zero_comp]
    exact ⟨hE.liftFromProjective _ hz, hE.liftFromProjective_comp _ hz⟩
  exact IsSerreTrace.isIso_of_split (A.ht₀.traceRight Q Q' Q'') ht (A.ht₁.traceRight Q Q' Q'')
    (A.f ▷ Q) _ s h hs hh (A.proj ▷ Q'')
    (by rw [IsSerreTrace.map_whiskerRight A.ht₁ A.ht₀ Q Q' Q'', ← comp_whiskerRight,
      A.map_comp_proj, MonoidalPreadditive.zero_whiskerRight])
    _ (A.proj_right Q Q' Q'' ht)

end Right

section Left

variable (W W' W'' : C) [ExactPairing W W'] [ExactPairing W' W''] {Z : C}
  {t : (W'' ⟶ Z) →ₗ[k] k} (ht : IsSerreTrace t)

omit [RigidCategory C] in
/-- The relations die under the left comparison. -/
theorem left_condition :
    W ◁ A.ht₁.map A.ht₀ A.f ≫
      (A.ht₀.traceLeft W W' W'').map ht (W'' ◁ A.p ≫ (ρ_ W'').hom) = 0 := by
  rw [← IsSerreTrace.map_whiskerLeft A.ht₁ A.ht₀ W W' W'', ← IsSerreTrace.map_comp,
    ← MonoidalCategory.whiskerLeft_comp_assoc, A.w, MonoidalPreadditive.whiskerLeft_zero,
    zero_comp, IsSerreTrace.map_zero]

/-- The left comparison `W ⊗ D ⟶ Z`. -/
noncomputable def left : W ⊗ A.obj ⟶ Z :=
  (tensorLeftHomEquiv _ (ᘁW : C) W _).symm (cokernel.desc _
    (tensorLeftHomEquiv _ (ᘁW : C) W _
      ((A.ht₀.traceLeft W W' W'').map ht (W'' ◁ A.p ≫ (ρ_ W'').hom)))
    (by
      apply (tensorLeftHomEquiv _ (ᘁW : C) W _).symm.injective
      rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, A.left_condition]
      simp [tensorLeftHomEquiv]))

/-- The defining equation of the left comparison. -/
@[reassoc]
theorem proj_left :
    W ◁ A.proj ≫ A.left W W' W'' ht =
      (A.ht₀.traceLeft W W' W'').map ht (W'' ◁ A.p ≫ (ρ_ W'').hom) := by
  rw [left]
  erw [← tensorLeftHomEquiv_symm_naturality, cokernel.π_desc]
  exact Equiv.symm_apply_apply _ _

instance : Epi (W ◁ A.proj) := (tensorLeft W).map_epi A.proj

/-- The left comparison is an isomorphism at a projective double dual. -/
theorem isIso_left [Projective W''] : IsIso (A.left W W' W'' ht) := by
  have : Projective (W'' ⊗ A.P₀) :=
    (tensorLeftAdjunction W' W'').map_projective A.P₀ A.projective
  have := A.epi
  have : Epi (W'' ◁ A.p) := (tensorLeft W'').map_epi A.p
  have hsplit : ∃ s, s ≫ (W'' ◁ A.p ≫ (ρ_ W'').hom) = 𝟙 W'' := Projective.factors (𝟙 W'') _
  obtain ⟨s, hs⟩ := hsplit
  have hE : ((ShortComplex.mk A.f A.p A.w).map (tensorLeft W'')).Exact :=
    A.exact.map (tensorLeft W'')
  obtain ⟨h, hh⟩ : ∃ h : W'' ⊗ A.P₀ ⟶ W'' ⊗ A.P₁,
      h ≫ W'' ◁ A.f = 𝟙 _ - (W'' ◁ A.p ≫ (ρ_ W'').hom) ≫ s := by
    have hz : (𝟙 (W'' ⊗ A.P₀) - (W'' ◁ A.p ≫ (ρ_ W'').hom) ≫ s) ≫ W'' ◁ A.p = 0 := by
      rw [← cancel_mono (ρ_ W'').hom]
      simp only [Preadditive.sub_comp, Category.assoc, hs, Category.id_comp, Category.comp_id,
        sub_self, zero_comp]
    exact ⟨hE.liftFromProjective _ hz, hE.liftFromProjective_comp _ hz⟩
  exact IsSerreTrace.isIso_of_split (A.ht₀.traceLeft W W' W'') ht (A.ht₁.traceLeft W W' W'')
    (W'' ◁ A.f) _ s h hs hh (W ◁ A.proj)
    (by rw [IsSerreTrace.map_whiskerLeft A.ht₁ A.ht₀ W W' W'',
      ← MonoidalCategory.whiskerLeft_comp, A.map_comp_proj, MonoidalPreadditive.whiskerLeft_zero])
    _ (A.proj_left W W' W'' ht)

end Left

end Presentation

end TensorCat
