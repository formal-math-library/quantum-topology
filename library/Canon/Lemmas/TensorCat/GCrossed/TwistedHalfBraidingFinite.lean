/-
On a simple object of a fusion category there are finitely many half-braidings twisted by a
given monoidal functor.
-/
import Canon.Lemmas.Ocneanu.GaugeSpace
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.GCrossed.TwistedHalfBraiding
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Twisted half-braidings on a simple object are finitely many

Let `C` be a fusion category over an algebraically closed field `k`, `X` a simple object and `T`
a monoidal endofunctor of `C`.  The half-braidings `β Y : X ⊗ Y ⟶ T Y ⊗ X` on `X` twisted by `T`
(`TensorCat.IsTwistedHalfBraiding`) are linearly independent, as families of morphisms, already
at the chosen representatives of the classes of simple objects; these values lie in a
finite-dimensional space, so the twisted half-braidings are finitely many.

The independence is Artin's argument for characters.  Let `∑ a_j β_j = 0` be a relation between
distinct twisted half-braidings.  The relation at `Y ⊗ Z`, rewritten by the compatibility of the
`β_j` with the tensor product, minus the relation at `Z` composed with `β_1 Y`, is
`∑_{j ≠ 1} a_j ((β_j Y - β_1 Y) ▷ Z) ≫ α ≫ T Y ◁ β_j Z = 0`.  Bending the strand `T Y` by a
duality and composing with a morphism `s : X ⟶ (T Y)ᘁ ⊗ (X ⊗ Y)` turns this into a relation
`∑_{j ≠ 1} a_j c_j β_j Z = 0` with scalars `c_j`, as `X` is simple; by induction `a_j c_j = 0`.
If `a_j ≠ 0`, then every `c_j` vanishes, whatever `s`, and so `β_j Y = β_1 Y` for all `Y`, as a
non-zero morphism onto a simple object has a section.

* `TensorCat.exists_comp_eq_id_of_hom_simple`: a non-zero morphism to a simple object of a
  semisimple locally finite category has a section;
* `TensorCat.linearIndependent_isTwistedHalfBraiding`: the independence;
* `TensorCat.finite_setOf_isTwistedHalfBraiding`: the finiteness.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Bend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Bending a strand past a whiskered composite.  Let `W'` be a right dual of `W`.  For
`E : X ⊗ Y ⟶ W ⊗ X` and `b : X ⊗ Z ⟶ U ⊗ X`, bending the strand `W` of the composite
`E ▷ Z ≫ α ≫ W ◁ b` to the left, after `s : X ⟶ W' ⊗ (X ⊗ Y)`, gives `b` after the whiskering
by `Z` of `s` followed by the bent `E`. -/
theorem whiskerRight_comp_eq_bend {W W' X Y Z U : C} [ExactPairing W W']
    (s : X ⟶ W' ⊗ (X ⊗ Y)) (E : X ⊗ Y ⟶ W ⊗ X) (b : X ⊗ Z ⟶ U ⊗ X) :
    s ▷ Z ≫ (α_ W' (X ⊗ Y) Z).hom ≫ W' ◁ (E ▷ Z ≫ (α_ W X Z).hom ≫ W ◁ b) ≫
        (α_ W' W (U ⊗ X)).inv ≫ ε_ W W' ▷ (U ⊗ X) ≫ (λ_ (U ⊗ X)).hom =
      (s ≫ W' ◁ E ≫ (α_ W' W X).inv ≫ ε_ W W' ▷ X ≫ (λ_ X).hom) ▷ Z ≫ b := by
  have h1 : W' ◁ (W ◁ b) ≫ (α_ W' W (U ⊗ X)).inv ≫ ε_ W W' ▷ (U ⊗ X) ≫ (λ_ (U ⊗ X)).hom =
      (α_ W' W (X ⊗ Z)).inv ≫ ε_ W W' ▷ (X ⊗ Z) ≫ (λ_ (X ⊗ Z)).hom ≫ b := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have h2 : s ▷ Z ≫ (α_ W' (X ⊗ Y) Z).hom ≫ W' ◁ (E ▷ Z) ≫ W' ◁ (α_ W X Z).hom ≫
      (α_ W' W (X ⊗ Z)).inv ≫ ε_ W W' ▷ (X ⊗ Z) ≫ (λ_ (X ⊗ Z)).hom =
      (s ≫ W' ◁ E ≫ (α_ W' W X).inv ≫ ε_ W W' ▷ X ≫ (λ_ X).hom) ▷ Z := by
    monoidal
  rw [← h2]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h1]

end Bend

section Section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C]

include k in
/-- In a semisimple locally finite category a non-zero morphism to a simple object has a
section. -/
theorem exists_comp_eq_id_of_hom_simple {V X : C} [Simple X] {g : V ⟶ X} (hg : g ≠ 0) :
    ∃ s : X ⟶ V, s ≫ g = 𝟙 X := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k V
  have h : ∃ i, b.ι i ≫ e.inv ≫ g ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hg
    have h0 : e.inv ≫ g = 0 := hb.isColimit.hom_ext fun ⟨j⟩ => by simpa using h j
    rw [← cancel_epi e.inv, h0, comp_zero]
  obtain ⟨i, hi⟩ := h
  have := hS i
  have := isIso_of_hom_simple hi
  exact ⟨inv (b.ι i ≫ e.inv ≫ g) ≫ b.ι i ≫ e.inv, by
    rw [Category.assoc, Category.assoc, IsIso.inv_hom_id]⟩

end Section

section Finite

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]

omit [IsAlgClosed k] in
/-- A combination of half-braidings on `X` twisted by `T` that vanishes at the chosen
representatives of the classes of simple objects vanishes at every object. -/
theorem sum_smul_isTwistedHalfBraiding_eq_zero (X : C) (T : C ⥤ C) [T.Monoidal]
    (s : Finset {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β})
    (g : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β} → k)
    (hg : ∑ i ∈ s, g i • (fun a : SimpleClass C => i.1 a.out) = 0) (Z : C) :
    ∑ i ∈ s, g i • i.1 Z = 0 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  refine Ocneanu.eq_of_forall_out k (tensorLeft X) (T ⋙ tensorRight X)
    (fun Z => ∑ i ∈ s, g i • i.1 Z) (fun _ => 0) ?_ ?_ ?_ Z
  · intro Y Y' f
    change X ◁ f ≫ ∑ i ∈ s, g i • i.1 Y' = (∑ i ∈ s, g i • i.1 Y) ≫ T.map f ▷ X
    rw [Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.comp_smul, Linear.smul_comp, i.2.2.1 f]
  · intro Y Y' f
    rw [comp_zero, zero_comp]
  · intro a
    have h := congrFun hg a
    rw [Finset.sum_apply] at h
    exact h

omit [IsAlgClosed k] [IsFusion k C] in
/-- The relation that Artin's argument draws from a relation `∑ g i • β_i = 0` between twisted
half-braidings: for `β₁` not in `s'`, an object `Y`, a morphism `s₀ : X ⟶ (T Y)ᘁ ⊗ (X ⊗ Y)` and
scalars `c i` with `s₀ ≫ (the bent β_i Y - β₁ Y) = c i • 𝟙 X`, the combination
`∑ i ∈ s', (g i * c i) • β_i` vanishes. -/
theorem sum_mul_smul_isTwistedHalfBraiding_eq_zero [RigidCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (X : C) (T : C ⥤ C) [T.Monoidal]
    [DecidableEq {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β}]
    {s' : Finset {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β}}
    {β₁ : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β}} (hβ₁ : β₁ ∉ s')
    (g : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β} → k)
    (hg : ∀ Z : C, ∑ i ∈ insert β₁ s', g i • i.1 Z = 0) (Y : C)
    (s₀ : X ⟶ (T.obj Y)ᘁ ⊗ (X ⊗ Y))
    (c : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β} → k)
    (hc : ∀ i, s₀ ≫ (T.obj Y)ᘁ ◁ (i.1 Y - β₁.1 Y) ≫ (α_ (T.obj Y)ᘁ (T.obj Y) X).inv ≫
      ε_ (T.obj Y) (T.obj Y)ᘁ ▷ X ≫ (λ_ X).hom = c i • 𝟙 X) (Z : C) :
    ∑ i ∈ s', (g i * c i) • i.1 Z = 0 := by
  -- the relation at `Y ⊗ Z`
  have e1 : ∑ i ∈ insert β₁ s', g i •
      (i.1 Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) = 0 := by
    have h : ∀ i : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β},
        g i • (i.1 Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) =
          (α_ X Y Z).hom ≫ (g i • i.1 (Y ⊗ Z)) ≫ δ T Y Z ▷ X ≫
            (α_ (T.obj Y) (T.obj Z) X).hom := fun i => by
      rw [← i.2.2.2 Y Z, Linear.smul_comp, Linear.comp_smul]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      hg, zero_comp, comp_zero]
  -- the relation at `Z`, after `β₁ Y`
  have e2 : ∑ i ∈ insert β₁ s', g i •
      (β₁.1 Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) = 0 := by
    have h : ∀ i : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β},
        g i • (β₁.1 Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) =
          β₁.1 Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ (g i • i.1 Z) := fun i => by
      rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul]
    rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
      ← whiskerLeft_sum, hg, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero]
  -- their difference
  have e3 : ∑ i ∈ s', g i •
      ((i.1 Y - β₁.1 Y) ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) = 0 := by
    have hsub : ∀ a b : X ⊗ Y ⟶ T.obj Y ⊗ X, (a - b) ▷ Z = a ▷ Z - b ▷ Z := fun a b =>
      (tensorRight Z).map_sub
    have h : ∀ i : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β},
        g i • ((i.1 Y - β₁.1 Y) ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) =
          g i • (i.1 Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) -
            g i • (β₁.1 Y ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) := fun i => by
      rw [hsub, Preadditive.sub_comp, smul_sub]
    have h' : ∑ i ∈ insert β₁ s', g i •
        ((i.1 Y - β₁.1 Y) ▷ Z ≫ (α_ (T.obj Y) X Z).hom ≫ T.obj Y ◁ i.1 Z) = 0 := by
      rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, e1, e2, sub_zero]
    rw [Finset.sum_insert hβ₁, sub_self, MonoidalPreadditive.zero_whiskerRight, zero_comp,
      smul_zero, zero_add] at h'
    exact h'
  -- bend the strand `T Y`
  have e4 := congrArg (fun h => s₀ ▷ Z ≫ (α_ (T.obj Y)ᘁ (X ⊗ Y) Z).hom ≫ (T.obj Y)ᘁ ◁ h ≫
    (α_ (T.obj Y)ᘁ (T.obj Y) (T.obj Z ⊗ X)).inv ≫
      ε_ (T.obj Y) (T.obj Y)ᘁ ▷ (T.obj Z ⊗ X) ≫ (λ_ (T.obj Z ⊗ X)).hom) e3
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero] at e4
  rw [← e4]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [whiskerRight_comp_eq_bend, hc i, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Category.id_comp, smul_smul]

/-- **Distinct twisted half-braidings are linearly independent.**  On a simple object `X` of a
fusion category over an algebraically closed field, the half-braidings twisted by a monoidal
functor `T` are linearly independent, already as the families of their values at the chosen
representatives of the classes of simple objects. -/
theorem linearIndependent_isTwistedHalfBraiding (X : C) [Simple X] (T : C ⥤ C) [T.Monoidal] :
    LinearIndependent k
      (fun (β : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β})
        (a : SimpleClass C) => β.1 a.out) := by
  classical
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun g _ i hi => absurd hi (Finset.notMem_empty i)
  | insert β₁ s' hβ₁ ih =>
    intro g hg
    have hgZ := sum_smul_isTwistedHalfBraiding_eq_zero k X T _ g hg
    -- the coefficients of the members of `s'` vanish
    have hs' : ∀ j ∈ s', g j = 0 := by
      intro j hj
      by_contra hgj
      apply hβ₁
      have hj1 : j = β₁ := by
        refine Subtype.ext (funext fun Y => ?_)
        by_contra hne
        have hE : j.1 Y - β₁.1 Y ≠ 0 := sub_ne_zero.2 hne
        -- the bent difference is not zero
        have hD : (T.obj Y)ᘁ ◁ (j.1 Y - β₁.1 Y) ≫ (α_ (T.obj Y)ᘁ (T.obj Y) X).inv ≫
            ε_ (T.obj Y) (T.obj Y)ᘁ ▷ X ≫ (λ_ X).hom ≠ 0 := by
          intro h0
          apply hE
          have h := (tensorLeftHomEquiv (X ⊗ Y) (T.obj Y) (T.obj Y)ᘁ X).apply_symm_apply
            (j.1 Y - β₁.1 Y)
          rw [← h]
          change (tensorLeftHomEquiv (X ⊗ Y) (T.obj Y) (T.obj Y)ᘁ X)
            ((T.obj Y)ᘁ ◁ (j.1 Y - β₁.1 Y) ≫ (α_ (T.obj Y)ᘁ (T.obj Y) X).inv ≫
              ε_ (T.obj Y) (T.obj Y)ᘁ ▷ X ≫ (λ_ X).hom) = 0
          rw [h0]
          simp [tensorLeftHomEquiv]
        obtain ⟨s₀, hs₀⟩ := exists_comp_eq_id_of_hom_simple k hD
        have hex : ∀ i : {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X // IsTwistedHalfBraiding X T β},
            ∃ c : k, s₀ ≫ (T.obj Y)ᘁ ◁ (i.1 Y - β₁.1 Y) ≫ (α_ (T.obj Y)ᘁ (T.obj Y) X).inv ≫
              ε_ (T.obj Y) (T.obj Y)ᘁ ▷ X ≫ (λ_ X).hom = c • 𝟙 X := fun i =>
          IsLocallyFinite.exists_eq_smul_id_of_simple k X inferInstance _
        choose c hc using hex
        have h0 : ∑ i ∈ s', (g i * c i) • (fun a : SimpleClass C => i.1 a.out) = 0 := by
          funext a
          rw [Finset.sum_apply]
          exact sum_mul_smul_isTwistedHalfBraiding_eq_zero k X T hβ₁ g hgZ Y s₀ c hc a.out
        have h1 := ih (fun i => g i * c i) h0 j hj
        have hcj : c j = 0 := (mul_eq_zero.1 h1).resolve_left hgj
        have h2 := hc j
        rw [hs₀, hcj, zero_smul] at h2
        exact id_nonzero X h2
      exact hj1 ▸ hj
    -- the coefficient of `β₁` vanishes
    have hβ : g β₁ = 0 := by
      by_contra hne
      have h := hgZ (𝟙_ C)
      rw [Finset.sum_insert hβ₁,
        Finset.sum_eq_zero (fun i hi => by rw [hs' i hi, zero_smul]), add_zero] at h
      have h0 : β₁.1 (𝟙_ C) = 0 := (smul_eq_zero.1 h).resolve_left hne
      have := β₁.2.1 (𝟙_ C)
      have hid : 𝟙 (X ⊗ 𝟙_ C) = 0 := by
        rw [← IsIso.hom_inv_id (β₁.1 (𝟙_ C))]
        exact (congrArg (fun f => f ≫ inv (β₁.1 (𝟙_ C))) h0).trans zero_comp
      exact Simple.not_isZero X
        (((IsZero.iff_id_eq_zero (X ⊗ 𝟙_ C)).2 hid).of_iso (ρ_ X).symm)
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hβ
    · exact hs' i hi

include k in
/-- On a simple object of a fusion category over an algebraically closed field
there are only finitely many half-braidings twisted by a given monoidal functor: distinct ones
are linearly independent, in a space of finite dimension. -/
theorem finite_setOf_isTwistedHalfBraiding (X : C) [Simple X] (T : C ⥤ C) [T.Monoidal] :
    {β : ∀ Y : C, X ⊗ Y ⟶ T.obj Y ⊗ X | IsTwistedHalfBraiding X T β}.Finite := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : ∀ a : SimpleClass C, Module.Finite k (X ⊗ a.out ⟶ T.obj a.out ⊗ X) := fun a =>
    IsLocallyFinite.finite_hom _ _
  exact Set.finite_coe_iff.1 (linearIndependent_isTwistedHalfBraiding k X T).finite

end Finite

end TensorCat
