/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.Proofs.CompositeAlgebraBar
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.InsertionAdjoints

/-!
# The tensor products of the bar construction as a diagram of families

The tensor products of the values of a family of algebras at the words `(0, 1, …, 1, 2)` come from
folds.
Together the folds form a natural transformation of diagrams in the pointwise structure.

## Main results

* `Supplements.exists_barFolds`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)
open HigherCat InfinityCat InfinityCat.Operators

noncomputable section

namespace Supplements

/-- The number of points is that of the source of a fold. -/
theorem fold_eq_of_source {m n : ℕ}
    (h : NFin.{1}.δ 1 (NFin.fold m).edge = NFin.{1}.δ 1 (NFin.fold n).edge) :
    (NFin.fold.{1} m).edge = (NFin.fold n).edge := by
  have h' : NFin.pt.{1} m = NFin.pt n :=
    (NFin.fold m).src_eq.symm.trans (h.trans (NFin.fold n).src_eq)
  obtain rfl : m = n := congrArg (fun v => (nerveEquiv v).card) h'
  rfl

variable {S : PrLModel} {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}
  (hΦ : Φ ≫ S.proj = fst _ _ ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1)
  {G : (NDelta.{1} 1 ⊗ Δ[1]) ⊗ Δ[1] ⟶ S.V} (hG₀ : ι₀ ≫ G = barWords ▷ Δ[1] ≫ Φ)
  {D : NDelta.{1} 1 ⊗ Δ[1] ⟶ (underlying S.proj : SSet.{1})}
  (hG₁ : ι₁ ≫ G = D ≫ (underlying S.proj).ι)
  (hG : ∀ k, IsCoCartesianEdge S.proj (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) ∧
    ∃ m, S.proj.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G)) = (NFin.fold m).edge)

/-- The pairs of a word and a stage, at one end of the family. -/
abbrev atEnd (i : Fin 2) : NDelta.{1} 1 ⊗ Δ[1] ⟶ (NDelta.{1} 1 ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm i))) (snd _ _)

/-- The pairs of a word and a stage, without the end of the family. -/
abbrev withoutEnd : (NDelta.{1} 1 ⊗ Δ[1]) ⊗ Δ[1] ⟶ NDelta.{1} 1 ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (snd _ _)

/-- The start of the cylinder at an end of the parameter. -/
theorem ι₀_atEnd (i : Fin 2) :
    ι₀ ≫ atEnd i = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, comp_lift, ι₀_fst, comp_const, Category.assoc, ι₀_fst,
      Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₀_snd, Category.assoc, ι₀_snd, comp_const]

/-- The end of the cylinder at an end of the parameter. -/
theorem ι₁_atEnd (i : Fin 2) :
    ι₁ ≫ atEnd i = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, comp_lift, ι₁_fst, comp_const, Category.assoc, ι₁_fst,
      Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₁_snd, Category.assoc, ι₁_snd, comp_const]

/-- The start of the cylinder, without its end. -/
theorem ι₀_withoutEnd : ι₀ ≫ withoutEnd = fst _ _ ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ι₀_fst_assoc, Category.assoc, ι₀_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₀_snd, Category.assoc, ι₀_snd, comp_const]

/-- The end of the cylinder, without its end. -/
theorem ι₁_withoutEnd : ι₁ ≫ withoutEnd = fst _ _ ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, ι₁_fst_assoc, Category.assoc, ι₁_fst, Category.comp_id]
  · rw [Category.assoc, lift_snd, ι₁_snd, Category.assoc, ι₁_snd, comp_const]

include hΦ hG₀ hG₁ hG in
/-- The folds lie over maps that don't vary in the family. -/
theorem barFolds_proj : G ≫ S.proj =
    withoutEnd ≫ atEnd 0 ≫ G ≫ S.proj := by
  have : NFin.{1}.IsStrictSegal := inferInstanceAs (nerve FinPtd.{1}).IsStrictSegal
  have e₀ : ι₀ ≫ G ≫ S.proj = fst _ _ ≫ barWords ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1 := by
    rw [← Category.assoc, hG₀, Category.assoc, hΦ, whiskerRight_fst_assoc]
  have e₁ : ι₁ ≫ G ≫ S.proj = SSet.const (NFin.pt 1) := by
    rw [← Category.assoc, hG₁, Category.assoc, fibre_ι_comp, comp_const]
  have s₀ : ι₀ ≫ withoutEnd ≫ atEnd 0 =
      lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ι₀ := by
    rw [← Category.assoc, ι₀_withoutEnd, Category.assoc, ι₀_atEnd, comp_lift_assoc,
      Category.comp_id, comp_const]
  have s₁ : ι₁ ≫ withoutEnd ≫ atEnd 0 =
      lift (fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ι₁ := by
    rw [← Category.assoc, ι₁_withoutEnd, Category.assoc, ι₁_atEnd, comp_lift_assoc,
      Category.comp_id, comp_const]
  have r₀ : ι₀ ≫ withoutEnd ≫ atEnd 0 ≫ G ≫ S.proj =
      fst _ _ ≫ barWords ≫ NDelta.overProj DeltaN.two ≫ NDelta.cut 1 := by
    rw [reassoc_of% s₀, e₀, lift_fst_assoc]
  have src (F : (NDelta.{1} 1 ⊗ Δ[1]) ⊗ Δ[1] ⟶ NFin.{1}) (x : (NDelta.{1} 1 ⊗ Δ[1]) _⦋0⦌) :
      NFin.{1}.δ 1 (F.app _ ((NDelta.{1} 1 ⊗ Δ[1]).σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1]))) =
        (ι₀ ≫ F).app _ x := by
    refine (δ_naturality_apply F 1 _).symm.trans (congrArg (F.app _) (Prod.ext ?_ ?_))
    · exact δ_comp_σ_succ_apply (0 : Fin 1) x
    · exact stdSimplex_δ_one_id
  have fold (x : (NDelta.{1} 1 ⊗ Δ[1]) _⦋0⦌) : ∃ m, (G ≫ S.proj).app _
      ((NDelta.{1} 1 ⊗ Δ[1]).σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) = (NFin.fold m).edge := by
    obtain ⟨-, m, hm⟩ := hG x
    exact ⟨m, (congrArg (S.proj.app (op ⦋1⦌)) (component_eq_app_σ G x)).symm.trans hm⟩
  refine cylinder_hom_ext (e₀.trans r₀.symm) ?_ fun x => ?_
  · rw [reassoc_of% s₁, e₁, comp_const]
  · let x' : (NDelta.{1} 1 ⊗ Δ[1]) _⦋0⦌ := (x.1, stdSimplex.obj₀Equiv.symm 0)
    obtain ⟨m, hm⟩ := fold x
    obtain ⟨n, hn⟩ := fold x'
    have hx : (withoutEnd ≫ atEnd 0).app (op ⦋1⦌)
        ((NDelta.{1} 1 ⊗ Δ[1]).σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) =
          ((NDelta.{1} 1 ⊗ Δ[1]).σ 0 x', SSet.yonedaEquiv (𝟙 Δ[1])) :=
      Prod.ext (Prod.ext rfl (InfinityCat.const_app_one (A := NDelta.{1} 1 ⊗ Δ[1])
        (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{1}) _⦋0⦌) (withoutEnd.app (op ⦋1⦌)
          ((NDelta.{1} 1 ⊗ Δ[1]).σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1]))))) rfl
    have hn' : (withoutEnd ≫ atEnd 0 ≫ G ≫ S.proj).app (op ⦋1⦌)
        ((NDelta.{1} 1 ⊗ Δ[1]).σ 0 x, SSet.yonedaEquiv (𝟙 Δ[1])) = (NFin.fold n).edge :=
      (congrArg ((G ≫ S.proj).app (op ⦋1⦌)) hx).trans hn
    rw [hm, hn']
    refine fold_eq_of_source ?_
    rw [← hm, ← hn', src, src, e₀, r₀]

section Maps

variable {N : SSet.{1}}

/-- The family parameter as the first factor. -/
abbrev parameterFirst : Δ[1] ⊗ (N ⊗ Δ[1]) ⟶ (N ⊗ Δ[1]) ⊗ Δ[1] :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)

/-- The start of the cylinder, with the parameter first. -/
theorem whiskerLeft_ι₀_parameterFirst :
    Δ[1] ◁ ι₀ ≫ parameterFirst = (β_ (Δ[1] : SSet.{1}) N).hom ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · rw [Category.assoc, Category.assoc, lift_fst_assoc, lift_fst, whiskerLeft_snd_assoc, ι₀_fst,
      Category.comp_id, Category.assoc, Category.assoc, ι₀_fst_assoc, braiding_hom_fst]
  · rw [Category.assoc, Category.assoc, lift_fst_assoc, lift_snd, whiskerLeft_fst, Category.assoc,
      Category.assoc, ι₀_fst_assoc, braiding_hom_snd]
  · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₀_snd, comp_const, Category.assoc,
      ι₀_snd, comp_const]

/-- The end of the cylinder, with the parameter first. -/
theorem whiskerLeft_ι₁_parameterFirst :
    Δ[1] ◁ ι₁ ≫ parameterFirst = (β_ (Δ[1] : SSet.{1}) N).hom ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
  · rw [Category.assoc, Category.assoc, lift_fst_assoc, lift_fst, whiskerLeft_snd_assoc, ι₁_fst,
      Category.comp_id, Category.assoc, Category.assoc, ι₁_fst_assoc, braiding_hom_fst]
  · rw [Category.assoc, Category.assoc, lift_fst_assoc, lift_snd, whiskerLeft_fst, Category.assoc,
      Category.assoc, ι₁_fst_assoc, braiding_hom_snd]
  · rw [Category.assoc, lift_snd, whiskerLeft_snd_assoc, ι₁_snd, comp_const, Category.assoc,
      ι₁_snd, comp_const]

/-- Forgetting the end, with the parameter first. -/
theorem parameterFirst_withoutEnd :
    parameterFirst ≫ withoutEnd = snd Δ[1] (NDelta.{1} 1 ⊗ Δ[1]) := by
  ext n x <;> rfl

/-- The map at an end of the parameter. -/
theorem lift_parameterFirst (i : Fin 2) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ parameterFirst = atEnd i := by
  ext n x <;> rfl

/-- The edge at a vertex and an end of the parameter. -/
theorem lift_atEnd (x : (NDelta.{1} 1) _⦋0⦌) (i : Fin 2) : lift (SSet.const x) (𝟙 Δ[1]) ≫ atEnd i =
    lift (SSet.const (x, stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) := by
  ext n y <;> rfl

end Maps

variable (D) in
/-- The tensor products, as families. -/
abbrev barFamilies : NDelta.{1} 1 ⟶ (ihom (Δ[1] : SSet.{1})).obj (underlying S.proj : SSet.{1}) :=
  curry ((β_ _ _).hom ≫ D)

variable (S) in
/-- Maps to families are equal if their members and their pointed sets are. -/
theorem families_hom_ext {N : SSet.{1}} {f g : N ⟶ S.families.total}
    (h : f ≫ pointwiseFun S.monoidal Δ[1] = g ≫ pointwiseFun S.monoidal Δ[1])
    (h' : f ≫ S.families.proj = g ≫ S.families.proj) : f = g :=
  (isPullback_pointwise S.monoidal Δ[1]).hom_ext h h'

include hΦ hG₀ hG₁ hG in
/-- The folds as a map to families. -/
theorem exists_foldMap : ∃ H : NDelta.{1} 1 ⊗ Δ[1] ⟶ S.families.total,
    H ≫ pointwiseFun S.monoidal Δ[1] = curry (parameterFirst ≫ G) ∧
      H ≫ S.families.proj = atEnd 0 ≫ G ≫ S.proj := by
  have w : curry (parameterFirst ≫ G) ≫ (ihom (Δ[1] : SSet.{1})).map S.proj =
      (atEnd 0 ≫ G ≫ S.proj) ≫ curry (snd Δ[1] NFin.{1}) := by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
    refine congrArg curry ((Category.assoc _ _ _).trans
      ((congrArg (parameterFirst ≫ ·) (barFolds_proj hΦ hG₀ hG₁ hG)).trans ?_))
    rw [reassoc_of% parameterFirst_withoutEnd]
  exact ⟨(isPullback_pointwise S.monoidal Δ[1]).lift _ _ w,
    (isPullback_pointwise S.monoidal Δ[1]).lift_fst _ _ w,
    (isPullback_pointwise S.monoidal Δ[1]).lift_snd _ _ w⟩

include hG₀ hG₁ hG in
/-- **The folds are a natural transformation** from the values at the words `(0, 1, …, 1, 2)` to
their tensor products. -/
theorem exists_barFolds : ∃ H : NDelta.{1} 1 ⊗ Δ[1] ⟶ S.families.total,
    ι₀ ≫ H = barWords ≫ pointwiseDiagram S.monoidal hΦ ∧
      ι₁ ≫ H = barFamilies D ≫ underlyingFamilies S.monoidal Δ[1] ∧
        ∀ x, (∃ m, S.families.proj.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) =
          (NFin.fold m).edge) ∧
            S.IsPointwiseCoCartesian (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) := by
  obtain ⟨H, hf, hp⟩ := exists_foldMap hΦ hG₀ hG₁ hG
  refine ⟨H, families_hom_ext S ?_ ?_, families_hom_ext S ?_ ?_, fun x => ⟨?_, fun i => ?_⟩⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hf).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (barWords ≫ ·)
        (pointwiseDiagram_fun (C := S.monoidal) hΦ))).symm))
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      reassoc_of% whiskerLeft_ι₀_parameterFirst, hG₀,
      BraidedCategory.braiding_naturality_right_assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hp).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (barWords ≫ ·)
        (pointwiseDiagram_proj (C := S.monoidal) hΦ))).symm))
    rw [reassoc_of% ι₀_atEnd, reassoc_of% hG₀, hΦ, whiskerRight_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hf).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (barFamilies D ≫ ·)
        (underlyingFamilies_comp_pointwiseFun S.monoidal Δ[1]))).symm))
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right,
      reassoc_of% whiskerLeft_ι₁_parameterFirst, hG₁, Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hp).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans (congrArg (barFamilies D ≫ ·)
        (underlyingFamilies_comp_proj S.monoidal Δ[1]))).symm))
    rw [reassoc_of% ι₁_atEnd, reassoc_of% hG₁, fibre_ι_comp, comp_const, comp_const, comp_const]
  · obtain ⟨-, m, hm⟩ := hG (x, stdSimplex.obj₀Equiv.symm 0)
    refine ⟨m, Eq.trans ?_ hm⟩
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hp,
      reassoc_of% lift_atEnd, Category.assoc]
  · have h : H ≫ S.familyEnd i = atEnd i ≫ G := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ SSet.evalAt S.V _) hf).trans ?_)
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, reassoc_of% lift_parameterFirst]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, h, reassoc_of% lift_atEnd]
    exact (hG _).1

end Supplements

end
