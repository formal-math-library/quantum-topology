import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.MarkedDescent.Sections
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Existence
import Canon.Lemmas.SatakeTheory.Existence.OperationSquares
import Canon.Lemmas.SatakeTheory.Existence.PairedUniversal

/-!
# Tensor products of sections position by position

A coCartesian family of symmetric monoidal infinity-categories has coCartesian sections along a
space, which form a symmetric monoidal infinity-category.  The tensor product there of two families
of sections has as values the tensor products of their values.

See more: Lurie, *Higher algebra*, 2.1.3.

## Main results

* `SatakeTheory.exists_isPointwiseTensorOf_map`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral InfinityCat.PointwiseTensor

noncomputable section

namespace SatakeTheory

variable {B E K L : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B}

/-- The values of a family of coCartesian sections are coCartesian along the space. -/
theorem isCoCartesianEdge_app_of_sectionFamily {S T Y : SSet.{w}} {q : E ⟶ S} {g : K ⊗ T ⟶ S}
    {t : T _⦋0⦌} {z : K ⊗ L ⟶ Y} {m : Y ⟶ E} {s : L ⟶ (MarkedPair.sectionsAt q g t : SSet.{w})}
    (h : z ≫ m = K ◁ s ≫ sectionFamily q g t) (e : K _⦋1⦌) (y : L _⦋0⦌) :
    IsCoCartesianEdge q (m.app _ (z.app _ (e, L.σ 0 y))) :=
  (congrArg (fun f : K ⊗ L ⟶ E => IsCoCartesianEdge q (f.app _ (e, L.σ 0 y))) h).mpr
    ((whiskerLeft_sectionFamily_spec s).2 e y)

/-- The family of a map to the sections. -/
abbrev familyOf (s : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})) :
    K ⊗ L ⟶ E :=
  K ◁ s ≫ sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1)

theorem familyOf_comp (s : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})) :
    familyOf s ≫ p = K ◁ SSet.const (NFin.pt.{w} 1) ≫ a ▷ NFin.{w} := by
  refine (whiskerLeft_sectionFamily_spec s).1.trans ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- A family of sections with the family of a map has this map as its value. -/
theorem value_eq_of_familyOf {ν : L ⟶ NFin.{w}} {T : K ⊗ L ⟶ E} (h : IsSectionFamily p a ν T)
    {s : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
    (e : T = familyOf s) (e' : ν = SSet.const (NFin.pt 1)) :
    h.value = s ≫ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))).ι := by
  refine coCartesianSections_hom_ext ?_ ?_
  · rw [h.uncurry_value, e, Category.assoc, MonoidalClosed.uncurry_natural_left]
  · refine h.value_proj.trans (e'.trans ?_)
    refine ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
      (fibre_ι_comp (coCartesianSectionsProj p (a ▷ NFin.{w})) (NFin.pt 1))).trans ?_)).symm
    exact comp_const _ _

variable [Quasicategory B] (hp : IsCoCartesianFibration p) (τ : PointwiseTensor p)
  {s t u : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
  {z : K ⊗ L ⟶ Limits.pullback p p} (h₀ : z ≫ pullback.fst p p = familyOf s)
  (h₁ : z ≫ pullback.snd p p = familyOf t) (hu : z ≫ τ.map = familyOf u)

include hp h₀ h₁ in
/-- An operation on pairs of values moves the tuple of two families of sections. -/
theorem exists_transformation_of_isOperation {α : double.{w} ⟶ 𝟭 FinPtd.{w}}
    {d₁ : Limits.pullback p p ⟶ E} {d : Limits.pullback p p ⊗ Δ[1] ⟶ E}
    (hd : IsOperation p (pairsProj p) α τ.pair d₁ d)
    {y : L ⟶ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w})}
    (hy : z ≫ d₁ = familyOf y) (hs : IsSectionFamily p a (SSet.const (NFin.pt 1) ≫
      (nerveMap double.{w} : NFin.{w} ⟶ NFin.{w})) (z ≫ τ.pair)) :
    ∃ H : L ⊗ Δ[1] ⟶ sectionsOn p a, ι₀ ≫ H = hs.value ∧
      ι₁ ≫ H = y ≫ (underlying (coCartesianSectionsProj p (a ▷ NFin.{w}))).ι ∧
        IsCoCartesianTransformation (coCartesianSectionsProj p (a ▷ NFin.{w}))
          (ComposableArrows.mk₁ (α.app (FinPtd.of.{w} 1))) H := by
  have := quasicategory_tensor_NFin B
  have hz : ∀ {C : SSet.{w}} (φ : C ⟶ L), (K ◁ φ ≫ z) ≫ pairsProj p =
      K ◁ SSet.const (NFin.pt.{w} 1) ≫ a ▷ NFin.{w} := fun φ => by
    rw [pairsProj, Category.assoc, reassoc_of% h₀, ← familyOf_comp (φ ≫ s)]
    simp
  have h := isSectionFamily_operation hd (hz (fst L Δ[1])) (snd L Δ[1])
    (fun e v => τ.isCoCartesianEdge_pair _ (isCoCartesianEdge_app_of_sectionFamily h₀ e v.1)
      (isCoCartesianEdge_app_of_sectionFamily h₁ e v.1))
    (fun e v => isCoCartesianEdge_app_of_sectionFamily hy e v.1)
  refine ⟨h.value, ?_, ?_, ?_, fun l => hp.isCoCartesianEdge_familiesProj _ fun v => ?_⟩
  · have e := whiskerLeft_operation_zero (K := K) (ν := SSet.const (NFin.pt.{w} 1)) hd
      (Θ := K ◁ fst L Δ[1] ≫ z) (snd L Δ[1]) ι₀ (ι₀_snd L)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ι₀_fst, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, comp_const] at e
    rw [← IsSectionFamily.value_whiskerLeft]
    exact IsSectionFamily.value_congr _ _ e.1 e.2
  · have e := whiskerLeft_operation_one (K := K) (ν := SSet.const (NFin.pt.{w} 1)) hd
      (Θ := K ◁ fst L Δ[1] ≫ z) (snd L Δ[1]) ι₁ (ι₁_snd L)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ι₁_fst, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, hy, comp_const] at e
    rw [← IsSectionFamily.value_whiskerLeft]
    exact value_eq_of_familyOf _ e.1 e.2
  · refine h.value_proj.trans ((congrArg (· ≫ nerveHomotopy α) ?_).trans
      (const_whiskerRight_nerveHomotopy α (FinPtd.of.{w} 1) L))
    exact CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans ((whiskerRight_fst _ _).trans (comp_const _ _)).symm)
      ((lift_snd _ _).trans (whiskerRight_snd _ _).symm)
  · have e := h.uncurry_value
    rw [uncurry_eq_familiesMap] at e
    refine Eq.mpr (congrArg (IsCoCartesianEdge p) (congrArg (fun f => f.app (op ⦋1⦌)
      (K.σ 0 v, SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1])))) e)) ?_
    refine (congrArg (IsCoCartesianEdge p) ?_).mp
      (hd.component (z.app _ ((v, l) : (K ⊗ L : SSet.{w}) _⦋0⦌)))
    refine congrArg (fun y => d.app (op ⦋1⦌) (y, SSet.yonedaEquiv (𝟙 Δ[1]))) ?_
    refine (InfinityCat.const_app_one (A := (Δ[1] : SSet.{w})) _ (SSet.yonedaEquiv (𝟙 Δ[1]))).trans
      ((σ_naturality_apply z 0 ((v, l) : (K ⊗ L : SSet.{w}) _⦋0⦌)).symm.trans ?_)
    exact congrArg (z.app _) (Prod.ext rfl
      (InfinityCat.const_app_one (A := (Δ[1] : SSet.{w})) l (SSet.yonedaEquiv (𝟙 Δ[1]))).symm)

include hp h₀ h₁ hu in
/-- **Tensor products of sections** are those of their values. -/
theorem exists_isPointwiseTensorOf_map : ∃ x pr v,
    IsPointwiseTensorOf (coCartesianSectionsProj p (a ▷ NFin.{w})) ![s, t] x pr u v := by
  have hz : z ≫ pairsProj p = K ◁ SSet.const (NFin.pt.{w} 1) ≫ a ▷ NFin.{w} := by
    rw [pairsProj, ← Category.assoc, h₀, familyOf_comp]
  have hs := isSectionFamily_start τ.isOperation_first.start_comp hz fun e v =>
    τ.isCoCartesianEdge_pair _ (isCoCartesianEdge_app_of_sectionFamily h₀ e v)
      (isCoCartesianEdge_app_of_sectionFamily h₁ e v)
  obtain ⟨r₀, h₀₀, h₀₁, h₀c⟩ :=
    exists_transformation_of_isOperation hp τ h₀ h₁ τ.isOperation_first h₀ hs
  obtain ⟨r₁, h₁₀, h₁₁, h₁c⟩ :=
    exists_transformation_of_isOperation hp τ h₀ h₁ τ.isOperation_second h₁ hs
  obtain ⟨v, hv₀, hv₁, hvc⟩ :=
    exists_transformation_of_isOperation hp τ h₀ h₁ τ.isOperation_product hu hs
  have hf : (fold.{w}.app (FinPtd.of 1) : double.obj (FinPtd.of.{w} 1) ⟶ _) = FinPtd.fold.{w} 2 :=
    funext fun i => congrArg some (Subsingleton.elim (α := Fin 1) _ _)
  have key : ∀ {α : double.{w} ⟶ 𝟭 FinPtd.{w}} {f : FinPtd.of.{w} 2 ⟶ FinPtd.of.{w} 1}
      {H : L ⊗ Δ[1] ⟶ sectionsOn p a}, α.app (FinPtd.of.{w} 1) = f →
      IsCoCartesianTransformation (coCartesianSectionsProj p (a ▷ NFin.{w}))
          (ComposableArrows.mk₁ (α.app (FinPtd.of.{w} 1))) H →
        IsCoCartesianTransformation (coCartesianSectionsProj p (a ▷ NFin.{w}))
          (nerve.edgeMk f).edge H := by
    rintro α f H rfl h
    exact h
  have hv := key hf hvc
  exact ⟨hs.value, ![r₀, r₁], v, ⟨hs.value_proj.trans ((SSet.const_comp _ _).trans
    (congrArg SSet.const (ComposableArrows.ext₀ rfl))), Fin.forall_fin_two.2 ⟨h₀₀, h₁₀⟩,
    Fin.forall_fin_two.2 ⟨h₀₁, h₁₁⟩,
    Fin.forall_fin_two.2 ⟨key (copy_app_one 0) h₀c, key (copy_app_one 1) h₁c⟩⟩,
    ⟨hv₀, hv₁, hv.1⟩, hv⟩

end SatakeTheory

end
