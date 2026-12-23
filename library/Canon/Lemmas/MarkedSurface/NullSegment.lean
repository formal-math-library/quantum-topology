/-
Null segments of closed curves, by pieces.
-/
import Canon.Lemmas.FundamentalGroup.ClosedCurve
import Canon.Lemmas.MarkedSurface.LoopCrossings
import Canon.MarkedSurface.NullSegment

/-!
# Null segments of generic loops

A diagram of one loop returns to a point only at a crossing.  So it has no null segment exactly when
no piece of it, of at most one turn, that ends where it starts contracts.

* `MarkedSurface.isTransverseLoop_of_isGenericLoop`: generic loops of surfaces are diagrams.
* `MarkedSurface.hasNoNullSegment_iff_of_isGenericLoop`: their null segments.
-/

open Set FundamentalGroup
open scoped Manifold ContDiff

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X]

/-- A diagram of one loop has no null segment if no piece of it, of at most one turn, that ends
where it starts contracts. -/
theorem hasNoNullSegment_of_not_homotopic_refl {α : C(AddCircle (1 : ℝ), X)}
    (hα : IsTransverseLoop α) (h : ∀ s t : ℝ, s < t → t ≤ s + 1 → ∀ P : Path (α s) (α s),
      (∀ u : unitInterval, P u = α ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ))) →
        ¬ P.Homotopic (Path.refl (α s))) : HasNoNullSegment α := by
  refine ⟨hα, fun hn => ?_, ?_⟩
  · let P : Path (α ((0 : ℝ) : AddCircle (1 : ℝ))) (α ((0 : ℝ) : AddCircle (1 : ℝ))) :=
      { toFun := fun u => α (((0 : ℝ) + (u : ℝ) * (1 - 0) : ℝ) : AddCircle (1 : ℝ))
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [AddCircle.coe_period] }
    exact h 0 1 one_pos (by norm_num) P (fun _ => rfl)
      ((nullhomotopic_iff_homotopic_refl α P fun u => by simp [P]).1 hn)
  · rintro ⟨s, t, ⟨hst, hts⟩, -, β, hβn, hβ⟩
    have h0 : β ((0 : ℝ) : AddCircle (1 : ℝ)) = α s := by
      simpa using hβ 0 ⟨le_rfl, zero_le_one⟩
    let P : Path (α s) (α s) :=
      { toFun := fun u => β ((u : ℝ) : AddCircle (1 : ℝ))
        continuous_toFun := by fun_prop
        source' := by simpa using h0
        target' := by rw [← h0]; simp [AddCircle.coe_period] }
    exact h s t hst hts.le P (fun u => hβ u u.2)
      ((nullhomotopic_iff_homotopic_refl β P fun _ => rfl).1 hβn)

/-- A diagram of one loop has no null segment exactly when no piece of it, of at most one turn, that
ends where it starts contracts. -/
theorem hasNoNullSegment_iff_not_homotopic_refl [T2Space X] {α : C(AddCircle (1 : ℝ), X)}
    (hα : IsTransverseLoop α) :
    HasNoNullSegment α ↔ ∀ s t : ℝ, s < t → t ≤ s + 1 → ∀ P : Path (α s) (α s),
      (∀ u : unitInterval, P u = α ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ))) →
        ¬ P.Homotopic (Path.refl (α s)) := by
  refine ⟨?_, hasNoNullSegment_of_not_homotopic_refl hα⟩
  rintro ⟨-, h0, h1⟩ s t hst hts P hP hn
  obtain ⟨β, hβ⟩ := exists_closedCurve P
  have hβn := (nullhomotopic_iff_homotopic_refl β P hβ).2 hn
  rcases hts.lt_or_eq with hlt | rfl
  · refine h1 ⟨s, t, ⟨hst, hlt⟩, isCrossing_of_exists_chart hα
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico ⟨hst.le, hlt⟩ ⟨le_rfl, by linarith⟩).not.2 hst.ne') ?_,
      β, hβn, fun u hu => ?_⟩
    · have h2 := hP 1
      rwa [P.target, Icc.coe_one, one_mul, add_sub_cancel, eq_comm] at h2
    · exact (hβ ⟨u, hu⟩).symm.trans (hP ⟨u, hu⟩)
  · -- one turn from the time `s`
    refine h0 ?_
    have h2 : α = β.comp ⟨fun θ => θ - (s : AddCircle (1 : ℝ)), by fun_prop⟩ := by
      ext θ
      obtain ⟨r, hr, rfl⟩ := AddCircle.coe_image_Ico_eq (1 : ℝ) s ▸ mem_univ θ
      have h3 := (hβ ⟨r - s, by linarith [hr.1], by linarith [hr.2]⟩).symm.trans (hP _)
      simp only [add_sub_cancel_left, mul_one, add_sub_cancel] at h3
      exact h3.symm
    exact h2 ▸ hβn.comp_left _

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {U : Set S} (hU : IsOpen U) (hUi : U ⊆ (𝓡∂ 2).interior S)
  {α : C(AddCircle (1 : ℝ), U)}
  (hα : Surface.IsGenericLoop (𝓡∂ 2) ((ContinuousMap.mk Subtype.val).comp α))
include hU hUi hα

/-- **Generic loops are diagrams**, also in an open part of the interior of the surface. -/
theorem isTransverseLoop_of_isGenericLoop : IsTransverseLoop α :=
  exists_chart_of_val hU (exists_chart_of_pairs hα.2.2.1 fun s t hst => by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact exists_pair_chart_of_contMDiff hα.1 (hUi (α s).2) (hα.2.1 s)
      (fun h => hα.2.2.2 s t h hst) hst)

/-- **Null segments of generic loops.**  A generic loop in an open part of the interior of a surface
has no null segment exactly when no piece of it, of at most one turn, that ends where it starts
contracts. -/
theorem hasNoNullSegment_iff_of_isGenericLoop [T2Space S] :
    HasNoNullSegment α ↔ ∀ s t : ℝ, s < t → t ≤ s + 1 → ∀ P : Path (α s) (α s),
      (∀ u : unitInterval, P u = α ((s + u * (t - s) : ℝ) : AddCircle (1 : ℝ))) →
        ¬ P.Homotopic (Path.refl (α s)) :=
  hasNoNullSegment_iff_not_homotopic_refl (isTransverseLoop_of_isGenericLoop hU hUi hα)

end MarkedSurface
