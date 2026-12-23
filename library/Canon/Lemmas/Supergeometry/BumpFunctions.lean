import Canon.Lemmas.Supergeometry.FunctionsSheaf.Universal
import Canon.Lemmas.Supergeometry.Points
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bump functions on supermanifolds

## Main results

* `Supermanifold.exists_bump`: functions that are one near a point and zero outside a neighbourhood.
* `Supermanifold.ModuleSheaf.exists_restrict_eq`: near a point every section of a family of
  topological vector spaces is the restriction of a section on a larger open set.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

/-- Sections on two open sets that agree on the intersection are restrictions of one section. -/
theorem ModuleSheaf.exists_glue_two (N : ModuleSheaf S) {U W W' : Opens S.space} (h : W ≤ U)
    (h' : W' ≤ U) (hU : U ≤ W ⊔ W') {x : N.sections W} {y : N.sections W'}
    (e : N.restrict (inf_le_left : W ⊓ W' ≤ W) x = N.restrict inf_le_right y) :
    ∃ z : N.sections U, N.restrict h z = x ∧ N.restrict h' z = y := by
  let O : ULift.{u} Bool → Opens S.space := fun i => cond i.down W W'
  have hO : iSup O = U := le_antisymm (iSup_le fun i => by rcases i with ⟨_ | _⟩ <;> assumption)
    (hU.trans (sup_le (le_iSup O ⟨true⟩) (le_iSup O ⟨false⟩)))
  subst hO
  have e' : N.restrict (inf_le_left : W' ⊓ W ≤ W') y = N.restrict inf_le_right x := by
    have := congrArg (N.restrict (le_inf inf_le_right inf_le_left : W' ⊓ W ≤ W ⊓ W')) e
    rw [N.restrict_restrict, N.restrict_restrict] at this
    exact this.symm
  obtain ⟨z, hz, -⟩ := N.glue O (fun i => match i with | ⟨true⟩ => x | ⟨false⟩ => y) fun i j => by
    rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩
    exacts [rfl, e', e, rfl]
  exact ⟨z, hz ⟨true⟩, hz ⟨false⟩⟩

/-- For every point of an open set `W` there is a function which is one near the point and zero on
an open set that covers the supermanifold together with `W`. -/
theorem exists_bump {W : Opens S.space} {x : S.space} (hx : x ∈ W) :
    ∃ (a : S.functions ⊤) (V O : Opens S.space), x ∈ V ∧ V ≤ W ∧ W ⊔ O = ⊤ ∧
      S.restrict (le_top : V ≤ ⊤) a = 1 ∧ S.restrict (le_top : O ≤ ⊤) a = 0 := by
  let x' := S.chartPoint x (S.mem_chartDomain x) hx
  obtain ⟨r, hr, hrW⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((S.chartCoords x W).2.mem_nhds x'.2)
  let f : ContDiffBump x'.1 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let s := (S.chartTriv x _ (S.chartCoords_le x W)).symm ⟨fun y => algebraMap ℝ _ (f y.1),
    fun i => by
      have h (y : S.chartCoords x W) : (Pi.basisFun ℝ (Fin S.oddDim)).ExteriorAlgebra.repr
          (algebraMap ℝ _ (f y.1)) i =
            f y.1 • (Pi.basisFun ℝ (Fin S.oddDim)).ExteriorAlgebra.repr 1 i := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply]
      simp only [h]
      exact (f.contDiff.contMDiff.comp contMDiff_subtype_val).smul contMDiff_const⟩
  have key (Q : Opens (EuclideanSpace ℝ (Fin S.evenDim))) (hQ : Q ≤ S.chartCoords x W) (c : ℝ)
      (hc : ∀ y ∈ Q, f y = c) :
      S.restrict (chartPreimage_mono (S.chartMap x) hQ) s = algebraMap ℝ _ c := by
    refine (S.chartTriv x Q (hQ.trans (S.chartCoords_le x W))).injective
      (Subtype.ext (funext fun y => ?_))
    rw [S.chartTriv_restrict _ _ _ hQ (S.chartCoords_le x W), AlgEquiv.apply_symm_apply,
      AlgEquiv.commutes]
    exact congrArg (algebraMap ℝ (ExteriorAlgebra ℝ (Fin S.oddDim → ℝ))) (hc y y.2)
  let K : Set S.space :=
    (fun y => ((S.chartMap x).symm y).1) '' (Subtype.val ⁻¹' Metric.closedBall x'.1 r)
  have hK : IsClosed K := by
    refine (IsCompact.image ?_
      (continuous_subtype_val.comp (S.chartMap x).symm.continuous)).isClosed
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _)
      (by rw [Subtype.range_coe]; exact hrW.trans (S.chartCoords_le x W))
  let O : Opens S.space := ⟨Kᶜ, hK.isOpen_compl⟩
  have hD : ⊤ ≤ chartPreimage (S.chartMap x) (S.chartCoords x W) ⊔ O := fun z _ => by
    by_cases hz : z ∈ K
    · obtain ⟨y, hy, rfl⟩ := hz
      exact Or.inl ⟨(S.chartMap x).symm y, by simpa using hrW hy, rfl⟩
    · exact Or.inr hz
  obtain ⟨a, ha, ha'⟩ := (functionsSheaf S).exists_glue_two le_top le_top hD (x := s) (y := 0) (by
    let Q : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
      S.chartCoords x W ⊓ ⟨(Metric.closedBall x'.1 r)ᶜ, Metric.isClosed_closedBall.isOpen_compl⟩
    have hQ : chartPreimage (S.chartMap x) (S.chartCoords x W) ⊓ O ≤
        chartPreimage (S.chartMap x) Q := by
      rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
      exact ⟨z, ⟨hz, fun h => hz' ⟨S.chartMap x z, h, by simp⟩⟩, rfl⟩
    have := key Q inf_le_left 0 fun y hy => f.zero_of_le_dist (by
      simpa using (not_le.1 (mt Metric.mem_closedBall.2 hy.2)).le)
    refine (S.restrict_restrict hQ (chartPreimage_mono (S.chartMap x) inf_le_left) s).symm.trans ?_
    rw [this, map_zero (algebraMap ℝ _), map_zero (S.restrict hQ).toAlgHom, map_zero]
    rfl)
  let Q : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
    S.chartCoords x W ⊓ ⟨Metric.ball x'.1 (r / 2), Metric.isOpen_ball⟩
  refine ⟨a, chartPreimage (S.chartMap x) Q, O,
    ⟨⟨x, S.mem_chartDomain x⟩, ⟨x'.2, Metric.mem_ball_self (half_pos hr)⟩, rfl⟩,
    (chartPreimage_mono (S.chartMap x) inf_le_left).trans (S.chartPreimage_chartCoords_le x W),
    top_le_iff.1 (hD.trans (sup_le_sup_right (S.chartPreimage_chartCoords_le x W) O)), ?_, ha'⟩
  refine (S.restrict_restrict (chartPreimage_mono (S.chartMap x) inf_le_left) le_top a).symm.trans
    ((congrArg (S.restrict _) ha).trans ((key Q inf_le_left 1 fun y hy => ?_).trans (map_one _)))
  exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.2)

/-- Near a point every section is the restriction of a section on a larger open set. -/
theorem ModuleSheaf.exists_restrict_eq (N : ModuleSheaf S) {U W : Opens S.space} (h : W ≤ U)
    {x : S.space} (hx : x ∈ W) (y : N.sections W) :
    ∃ (z : N.sections U) (V : Opens S.space) (hV : V ≤ W), x ∈ V ∧
      N.restrict (hV.trans h) z = N.restrict hV y := by
  obtain ⟨a, V, O, hxV, hV, hO, h₁, h₀⟩ := exists_bump hx
  have hU : U ≤ W ⊔ U ⊓ O := fun t ht =>
    (hO.ge (trivial : t ∈ (⊤ : Opens S.space))).imp id fun h => ⟨ht, h⟩
  obtain ⟨z, hz, -⟩ := N.exists_glue_two h inf_le_left hU (x := S.restrict (le_top : W ≤ ⊤) a • y)
    (y := 0) (by
      rw [N.restrict_smul, S.restrict_restrict, map_zero,
        ← S.restrict_restrict (inf_le_right.trans inf_le_right : W ⊓ (U ⊓ O) ≤ O) le_top, h₀,
        map_zero (S.restrict _).toAlgHom, zero_smul])
  refine ⟨z, V, hV, hxV, ?_⟩
  rw [← N.restrict_restrict hV h, hz, N.restrict_smul, S.restrict_restrict, h₁, one_smul]

end Supermanifold

end
