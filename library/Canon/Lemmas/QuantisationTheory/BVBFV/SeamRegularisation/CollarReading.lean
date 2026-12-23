/-
Forms on pairs read in collar charts, and their squashed bounds.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.PrimitiveOn
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.HalfOrderBound
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SquashedKernel

/-!
# Forms on pairs in collar charts

A form on pairs is read at two feet in charts of the seam and two heights.  Its squashed reading is
the pull-back of this reading by the squashing of the heights, whose differential is bounded at all
heights and widths.  So where the reading is bounded the squashed reading is: this covers forms
smooth near all pairs of seam points and smooth forms of pairs and two heights at the absolute
heights.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.collarReading`: the reading in collar charts.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.norm_chartReading_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_hasSquashedBound_smooth`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_hasSquashedBound_absolute`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

section Squashing

variable {k : ℕ}

/-- Two feet and the two squashed heights of two feet, two heights and a width. -/
def squashHeights
    (z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ) :=
  (z.1, (signedSquash z.2.2.2 z.2.1, signedSquash z.2.2.2 z.2.2.1))

/-- **The squashing of the heights has a bounded differential** at all positive widths. -/
theorem exists_norm_fderiv_squashHeights_le : ∃ K : ℝ, 1 ≤ K ∧ ∀ {k : ℕ}
    (z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)), 0 < z.2.2.2 →
      DifferentiableAt ℝ squashHeights z ∧ ‖fderiv ℝ squashHeights z‖ ≤ K := by
  obtain ⟨Kv, hKv, hvel⟩ := exists_squashVelocity_le_min
  refine ⟨1 + Kv, le_add_of_nonneg_right hKv.le, fun {k} z hw => ?_⟩
  set aw : ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))
  set a₁ : ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ))
  set a₂ : ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ (ℝ × ℝ × ℝ)))
  have hd : ∀ a : ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ,
      DifferentiableAt ℝ (fun y => signedSquash (aw y) (a y)) z := fun a =>
    ((contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (aw z, a z) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hw, trivial⟩))).differentiableAt
        (by simp)).comp z (f := fun y => (aw y, a y))
      (aw.differentiableAt.prodMk a.differentiableAt)
  have h : HasFDerivAt squashHeights ((ContinuousLinearMap.fst ℝ _ _).prod
      ((fderiv ℝ (fun y => signedSquash (aw y) (a₁ y)) z).prod
        (fderiv ℝ (fun y => signedSquash (aw y) (a₂ y)) z))) z :=
    hasFDerivAt_fst.prodMk ((hd a₁).hasFDerivAt.prodMk (hd a₂).hasFDerivAt)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, ContinuousLinearMap.opNorm_prod, Prod.norm_def, ContinuousLinearMap.opNorm_prod,
    Prod.norm_def]
  have hb : ∀ a : ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)) →L[ℝ] ℝ,
      (∀ ξ, |a ξ| ≤ ‖ξ‖) →
      ‖fderiv ℝ (fun y => signedSquash (aw y) (a y)) z‖ ≤ 1 + Kv := fun a ha =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => by
      refine (hvel a aw z ξ ‖ξ‖ hw (ha ξ)
        ((norm_snd_le ξ.2.2).trans ((norm_snd_le ξ.2).trans (norm_snd_le ξ)))).trans ?_
      exact (mul_le_of_le_one_right (mul_nonneg hKv.le (norm_nonneg _)) (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  exact max_le ((ContinuousLinearMap.norm_fst_le _ _ _).trans (le_add_of_nonneg_right hKv.le))
    (max_le (hb a₁ fun ξ => (norm_fst_le ξ.2).trans (norm_snd_le ξ))
      (hb a₂ fun ξ => (norm_fst_le ξ.2.2).trans ((norm_snd_le ξ.2).trans (norm_snd_le ξ))))

end Squashing

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

/-- The pair over two feet in charts and two heights. -/
def collarChart (B : S × ℝ → M) (s s' : S)
    (z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ)) : M × M :=
  (B ((extChartAt (𝓡 k) s).symm z.1.1, z.2.1), B ((extChartAt (𝓡 k) s').symm z.1.2, z.2.2))

/-- The feet in the two charts and heights below `δ`. -/
def collarChartDomain (s s' : S) (δ : ℝ) :
    Set ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ)) :=
  ((extChartAt (𝓡 k) s).target ×ˢ (extChartAt (𝓡 k) s').target) ×ˢ (Ioo (-δ) δ ×ˢ Ioo (-δ) δ)

/-- **A form on pairs read in collar charts.** -/
def collarReading (B : S × ℝ → M) (s s' : S)
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ) :
    (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ) →
      ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarChart B s s') R

theorem isOpen_collarChartDomain (s s' : S) (δ : ℝ) :
    IsOpen (collarChartDomain (k := k) s s' δ) :=
  ((isOpen_extChartAt_target s).prod (isOpen_extChartAt_target s')).prod
    (isOpen_Ioo.prod isOpen_Ioo)

variable [IsManifold (𝓡 k) ∞ S] {seam : S → M} {V : Set M} {B : S × ℝ → M} {p : M → S}
  {t : M → ℝ} {δ : ℝ} (h : IsSeamCollar (k := k) seam V B p t δ) {s s' : S}

include h in
/-- The pair is smooth in feet and heights. -/
theorem IsSeamCollar.contMDiffAt_collarChart
    {z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ)}
    (hz : z ∈ collarChartDomain s s' δ) :
    ContMDiffAt 𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ))
      ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ∞ (collarChart B s s') z := by
  have hsymm : ∀ {r : S} {x : EuclideanSpace ℝ (Fin k)}, x ∈ (extChartAt (𝓡 k) r).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (extChartAt (𝓡 k) r).symm x :=
    fun {r x} hx => (contMDiffOn_extChartAt_symm r).contMDiffAt
      ((isOpen_extChartAt_target r).mem_nhds hx)
  have hB : ∀ y : S × ℝ, y.2 ∈ Ioo (-δ) δ →
      ContMDiffAt ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B y := fun y hy =>
    h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy⟩)
  exact ((hB _ hz.2.1).comp z (((hsymm hz.1.1).comp z contDiffAt_fst.fst.contMDiffAt).prodMk
      contDiffAt_snd.fst.contMDiffAt)).prodMk
    ((hB _ hz.2.2).comp z (((hsymm hz.1.2).comp z contDiffAt_fst.snd.contMDiffAt).prodMk
      contDiffAt_snd.snd.contMDiffAt))

include h in
/-- **The squashed reading** is the pull-back of the reading by the squashing of the heights. -/
theorem IsSeamCollar.chartReading_eq_pullback
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    {u v : EuclideanSpace ℝ (Fin k)} (hu : u ∈ (extChartAt (𝓡 k) s).target)
    (hv : v ∈ (extChartAt (𝓡 k) s').target) {a : ℝ × ℝ × ℝ} (ha : a ∈ heightDomain δ)
    (hd : DifferentiableAt ℝ squashHeights ((u, v), a)) :
    chartReading s s' (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R) ((u, v), a) =
      (collarReading B s s' R (squashHeights ((u, v), a))).compContinuousLinearMap
        (fderiv ℝ squashHeights ((u, v), a)) := by
  set E := (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ)
  set pc : E → (S × S) × (ℝ × ℝ × ℝ) :=
    Prod.map (Prod.map (extChartAt (𝓡 k) s).symm (extChartAt (𝓡 k) s').symm) id
  have hsymm : ∀ {r : S} {x : EuclideanSpace ℝ (Fin k)}, x ∈ (extChartAt (𝓡 k) r).target →
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ (extChartAt (𝓡 k) r).symm x :=
    fun {r x} hx => (contMDiffOn_extChartAt_symm r).contMDiffAt
      ((isOpen_extChartAt_target r).mem_nhds hx)
  have hpcd : MDifferentiableAt 𝓘(ℝ, E) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) pc
      ((u, v), a) :=
    ((((hsymm hu).comp ((u, v), a) (f := fun z : E => z.1.1)
      contDiffAt_fst.fst.contMDiffAt).prodMk ((hsymm hv).comp ((u, v), a)
      (f := fun z : E => z.1.2) contDiffAt_fst.snd.contMDiffAt)).prodMk
        contDiffAt_snd.contMDiffAt).mdifferentiableAt (by simp)
  have hcold := (h.contMDiffAt_collarPoint (z := pc ((u, v), a)) ha).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hσ : squashHeights ((u, v), a) ∈ collarChartDomain s s' δ :=
    ⟨⟨hu, hv⟩, abs_lt.1 (abs_signedSquash_lt ha.2.2.1 (by linarith [ha.2.2.2]) ha.1),
      abs_lt.1 (abs_signedSquash_lt ha.2.2.1 (by linarith [ha.2.2.2]) ha.2.1)⟩
  refine ((pullback_pullback_at (J' := (𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (g := pc)
    (h := collarPoint B) hcold hpcd R).trans (pullback_pullback_at (g := squashHeights)
      (h := collarChart B s s') ((h.contMDiffAt_collarChart hσ).mdifferentiableAt (by simp))
        hd.mdifferentiableAt R).symm).trans ?_
  rw [Manifold.pullback, mfderiv_eq_fderiv]
  rfl

include h in
/-- **The squashed reading** is bounded by the reading at the squashed heights. -/
theorem IsSeamCollar.norm_chartReading_le {K : ℝ}
    (hK : ∀ z : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ × ℝ),
      0 < z.2.2.2 → DifferentiableAt ℝ squashHeights z ∧ ‖fderiv ℝ squashHeights z‖ ≤ K)
    (R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin q]→L[ℝ] ℝ)
    {u v : EuclideanSpace ℝ (Fin k)} (hu : u ∈ (extChartAt (𝓡 k) s).target)
    (hv : v ∈ (extChartAt (𝓡 k) s').target) {a : ℝ × ℝ × ℝ} (ha : a ∈ heightDomain δ) :
    ‖chartReading s s' (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R) ((u, v), a)‖ ≤
      ‖collarReading B s s' R (squashHeights ((u, v), a))‖ * K ^ q := by
  obtain ⟨hd, hle⟩ := hK ((u, v), a) ha.2.2.1
  rw [h.chartReading_eq_pullback R hu hv ha hd]
  exact (ContinuousAlternatingMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) hle _).trans_eq' (by simp)) (norm_nonneg _))

omit [IsManifold (𝓡 k) ∞ S] in
include h in
/-- A property of two feet and two heights holding near the seam holds up to one height. -/
theorem IsSeamCollar.exists_radius [CompactSpace S] {A : Set ((S × S) × (ℝ × ℝ))}
    (hA : ∀ x : S × S, A ∈ 𝓝 (x, ((0 : ℝ), (0 : ℝ)))) :
    ∃ d ∈ Ioo 0 δ, ∀ (x : S × S) (c : ℝ × ℝ), |c.1| ≤ d → |c.2| ≤ d → (x, c) ∈ A := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (s := (univ : Set (S × S)))
    isCompact_univ (t := {((0 : ℝ), (0 : ℝ))}) isCompact_singleton (n := interior A) isOpen_interior
    (fun x hx => by
      obtain ⟨x, c⟩ := x
      obtain rfl : c = (0, 0) := hx.2
      exact mem_interior_iff_mem_nhds.2 (hA x))
  obtain ⟨r, hr, hrv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (h0 (mem_singleton _)))
  refine ⟨min (r / 2) (δ / 2), ⟨lt_min (half_pos hr) (half_pos h.pos),
    (min_le_right _ _).trans_lt (half_lt_self h.pos)⟩, fun x c h1 h2 => interior_subset
      (huv ⟨hu trivial, hrv ?_⟩)⟩
  rw [Metric.mem_ball, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, dist_zero_right]
  exact (max_le (h1.trans (min_le_left _ _)) (h2.trans (min_le_left _ _))).trans_lt
    (half_lt_self hr)

variable {R R₂ : (x : M × M) →
  TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [IsManifold (𝓡 k) ∞ S] in
/-- Squashed bounds add. -/
theorem HasSquashedBound.add (hR : HasSquashedBound B δ R) (hR₂ : HasSquashedBound B δ R₂) :
    HasSquashedBound B δ (R + R₂) := fun s s' => by
  obtain ⟨O, O', C, θ, hO, hO', hθ, hb⟩ := hR s s'
  obtain ⟨O₂, O₂', C₂, θ₂, hO₂, hO₂', hθ₂, hb₂⟩ := hR₂ s s'
  refine ⟨O ∩ O₂, O' ∩ O₂', (1 + δ) ^ (max θ θ₂ - θ) * |C| + (1 + δ) ^ (max θ θ₂ - θ₂) * |C₂|,
    max θ θ₂, inter_mem hO hO₂, inter_mem hO' hO₂', max_lt hθ hθ₂, fun u hu v hv a ha => ?_⟩
  have hw : a.2.2 ∈ Ioc 0 δ := ⟨ha.2.2.1, by linarith [ha.2.2.1, ha.2.2.2]⟩
  have hadd : chartReading s s' (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
      ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) (R + R₂)) ((u, v), a) =
      chartReading s s' (Manifold.pullback _ _ (collarPoint B) R) ((u, v), a) +
        chartReading s s' (Manifold.pullback _ _ (collarPoint B) R₂) ((u, v), a) := by
    rw [chartReading, Manifold.pullback_add, Manifold.pullback_add]
    rfl
  rw [hadd]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ((hb u hu.1 v hv.1 a ha).trans ?_) ((hb₂ u hu.2 v hv.2 a ha).trans ?_)
  · rw [mul_comm ((1 + δ) ^ _), mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hw.1.le _)).trans
      (mul_le_mul_of_nonneg_left ((rpow_le_const_mul_rpow' hw
        (neg_le_neg (le_max_left θ θ₂))).trans_eq (by rw [neg_sub_neg])) (abs_nonneg C))
  · rw [mul_comm ((1 + δ) ^ _), mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C₂) (Real.rpow_nonneg hw.1.le _)).trans
      (mul_le_mul_of_nonneg_left ((rpow_le_const_mul_rpow' hw
        (neg_le_neg (le_max_right θ θ₂))).trans_eq (by rw [neg_sub_neg])) (abs_nonneg C₂))

omit [IsManifold (𝓡 k) ∞ S] in
/-- The squashed bound of a negative. -/
theorem HasSquashedBound.neg (hR : HasSquashedBound B δ R) : HasSquashedBound B δ (-R) :=
  fun s s' => by
    obtain ⟨O, O', C, θ, hO, hO', hθ, hb⟩ := hR s s'
    refine ⟨O, O', C, θ, hO, hO', hθ, fun u hu v hv a ha => le_of_eq_of_le ?_ (hb u hu v hv a ha)⟩
    rw [show -R = (-1 : ℝ) • R from (neg_one_smul ℝ R).symm, chartReading,
      Manifold.pullback_smul, Manifold.pullback_smul, Pi.smul_apply, neg_one_smul]
    exact norm_neg _

include h in
/-- **A reading bounded near the seam gives the squashed bound**. -/
theorem IsSeamCollar.hasSquashedBound_of_bound {d : ℝ} (hd : d < δ)
    (hb : ∀ s s' : S, ∃ (O O' : Set (EuclideanSpace ℝ (Fin k))) (C : ℝ),
      O ∈ 𝓝 (extChartAt (𝓡 k) s s) ∧ O' ∈ 𝓝 (extChartAt (𝓡 k) s' s') ∧
      O ⊆ (extChartAt (𝓡 k) s).target ∧ O' ⊆ (extChartAt (𝓡 k) s').target ∧
      ∀ u ∈ O, ∀ v ∈ O', ∀ c c' : ℝ, |c| ≤ d → |c'| ≤ d →
        ‖collarReading B s s' R ((u, v), (c, c'))‖ ≤ C) :
    HasSquashedBound B d R := fun s s' => by
  obtain ⟨K, hK1, hK⟩ := exists_norm_fderiv_squashHeights_le
  obtain ⟨O, O', C, hO, hO', hOt, hOt', hC⟩ := hb s s'
  refine ⟨O, O', C * K ^ (q + 1), 0, hO, hO', zero_lt_one, fun u hu v hv a ha => ?_⟩
  rw [neg_zero, Real.rpow_zero, mul_one]
  refine (h.norm_chartReading_le (hK (k := k)) R (hOt hu) (hOt' hv)
    ⟨ha.1.trans hd, ha.2.1.trans hd, ha.2.2.1, by linarith [ha.2.2.2]⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (hC u hu v hv _ _
    (abs_signedSquash_lt ha.2.2.1 (by linarith [ha.2.2.2]) ha.1).le
    (abs_signedSquash_lt ha.2.2.1 (by linarith [ha.2.2.2]) ha.2.1).le)
    (pow_nonneg (zero_le_one.trans hK1) _)

omit [IsManifold (𝓡 k) ∞ S] in
include h in
/-- The feet and heights of pairs in a set are a neighbourhood of the seam. -/
theorem IsSeamCollar.mem_nhds_feet {Ω : Set (M × M)} (hΩ : IsOpen Ω) (x : S × S)
    (hx : (seam x.1, seam x.2) ∈ Ω) :
    {y : (S × S) × (ℝ × ℝ) | (B (y.1.1, y.2.1), B (y.1.2, y.2.2)) ∈ Ω} ∈
      𝓝 (x, ((0 : ℝ), (0 : ℝ))) := by
  have hB : ∀ r : S, ContinuousAt B (r, 0) := fun r =>
    h.contMDiffOn_param.continuousOn.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      ⟨mem_univ _, neg_neg_of_pos h.pos, h.pos⟩)
  have hc : ContinuousAt (fun y : (S × S) × (ℝ × ℝ) =>
      (B (y.1.1, y.2.1), B (y.1.2, y.2.2))) (x, ((0 : ℝ), (0 : ℝ))) :=
    ((hB x.1).comp (f := fun y : (S × S) × (ℝ × ℝ) => (y.1.1, y.2.1)) (x := (x, (0, 0)))
      (by fun_prop)).prodMk
      ((hB x.2).comp (f := fun y : (S × S) × (ℝ × ℝ) => (y.1.2, y.2.2)) (x := (x, (0, 0)))
        (by fun_prop))
  exact hc.preimage_mem_nhds (hΩ.mem_nhds (by simpa only [h.param_zero] using hx))

include h in
/-- **A form smooth near all pairs of seam points** has squashed bounds at all small sizes. -/
theorem IsSeamCollar.exists_hasSquashedBound_smooth [CompactSpace S]
    [IsManifold (𝓡∂ (k + 1)) ∞ M] {Ω : Set (M × M)}
    (hΩ : IsOpen Ω) (hmem : ∀ s s', (seam s, seam s') ∈ Ω)
    (hR : Manifold.IsSmoothFormOn ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) Ω R) :
    ∃ δ₀ ∈ Ioo 0 δ, ∀ d ∈ Ioc 0 δ₀, HasSquashedBound B d R := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := h.exists_radius fun x => h.mem_nhds_feet hΩ x (hmem _ _)
  refine ⟨δ₀, hδ₀, fun d hd => h.hasSquashedBound_of_bound (hd.2.trans_lt hδ₀.2) fun s s' => ?_⟩
  obtain ⟨W, hW, hsW, hWt⟩ := exists_compact_subset (isOpen_extChartAt_target (I := 𝓡 k) s)
    (mem_extChartAt_target s)
  obtain ⟨W', hW', hsW', hWt'⟩ := exists_compact_subset (isOpen_extChartAt_target (I := 𝓡 k) s')
    (mem_extChartAt_target s')
  have hD : IsOpen (collarChartDomain s s' δ ∩ collarChart B s s' ⁻¹' Ω) :=
    ContinuousOn.isOpen_inter_preimage
      (fun z hz => (h.contMDiffAt_collarChart hz).continuousAt.continuousWithinAt)
      (isOpen_collarChartDomain s s' δ) hΩ
  have hs : ∀ z ∈ collarChartDomain s s' δ ∩ collarChart B s s' ⁻¹' Ω,
      ContDiffAt ℝ ∞ (collarReading B s s' R) z :=
    isSmoothFormOn_self_iff.1
      (hR.pullback hD (fun z hz => h.contMDiffAt_collarChart hz.1) fun z hz => hz.2)
  have hin : ∀ {c : ℝ}, c ∈ Icc (-d) d → c ∈ Ioo (-δ) δ := fun hc =>
    ⟨by linarith [hc.1, hd.2, hδ₀.2], by linarith [hc.2, hd.2, hδ₀.2]⟩
  obtain ⟨C, hC⟩ := ((hW.prod hW').prod
      (isCompact_Icc.prod (isCompact_Icc (a := -d) (b := d)))).exists_bound_of_continuousOn
    fun z hz => (hs z ⟨⟨⟨hWt hz.1.1, hWt' hz.1.2⟩, hin hz.2.1, hin hz.2.2⟩,
      hsub (_, _) (_, _) ((abs_le.2 hz.2.1).trans hd.2) ((abs_le.2 hz.2.2).trans hd.2)⟩
      ).continuousAt.continuousWithinAt
  exact ⟨W, W', C, mem_interior_iff_mem_nhds.1 hsW, mem_interior_iff_mem_nhds.1 hsW', hWt, hWt',
    fun u hu v hv c c' hc hc' => hC _ ⟨⟨hu, hv⟩, abs_le.1 hc, abs_le.1 hc'⟩⟩

variable {G : (x : (M × M) × (ℝ × ℝ)) →
  TangentSpace (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}

include h in
/-- **A form of pairs and two heights at the absolute heights**, smooth near the seam, has
squashed bounds at all small sizes. -/
theorem IsSeamCollar.exists_hasSquashedBound_absolute [CompactSpace S]
    [IsManifold (𝓡∂ (k + 1)) ∞ M] {Ω : Set ((M × M) × (ℝ × ℝ))} (hΩ : IsOpen Ω)
    (hmem : ∀ s s', ((seam s, seam s'), ((0 : ℝ), (0 : ℝ))) ∈ Ω)
    (hG : Manifold.IsSmoothFormOn (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) Ω G) :
    ∃ δ₀ ∈ Ioo 0 δ, ∀ d ∈ Ioc 0 δ₀, HasSquashedBound B d (absolutePullback t G) := by
  obtain ⟨δ₀, hδ₀, hsub⟩ := h.exists_radius
    (A := {y : (S × S) × (ℝ × ℝ) |
      ((B (y.1.1, y.2.1), B (y.1.2, y.2.2)), (|y.2.1|, |y.2.2|)) ∈ Ω}) fun x => by
    have hB : ∀ r : S, ContinuousAt B (r, 0) := fun r =>
      h.contMDiffOn_param.continuousOn.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, neg_neg_of_pos h.pos, h.pos⟩)
    have hc : ContinuousAt (fun y : (S × S) × (ℝ × ℝ) =>
        ((B (y.1.1, y.2.1), B (y.1.2, y.2.2)), (|y.2.1|, |y.2.2|))) (x, ((0 : ℝ), (0 : ℝ))) :=
      (((hB x.1).comp (f := fun y : (S × S) × (ℝ × ℝ) => (y.1.1, y.2.1)) (x := (x, (0, 0)))
        (by fun_prop)).prodMk
        ((hB x.2).comp (f := fun y : (S × S) × (ℝ × ℝ) => (y.1.2, y.2.2)) (x := (x, (0, 0)))
          (by fun_prop))).prodMk (by fun_prop)
    exact hc.preimage_mem_nhds (hΩ.mem_nhds (by simpa [h.param_zero] using hmem x.1 x.2))
  refine ⟨δ₀, hδ₀, fun d hd => h.hasSquashedBound_of_bound (hd.2.trans_lt hδ₀.2) fun s s' => ?_⟩
  obtain ⟨W, hW, hsW, hWt⟩ := exists_compact_subset (isOpen_extChartAt_target (I := 𝓡 k) s)
    (mem_extChartAt_target s)
  obtain ⟨W', hW', hsW', hWt'⟩ := exists_compact_subset (isOpen_extChartAt_target (I := 𝓡 k) s')
    (mem_extChartAt_target s')
  set E := (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) × (ℝ × ℝ)
  set g : E × (ℝ × ℝ) → (M × M) × (ℝ × ℝ) := Prod.map (collarChart B s s') id
  have hgs : ∀ z ∈ collarChartDomain s s' δ ×ˢ (univ : Set (ℝ × ℝ)),
      ContMDiffAt 𝓘(ℝ, E × (ℝ × ℝ)) (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) ∞ g z :=
    fun z hz => ((h.contMDiffAt_collarChart hz.1).comp z (f := fun z : E × (ℝ × ℝ) => z.1)
      contDiffAt_fst.contMDiffAt).prodMk contDiffAt_snd.contMDiffAt
  have hD : IsOpen (collarChartDomain s s' δ ×ˢ (univ : Set (ℝ × ℝ)) ∩ g ⁻¹' Ω) :=
    ContinuousOn.isOpen_inter_preimage
      (fun z hz => (hgs z hz).continuousAt.continuousWithinAt)
      ((isOpen_collarChartDomain s s' δ).prod isOpen_univ) hΩ
  set G' : E × (ℝ × ℝ) → (E × (ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ, E × (ℝ × ℝ)) (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) g G
  have hs : ∀ z ∈ collarChartDomain s s' δ ×ˢ (univ : Set (ℝ × ℝ)) ∩ g ⁻¹' Ω,
      ContDiffAt ℝ ∞ G' z :=
    isSmoothFormOn_self_iff.1 (hG.pullback hD (fun z hz => hgs z hz.1) fun z hz => hz.2)
  have hin : ∀ {c : ℝ}, c ∈ Icc (-d) d → c ∈ Ioo (-δ) δ := fun hc =>
    ⟨by linarith [hc.1, hd.2, hδ₀.2], by linarith [hc.2, hd.2, hδ₀.2]⟩
  set Δ : Set E := (W ×ˢ W') ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)
  have hΔ : ∀ z ∈ Δ, (z, (|z.2.1|, |z.2.2|)) ∈
      collarChartDomain s s' δ ×ˢ (univ : Set (ℝ × ℝ)) ∩ g ⁻¹' Ω := fun z hz =>
    ⟨⟨⟨⟨hWt hz.1.1, hWt' hz.1.2⟩, hin hz.2.1, hin hz.2.2⟩, trivial⟩,
      hsub (_, _) (_, _) ((abs_le.2 hz.2.1).trans hd.2) ((abs_le.2 hz.2.2).trans hd.2)⟩
  obtain ⟨C, hC⟩ := ((hW.prod hW').prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact Δ).exists_bound_of_continuousOn
    (f := fun z => G' (z, (|z.2.1|, |z.2.2|))) fun z hz =>
      (ContinuousAt.comp (g := G') (f := fun z : E => (z, (|z.2.1|, |z.2.2|)))
        (hs _ (hΔ z hz)).continuousAt (by fun_prop)).continuousWithinAt
  refine ⟨W, W', |C|, mem_interior_iff_mem_nhds.1 hsW, mem_interior_iff_mem_nhds.1 hsW', hWt, hWt',
    fun u hu v hv c c' hc hc' => ?_⟩
  have hz : ((u, v), (c, c')) ∈ Δ := ⟨⟨hu, hv⟩, abs_le.1 hc, abs_le.1 hc'⟩
  set z : E := ((u, v), (c, c'))
  have hdom : z ∈ collarChartDomain s s' δ := (hΔ z hz).1.1
  have hcd := (h.contMDiffAt_collarChart hdom).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  refine ContinuousAlternatingMap.opNorm_le_bound _ (abs_nonneg C) fun ξ => ?_
  -- the heights move as their absolute values
  set η : Fin (q + 1) → E × (ℝ × ℝ) := fun i =>
    (ξ i, ((SignType.sign c : ℝ) * (ξ i).2.1, (SignType.sign c' : ℝ) * (ξ i).2.2))
  have hsign : ∀ r x : ℝ, ‖(SignType.sign r : ℝ) * x‖ ≤ ‖x‖ := fun r x => by
    rcases lt_trichotomy r 0 with h0 | h0 | h0
    · simp [sign_neg h0]
    · simp [h0]
    · simp [sign_pos h0]
  have hη : ∀ i, ‖η i‖ ≤ ‖ξ i‖ := fun i => max_le le_rfl (max_le
    ((hsign _ _).trans ((norm_fst_le (ξ i).2).trans (norm_snd_le (ξ i))))
    ((hsign _ _).trans ((norm_snd_le (ξ i).2).trans (norm_snd_le (ξ i)))))
  suffices hval : collarReading B s s' (absolutePullback t G) z ξ = G' (z, (|c|, |c'|)) η by
    rw [hval]
    exact ((G' _).le_opNorm η).trans (mul_le_mul ((hC z hz).trans (le_abs_self C))
      (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hη i)
      (Finset.prod_nonneg fun i _ => norm_nonneg _) (abs_nonneg C))
  refine (Manifold.pullback_apply _ _ _ _).trans (Eq.trans ?_
    (Manifold.pullback_apply _ _ _ _).symm)
  have htB : ∀ {r : S} {a : ℝ}, a ∈ Ioo (-δ) δ → t (B (r, a)) = a := fun {r a} ha =>
    (h.param_mem (r, a) ⟨trivial, ha⟩).2.2
  have hheight : ∀ ξ : E,
      mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (collarChart B s s' z).1
          (mfderiv 𝓘(ℝ, E) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarChart B s s') z ξ).1 = ξ.2.1 ∧
      mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ) t (collarChart B s s' z).2
          (mfderiv 𝓘(ℝ, E) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarChart B s s') z ξ).2 = ξ.2.2 :=
    fun ξ => by
    have ht : ∀ y : M, MDifferentiableAt (𝓡∂ (k + 1)) 𝓘(ℝ) t y := fun y =>
      (h.contMDiff_height y).mdifferentiableAt (by simp)
    have hnhds := (isOpen_collarChartDomain s s' δ).mem_nhds hdom
    have h₁ : (t ∘ Prod.fst) ∘ collarChart B s s' =ᶠ[𝓝 z] fun z : E => z.2.1 :=
      eventually_of_mem hnhds fun y hy => htB hy.2.1
    have h₂ : (t ∘ Prod.snd) ∘ collarChart B s s' =ᶠ[𝓝 z] fun z : E => z.2.2 :=
      eventually_of_mem hnhds fun y hy => htB hy.2.2
    have e₁ := h₁.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))
    have e₂ := h₂.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ))
    rw [mfderiv_comp z ((ht _).comp _ mdifferentiableAt_fst) hcd,
      mfderiv_comp (collarChart B s s' z) (ht _) mdifferentiableAt_fst, mfderiv_fst,
      mfderiv_eq_fderiv, (hasFDerivAt_snd.fst).fderiv] at e₁
    rw [mfderiv_comp z ((ht _).comp _ mdifferentiableAt_snd) hcd,
      mfderiv_comp (collarChart B s s' z) (ht _) mdifferentiableAt_snd, mfderiv_snd,
      mfderiv_eq_fderiv, (hasFDerivAt_snd.snd).fderiv] at e₂
    exact ⟨DFunLike.congr_fun e₁ ξ, DFunLike.congr_fun e₂ ξ⟩
  have hg : mfderiv 𝓘(ℝ, E × (ℝ × ℝ)) (((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))).prod 𝓘(ℝ, ℝ × ℝ)) g
      (z, (|c|, |c'|)) = (mfderiv 𝓘(ℝ, E) ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarChart B s s')
        z).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      mfderiv_prodMap hcd mdifferentiableAt_id, mfderiv_id]
    rfl
  rw [hg]
  show absolutePullback t G (collarChart B s s' z) _ = _
  rw [absolutePullback, show t (collarChart B s s' z).1 = c from htB hdom.2.1,
    show t (collarChart B s s' z).2 = c' from htB hdom.2.2]
  refine congrArg (G (g (z, (|c|, |c'|)))) (funext fun i => Prod.ext rfl (Prod.ext ?_ ?_))
  · exact congrArg₂ (fun x y : ℝ => x * y)
      (congrArg (fun r : ℝ => (SignType.sign r : ℝ))
        (show t (collarChart B s s' z).1 = c from htB hdom.2.1)) (hheight (ξ i)).1
  · exact congrArg₂ (fun x y : ℝ => x * y)
      (congrArg (fun r : ℝ => (SignType.sign r : ℝ))
        (show t (collarChart B s s' z).2 = c' from htB hdom.2.2)) (hheight (ξ i)).2

end QuantisationTheory.BVBFV.SeamRegularisation

end
