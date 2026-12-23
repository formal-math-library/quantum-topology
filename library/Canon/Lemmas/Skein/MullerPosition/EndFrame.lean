/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Chart
import Canon.Lemmas.Skein.Wall.EndRibbon
import Canon.Lemmas.Skein.EndNormal.Prepared

/-!
# The shadows of the arcs of a germ of a tangle at their ends

For a germ of a tangle of a surface charted over the half-plane, the shadow of an arc is read at
its end in the preferred chart of the surface at the end point: its first coordinate is positive
after the end, and its velocity at the end is the velocity of the shadow there.

## Main definitions and results

* `Skein.KRel.endShadow a j b`: the shadow of the arc `j` as a function of the distance from its
  end `b`; `Skein.KRel.endVelocity a j b`: its velocity at the end, which points into the arc.
* `Skein.KRel.IsTransverseEnds a`: the shadows leave the boundary transversally, two of them at
  one point along different rays.
* `Skein.KRel.endVelocity_eq_derivWithin`: the velocity in the preferred chart at the end point.
* `Skein.KRel.IsTangleGerm.endShadow_chart`: the shadow in this chart.
* `Skein.KRel.injective_mfderivWithin_verticalRibbon`: vertical ribbons over immersed curves are
  immersed.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-- A map into a thickened manifold whose shadow is a function `P` of the first variable with
nonzero velocity and whose height increases at unit speed in the second variable has injective
differential. -/
theorem injective_mfderivWithin_verticalRibbon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {T : Set ℝ} {P : ℝ → S} {h : ℝ → ℝ} {t : ℝ} (ht : t ∈ T)
    (hT : UniqueDiffOn ℝ T) (hP : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I P T t)
    (hh : DifferentiableWithinAt ℝ h T t) (hne : mfderivWithin 𝓘(ℝ, ℝ) I P T t (1 : ℝ) ≠ 0) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × ℝ => (P q.1, h q.1 + q.2)) (T ×ˢ univ) (t, 0)) := by
  set D : Set (ℝ × ℝ) := T ×ˢ (univ : Set ℝ) with hD
  have hu : UniqueDiffWithinAt ℝ D (t, 0) := (hT t ht).prod uniqueDiffWithinAt_univ
  have hfst : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) D (t, 0)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    hasFDerivWithinAt_fst.hasMFDerivWithinAt
  have h1 := HasMFDerivWithinAt.comp (t, (0 : ℝ)) hP.hasMFDerivWithinAt hfst fun q hq => hq.1
  have h2' : HasFDerivWithinAt (fun q : ℝ × ℝ => h q.1 + q.2)
      ((fderivWithin ℝ h T t).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
        ContinuousLinearMap.snd ℝ ℝ ℝ) D (t, 0) :=
    (hh.hasFDerivWithinAt.comp (f := Prod.fst) (t, (0 : ℝ)) hasFDerivWithinAt_fst
      fun q hq => hq.1).add hasFDerivWithinAt_snd
  have h2 := h2'.hasMFDerivWithinAt
  have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun q : ℝ × ℝ => (P q.1, h q.1 + q.2))
      D (t, 0) = _ := (h1.prodMk h2).mfderivWithin hu.uniqueMDiffWithinAt
  rw [h3]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set L : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) I P T t with hL
  have hv1 : L v.1 = 0 := congrArg Prod.fst hv
  have hv2 : fderivWithin ℝ h T t v.1 + v.2 = 0 := congrArg Prod.snd hv
  have hz : v.1 = 0 := by
    by_contra hz
    have : L (1 : ℝ) = v.1⁻¹ • L v.1 := by
      rw [← L.map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    exact hne (this.trans (hv1.symm ▸ smul_zero v.1⁻¹))
  rw [hz, map_zero, zero_add] at hv2
  exact Prod.ext hz hv2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The shadow of the arc `j` as a function of the distance from its end `b`. -/
def endShadow (a : Fin m → ℝ × ℝ → S × ℝ) (j : Fin m) (b : Bool) (τ : ℝ) : S :=
  (a j (fromEnd b τ, 0)).1

/-- The velocity at the end `b` of the shadow of the arc `j`, run through from this end. -/
def endVelocity (a : Fin m → ℝ × ℝ → S × ℝ) (j : Fin m) (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (endShadow a j b) (Icc 0 1) 0 (1 : ℝ)

/-- The shadows of the arcs leave the boundary transversally, and two of them which leave one
point do it along different rays. -/
structure IsTransverseEnds (a : Fin m → ℝ × ℝ → S × ℝ) : Prop where
  /-- The velocity at an end is transverse to the boundary. -/
  transverse : ∀ j b, endVelocity a j b 0 ≠ 0
  /-- The rays at one point differ. -/
  rays : ∀ j j' b b', endShadow a j b 0 = endShadow a j' b' 0 → (j, b) ≠ (j', b') →
    ∀ r : ℝ, 0 < r → endVelocity a j b ≠ r • endVelocity a j' b'

/-- The velocity at the end, read in the preferred chart at the end point. -/
theorem endVelocity_eq_derivWithin {j : Fin m} {b : Bool} {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1)
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (endShadow a j b) (Icc 0 1) 0) :
    endVelocity a j b = derivWithin
      (fun τ => extChartAt (𝓡∂ 2) (endShadow a j b 0) (endShadow a j b τ)) (Icc 0 w) 0 := by
  have h1 : Icc (0 : ℝ) w =ᶠ[𝓝 0] Icc (0 : ℝ) 1 := by
    filter_upwards [Iio_mem_nhds hw] with τ hτ
    exact propext ⟨fun h => ⟨h.1, h.2.trans hw1⟩, fun h => ⟨h.1, le_of_lt hτ⟩⟩
  rw [derivWithin_congr_set h1, endVelocity]
  simp [mfderivWithin, hd, derivWithin, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  rfl

variable [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The shadow of an arc, run through from an end, is smooth. -/
theorem IsTangleGerm.contMDiffOn_endShadow (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m)
    (b : Bool) : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (endShadow a j b) (Icc 0 1) :=
  contMDiff_fst.comp_contMDiffOn ((hg.contMDiffOn j).comp
    (((contDiff_fromEnd b).prodMk contDiff_const).contMDiff.contMDiffOn)
      fun _ hτ => ⟨fromEnd_mem_Icc b hτ, mem_univ _⟩)

/-- **The shadow of an arc in the preferred chart at its end point.**  On a short window it lies
in the domain of the chart, its coordinates are smooth, and the first of them is positive after
the end, where it is `0`. -/
theorem IsTangleGerm.endShadow_chart (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m) (b : Bool) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧
      (∀ τ ∈ Icc (0 : ℝ) w,
        endShadow a j b τ ∈ (extChartAt (𝓡∂ 2) (endShadow a j b 0)).source) ∧
      ContDiffOn ℝ ∞ (fun τ => extChartAt (𝓡∂ 2) (endShadow a j b 0) (endShadow a j b τ))
        (Icc 0 w) ∧
      extChartAt (𝓡∂ 2) (endShadow a j b 0) (endShadow a j b 0) 0 = 0 ∧
      ∀ τ ∈ Ioc (0 : ℝ) w,
        0 < extChartAt (𝓡∂ 2) (endShadow a j b 0) (endShadow a j b τ) 0 := by
  set p := endShadow a j b 0 with hp
  have hsm := hg.contMDiffOn_endShadow j b
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] 0, endShadow a j b τ ∈ (extChartAt (𝓡∂ 2) p).source :=
    (hsm.continuousOn 0 h00).eventually ((isOpen_extChartAt_source p).mem_nhds
      (mem_extChartAt_source p))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨w, hw, hwε, hw4⟩ : ∃ w : ℝ, 0 < w ∧ w < ε ∧ w ≤ 1 / 4 :=
    ⟨min (ε / 2) (1 / 4), lt_min (half_pos hε) (by norm_num),
      (min_le_left _ _).trans_lt (half_lt_self hε), min_le_right _ _⟩
  have h1 : Icc (0 : ℝ) w ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsrc : ∀ τ ∈ Icc (0 : ℝ) w, endShadow a j b τ ∈ (extChartAt (𝓡∂ 2) p).source :=
    fun τ hτ => hball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact hτ.2.trans_lt hwε) (h1 hτ)
  -- a point of the window is a boundary point only at the end
  have hbd : ∀ τ ∈ Icc (0 : ℝ) w, endShadow a j b τ ∈ (𝓡∂ 2).boundary S ↔ τ = 0 := by
    intro τ hτ
    rw [endShadow, ← TangleStack.mem_boundary_prod_real_iff,
      hg.mem_boundary_iff j _ (fromEnd_mem_Icc b (h1 hτ)) 0]
    cases b <;> simp only [fromEnd_false, fromEnd_true]
    · exact ⟨fun h => h.resolve_right (by linarith [hτ.2]), Or.inl⟩
    · exact ⟨fun h => by rcases h with h | h <;> linarith [hτ.2], fun h => Or.inr (by linarith)⟩
  have hcoord : ∀ τ ∈ Icc (0 : ℝ) w, 0 ≤ extChartAt (𝓡∂ 2) p (endShadow a j b τ) 0 ∧
      (extChartAt (𝓡∂ 2) p (endShadow a j b τ) 0 = 0 ↔ τ = 0) := by
    intro τ hτ
    have hm : extChartAt (𝓡∂ 2) p (endShadow a j b τ) ∈ range (𝓡∂ 2) :=
      extChartAt_target_subset_range _ ((extChartAt (𝓡∂ 2) p).map_source (hsrc τ hτ))
    have h0 : 0 ≤ extChartAt (𝓡∂ 2) p (endShadow a j b τ) 0 := by
      rw [range_modelWithCornersEuclideanHalfSpace] at hm
      exact hm
    refine ⟨h0, ?_⟩
    rw [← hbd τ hτ, mem_boundary_iff_extChartAt (by simpa using hsrc τ hτ),
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact ⟨fun h hlt => lt_irrefl (0 : ℝ) (lt_of_lt_of_eq hlt h),
      fun h => le_antisymm (not_lt.1 h) h0⟩
  refine ⟨w, hw, hw4, hsrc, ?_, (hcoord 0 ⟨le_rfl, hw.le⟩).2.2 rfl, fun τ hτ => ?_⟩
  · have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun τ => extChartAt (𝓡∂ 2) p (endShadow a j b τ)) (Icc 0 w) :=
      contMDiffOn_extChartAt.comp (hsm.mono h1) fun τ hτ => by simpa using hsrc τ hτ
    exact h2.contDiffOn
  · obtain ⟨h0, hiff⟩ := hcoord τ (Ioc_subset_Icc_self hτ)
    exact h0.lt_of_ne fun h => hτ.1.ne' (hiff.1 h.symm)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The shadow of an arc of a germ of a tangle has nonzero velocity at an end. -/
theorem IsTangleGerm.endVelocity_ne_zero (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m) (b : Bool) :
    endVelocity a j b ≠ 0 := by
  set t : ℝ := fromEnd b 0 with hte
  have ht : t ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [hte]
  have ht' : t ∈ Icc (0 : ℝ) 1 := fromEnd_mem_Icc b ⟨le_rfl, zero_le_one⟩
  set D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) with hD
  have hbd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) D (t, 0) :=
    (hg.contMDiffOn j _ ⟨ht', mem_univ _⟩).mdifferentiableWithinAt (by simp)
  set L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (a j) D (t, 0) with hL
  have h01 : (L (0, 1)).1 = 0 :=
    fst_mfderivWithin_eq_zero_of_forall_fst_eq ht' hbd fun s => (hg.end_vertical j t ht s).1
  -- the velocity is the shadow of the image of a nonzero multiple of `(1, 0)`
  obtain ⟨σ, hσ, hder⟩ := exists_hasDerivAt_fromEnd b
  have hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun τ : ℝ => (fromEnd b τ, (0 : ℝ)))
      (Icc (0 : ℝ) 1) 0 (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((σ, 0) : ℝ × ℝ)) :=
    ((hder 0).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
  have hc := HasMFDerivWithinAt.comp (f := fun τ : ℝ => (fromEnd b τ, (0 : ℝ))) (0 : ℝ)
    hbd.hasMFDerivWithinAt hγ
    fun τ hτ => ⟨fromEnd_mem_Icc b hτ, mem_univ _⟩
  have hfst := (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (a j (t, 0))).comp_hasMFDerivWithinAt
    (0 : ℝ) hc
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) (0 : ℝ) :=
    (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt
  have hvel : endVelocity a j b = (L (σ, 0)).1 := by
    have h := hfst.mfderivWithin hu
    refine (DFunLike.congr_fun h (1 : ℝ)).trans ?_
    show (L ((1 : ℝ) • ((σ, 0) : ℝ × ℝ))).1 = (L (σ, 0)).1
    rw [one_smul]
  intro h0
  rw [hvel] at h0
  have hs : (L (0, 1)).2 ≠ 0 := by
    intro hz
    have h3 : ((0 : ℝ), (1 : ℝ)) = 0 :=
      hg.injective_mfderivWithin j t ht' ((Prod.ext h01 hz).trans (map_zero L).symm)
    simp at h3
  have h4 : L ((σ, 0) - ((L (σ, 0)).2 / (L (0, 1)).2) • ((0, 1) : ℝ × ℝ)) = 0 := by
    rw [map_sub, map_smul]
    refine Prod.ext ?_ ?_
    · simp [h0, h01]
    · simp [div_mul_cancel₀ _ hs]
  have h5 := hg.injective_mfderivWithin j t ht' (h4.trans (map_zero L).symm)
  exact hσ (by simpa using congrArg Prod.fst h5)

end Skein.KRel
