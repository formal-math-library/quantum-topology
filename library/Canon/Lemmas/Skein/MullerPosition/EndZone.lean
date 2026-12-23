/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.EndChart
import Canon.Lemmas.Skein.MullerPosition.ShadowPosition
import Mathlib.Topology.Separation.Regular

/-!
# The shadow of a germ of a tangle near the ends of its arcs

When the shadows of the arcs leave the boundary transversally and along different rays, a closed
neighbourhood of the end points contains no point of the shadows of the closed cores, only
immersed pieces of the shadows of the arcs, and no double point of the shadows except the end
points: two arcs leaving one point along different rays have different slopes near it.

## Main results

* `Skein.KRel.IsTransverseEnds.slope_ne`: the rays at one point have different slopes.
* `Skein.KRel.IsTangleGerm.exists_pair_window`: two arcs at one point separate near it.
* `Skein.KRel.IsTangleGerm.exists_endZone`: the zone.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- The first coordinate of a velocity at a transverse end is positive. -/
theorem IsTransverseEnds.endVelocity_zero_pos (ht : IsTransverseEnds a)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m) (b : Bool) : 0 < endVelocity a j b 0 :=
  (hg.endVelocity_zero_nonneg j b).lt_of_ne (ht.transverse j b).symm

/-- Two arcs leaving one point transversally along different rays have different slopes. -/
theorem IsTransverseEnds.slope_ne (ht : IsTransverseEnds a) (hg : IsTangleGerm (𝓡∂ 2) X c a)
    {j j' : Fin m} {b b' : Bool} (hp : endShadow a j b 0 = endShadow a j' b' 0)
    (hne : (j, b) ≠ (j', b')) :
    endVelocity a j b 1 / endVelocity a j b 0 ≠ endVelocity a j' b' 1 / endVelocity a j' b' 0 := by
  intro h
  have h0 := ht.endVelocity_zero_pos hg j b
  have h0' := ht.endVelocity_zero_pos hg j' b'
  refine ht.rays j j' b b' hp hne (endVelocity a j b 0 / endVelocity a j' b' 0)
    (div_pos h0 h0') ?_
  rw [div_eq_div_iff h0.ne' h0'.ne'] at h
  ext i
  fin_cases i
  · simp [PiLp.smul_apply, h0'.ne']
  · simp only [PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    field_simp
    linarith

/-- The slope of the shadow in the chart at its end point tends to the slope of the velocity. -/
theorem IsTransverseEnds.tendsto_slope (ht : IsTransverseEnds a)
    (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m) (b : Bool) :
    Tendsto (fun τ => (endCoord a j b τ 1 - endCoord a j b 0 1) / endCoord a j b τ 0)
      (𝓝[>] 0) (𝓝 (endVelocity a j b 1 / endVelocity a j b 0)) := by
  obtain ⟨w, hw, -, -, -, hsm, hX0, hvel, -⟩ :=
    hg.exists_coord_window j b (ht.transverse j b) one_pos
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) w := ⟨le_rfl, hw.le⟩
  have hd := (hsm.differentiableOn (by simp) 0 h00).hasDerivWithinAt
  rw [hvel] at hd
  have hlim : ∀ i : Fin 2, Tendsto (fun τ => (endCoord a j b τ i - endCoord a j b 0 i) / τ)
      (𝓝[>] 0) (𝓝 (endVelocity a j b i)) := by
    intro i
    have h := (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      ).comp_hasDerivWithinAt (0 : ℝ) hd).mono (Ioc_subset_Icc_self (b := w))
    rw [hasDerivWithinAt_iff_tendsto_slope, sdiff_singleton_eq_self (by simp),
      nhdsWithin_Ioc_eq_nhdsGT hw] at h
    refine h.congr fun τ => ?_
    rw [slope_def_field, sub_zero]
    rfl
  refine ((hlim 1).div (hlim 0) (ht.transverse j b)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hw] with τ hτ
  have e0 : endCoord a j b 0 0 = 0 := (hX0 0 h00).2.2 rfl
  simp only [Pi.div_apply, e0, sub_zero]
  rw [div_div_div_cancel_right₀ hτ.1.ne']

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The shadow of an end is on the boundary only at the end. -/
theorem IsTangleGerm.endShadow_mem_boundary_iff (hg : IsTangleGerm (𝓡∂ 2) X c a) (j : Fin m)
    (b : Bool) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 2)) :
    endShadow a j b τ ∈ (𝓡∂ 2).boundary S ↔ τ = 0 := by
  rw [endShadow, ← TangleStack.mem_boundary_prod_real_iff,
    hg.mem_boundary_iff j _ (fromEnd_mem_Icc b ⟨hτ.1, by linarith [hτ.2]⟩) 0]
  cases b <;> simp only [fromEnd_false, fromEnd_true]
  · exact ⟨fun h => h.resolve_right (by linarith [hτ.2]), Or.inl⟩
  · exact ⟨fun h => by rcases h with h | h <;> linarith [hτ.2], fun h => Or.inr (by linarith)⟩

/-- **Two arcs at one point separate near it.**  Two arcs which leave one point transversally
along different rays meet, on a short window, only at this point. -/
theorem IsTangleGerm.exists_pair_window (hg : IsTangleGerm (𝓡∂ 2) X c a)
    (ht : IsTransverseEnds a) (k k' : Fin m × Bool) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 / 2 ∧ (k ≠ k' → endShadow a k.1 k.2 0 = endShadow a k'.1 k'.2 0 →
      ∀ τ ∈ Icc (0 : ℝ) v, ∀ τ' ∈ Icc (0 : ℝ) v,
        endShadow a k.1 k.2 τ = endShadow a k'.1 k'.2 τ' → τ = 0 ∧ τ' = 0) := by
  by_cases hkk : k ≠ k' ∧ endShadow a k.1 k.2 0 = endShadow a k'.1 k'.2 0
  swap
  · exact ⟨1 / 2, by norm_num, le_rfl, fun h h' => absurd ⟨h, h'⟩ hkk⟩
  obtain ⟨hne, hp⟩ := hkk
  obtain ⟨j, b⟩ := k
  obtain ⟨j', b'⟩ := k'
  obtain ⟨U, U', hU, hU', hmU, hmU', hd⟩ := t2_separation (ht.slope_ne hg hp hne)
  have h1 := (ht.tendsto_slope hg j b).eventually (hU.mem_nhds hmU)
  have h2 := (ht.tendsto_slope hg j' b').eventually (hU'.mem_nhds hmU')
  obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h1.and h2)
  replace hv : 0 < v := hv
  refine ⟨min v (1 / 2), lt_min hv (by norm_num), min_le_right _ _,
    fun _ _ τ hτ τ' hτ' he => ?_⟩
  have hm : τ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  have hm' : τ' ∈ Icc (0 : ℝ) (1 / 2) := ⟨hτ'.1, hτ'.2.trans (min_le_right _ _)⟩
  rcases hτ.1.eq_or_lt with h | h
  · refine ⟨h.symm, (hg.endShadow_mem_boundary_iff j' b' hm').1 ?_⟩
    rw [← he]
    exact (hg.endShadow_mem_boundary_iff j b hm).2 h.symm
  rcases hτ'.1.eq_or_lt with h' | h'
  · refine ⟨(hg.endShadow_mem_boundary_iff j b hm).1 ?_, h'.symm⟩
    rw [he]
    exact (hg.endShadow_mem_boundary_iff j' b' hm').2 h'.symm
  exfalso
  have e1 : endCoord a j b τ = endCoord a j' b' τ' := by simp only [endCoord, hp, he]
  have e0 : endCoord a j b 0 = endCoord a j' b' 0 := by simp only [endCoord, hp]
  have hin := (hsub ⟨h, hτ.2.trans (min_le_left _ _)⟩).1
  have hin' := (hsub ⟨h', hτ'.2.trans (min_le_left _ _)⟩).2
  rw [e1, e0] at hin
  exact Set.disjoint_left.1 hd hin hin'

/-- The shadow near an end is injective and immersed. -/
theorem IsTangleGerm.exists_end_window (hg : IsTangleGerm (𝓡∂ 2) X c a) (ht : IsTransverseEnds a)
    (j : Fin m) (b : Bool) :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 / 4 ∧ InjOn (endShadow a j b) (Icc 0 w) ∧
      ∀ τ ∈ Icc (0 : ℝ) w, shadowDeriv c a (Sum.inr j) (fromEnd b τ) ≠ 0 := by
  obtain ⟨w, hw, -, hw4, hsrc, hsm, -, -, hder⟩ :=
    hg.exists_coord_window j b (ht.transverse j b) one_pos
  have hd : ∀ τ ∈ Icc (0 : ℝ) w, HasDerivWithinAt (fun τ => endCoord a j b τ 0)
      (derivWithin (endCoord a j b) (Icc 0 w) τ 0) (Icc 0 w) τ := fun τ hτ =>
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      ).comp_hasDerivWithinAt τ ((hsm.differentiableOn (by simp) τ hτ).hasDerivWithinAt)
  refine ⟨w, hw, hw4, fun τ hτ τ' hτ' he => injOn_Icc_of_hasDerivWithinAt_ne_zero hd hder hτ hτ'
    (by simp only [endCoord, he]), fun τ hτ h0 => hder τ hτ ?_⟩
  -- a vanishing velocity would make the coordinates stationary
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) w) τ :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hw τ hτ)
  have hsub : Icc (0 : ℝ) w ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  have hx := (hg.contMDiffOn_coreShadow (Sum.inr j) (fromEnd b τ)
    (fromEnd_mem_Icc b (hsub hτ))).mdifferentiableWithinAt (by simp)
  obtain ⟨σ, hσ, hσd⟩ := exists_hasDerivAt_fromEnd b
  have hc := HasMFDerivWithinAt.comp (f := fromEnd b) τ hx.hasMFDerivWithinAt
    (hσd τ).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    fun y hy => fromEnd_mem_Icc b (hsub hy)
  have hφ := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) (x := endShadow a j b 0)
    (by rw [← extChartAt_source (𝓡∂ 2)]; exact hsrc τ hτ)).hasMFDerivAt.comp_hasMFDerivWithinAt τ
      (f := fun y => coreShadow c a (Sum.inr j) (fromEnd b y)) hc
  set V := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (coreShadow c a (Sum.inr j))
    (coreDom (n := n) (m := m) (Sum.inr j)) (fromEnd b τ) with hV
  have hV0 : ∀ r : ℝ, V r = 0 := fun r => by
    have e : (r : ℝ) = r • (1 : ℝ) := by simp
    refine (congrArg V e).trans ((V.map_smul r (1 : ℝ)).trans ?_)
    rw [show V (1 : ℝ) = 0 from h0, smul_zero]
  have hzero : HasFDerivWithinAt (endCoord a j b) (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (Icc 0 w) τ := by
    refine (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hφ).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun r => ?_
    exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (extChartAt (𝓡∂ 2) (endShadow a j b 0)) (endShadow a j b τ)) (hV0 _)).trans (map_zero _)
  rw [hzero.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hw τ hτ)]
  simp

variable [T2Space S]

/-- **The end zone.**  A closed neighbourhood of the end points of a germ with transverse ends
contains no point of the shadow of a closed core; the shadows of the arcs are immersed over it,
and two parameters with one shadow there are equal or are both ends. -/
theorem IsTangleGerm.exists_endZone (hg : IsTangleGerm (𝓡∂ 2) X c a) (ht : IsTransverseEnds a) :
    ∃ Z : Set S, IsClosed Z ∧ (∀ j b, Z ∈ 𝓝 (endShadow a j b 0)) ∧
      (∀ i s, coreShadow c a (Sum.inl i) s ∉ Z) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, coreShadow c a (Sum.inr j) t ∈ Z →
        shadowDeriv c a (Sum.inr j) t ≠ 0) ∧
      ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, coreShadow c a (Sum.inr j) t ∈ Z →
        coreShadow c a (Sum.inr j) t = coreShadow c a (Sum.inr j') t' →
          (j = j' ∧ t = t') ∨ (t ∈ ({0, 1} : Set ℝ) ∧ t' ∈ ({0, 1} : Set ℝ)) := by
  classical
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  choose W hW hW4 hWinj hWimm using fun k : Fin m × Bool => hg.exists_end_window ht k.1 k.2
  choose V hV hV2 hVp using fun K : (Fin m × Bool) × (Fin m × Bool) =>
    hg.exists_pair_window ht K.1 K.2
  -- one width serving all windows
  obtain ⟨v, hv, hv4, hvW, hvV⟩ : ∃ v : ℝ, 0 < v ∧ v ≤ 1 / 4 ∧ (∀ k, v ≤ W k) ∧
      ∀ K, v ≤ V K := by
    rcases isEmpty_or_nonempty (Fin m × Bool) with he | he
    · exact ⟨1 / 4, by norm_num, le_rfl, fun k => (he.false k).elim, fun K => (he.false K.1).elim⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min W
      obtain ⟨K₀, hK₀⟩ := Finite.exists_min V
      exact ⟨min (W k₀) (V K₀), lt_min (hW _) (hV _), (min_le_left _ _).trans (hW4 _),
        fun k => (min_le_left _ _).trans (hk₀ k), fun K => (min_le_right _ _).trans (hK₀ K)⟩
  -- the points to avoid at an end point
  set P : Fin m × Bool → Fin m → Set ℝ := fun p j =>
    {t ∈ Icc (0 : ℝ) 1 | ∀ b, endShadow a j b 0 = endShadow a p.1 p.2 0 → v ≤ fromEnd b t}
    with hP
  set R : Fin m × Bool → Set S := fun p => (⋃ i, coreShadow c a (Sum.inl i) '' Icc 0 1) ∪
    ⋃ j, coreShadow c a (Sum.inr j) '' P p j with hR
  have hPc : ∀ p j, IsCompact (P p j) := fun p j => by
    refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    simp only [hP, ofPred_and, ofPred_forall]
    exact isClosed_Icc.inter (isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (contDiff_fromEnd b).continuous)
  have hRc : ∀ p, IsClosed (R p) := fun p =>
    ((isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn
      ((hg.contMDiffOn_coreShadow (Sum.inl i)).continuousOn.mono (subset_univ _))).union
    (isCompact_iUnion fun j => (hPc p j).image_of_continuousOn
      ((hg.contMDiffOn_coreShadow (Sum.inr j)).continuousOn.mono fun t ht => ht.1))).isClosed
  have hmiss : ∀ p : Fin m × Bool, endShadow a p.1 p.2 0 ∉ R p := by
    intro p hp
    have hb : endShadow a p.1 p.2 0 ∈ (𝓡∂ 2).boundary S :=
      (hg.endShadow_mem_boundary_iff p.1 p.2 ⟨le_rfl, by norm_num⟩).2 rfl
    rcases hp with hp | hp
    · obtain ⟨i, s, -, e⟩ := mem_iUnion.1 hp
      exact hg.notMem_boundary_of_mem_innerDom (k := Sum.inl i) (mem_univ s) (e.symm ▸ hb)
    · obtain ⟨j, t, ht', e⟩ := mem_iUnion.1 hp
      rcases mem_innerDom_or_exists (n := n) (k := Sum.inr j) ht'.1 with h | ⟨j', b, hj, rfl⟩
      · exact hg.notMem_boundary_of_mem_innerDom h (e.symm ▸ hb)
      · obtain rfl : j = j' := Sum.inr.inj hj
        have := ht'.2 b e
        rw [fromEnd_fromEnd] at this
        linarith
  choose C hC hCc hCR using fun p : Fin m × Bool =>
    exists_mem_nhds_isClosed_subset ((hRc p).isOpen_compl.mem_nhds (hmiss p))
  -- over the zone there are only short pieces at the ends of one point
  have key : ∀ (p : Fin m × Bool) (k : Fin n ⊕ Fin m) (s : ℝ),
      s ∈ coreDom (n := n) (m := m) k → coreShadow c a k s ∈ C p →
      ∃ j b τ, k = Sum.inr j ∧ endShadow a j b 0 = endShadow a p.1 p.2 0 ∧
        τ ∈ Icc (0 : ℝ) v ∧ s = fromEnd b τ := by
    intro p k s hs hmem
    have hnot : coreShadow c a k s ∉ R p := hCR p hmem
    cases k with
    | inl i =>
      refine absurd ?_ hnot
      refine Or.inl (mem_iUnion.2 ⟨i, Int.fract s,
        ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩)
      refine congrArg Prod.fst (SameParam.core_eq hg (k := Sum.inl i) (k' := Sum.inl i) ?_)
      exact ⟨rfl, Or.inr ⟨rfl, ⌊s⌋, (Int.fract_add_floor s).symm⟩⟩
    | inr j =>
      by_contra hcon
      refine hnot (Or.inr (mem_iUnion.2 ⟨j, s, ⟨hs, fun b hb => ?_⟩, rfl⟩))
      by_contra hlt
      exact hcon ⟨j, b, fromEnd b s, rfl, hb,
        ⟨(fromEnd_mem_Icc b hs).1, (not_le.1 hlt).le⟩, (fromEnd_fromEnd b s).symm⟩
  refine ⟨⋃ p, C p, isClosed_iUnion_of_finite hCc,
    fun j b => mem_of_superset (hC (j, b)) (subset_iUnion C (j, b)), fun i s hmem => ?_,
    fun j t ht' hmem => ?_, fun j j' t ht' t' ht'' hmem he => ?_⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hmem
    obtain ⟨j, b, τ, hk, -⟩ := key p (Sum.inl i) s (mem_univ s) hp
    cases hk
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hmem
    obtain ⟨j₁, b, τ, hk, -, hτ, rfl⟩ := key p (Sum.inr j) t ht' hp
    obtain rfl : j = j₁ := Sum.inr.inj hk
    exact hWimm (j, b) τ ⟨hτ.1, hτ.2.trans (hvW _)⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hmem
    obtain ⟨j₁, b, τ, hk, hjp, hτ, rfl⟩ := key p (Sum.inr j) t ht' hp
    obtain ⟨j₂, b', τ', hk', hjp', hτ', rfl⟩ := key p (Sum.inr j') t' ht'' (he ▸ hp)
    obtain rfl : j = j₁ := Sum.inr.inj hk
    obtain rfl : j' = j₂ := Sum.inr.inj hk'
    by_cases hkk : (j, b) = (j', b')
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hkk
      exact Or.inl ⟨rfl, congrArg (fromEnd b) (hWinj (j, b) ⟨hτ.1, hτ.2.trans (hvW _)⟩
        ⟨hτ'.1, hτ'.2.trans (hvW _)⟩ he)⟩
    · obtain ⟨rfl, rfl⟩ := hVp ((j, b), (j', b')) hkk (hjp.trans hjp'.symm) τ
        ⟨hτ.1, hτ.2.trans (hvV _)⟩ τ' ⟨hτ'.1, hτ'.2.trans (hvV _)⟩ he
      exact Or.inr ⟨by cases b <;> simp, by cases b' <;> simp⟩

end Skein.KRel
