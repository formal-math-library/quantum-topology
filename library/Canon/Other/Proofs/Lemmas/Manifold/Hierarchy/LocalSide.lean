import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A compact set that is locally a regular side

A function that is non-negative where a second one with a regular zero is positive has there a
non-negative multiple of its differential. So functions with one side have positively proportional
differentials at common regular zeros, and a compact set that near each of its points is the
non-negative set of a function with regular zeros is the side of one function.

## Main results

* `Canon.Chartwise.exists_isCompactSide_of_locally`
* `Canon.Chartwise.surjective_mfderiv_prod_of_side`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A function differentiable at a point is differentiable there in the chart at the point. -/
private theorem differentiableAt_chartAt {k : N → ℝ} {y : N}
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k y) :
    DifferentiableAt ℝ (k ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm)
      (chartAt (EuclideanSpace ℝ (Fin 3)) y y) := by
  have := ((mdifferentiableAt_iff k y).1 hk).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at this
  exact this

/-- A regular zero in the chart at the point. -/
private theorem fderiv_chartAt_ne_zero {k : N → ℝ} {y : N}
    (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k y) (h : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k y ≠ 0) :
    fderiv ℝ (k ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm)
      (chartAt (EuclideanSpace ℝ (Fin 3)) y y) ≠ 0 := fun h0 =>
  h <| ContinuousLinearMap.ext fun v => (mfderiv_eq_fderiv_chartAt hk v).trans (by rw [h0]; rfl)

/-- Where a function is non-negative if a second with a regular zero is positive, its differential
at a common zero is a non-negative multiple. -/
theorem exists_nonneg_smul_fderiv_eq {f g : N → ℝ} {y : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y)
    (hf0 : f y = 0) (hg0 : g y = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0)
    (h : ∀ᶠ z in 𝓝 y, 0 < f z → 0 ≤ g z) :
    ∃ c : ℝ, 0 ≤ c ∧ fderiv ℝ (g ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm)
        (chartAt (EuclideanSpace ℝ (Fin 3)) y y) =
      c • fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) y).symm)
        (chartAt (EuclideanSpace ℝ (Fin 3)) y y) := by
  have hA := fderiv_chartAt_ne_zero hf hreg
  have hdf := (differentiableAt_chartAt hf).hasFDerivAt
  have hdg := (differentiableAt_chartAt hg).hasFDerivAt
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) y
  set A := fderiv ℝ (f ∘ e.symm) (e y)
  set B := fderiv ℝ (g ∘ e.symm) (e y)
  have hye : y ∈ e.source := mem_chart_source _ y
  have hey : e.symm (e y) = y := e.left_inv hye
  -- where the first differential is positive the second is not negative
  have hAB : ∀ v, 0 < A v → 0 ≤ B v := fun v hv => by
    have hline : ∀ {k : N → ℝ} {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ},
        HasFDerivAt (k ∘ e.symm) D (e y) →
          HasDerivAt (fun t : ℝ => k (e.symm (e y + t • v))) (D v) 0 := fun hk => by
      have h1 : HasDerivAt (fun t : ℝ => e y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e y)
      exact hk.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have hlim : ContinuousAt (fun t : ℝ => e.symm (e y + t • v)) 0 :=
      (e.continuousAt_symm (e.map_source hye)).comp_of_eq (by fun_prop) (by simp)
    have h1 := (hasDerivAt_iff_tendsto_slope.1 (hline hdf)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => (mem_Ioi.1 ht).ne')
    have h2 := (hasDerivAt_iff_tendsto_slope.1 (hline hdg)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Ioi (0 : ℝ)) => (mem_Ioi.1 ht).ne')
    refine ge_of_tendsto h2 ?_
    filter_upwards [h1.eventually (lt_mem_nhds hv), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hlim.preimage_mem_nhds
        (by simpa [hey, Filter.Eventually] using h))] with t ht ht0 hfg
    simp only [slope_def_field, zero_smul, add_zero, hey, hf0, hg0, sub_zero] at ht ⊢
    exact div_nonneg (hfg ((div_pos_iff_of_pos_right (mem_Ioi.1 ht0)).1 ht))
      (mem_Ioi.1 ht0).le
  obtain ⟨q, hq⟩ : ∃ q, A q ≠ 0 := by
    by_contra! hall
    exact hA (ContinuousLinearMap.ext hall)
  obtain ⟨u, hu⟩ : ∃ u, A u = 1 := ⟨(A q)⁻¹ • q, by simp [hq]⟩
  refine ⟨B u, hAB u (hu ▸ one_pos), ContinuousLinearMap.ext fun v => ?_⟩
  have hker : B (v - A v • u) = 0 := by
    by_contra hne
    have := hAB (u + (-(B u + 1) / B (v - A v • u)) • (v - A v • u)) (by simp [hu])
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at hker
  rw [_root_.smul_apply, smul_eq_mul, hker, mul_comm]

/-- Where two functions have regular zeros and one side, a third function that is transversal to
the zeros of the first is so to those of the second. -/
theorem surjective_mfderiv_prod_of_side {f g s : N → ℝ} {y : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g y)
    (hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) s y) (hf0 : f y = 0) (hg0 : g y = 0)
    (hfreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ≠ 0) (hgreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0)
    (hside : ∀ᶠ z in 𝓝 y, 0 ≤ f z → 0 ≤ g z)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f z, s z)) y)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (g z, s z)) y) := by
  obtain ⟨c, -, he⟩ :=
    exists_nonneg_smul_fderiv_eq hf hg hf0 hg0 hfreg (hside.mono fun z hz h' => hz h'.le)
  have hc : c ≠ 0 := fun h0 => fderiv_chartAt_ne_zero hg hgreg (by rw [he, h0, zero_smul])
  intro w
  have hfm := fun v => mfderiv_eq_fderiv_chartAt hf v
  have hgm := fun v => mfderiv_eq_fderiv_chartAt hg v
  have hpair : ∀ {k : N → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k y →
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (k z, s z)) y
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k y).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s y)) := fun hk => by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hk.hasMFDerivAt.prodMk hs.hasMFDerivAt
  rw [(hpair hg).mfderiv]
  rw [(hpair hf).mfderiv] at h
  let w' : ℝ × ℝ := w
  obtain ⟨v, hv⟩ := h ((w'.1 / c, w'.2) : ℝ × ℝ)
  refine ⟨v, Prod.ext ?_ (congrArg Prod.snd hv :)⟩
  refine (hgm v).trans ?_
  rw [he]
  refine Eq.trans (congrArg (c * ·) ((hfm v).symm.trans (congrArg Prod.fst hv))) ?_
  exact mul_div_cancel₀ _ hc

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A compact set that near each of its points is the non-negative set of a smooth function with
regular zeros is the side of one such function. -/
theorem exists_isCompactSide_of_locally {S : Set N} (hS : IsCompact S)
    (hloc : ∀ y ∈ S, ∃ (V : Set N) (f : N → ℝ), IsOpen V ∧ y ∈ V ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V ∧ (∀ z ∈ V, (0 ≤ f z ↔ z ∈ S)) ∧
      ∀ z ∈ V, f z = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f z ≠ 0) :
    ∃ h : N → ℝ, IsCompactSide h ∧ {z | 0 ≤ h z} = S := by
  classical
  choose V f hV hyV hf hside hreg using hloc
  let U : Option ↥S → Set N := fun i => i.elim Sᶜ fun y => V y y.2
  let F : Option ↥S → N → ℝ := fun i => i.elim (fun _ => -1) fun y => f y y.2
  have hU : ∀ i, IsOpen (U i) := fun i => by
    cases i with
    | none => exact hS.isClosed.isOpen_compl
    | some y => exact hV _ _
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ U hU
    fun z _ => mem_iUnion.2 (by
      by_cases hz : z ∈ S
      exacts [⟨some ⟨z, hz⟩, hyV z hz⟩, ⟨none, hz⟩])
  have hFU : ∀ i z, z ∈ U i → (0 ≤ F i z ↔ z ∈ S) := fun i z hz => by
    cases i with
    | none => exact ⟨fun h => absurd h (by norm_num [F]), fun h => absurd h hz⟩
    | some y => exact hside _ _ z hz
  have hFc : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F i) (U i) := fun i => by
    cases i with
    | none => exact contMDiffOn_const
    | some y => exact hf _ _
  have hFreg : ∀ i z, z ∈ U i → F i z = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (F i) z ≠ 0 := fun i z hz h0 => by
    cases i with
    | none => exact absurd h0 (by norm_num [F])
    | some y => exact hreg _ _ z hz h0
  set h : N → ℝ := fun z => ∑ᶠ i, ρ i z • F i z
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := ρ.contMDiff_finsum_smul fun i z hz =>
    (hFc i).contMDiffAt ((hU i).mem_nhds (hρ i hz))
  have hmem : ∀ z, ∀ i ∈ ρ.finsupport z, z ∈ U i := fun z i hi =>
    hρ i (subset_closure ((ρ.mem_finsupport z).1 hi))
  have hsum : ∀ z, h z = ∑ i ∈ ρ.finsupport z, ρ i z * F i z := fun z =>
    (ρ.sum_finsupport_smul_eq_finsum (φ := F) (x₀ := z)).symm
  -- signs
  have hpos : ∀ z ∈ S, 0 ≤ h z := fun z hz => by
    rw [hsum]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (ρ.nonneg i z) ((hFU i z (hmem z i hi)).2 hz)
  have hneg : ∀ z ∉ S, h z < 0 := fun z hz => by
    rw [hsum]
    refine Finset.sum_neg (fun i hi => mul_neg_of_pos_of_neg
      ((ρ.nonneg i z).lt_of_ne' ((ρ.mem_finsupport z).1 hi))
      (not_le.1 fun h0 => hz ((hFU i z (hmem z i hi)).1 h0)))
      (Finset.nonempty_of_ne_empty fun he => ?_)
    have := ρ.sum_finsupport (x₀ := z) (mem_univ z)
    simp [he] at this
  have hside' : {z | 0 ≤ h z} = S := Set.ext fun z =>
    ⟨fun hz => by_contra fun h' => (hneg z h').not_ge hz, hpos z⟩
  refine ⟨h, ⟨hh, fun z hz hd => ?_, hside' ▸ hS⟩, hside'⟩
  -- a zero is a zero of every term around it
  have hzS : z ∈ S := hside' ▸ (show 0 ≤ h z from hz.ge)
  obtain ⟨i₀, hρ₀⟩ := ρ.exists_pos_of_mem (mem_univ z)
  have hi₀ := (ρ.mem_finsupport z).2 hρ₀.ne'
  have hz₀ := hmem z i₀ hi₀
  have hg0 : F i₀ z = 0 := (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
    mul_nonneg (ρ.nonneg j z) ((hFU j z (hmem z j hj)).2 hzS)).1 ((hsum z).symm.trans hz) i₀
      hi₀)).resolve_left hρ₀.ne'
  set I := ρ.fintsupport z
  have hI : ∀ i ∈ I, z ∈ U i := fun i hi => hρ i ((ρ.mem_fintsupport_iff z i).1 hi)
  have hmd : ∀ i ∈ I, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F i) z := fun i hi =>
    ((hFc i).contMDiffAt ((hU i).mem_nhds (hI i hi))).mdifferentiableAt (by simp)
  have hmd₀ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (F i₀) z :=
    ((hFc i₀).contMDiffAt ((hU i₀).mem_nhds hz₀)).mdifferentiableAt (by simp)
  have hI0 : ∀ i ∈ I, F i z = 0 := fun i hi => by
    by_contra hne
    have hint : ∀ᶠ w in 𝓝 z, 0 ≤ F i₀ w := by
      filter_upwards [((hFc i).continuousOn.continuousAt ((hU i).mem_nhds (hI i hi))).eventually
        (lt_mem_nhds (((hFU i z (hI i hi)).2 hzS).lt_of_ne' hne)), (hU i).mem_nhds (hI i hi),
        (hU i₀).mem_nhds hz₀] with w hw hw' hw₀
      exact (hFU i₀ w hw₀).2 ((hFU i w hw').1 hw.le)
    -- else a regular zero would be a least value
    obtain ⟨c, hc, he⟩ := exists_nonneg_smul_fderiv_eq (f := -F i₀) hmd₀.neg hmd₀
      (by simp [hg0]) hg0 (fun h0 => hFreg i₀ z hz₀ hg0 (neg_eq_zero.1 (mfderiv_neg.symm.trans h0)))
      (hint.mono fun w hw _ => hw)
    rw [show (-F i₀) ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) z).symm =
      -(F i₀ ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) z).symm) from rfl, fderiv_neg, smul_neg,
      ← neg_smul, ← sub_eq_zero] at he
    refine fderiv_chartAt_ne_zero hmd₀ (hFreg i₀ z hz₀ hg0) ?_
    set D := fderiv ℝ (F i₀ ∘ (chartAt (EuclideanSpace ℝ (Fin 3)) z).symm)
      (chartAt (EuclideanSpace ℝ (Fin 3)) z z)
    have he' : (1 + c) • D = 0 := by rw [add_smul, one_smul]; simpa [neg_smul] using he
    exact (smul_eq_zero.1 he').resolve_left (by linarith)
  choose! c hc hdc using fun i (hi : i ∈ I) =>
    exists_nonneg_smul_fderiv_eq hmd₀ (hmd i hi) hg0 (hI0 i hi) (hFreg i₀ z hz₀ hg0) (by
      filter_upwards [(hU i).mem_nhds (hI i hi), (hU i₀).mem_nhds hz₀] with w hw hw₀ hpos'
      exact (hFU i w hw).2 ((hFU i₀ w hw₀).1 hpos'.le))
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) z
  have hez : e.symm (e z) = z := e.left_inv (mem_chart_source _ z)
  have hev : h ∘ e.symm =ᶠ[𝓝 (e z)] fun w => ∑ i ∈ I, ρ i (e.symm w) * F i (e.symm w) := by
    have h1 : ∀ᶠ u in 𝓝 z, h u = ∑ i ∈ I, ρ i u * F i u := by
      filter_upwards [ρ.eventually_finsupport_subset z] with u hu
      rw [hsum]
      exact Finset.sum_subset hu fun i _ hi => by
        rw [show ρ i u = 0 from not_not.1 fun h' => hi ((ρ.mem_finsupport u).2 h'), zero_mul]
    exact ((e.continuousAt_symm (e.map_source (mem_chart_source _ z))).eventually
      (hez.symm ▸ h1))
  have hρd : ∀ i, DifferentiableAt ℝ (ρ i ∘ e.symm) (e z) := fun i =>
    differentiableAt_chartAt ((ρ i).contMDiff.mdifferentiableAt (by simp))
  have hD := HasFDerivAt.fun_sum (u := I) fun i hi =>
    (hρd i).hasFDerivAt.mul (differentiableAt_chartAt (hmd i hi)).hasFDerivAt
  have hzero : fderiv ℝ (h ∘ e.symm) (e z) = 0 := by
    ext v
    rw [← mfderiv_eq_fderiv_chartAt ((hh z).mdifferentiableAt (by simp)) v, hd]
    rfl
  have hsum0 := (hD.congr_of_eventuallyEq hev).fderiv.symm.trans hzero
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (F i₀ ∘ e.symm) (e z) v ≠ 0 := by
    by_contra! hall
    exact fderiv_chartAt_ne_zero hmd₀ (hFreg i₀ z hz₀ hg0) (ContinuousLinearMap.ext hall)
  have hv0 : (∑ i ∈ I, ρ i z * c i) * fderiv ℝ (F i₀ ∘ e.symm) (e z) v = 0 := by
    have h2 := DFunLike.congr_fun hsum0 v
    rw [_root_.sum_apply, _root_.zero_apply] at h2
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) h2
    simp [comp_apply, hez, hI0 i hi, hdc i hi, mul_assoc, e]
  have hi₀I : i₀ ∈ I := (ρ.mem_fintsupport_iff z i₀).2 (subset_closure hρ₀.ne')
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (ρ.nonneg j z) (hc j hj)).1
    ((mul_eq_zero.1 hv0).resolve_right hv) i₀ hi₀I
  have hc0 : c i₀ = 0 := (mul_eq_zero.1 hterm).resolve_left hρ₀.ne'
  have := hdc i₀ hi₀I
  rw [hc0, zero_smul] at this
  exact hv (by rw [this]; rfl)

end Canon.Chartwise

end
