/-
Morphisms of supermanifolds pull functions back continuously.
-/
import Canon.Lemmas.Supergeometry.FunctionsTopology.Estimates
import Canon.Lemmas.Supergeometry.FunctionsTopology.LocalValues

/-!
# Continuity of pullbacks

The pullback of functions along a morphism of supermanifolds is continuous for the topology of
uniform convergence of all derivatives on compact sets.

## Main results

* `Supermanifold.Hom.continuous_pullback`
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Supermanifold

variable {S T : Supermanifold.{u}}

/-- Near a point the derivatives of a pullback are controlled by those of the function. -/
theorem Hom.eventually_norm_iteratedFDeriv_coefficient_pullback_lt (f : Hom T S)
    (t : Trivialization T)
    (t' : Trivialization S) {U : Opens S.space} {W : Opens (EuclideanSpace ℝ (Fin S.evenDim))}
    (hW : W ≤ t'.image) (hU : chartPreimage t'.chart W ≤ U)
    {V : Opens (EuclideanSpace ℝ (Fin T.evenDim))} (hV : V ≤ t.image)
    (hfV : chartPreimage t.chart V ≤ Opens.comap f.toContinuousMap (chartPreimage t'.chart W))
    (hfU : chartPreimage t.chart V ≤ Opens.comap f.toContinuousMap U)
    (s : Finset (Fin T.oddDim)) (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin T.evenDim))}
    (hK : IsCompact K) (hKV : K ⊆ V) (a₀ : S.functions U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in @nhds _ (functionsTopology S U) a₀, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (t.coefficient hV hfU s (f.pullback U (a - a₀))) z‖ < ε := by
  classical
  let φ := Function.extend Subtype.val (f.bodyMap t t' hV hfV)
    (0 : EuclideanSpace ℝ (Fin T.evenDim) → EuclideanSpace ℝ (Fin S.evenDim))
  have hφ : ContDiffOn ℝ ∞ φ V := f.contDiffOn_bodyMap t t' hW hV hfV
  have hφe : ∀ z : V, φ z = f.bodyMap t t' hV hfV z := Subtype.val_injective.extend_apply _ _
  have hφW : MapsTo φ V W := fun z hz => by
    rw [show z = ((⟨z, hz⟩ : V) : EuclideanSpace ℝ (Fin T.evenDim)) from rfl, hφe]
    exact f.bodyMap_mem t t' hV hfV ⟨z, hz⟩
  have hφK : IsCompact (φ '' K) := hK.image_of_continuousOn (hφ.continuousOn.mono hKV)
  have hφKW : φ '' K ⊆ W := (image_mono hKV).trans hφW.image_subset
  let J : Finset (Finset (Fin S.oddDim) × (Σ m : ℕ, Fin m → Fin S.evenDim)) :=
    Finset.univ ×ˢ ((Finset.range (T.oddDim + 1)).sigma fun m => Finset.univ)
  let c : (j : Finset (Fin S.oddDim) × (Σ m : ℕ, Fin m → Fin S.evenDim)) →
      EuclideanSpace ℝ (Fin T.evenDim) → ℝ := fun j =>
    NilpotentTaylor.extendZero (f.pullbackWeight t t' hW hV hfV s j.1 j.2.2)
  have hc : ∀ j, ContDiffOn ℝ ∞ (c j) V := fun j =>
    NilpotentTaylor.contDiffOn_extend (f.pullbackWeight t t' hW hV hfV s j.1 j.2.2).contMDiff
  choose C hC using fun j => exists_forall_norm_iteratedFDeriv_mul_comp_le V.isOpen W.isOpen (hc j)
    hφ hφW hK hKV k
  let δ := ε / (1 + ∑ j ∈ J, |C j|)
  have hpos : 0 < 1 + ∑ j ∈ J, |C j| :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hδ : 0 < δ := div_pos hε hpos
  have hev : ∀ᶠ a in @nhds _ (functionsTopology S U) a₀, ∀ j ∈ J, ∀ i ∈ Finset.range (k + 1),
      ∀ y ∈ φ '' K, ‖iteratedFDeriv ℝ (i + j.2.1) (t'.coefficient hW hU j.1 (a - a₀)) y‖ < δ :=
    (Filter.eventually_all_finset J).mpr fun j _ => (Filter.eventually_all_finset _).mpr fun i _ =>
      eventually_norm_iteratedFDeriv_coefficient_lt t' hW hU j.1 (i + j.2.1) hφK hφKW a₀ hδ
  filter_upwards [hev] with a ha z hz
  let H : (j : Finset (Fin S.oddDim) × (Σ m : ℕ, Fin m → Fin S.evenDim)) →
      EuclideanSpace ℝ (Fin S.evenDim) → ℝ := fun j y =>
    iteratedFDeriv ℝ j.2.1 (t'.coefficient hW hU j.1 (a - a₀)) y
      fun l => NilpotentTaylor.axis (j.2.2 l)
  have hH : ∀ j, ContDiffOn ℝ ∞ (H j) W := fun j y hy =>
    (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j.2.1 => EuclideanSpace ℝ (Fin S.evenDim)) ℝ
      fun l => NilpotentTaylor.axis (j.2.2 l)).contDiff.contDiffAt.comp y
      (((t'.contDiffOn_coefficient hW hU j.1 (a - a₀)).contDiffAt
        (W.isOpen.mem_nhds hy)).iteratedFDeriv_right (m := ∞)
          (by exact_mod_cast le_top)))).contDiffWithinAt
  have hle : ∀ j ∈ J, ‖iteratedFDeriv ℝ k (fun z => c j z * H j (φ z)) z‖ ≤ |C j| * δ := by
    intro j hj
    refine (hC j (H j) (hH j) δ (fun i hi y hy => ?_) z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) hδ.le)
    refine (norm_iteratedFDeriv_iteratedFDeriv_apply_le W.isOpen
      (t'.contDiffOn_coefficient hW hU j.1 (a - a₀)) _ i (hφKW hy)).trans ?_
    rw [Finset.prod_eq_one fun l _ => by simp [NilpotentTaylor.axis], one_mul]
    exact (ha j hj i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) y hy).le
  have he : t.coefficient hV hfU s (f.pullback U (a - a₀)) =ᶠ[𝓝 z]
      fun z => ∑ j ∈ J, c j z * H j (φ z) := by
    filter_upwards [V.isOpen.mem_nhds (hKV hz)] with x hx
    have h := f.repr_localHom_pullback t t' hW hV hfV hU hfU (a - a₀) s ⟨x, hx⟩
    rw [Trivialization.coefficient, dif_pos (show x ∈ V from hx)]
    refine h.trans ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [c, H, show φ x = f.bodyMap t t' hV hfV ⟨x, hx⟩ from hφe ⟨x, hx⟩]
    rw [show NilpotentTaylor.extendZero (f.pullbackWeight t t' hW hV hfV s I w) x =
      f.pullbackWeight t t' hW hV hfV s I w ⟨x, hx⟩ from NilpotentTaylor.extendZero_apply _ ⟨x, hx⟩]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply (f := fun j z => c j z * H j (φ z)) fun j _ =>
    (((hc j).mul ((hH j).comp hφ hφW)).contDiffAt (V.isOpen.mem_nhds (hKV hz))).of_le
      (by exact_mod_cast le_top)]
  calc ‖∑ j ∈ J, iteratedFDeriv ℝ k (fun z => c j z * H j (φ z)) z‖
      ≤ ∑ j ∈ J, |C j| * δ := (norm_sum_le _ _).trans (Finset.sum_le_sum hle)
    _ = (∑ j ∈ J, |C j|) * δ := (Finset.sum_mul _ _ _).symm
    _ < (1 + ∑ j ∈ J, |C j|) * δ := mul_lt_mul_of_pos_right (lt_one_add _) hδ
    _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- **Pullback of functions along a morphism of supermanifolds is continuous.** -/
theorem Hom.continuous_pullback (f : Hom T S) (U : Opens S.space) :
    Continuous[functionsTopology S U, functionsTopology T (Opens.comap f.toContinuousMap U)]
      (f.pullback U).toAlgHom := by
  let τ := functionsTopology S U
  let τ' := functionsTopology T (Opens.comap f.toContinuousMap U)
  refine continuous_iff_continuousAt.2 fun a₀ => tendsto_functions_iff.2 fun i => ?_
  obtain ⟨t, V, hV, hfU, s, k, K, hK, hKV⟩ := i
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have main : ∀ᶠ a in 𝓝 a₀, ∀ z ∈ K ∩ K,
      ‖iteratedFDeriv ℝ k (t.coefficient hV hfU s (f.pullback U (a - a₀))) z‖ < ε / 2 := by
    refine hK.induction_on
      (p := fun K' => ∀ᶠ a in 𝓝 a₀, ∀ z ∈ K ∩ K',
        ‖iteratedFDeriv ℝ k (t.coefficient hV hfU s (f.pullback U (a - a₀))) z‖ < ε / 2)
      (Eventually.of_forall fun a z hz => hz.2.elim)
      (fun A B hAB hB => hB.mono fun a ha z hz => ha z ⟨hz.1, hAB hz.2⟩)
      (fun A B hA hB => (hA.and hB).mono fun a ha z hz =>
        hz.2.elim (fun h => ha.1 z ⟨hz.1, h⟩) fun h => ha.2 z ⟨hz.1, h⟩)
      fun z₀ hz₀ => ?_
    let t' := Trivialization.ofChart S (f.toContinuousMap (t.point hV ⟨z₀, hKV hz₀⟩))
    let W := t'.coords U
    let V₀ : Opens (EuclideanSpace ℝ (Fin T.evenDim)) :=
      ⟨Subtype.val '' {z : V | f.toContinuousMap (t.point hV z) ∈ chartPreimage t'.chart W},
        V.isOpen.isOpenMap_subtype_val _ ((chartPreimage t'.chart W).isOpen.preimage
          (f.toContinuousMap.continuous.comp (t.continuous_point hV)))⟩
    have hV₀V : V₀ ≤ V := by rintro _ ⟨w, -, rfl⟩; exact w.2
    have hfV : chartPreimage t.chart V₀ ≤
        Opens.comap f.toContinuousMap (chartPreimage t'.chart W) := by
      rintro _ ⟨x, ⟨w, hw, hwx⟩, rfl⟩
      have e : t.point hV w = x.1 := by
        rw [Trivialization.point, show (⟨w.1, hV w.2⟩ : t.image) = t.chart x from Subtype.ext hwx,
          Homeomorph.symm_apply_apply]
      rw [← e]
      exact hw
    have hz₀V₀ : z₀ ∈ V₀ :=
      ⟨⟨z₀, hKV hz₀⟩, t'.mem_chartPreimage (p := ⟨_, S.mem_chartDomain _⟩)
        (t'.mem_coords (p := ⟨_, S.mem_chartDomain _⟩)
          (hfU (t.point_mem_chartPreimage hV _))), rfl⟩
    obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (V₀.isOpen.mem_nhds hz₀V₀)
    refine ⟨Metric.closedBall z₀ r,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z₀ hr), ?_⟩
    filter_upwards [f.eventually_norm_iteratedFDeriv_coefficient_pullback_lt t t' (t'.coords_le U)
      (t'.chartPreimage_coords_le U) (hV₀V.trans hV) hfV
      ((chartPreimage_mono t.chart hV₀V).trans hfU) s k
      (hK.inter_right Metric.isClosed_closedBall) (fun z hz => hrV hz.2) a₀ (half_pos hε)]
      with a ha z hz
    rw [(((t.eqOn_coefficient hV hfU hV₀V s (f.pullback U (a - a₀))).eventuallyEq_of_mem
      (V₀.isOpen.mem_nhds (hrV hz.2))).iteratedFDeriv ℝ k).eq_of_nhds.symm]
    exact ha z hz
  filter_upwards [main] with a ha
  refine lt_of_eq_of_lt (dist_eq_norm
    (DerivIndex.deriv ⟨t, V, hV, hfU, s, k, K, hK, hKV⟩ (f.pullback U a))
    (DerivIndex.deriv ⟨t, V, hV, hfU, s, k, K, hK, hKV⟩ (f.pullback U a₀))) ?_
  refine lt_of_eq_of_lt (congrArg _ (map_sub
    (DerivIndex.deriv ⟨t, V, hV, hfU, s, k, K, hK, hKV⟩)
    (f.pullback U a) (f.pullback U a₀)).symm) ?_
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun z => ?_)
    (half_lt_self hε)
  rw [DerivIndex.deriv_apply, ← map_sub]
  exact (ha z.1 ⟨z.2, z.2⟩).le

end Supermanifold

end
