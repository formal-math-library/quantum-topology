/-
Parts of positive currents.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.LocalVanishing

/-!
# Parts of positive currents

A positive current on `ℝ × Y` vanishes near the edge of an open set `V` of `Y`. Then its part in `V`
is a positive current, too.

## Main results

* `SeibergWitten.MovingPath.IsPositiveCurrent.comp_cutOff`: products with functions of the point.
* `SeibergWitten.MovingPath.IsPositiveCurrent.exists_part`: the part in an open set.
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open SeibergWitten.VortexSurface
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.MovingPath

open PathForm

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ}
  {T : PathForm Y →ₗ[ℝ] ℝ} {O V Z : Set Y} {k : Y → ℝ}

/-- **The product of a positive current and a function** of the point is a positive current, if the
current vanishes where the function is not constant. -/
theorem IsPositiveCurrent.comp_cutOff (h : IsPositiveCurrent e w T)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hk1 : ∀ y, k y ∈ Icc 0 1)
    (hT : VanishesOn w T (univ ×ˢ O)) (hkO : ∀ y ∉ O, ∀ᶠ x in 𝓝 y, k x = k y)
    (hw0 : ∃ c > 0, ∀ t, ∀ y ∈ O, c ≤ w t y ⬝ᵥ w t y) :
    IsPositiveCurrent e w (T ∘ₗ cutOff fun _ => k) := by
  have hk' : IsSmoothFunctionFamily fun (_ : ℝ) => k := LargeField.isSmoothFunctionFamily_const hk
  have hk2 (y : Y) : |k y| ≤ 1 := (abs_of_nonneg (hk1 y).1).trans_le (hk1 y).2
  refine ⟨fun f α hf hα h0 h1 h2 => ?_, fun θ hθ ⟨C, hC⟩ h2 => ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h1
    obtain ⟨C', hC'⟩ := h2
    obtain ⟨c, hc, hwc⟩ := hw0
    have hV := ofOneForm_smul he hk' hf hα
    have hkf : IsSmoothFunctionFamily fun t y => k y * f t y := hk'.mul hf
    have hkα : IsSmoothFunctionFamily fun t => formField e fun y => k y • α t y := hk'.smul hα
    have hkfα : ∃ R, ∀ t, R ≤ |t| → (fun y => k y * f t y) = 0 ∧ (fun y => k y • α t y) = 0 := by
      obtain ⟨R, hR⟩ := h0
      exact ⟨R, fun t ht => ⟨by ext y; simp [hR t ht], by ext y; simp [hR t ht]⟩⟩
    -- the product of the derivative of `k` and the one-form
    have hd {y : Y} (hy : y ∉ O) (t : ℝ) : ∀ᶠ q in 𝓝 (t, y),
        (derivWedge e (fun _ => k) f α).1 q.1 q.2 = 0 ∧
          (derivWedge e (fun _ => k) f α).2 q.1 q.2 = 0 := by
      filter_upwards [continuousAt_snd.eventually (hkO y hy).eventually_nhds] with q hq
      have h3 (i : Fin 3) : frameDeriv e i k q.2 = 0 := by
        have h4 : k =ᶠ[𝓝 q.2] fun _ => k y := hq
        rw [frameDeriv, h4.mfderiv_eq]
        exact frameDeriv_fun_const e i (k y) q.2
      have h4 : deriv (fun _ : ℝ => k q.2) q.1 = 0 := deriv_const _ _
      refine ⟨funext fun i => ?_, ?_⟩
      · change deriv (fun _ : ℝ => k q.2) q.1 * _ - frameDeriv e i k q.2 * _ = 0
        rw [h3, h4, zero_mul, zero_mul, sub_zero]
      · change (fun i => frameDeriv e i k q.2) ⨯₃ _ = 0
        rw [show (fun i => frameDeriv e i k q.2) = 0 from funext h3, map_zero,
          LinearMap.zero_apply]
    have hd0 (t : ℝ) (y : Y) (hy : w t y ⬝ᵥ w t y < c) :
        (derivWedge e (fun _ => k) f α).1 t y = 0 ∧ (derivWedge e (fun _ => k) f α).2 t y = 0 :=
      (hd (fun h3 => hy.not_ge (hwc t y h3)) t).self_of_nhds
    have hW : (derivWedge e (fun _ => k) f α).IsTest := by
      have h3 : derivWedge e (fun _ => k) f α = ofOneForm e (fun t y => k y * f t y)
          (fun t y => k y • α t y) + cutOff (fun _ y => -k y) (ofOneForm e f α) := by
        rw [hV]
        ext t y <;> simp [cutOff]
      rw [h3]
      exact (isTest_ofOneForm he hkf hkα hkfα).add ((isTest_ofOneForm he hf hα h0).cutOff hk'.neg)
    obtain ⟨Q, hQ⟩ := hW.exists_isBoundedBy hc hd0
    have h3 := h.map_ofOneForm _ _ hkf hkα hkfα ⟨C, fun t y => (le_of_eq ?_).trans
      ((mul_le_of_le_one_left (by positivity) (hk2 y)).trans (hC t y))⟩
      ⟨_, hV ▸ (hC'.cutOff fun _ => hk2).add hQ⟩
    · rw [hV, map_add, hT _ hW (fun p hp => ⟨trivial, by_contra fun h4 =>
        notMem_tsupport_iff_eventuallyEq.2 ?_ hp⟩) ⟨c, hc, hd0⟩, add_zero] at h3
      · exact h3
      · filter_upwards [hd h4 p.1] with q hq using Prod.ext hq.1 hq.2
    · change |k y * f t y| + ‖k y • formField e (α t) y‖ = _
      rw [abs_mul, norm_smul, Real.norm_eq_abs, mul_add]
  · exact h.nonneg _ (hθ.cutOff hk') ⟨C, hC.cutOff fun _ => hk2⟩ fun t y => (h2 t y).smul (hk1 y).1
  · obtain ⟨C, hC⟩ := h.exists_abs_le
    exact ⟨C, fun s M θ hθ hM h0 => hC s M _ (hθ.cutOff hk') (hM.cutOff fun _ => hk2) fun t ht => by
      constructor <;> ext y i <;> simp [cutOff, h0 t ht]⟩

/-- **The part of a positive current** in an open set, if the current vanishes near the edge of this
set. -/
theorem IsPositiveCurrent.exists_part [T2Space Y] (h : IsPositiveCurrent e w T)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hV : IsOpen V)
    (hZ : IsClosed Z) (hZV : Z ⊆ V) (hw0 : ∃ c > 0, ∀ t, ∀ y ∉ Z, c ≤ w t y ⬝ᵥ w t y)
    (hT : ∀ y ∈ frontier V, ∃ W ∈ 𝓝 y, VanishesOn w T (univ ×ˢ W)) :
    ∃ (T' : PathForm Y →ₗ[ℝ] ℝ) (K : Set Y), IsPositiveCurrent e w T' ∧ IsClosed K ∧ K ⊆ V ∧
      VanishesOn w T' (univ ×ˢ Kᶜ) ∧
        ∀ X, VanishesOn w T' (univ ×ˢ V \ X) → VanishesOn w T (univ ×ˢ V \ X) := by
  -- the places of the current
  let O : Set Y := {y | ∃ W ∈ 𝓝 y, VanishesOn w T (univ ×ˢ W)}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun y ⟨W, hW, h1⟩ => by
    filter_upwards [eventually_mem_nhds_iff.2 hW] with x hx using ⟨W, hx, h1⟩
  have hTO : VanishesOn w T (univ ×ˢ O) := vanishesOn_of_forall fun p ⟨_, W, hW, h1⟩ =>
    ⟨_, continuous_snd.continuousAt.eventually_mem hW, h1.mono fun q hq => ⟨trivial, hq.2⟩⟩
  have hK : IsClosed (Z ∪ closure V ∩ Oᶜ) := hZ.union (isClosed_closure.inter hO.isClosed_compl)
  have hKV : Z ∪ closure V ∩ Oᶜ ⊆ V := union_subset hZV fun y hy => by
    by_contra h1
    exact hy.2 (hT y ⟨hy.1, fun h2 => h1 (interior_subset h2)⟩)
  obtain ⟨k, hk0, hk1, hk⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hV.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKV)
  have hkO {y : Y} (hy : y ∉ O ∩ Zᶜ) : ∀ᶠ x in 𝓝 y, k x = k y := by
    obtain ⟨a, h1⟩ : ∃ a : ℝ, ∀ᶠ x in 𝓝 y, k x = a := by
      by_cases hyV : y ∈ V
      · refine ⟨1, eventually_nhdsSet_iff_forall.1 hk1 y (by_contra fun h3 => hy ?_)⟩
        exact ⟨by_contra fun h4 => h3 (.inr ⟨subset_closure hyV, h4⟩), fun h4 => h3 (.inl h4)⟩
      · exact ⟨0, eventually_nhdsSet_iff_forall.1 hk0 y hyV⟩
    rwa [h1.self_of_nhds]
  obtain ⟨c, hc, hwc⟩ := hw0
  have hk' : IsSmoothFunctionFamily fun (_ : ℝ) => k :=
    LargeField.isSmoothFunctionFamily_const k.contMDiff
  refine ⟨_, tsupport k, h.comp_cutOff he k.contMDiff hk (hTO.mono
    (prod_mono_right inter_subset_left)) (fun y hy => hkO hy) ⟨c, hc, fun t y hy => hwc t y hy.2⟩,
    isClosed_tsupport _, fun y hy => by_contra fun h1 => notMem_tsupport_iff_eventuallyEq.2
      (eventually_nhdsSet_iff_forall.1 hk0 y h1) hy, fun θ hθ hs h0 => ?_,
    fun X hX θ hθ hs h0 => ?_⟩
  · have h1 (t : ℝ) (y : Y) : k y = 0 ∨ θ.1 t y = 0 ∧ θ.2 t y = 0 :=
      or_iff_not_imp_left.2 fun h2 => PathForm.eq_zero_of_notMem_closedSupport (p := (t, y))
        fun h3 => (hs h3).2 (subset_tsupport _ h2)
    have h2 : cutOff (fun _ => k) θ = 0 := by
      ext t y i <;> obtain h2 | h2 := h1 t y <;> simp [cutOff, h2]
    exact (congrArg T h2).trans (map_zero T)
  · have h1 : T (cutOff (fun _ => k) θ) = 0 := hX θ hθ hs h0
    obtain ⟨c', hc', h0⟩ := h0
    have h2 : T (cutOff (fun _ y => 1 - k y) θ) = 0 := by
      refine hTO _ (hθ.cutOff (contMDiff_const.sub hk')) (fun p hp => ⟨trivial, by_contra fun h2 =>
        notMem_tsupport_iff_eventuallyEq.2 ?_ hp⟩) ⟨c', hc', fun t y hy => by
          simp [cutOff, h0 t y hy]⟩
      by_cases hpθ : p ∈ θ.closedSupport
      · filter_upwards [continuousAt_snd.eventually (eventually_nhdsSet_iff_forall.1 hk1 p.2
          (.inr ⟨subset_closure (hs hpθ).1.2, h2⟩))] with q hq
        simp [cutOff, hq]
      · filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hpθ] with q hq
        simp [cutOff, PathForm.eq_zero_of_notMem_closedSupport hq]
    have h3 : θ = cutOff (fun _ => k) θ + cutOff (fun _ y => 1 - k y) θ := by
      ext t y <;> simp [cutOff, sub_mul]
    rw [h3, map_add, h1, h2, add_zero]

end SeibergWitten.MovingPath
