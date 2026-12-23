/-
Families of tangles at a wall give deformations of plugged webs.
-/
import Canon.Lemmas.Skein.SLnCut.PlugWeb
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Families of tangles plugged at a wall

## Main results

* `Skein.WallTangle.IsBase.deformation_plug`: a family of tangles with constant states deforms
  the plugged webs into each other.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n k m nC nE : ℕ}

namespace IsBase

variable {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ} {T : ℝ → Data n k m}

omit [FiniteDimensional ℝ E] in
/-- The pieces of a family of tangles, run through by the time, form a smooth family of curves
with continuous framings. -/
theorem contMDiffOn_pieceCurve (hB : IsBase o ψ f n c e loc δ line)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line (T u))
    (hpos : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (T p.1).pos a p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hframe : ∀ a, ContinuousOn (fun p : ℝ × ℝ => (T p.1).framing a p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (a : Fin k ⊕ Fin m) {σ τ : ℝ → ℝ} {K : Set ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσm : ∀ u, σ u ∈ Icc (0 : ℝ) 1) (hτ : ContDiff ℝ ∞ τ) (hτm : MapsTo τ K (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (pieceCurve (I := I) ψ f (T (σ p.1)) a (τ p.2)).proj) (univ ×ˢ K) ∧
      ContinuousOn (fun p : ℝ × ℝ => pieceCurve (I := I) ψ f (T (σ p.1)) a (τ p.2))
        (univ ×ˢ K) := by
  have hm : MapsTo (fun p : ℝ × ℝ => (σ p.1, τ p.2)) (univ ×ˢ K) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun p hp => ⟨hσm p.1, hτm hp.2⟩
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, τ p.2) :=
    (hσ.comp contDiff_fst).prodMk (hτ.comp contDiff_snd)
  have hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (T (σ p.1)).pos a (τ p.2)) (univ ×ˢ K) :=
    (hpos a).comp hc.contDiffOn hm
  have hφ : ContinuousOn (fun p : ℝ × ℝ => (T (σ p.1)).framing a (τ p.2)) (univ ×ˢ K) :=
    (hframe a).comp hc.continuous.continuousOn hm
  have hx : ∀ p ∈ univ ×ˢ K, 0 ≤ ((T (σ p.1)).pos a (τ p.2)).1 0 := fun p hp =>
    (hT _ (hσm p.1)).zero_le a (hτm hp.2)
  have hΦ := contMDiff_wallChart hB.halfDisc hB.height
  exact ⟨hΦ.comp_contMDiffOn (contMDiffOn_modelPoint_comp hg hx),
    (hΦ.continuous_tangentMap (by simp)).comp_continuousOn
      (continuousOn_modelCurve hg.continuousOn hφ)⟩

/-- A family of tangles with constant states deforms the plugged webs into each other. -/
theorem deformation_plug (hB : IsBase o ψ f n c e loc δ line) (s : Fin nE → Bool → Fin n)
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangle (fun i => (loc i).2) line (T u))
    (hpos : ∀ a, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (T p.1).pos a p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hframe : ∀ a, ContinuousOn (fun p : ℝ × ℝ => (T p.1).framing a p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hstate : (T 1).state = (T 0).state) :
    (hB.plug s (hT 0 ⟨le_rfl, zero_le_one⟩)).Deformation
      (hB.plug s (hT 1 ⟨zero_le_one, le_rfl⟩)) := by
  let σ : ℝ → ℝ := smoothTransition
  have hσ : ContDiff ℝ ∞ σ := smoothTransition.contDiff
  have hσm : ∀ u, σ u ∈ Icc (0 : ℝ) 1 :=
    fun u => ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have h0 : σ 0 = 0 := smoothTransition.zero
  have h1 : σ 1 = 1 := smoothTransition.one
  refine ⟨nC, nE + m, fun _ => c, fun u => plugEdge ψ f e loc δ (T (σ u)),
    plugState s loc (T 0), fun i => ?_, fun J => ?_,
    fun u _ => hB.isWebParam_plug (hT _ (hσm u)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨hs, hc, -⟩, -⟩ := hB.param.1 i
    exact ⟨(contMDiffOn_univ.1 hs).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 hc).comp continuous_snd⟩
  · induction J using Fin.addCases with
    | right a =>
      simp only [plugEdge_natAdd]
      exact hB.contMDiffOn_pieceCurve hT hpos hframe (.inr a) hσ hσm contDiff_id (mapsTo_id _)
    | left j =>
      simp only [plugEdge_castAdd]
      suffices h : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
          ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
              (fun p : ℝ × ℝ => (windowEdge ψ f e loc δ (T (σ p.1)) j p.2).proj)
              (univ ×ˢ Icc 0 1) p ∧
            ContinuousWithinAt (fun p : ℝ × ℝ => windowEdge ψ f e loc δ (T (σ p.1)) j p.2)
              (univ ×ˢ Icc 0 1) p from
        ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩
      rintro ⟨u, t⟩ hut
      obtain ⟨-, ht⟩ : u ∈ (univ : Set ℝ) ∧ t ∈ Icc (0 : ℝ) 1 := hut
      by_cases h : ∃ i, (loc i).1 = j ∧ depth (loc i).2 t < δ i
      · obtain ⟨i, rfl, hd⟩ := h
        set b := (loc i).2
        have hδ : δ i ≤ 1 := by linarith [hB.lt_half i]
        have hn : (univ : Set ℝ) ×ˢ windowSet b (δ i) ∈ 𝓝[univ ×ˢ Icc 0 1] (u, t) := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (((continuous_depth b).comp continuous_snd).continuousAt.preimage_mem_nhds
              (Iio_mem_nhds (show depth b (u, t).2 < δ i from hd)))] with p hp hp'
          exact ⟨trivial, (mem_windowSet hδ).2 ⟨hp.2, hp'.le⟩⟩
        have hw : (u, t) ∈ (univ : Set ℝ) ×ˢ windowSet b (δ i) :=
          ⟨trivial, (mem_windowSet hδ).2 ⟨ht, hd.le⟩⟩
        have heq : EqOn (fun p : ℝ × ℝ => windowEdge ψ f e loc δ (T (σ p.1)) (loc i).1 p.2)
            (fun p => pieceCurve ψ f (T (σ p.1)) (.inl i) (windowTime b (δ i) p.2))
            (univ ×ˢ windowSet b (δ i)) := fun p hp =>
          hB.windowEdge_of_le ((mem_windowSet hδ).1 hp.2).2
        have hτ : ContDiff ℝ ∞ (windowTime b (δ i)) := by
          cases b <;> unfold windowTime <;> simp only [cond_true, cond_false] <;> fun_prop
        obtain ⟨hs, hc⟩ := hB.contMDiffOn_pieceCurve hT hpos hframe (.inl i) hσ hσm hτ
          (K := windowSet b (δ i)) fun v hv => windowTime_mem (hB.pos i) hv
        exact ⟨((hs _ hw).congr (fun p hp => congrArg Bundle.TotalSpace.proj (heq hp))
            (congrArg Bundle.TotalSpace.proj (heq hw))).mono_of_mem_nhdsWithin hn,
          ((hc _ hw).congr heq (heq hw)).mono_of_mem_nhdsWithin hn⟩
      · simp only [not_exists, not_and, not_lt] at h
        obtain ⟨⟨hs, hc, -⟩, -⟩ := hB.param.2.1 j
        have hev : ∀ᶠ p : ℝ × ℝ in 𝓝[univ ×ˢ Icc 0 1] (u, t),
            windowEdge ψ f e loc δ (T (σ p.1)) j p.2 = e j p.2 := by
          have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (u, t),
              ∀ i : Fin k, (loc i).1 = j → 3 * δ i / 4 < depth (loc i).2 p.2 := by
            refine eventually_all.2 fun i => ?_
            by_cases hi : (loc i).1 = j
            · refine (((continuous_depth (loc i).2).comp continuous_snd).continuousAt
                |>.eventually_const_lt ?_).mono fun p hp _ => hp
              show 3 * δ i / 4 < depth (loc i).2 t
              linarith [h i hi, (hB.pos i)]
            · exact Eventually.of_forall fun p h => absurd h hi
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with p hp hp'
          refine hB.windowEdge_of_outer (hT _ (hσm p.1)) hp.2 fun i b hl => ?_
          have := hp' i (by rw [hl])
          rw [hl] at this
          exact this.le
        have hut' : (u, t) ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, ht⟩
        have ht' := hev.self_of_nhdsWithin hut'
        refine ⟨ContMDiffWithinAt.congr_of_eventuallyEq ?_
            (hev.mono fun p hp => congrArg Bundle.TotalSpace.proj hp)
            (congrArg Bundle.TotalSpace.proj ht'),
          ContinuousWithinAt.congr_of_eventuallyEq ?_ hev ht'⟩
        · exact (hs.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) _ hut'
        · exact (hc.comp continuous_snd.continuousOn fun p hp => hp.2) _ hut'
  all_goals simp only [plug, h0, h1]
  rw [show plugState s loc (T 1) = plugState s loc (T 0) by simp only [plugState, hstate]]

end IsBase

end WallTangle

end Skein
