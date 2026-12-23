/-
Phases of spinors whose zeros follow the same points of a surface.
-/
import Canon.Lemmas.ContinuousLog.Carried
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyOn
import Canon.Lemmas.SeibergWitten.LargeField.RelativePhase

/-!
# Phases are carried along

The zeros of two families of paths of spinors tend to the same moving points of a surface. So the
class of the phase of one family relative to the other does not change in time.

## Main definition

* `SeibergWitten.HeegaardPlug.FollowsPoints`: the zeros tend to given points.

## Main result

* `SeibergWitten.HeegaardPlug.FollowsPoints.hasLogOn_div`
-/

open Complex ContinuousLog EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*}

/-- On the line `re ζ = x`, at the times in `J`, the zeros of the spinors of the paths `z i` tend
along the filter `l` to the points of `K` with the multiplicities `N`. The map `Φ` gives the
coordinates. -/
structure FollowsPoints (l : Filter ι) (G : ι → ExactField o) (d : M → Fin 3 → ℝ)
    (Φ : ℂ × S → ℝ × M) (x : ℝ) (J : Set ℝ) (K : Set S) (N : ℝ → S → ℕ)
    (z : ι → ℝ → MonopoleFloer.Field M) : Prop where
  eventually_isSmoothFamily : ∀ᶠ i in l, MonopoleFloer.IsSmoothFamily (z i)
  eventually_notMem (t : ℝ) (ht : t ∈ J) (p : S) (hp : p ∈ K) (h : N t p = 0) :
    ∀ᶠ y in l ×ˢ 𝓝[J ×ˢ K] (t, p), Φ (x + y.2.1 * I, y.2.2) ∉ smallSet (G y.1).isFrame
      (fun y' => (G y.1).vector (d y') y') (G y.1).field (z y.1)
  exists_form : ∃ τ : ι → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ,
    (∀ᶠ i in l, IsWindingForm (G i).isFrame (fun y => (G i).vector (d y) y) (G i).field (z i)
      (τ i)) ∧ ∀ t ∈ J, ∀ (p : S) (r : ℝ), 0 < r →
        closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target →
        (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r ⊆ K →
        (∀ w ∈ sphere (chartAt ℂ p p) r, N t ((chartAt ℂ p).symm w) = 0) → ∀ᶠ i in l,
          ∫ w in ball 0 1, discDensity (τ i) (fun w => Φ (x + t * I,
            (chartAt ℂ p).symm (chartAt ℂ p p + r * w))) w =
              (∑ᶠ w ∈ ball (chartAt ℂ p p) r, N t ((chartAt ℂ p).symm w) : ℕ)

/-- Off the set where the spinor is small its part `α` is not zero. -/
theorem alphaPart_ne_zero_of_notMem_smallSet {G : ExactField o} {d : M → Fin 3 → ℝ}
    (hd : direction G.isFrame (fun y => G.vector (d y) y) = d) {z : ℝ → MonopoleFloer.Field M}
    {q : ℝ × M} (hq : q ∉ smallSet G.isFrame (fun y => G.vector (d y) y) G.field z) :
    alphaPart (G.field q.2) (d q.2) ((z q.1).2 q.2) ≠ 0 := fun h => hq (by
  have h1 : alphaPath G.isFrame (fun y => G.vector (d y) y) G.field z q.1 q.2 = 0 := by
    rw [alphaPath, hd, h]
  change ‖_‖ ^ 2 < (3 / 4 : ℝ)
  rw [h1]
  norm_num)

namespace FollowsPoints

variable {l : Filter ι} {G : ι → ExactField o} {d : M → Fin 3 → ℝ} {Φ : ℂ × S → ℝ × M} {x : ℝ}
  {J : Set ℝ} {K : Set S} {N : ℝ → S → ℕ} {z w : ι → ℝ → MonopoleFloer.Field M}

/-- **Phases are carried along.** If the zeros of two families follow the same points, then the
phases at two times differ by the exponential of a function. -/
theorem hasLogOn_div [T2Space M] [CompactSpace M] [T2Space S] [CompactSpace S]
    [IsManifold 𝓘(ℂ) ω S] (hz : FollowsPoints l G d Φ x J K N z)
    (hw : FollowsPoints l G d Φ x J K N w) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ y, d y ⬝ᵥ d y = 1) (hJ : J.OrdConnected) (hK : IsCompact K)
    (hN : ∀ t ∈ J, {p | N t p ≠ 0}.Finite ∧ {p | N t p ≠ 0} ⊆ interior K)
    (hNc : ∀ t ∈ J, ∀ p ∈ K, N t p = 0 → ∀ᶠ y in 𝓝[J ×ˢ K] (t, p), N y.1 y.2 = 0)
    (hG : ∀ t ∈ J, ∀ p ∈ K, ∃ v : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧
      ∃ U ∈ 𝓝 (Φ (x + t * I, p)).2, ∀ᶠ i in l, ∀ y ∈ U, (G i).field y = v y ∧ v y ⬝ᵥ v y = 1)
    (hΦ : ∀ t ∈ J, ∀ p ∈ K, ∃ W, IsOpen W ∧ ((x + t * I : ℂ), chartAt ℂ p p) ∈ W ∧ ContMDiffOn
      𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun y => Φ (y.1, (chartAt ℂ p).symm y.2)) W) {a b : ℝ}
    (ha : a ∈ J) (hb : b ∈ J) {A : Set S} (hA : A ⊆ K) (hAc : IsCompact A)
    (hAa : ∀ p ∈ A, N a p = 0) (hAb : ∀ p ∈ A, N b p = 0) :
    let f (i : ι) (t : ℝ) (p : S) : ℂ := phase (G i).field d (z i (Φ (x + t * I, p)).1)
      (w i (Φ (x + t * I, p)).1) (Φ (x + t * I, p)).2
    ∀ᶠ i in l, HasLogOn (fun p => f i b p / f i a p) A := by
  intro f
  have hdir (i : ι) : direction (G i).isFrame (fun y => (G i).vector (d y) y) = d :=
    funext fun y => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hd1 y)
  have hd' (i : ι) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (direction (G i).isFrame fun y => (G i).vector (d y) y) := (hdir i).symm ▸ hd
  have hd1' (i : ι) (y : M) : direction (G i).isFrame (fun y => (G i).vector (d y) y) y ⬝ᵥ
      direction (G i).isFrame (fun y => (G i).vector (d y) y) y = 1 := by rw [hdir, hd1]
  have hΦc (t) (ht : t ∈ J) (p) (hp : p ∈ K) : ContinuousAt Φ (x + t * I, p) := by
    obtain ⟨W, hW, hpW, hΦW⟩ := hΦ t ht p hp
    have h1 : ContinuousAt (fun y : ℂ × S => (y.1, chartAt ℂ p y.2)) (x + t * I, p) :=
      continuousAt_fst.prodMk (ContinuousAt.comp ((chartAt ℂ p).continuousAt
        (mem_chart_source ℂ p)) continuousAt_snd)
    refine (ContinuousAt.comp (g := fun y => Φ (y.1, (chartAt ℂ p).symm y.2))
      (hΦW.continuousOn.continuousAt (hW.mem_nhds hpW)) h1).congr ?_
    filter_upwards [continuousAt_snd.eventually_mem (chart_source_mem_nhds ℂ p)] with y hy
    exact congrArg (fun p' => Φ (y.1, p')) ((chartAt ℂ p).left_inv hy)
  refine hasLogOn_div_carried (Z := fun t => {p | N t p ≠ 0}) hJ hK hN
    (fun t ht p hp h => ?_) (fun t ht p hp h => ?_) (fun t ht p h => ?_) ha hb hA hAc
    (disjoint_left.2 fun p hp h => h (hAa p hp)) (disjoint_left.2 fun p hp h => h (hAb p hp))
  · exact (hNc t ht p hp (not_not.1 h)).mono fun y hy h' => h' hy
  · have h1 : Tendsto (fun y : ι × ℝ × S => (y.1, (x + y.2.1 * I : ℂ), y.2.2))
        (l ×ˢ 𝓝[J ×ˢ K] (t, p)) (l ×ˢ 𝓝 ((x + t * I : ℂ), p)) :=
      tendsto_fst.prodMk (((Continuous.tendsto' (by fun_prop :
        Continuous fun y : ℝ × S => ((x + y.1 * I : ℂ), y.2)) (t, p) _ rfl).mono_left
          nhdsWithin_le_nhds).comp tendsto_snd)
    obtain ⟨v, -, U, hU, hv⟩ := hG t ht p hp
    have h2 : ∀ᶠ y in l ×ˢ 𝓝[J ×ˢ K] (t, p), y.2 ∈ J ×ˢ K :=
      tendsto_snd.eventually self_mem_nhdsWithin
    have h3 : ∀ᶠ y in 𝓝 ((x + t * I : ℂ), p), (Φ y).2 ∈ U :=
      (continuousAt_snd.comp (hΦc t ht p hp)).eventually_mem hU
    filter_upwards [h2, h1.eventually (tendsto_snd.eventually h3),
      hz.eventually_notMem t ht p hp (not_not.1 h), hw.eventually_notMem t ht p hp (not_not.1 h),
      tendsto_fst.eventually hv, tendsto_fst.eventually hz.eventually_isSmoothFamily,
      tendsto_fst.eventually hw.eventually_isSmoothFamily] with y h2 h3 h4 h5 h6 hz hw
    have h7 : (G y.1).field (Φ (x + y.2.1 * I, y.2.2)).2 ⬝ᵥ
        (G y.1).field (Φ (x + y.2.1 * I, y.2.2)).2 = 1 := by rw [(h6 _ h3).1, (h6 _ h3).2]
    refine ⟨ContinuousAt.continuousWithinAt ?_, phase_ne_zero h7 (hd1 _)
      (alphaPart_ne_zero_of_notMem_smallSet (hdir _) h4)
      (alphaPart_ne_zero_of_notMem_smallSet (hdir _) h5)⟩
    exact (continuous_phase (G y.1).contMDiff.continuous hd.continuous continuous_snd
      hz.2.continuous hw.2.continuous).continuousAt.comp
        (f := fun y' : ℝ × S => Φ (x + y'.1 * I, y'.2))
      (ContinuousAt.comp (hΦc y.2.1 h2.1 y.2.2 h2.2) (by fun_prop))
  · have hp := (hN t ht).2 h
    obtain ⟨v, hv, U, hU, hGv⟩ := hG t ht p (interior_subset hp)
    obtain ⟨W, hW, hpW, hΦW⟩ := hΦ t ht p (interior_subset hp)
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
    · exact .of_forall fun r => by simp [Subsingleton.elim l ⊥]
    -- a unit section near the point
    obtain ⟨s, hs, hs1⟩ := exists_unit_section_where (he := (G i₀).isFrame) (hd' i₀) (hd1' i₀) hv
      (Φ (x + t * I, p)).2
    obtain ⟨U', hU', hU'o, hpU'⟩ := mem_nhds_iff.1 (inter_mem hU hs1)
    set κ := chartAt ℂ p
    set Ψ : ℂ × ℂ → ℝ × M := fun y => Φ (y.1, κ.symm y.2)
    have hκp : κ.symm (κ p) = p := κ.left_inv (mem_chart_source ℂ p)
    have hW' : IsOpen (W ∩ (fun y => (Ψ y).2) ⁻¹' U') :=
      hΦW.continuousOn.snd.isOpen_inter_preimage hW hU'o
    set W' := W ∩ (fun y => (Ψ y).2) ⁻¹' U'
    have hpW' : ((x + t * I : ℂ), κ p) ∈ W' := ⟨hpW, by simpa only [mem_preimage, Ψ, hκp]⟩
    -- small circles
    have h1 : {w' | ((x + t * I : ℂ), w') ∈ W'} ∩ (κ.target ∩ κ.symm ⁻¹' (interior K ∩
        ({q | N t q ≠ 0} \ {p})ᶜ)) ∈ 𝓝 (κ p) :=
      inter_mem ((hW'.preimage (by fun_prop : Continuous fun w' : ℂ =>
        ((x + t * I : ℂ), w'))).mem_nhds hpW') (inter_mem (chart_target_mem_nhds ℂ p)
          (κ.symm.continuousAt (mem_chart_target ℂ p) (hκp.symm ▸ inter_mem
            (isOpen_interior.mem_nhds hp) (((hN t ht).1.sdiff).isClosed.isOpen_compl.mem_nhds
              fun h => h.2 rfl))))
    obtain ⟨r₀, hr₀, h1⟩ := nhds_basis_closedBall.mem_iff.1 h1
    obtain ⟨τ, hτ, hzτ⟩ := hz.exists_form
    obtain ⟨τ', hτ', hwτ⟩ := hw.exists_form
    filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
    have h4 (w') (hw' : w' ∈ closedBall (κ p) r) := h1 (closedBall_subset_closedBall hr.2 hw')
    have h5 (w') (hw' : w' ∈ sphere (κ p) r) : N t (κ.symm w') = 0 := by
      have h5 := h4 w' (sphere_subset_closedBall hw')
      refine by_contra fun h6 => h5.2.2.2 ⟨h6, fun h7 => ?_⟩
      have h8 : w' = κ p := by
        rw [← κ.right_inv h5.2.1]
        exact congrArg κ h7
      rw [h8, mem_sphere, dist_self] at hw'
      exact hr.1.ne hw'
    have h6 {z : ι → ℝ → MonopoleFloer.Field M} (hz : FollowsPoints l G d Φ x J K N z) :
        ∀ᶠ i in l, ∀ w' ∈ sphere (κ p) r, Ψ (x + t * I, w') ∉ smallSet (G i).isFrame
          (fun y => (G i).vector (d y) y) (G i).field (z i) := by
      refine (Eventually.curry ((isCompact_sphere (κ p) r).mem_prod_nhdsSet_of_forall
        (s := {y | Ψ (x + t * I, y.2) ∉ smallSet (G y.1).isFrame
          (fun y' => (G y.1).vector (d y') y') (G y.1).field (z y.1)}) fun w' hw' => ?_)).mono
            fun i hi w' hw' => hi.self_of_nhdsSet w' hw'
      have h6 := h4 w' (sphere_subset_closedBall hw')
      have h7 : Tendsto (fun y : ι × ℂ => (y.1, t, κ.symm y.2)) (l ×ˢ 𝓝 w')
          (l ×ˢ 𝓝[J ×ˢ K] (t, κ.symm w')) := by
        refine tendsto_fst.prodMk (Tendsto.comp (g := fun w' => (t, κ.symm w'))
          (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds (κ.symm.continuousAt h6.2.1),
            ?_⟩) tendsto_snd)
        exact ((κ.symm.continuousAt h6.2.1).eventually_mem (isOpen_interior.mem_nhds
          h6.2.2.1)).mono fun w' h => ⟨ht, interior_subset h⟩
      exact h7.eventually (hz.eventually_notMem t ht _ (interior_subset h6.2.2.1) (h5 w' hw'))
    have h7 : κ.symm '' closedBall (κ p) r ⊆ K := by
      rintro _ ⟨w', hw', rfl⟩
      exact interior_subset (h4 w' hw').2.2.1
    have h8 : closedBall (κ p) r ⊆ κ.target := fun w' hw' => (h4 w' hw').2.1
    filter_upwards [hzτ t ht p r hr.1 h8 h7 h5, hwτ t ht p r hr.1 h8 h7 h5, h6 hz, h6 hw, hGv, hτ,
      hτ', hz.eventually_isSmoothFamily, hw.eventually_isSmoothFamily]
      with i h2 h3 h6 h7 h8 hτ hτ' hz hw
    have h9 (y) (hy : y ∈ W') := hU' hy.2
    have hΦW' := hΦW.mono (inter_subset_left : W' ⊆ W)
    have h10 := hτ'.hasLogOn_spinorInner (hd' i) (hd1' i) (G i).contMDiff hw
      hW' hΦW' (q := fun y => s (Ψ y).2)
      (hs.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hΦW')).contDiffOn
      (fun y hy => by rw [(h8 _ (h9 y hy).1).1, (h8 _ (h9 y hy).1).2])
      (fun y hy => ⟨(h9 y hy).2.1, by
        rw [(h8 _ (h9 y hy).1).1, hdir i, ← hdir i₀]
        exact (h9 y hy).2.2 (h8 _ (h9 y hy).1).2⟩)
      hz hτ hr.1 (fun w' hw' => (h4 w' hw').1) (fun w' hw' =>
        ⟨h7 w' hw', h6 w' hw'⟩) (h3.trans h2.symm)
    refine (h10.comp (κ.continuousOn.mono ?_) ?_).congr ?_
    · rintro _ ⟨w', hw', rfl⟩
      exact κ.map_target (h4 w' (sphere_subset_closedBall hw')).2.1
    · rintro _ ⟨w', hw', rfl⟩
      rwa [κ.right_inv (h4 w' (sphere_subset_closedBall hw')).2.1]
    · rintro _ ⟨w', hw', rfl⟩
      simp only [f, phase, alphaPath, hdir, Ψ,
        κ.right_inv (h4 w' (sphere_subset_closedBall hw')).2.1]

end FollowsPoints

end SeibergWitten.HeegaardPlug
