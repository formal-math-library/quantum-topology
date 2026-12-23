/-
A lane that ends in a box is continued straight through it.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneClimb

/-!
# Joining a lane to a box

Along a climb of a lane in a box the central line is kept while the frame across it is blended
into the frame of the box; then the line itself is blended into a vertical line of the box which
climbs at unit speed through height zero.

## Main results

* `Sutured.GoodSurface.exists_join`: the continued lane.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {L B : EuclideanHalfSpace 3 → M}

namespace IsClimb

variable {A a η b₀ τ δ s : ℝ}

/-- The position of the straightened line at height parameter `v`. -/
def across (B L : EuclideanHalfSpace 3 → M) (τ δ v : ℝ) : ℝ :=
  (1 - step (τ + 2 * δ) δ v) * reading B L (point 0 0 v) 1 +
    step (τ + 2 * δ) δ v * reading B L (point 0 0 (τ + 3 * δ)) 1

/-- The parameter at which the straightened line is at height zero. -/
def crossing (B L : EuclideanHalfSpace 3 → M) (τ δ : ℝ) : ℝ :=
  τ + 2 * δ - reading B L (point 0 0 (τ + 3 * δ)) 2

/-- The height of the straightened line. -/
def height (B L : EuclideanHalfSpace 3 → M) (τ δ v : ℝ) : ℝ :=
  (1 - step (τ + 2 * δ) δ v) * reading B L (point 0 0 v) 2 +
    step (τ + 2 * δ) δ v * (v - crossing B L τ δ)

/-- The blended map: first the frame, then the line. -/
def blend (B L : EuclideanHalfSpace 3 → M) (τ δ s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - step (τ + δ) δ (y 2)) * extended (reading B L) y 0 + step (τ + δ) δ (y 2) * y 0,
    (1 - step (τ + δ) δ (y 2)) * extended (reading B L) y 1 +
      step (τ + δ) δ (y 2) * (across B L τ δ (y 2) + s * y 1),
    (1 - step (τ + δ) δ (y 2)) * extended (reading B L) y 2 +
      step (τ + δ) δ (y 2) * height B L τ δ (y 2)]

variable (hc : IsClimb B L A a η b₀ τ δ s)

include hc
omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem strictMonoOn_reading :
    StrictMonoOn (fun v => reading B L (point 0 0 v) 2) (Icc τ (τ + 4 * δ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨D, -, -, -, -, -, -, hd⟩ := hc.differential v hv
    exact (hd 2).continuousAt.continuousWithinAt
  · rw [interior_Icc] at hv
    obtain ⟨D, -, -, -, -, h, -, hd⟩ := hc.differential v (Ioo_subset_Icc_self hv)
    rw [(hd 2).deriv]
    exact h

theorem lt_crossing : τ + 3 * δ < crossing B L τ δ := by
  have := hc.low
  unfold crossing
  linarith

theorem height_eq {v : ℝ} (hv : τ + 3 * δ ≤ v) :
    height B L τ δ v = v - crossing B L τ δ := by
  simp [height, ((step_spec (t := τ + 2 * δ) hc.delta_pos).2.2.2 v (by linarith)).1]

theorem across_eq {v : ℝ} (hv : τ + 3 * δ ≤ v) :
    across B L τ δ v = reading B L (point 0 0 (τ + 3 * δ)) 1 := by
  simp [across, ((step_spec (t := τ + 2 * δ) hc.delta_pos).2.2.2 v (by linarith)).1]

theorem abs_across_lt {v : ℝ} (hv : τ ≤ v) : |across B L τ δ v| < η / 2 := by
  have hδ := hc.delta_pos
  have h3 := (hc.central (τ + 3 * δ) ⟨by linarith, by linarith⟩).2.2.1
  rcases le_or_gt (τ + 3 * δ) v with h | h
  · rwa [hc.across_eq h]
  · have h4 := (hc.central v ⟨hv, by linarith⟩).2.2.1
    obtain ⟨h5, h6, -⟩ := (step_spec (t := τ + 2 * δ) hδ).2.1 v
    rw [abs_lt] at h3 h4 ⊢
    unfold across
    rcases eq_or_lt_of_le h6 with e | e
    · rw [e]
      constructor <;> linarith
    · constructor <;> nlinarith [mul_pos (sub_pos.2 e) (sub_pos.2 h4.1),
        mul_pos (sub_pos.2 e) (sub_pos.2 h4.2), mul_nonneg h5 (sub_pos.2 h3.1).le,
        mul_nonneg h5 (sub_pos.2 h3.2).le]

theorem exists_hasDerivAt_height {v : ℝ} (hv : τ ≤ v) :
    ∃ d, HasDerivAt (height B L τ δ) d v ∧ 0 < d ∧
      ∀ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
        HasDerivAt (fun w => reading B L (point 0 0 w) 2) (D (EuclideanSpace.single 2 1) 2) v →
        v ≤ τ + 2 * δ → d = D (EuclideanSpace.single 2 1) 2 := by
  have hδ := hc.delta_pos
  obtain ⟨hs, hb, h0, h1⟩ := step_spec (t := τ + 2 * δ) hδ
  have hξ : HasDerivAt (step (τ + 2 * δ) δ) (deriv (step (τ + 2 * δ) δ) v) v :=
    (hs.differentiable (by simp) v).hasDerivAt
  rcases lt_or_ge (τ + 3 * δ) v with h3 | h3
  · have he : height B L τ δ =ᶠ[𝓝 v] fun w => w - crossing B L τ δ := by
      filter_upwards [Ioi_mem_nhds h3] with w (hw : τ + 3 * δ < w)
      exact hc.height_eq hw.le
    exact ⟨1, ((hasDerivAt_id v).sub_const _).congr_of_eventuallyEq he, one_pos,
      fun _ _ h => absurd h (by linarith)⟩
  · obtain ⟨D, -, -, -, -, h2, -, hD⟩ := hc.differential v ⟨hv, by linarith⟩
    have hd := ((hξ.const_sub 1).mul (hD 2)).add
      (hξ.mul ((hasDerivAt_id v).sub_const (crossing B L τ δ)))
    refine ⟨_, hd, ?_, fun D' hD' hv2 => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := hb v
      have hmid : 0 ≤ deriv (step (τ + 2 * δ) δ) v *
          (v - crossing B L τ δ - reading B L (point 0 0 v) 2) := by
        rcases le_or_gt v (τ + 2 * δ) with h' | h'
        · simp [(h0 v h').2]
        · refine mul_nonneg b3 ?_
          have := hc.strictMonoOn_reading.monotoneOn ⟨hv, by linarith⟩
            ⟨by linarith, by linarith⟩ h3
          unfold crossing
          linarith
      simp only [id_eq, mul_one]
      rcases eq_or_lt_of_le b2 with e | e
      · rw [e]; linarith
      · nlinarith [mul_pos (sub_pos.2 e) h2]
    · rw [(hD 2).unique hD']
      simp [(h0 v hv2).1, (h0 v hv2).2]

theorem strictMonoOn_height : StrictMonoOn (height B L τ δ) (Ici τ) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun v hv => ?_) fun v hv => ?_
  · obtain ⟨d, hd, -⟩ := hc.exists_hasDerivAt_height hv
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Ici] at hv
    obtain ⟨d, hd, hd0, -⟩ := hc.exists_hasDerivAt_height (le_of_lt hv)
    rwa [hd.deriv]

theorem blend_eq_reading {x : EuclideanHalfSpace 3} (hx : x.1 2 ≤ τ + δ) :
    blend B L τ δ s x.1 = reading B L x := by
  have h := ((step_spec (t := τ + δ) hc.delta_pos).2.2.1 (x.1 2) hx).1
  ext i
  fin_cases i <;> simp [blend, h, extended_val]

theorem blend_eq_straight {y : EuclideanSpace ℝ (Fin 3)} (hy : τ + 3 * δ ≤ y 2) :
    blend B L τ δ s y = !₂[y 0, reading B L (point 0 0 (τ + 3 * δ)) 1 + s * y 1,
      y 2 - crossing B L τ δ] := by
  have h := ((step_spec (t := τ + δ) hc.delta_pos).2.2.2 (y 2)
    (by linarith [hc.delta_pos])).1
  simp [blend, h, hc.across_eq hy, hc.height_eq hy]

theorem blend_axis {v : ℝ} (hv : τ ≤ v) :
    blend B L τ δ s (axis v) = !₂[0, across B L τ δ v, height B L τ δ v] := by
  have hδ := hc.delta_pos
  rcases le_or_gt (τ + 2 * δ) v with h | h
  · have e := ((step_spec (t := τ + δ) hδ).2.2.2 v (by linarith)).1
    ext i
    fin_cases i <;> simp [blend, axis, e]
  · obtain ⟨h0, -⟩ := hc.central v ⟨hv, by linarith⟩
    have e := ((step_spec (t := τ + 2 * δ) hδ).2.2.1 v h.le).1
    have ha : extended (reading B L) (!₂[0, 0, v]) = reading B L (point 0 0 v) :=
      extended_axis _ v
    ext i
    fin_cases i
    · simp [blend, axis, ha, h0]
    all_goals simp [blend, axis, ha, across, height, e]
    all_goals ring

theorem blend_nonneg (x : EuclideanHalfSpace 3) : 0 ≤ blend B L τ δ s x.1 0 := by
  obtain ⟨h1, h2, -⟩ := (step_spec (t := τ + δ) hc.delta_pos).2.1 (x.1 2)
  have h3 := reading_nonneg B L x
  simp only [blend, extended_val, Matrix.cons_val_zero]
  exact add_nonneg (mul_nonneg (by linarith) h3) (mul_nonneg h1 x.2)

theorem eventually_contMDiffAt_blend {v : ℝ} (hv : τ + δ ≤ v) :
    ∀ᶠ x in 𝓝 (point 0 0 v), ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun y : EuclideanHalfSpace 3 => blend B L τ δ s y.1) x := by
  have hδ := hc.delta_pos
  have hc2 : Continuous fun x : EuclideanHalfSpace 3 => x.1 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hval : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 3 => x.1 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp (𝓡∂ 3).contMDiff
  rcases lt_or_ge v (τ + 4 * δ) with hv4 | hv4
  · have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun w : ℝ => point 0 0 w := by
      refine Manifold.HalfSpace.contMDiff_symm_comp (p := fun w : ℝ => !₂[max (0 : ℝ) 0, 0, w])
        (ContDiff.contMDiff ((PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_))) (by simp)
      fin_cases i
      exacts [contDiff_const, contDiff_const, contDiff_id]
    have hmem : v ∈ Icc τ (τ + 4 * δ) := ⟨by linarith, hv4.le⟩
    have hev := hc.smooth v hmem
    have hev' : ∀ᶠ x in 𝓝 (point 0 0 v), ContMDiffAt (𝓡∂ 3)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (reading B L) (point 0 0 (x.1 2)) := by
      have : Tendsto (fun x : EuclideanHalfSpace 3 => point 0 0 (x.1 2)) (𝓝 (point 0 0 v))
          (𝓝 (point 0 0 v)) := by
        simpa [Function.comp_def] using (hline.continuous.comp hc2).tendsto (point 0 0 v)
      exact this.eventually (hev.mono fun x hx => hx.2.1)
    filter_upwards [hev, hev'] with x hx hx'
    have hR : ∀ i, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => reading B L y i) x := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x hx.2.1
    have hL2 : ∀ i, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => reading B L (point 0 0 (y.1 2)) i) x := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.contMDiffAt.comp x
        (hx'.comp x ((hline _).comp x ((hval 2) x)))
    have hst : ∀ t, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => step t δ (y.1 2)) x := fun t =>
      ((step_spec hδ).1.contMDiff _).comp x ((hval 2) x)
    have h1 : ∀ t, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => 1 - step t δ (y.1 2)) x := fun t =>
      contMDiffAt_const.sub (hst t)
    have hA : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => across B L τ δ (y.1 2)) x :=
      ((h1 _).mul (hL2 1)).add ((hst _).mul contMDiffAt_const)
    have hH : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
        (fun y : EuclideanHalfSpace 3 => height B L τ δ (y.1 2)) x :=
      ((h1 _).mul (hL2 2)).add ((hst _).mul (((hval 2) x).sub contMDiffAt_const))
    have hl : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (!₂[q.1, q.2.1, q.2.2] : EuclideanSpace ℝ (Fin 3)) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        exacts [contDiff_fst, contDiff_fst.comp contDiff_snd, contDiff_snd.comp contDiff_snd]
    have h := hl.contDiffAt.comp_contMDiffAt
      ((((h1 (τ + δ)).mul (hR 0)).add ((hst (τ + δ)).mul ((hval 0) x))).prodMk_space
        ((((h1 (τ + δ)).mul (hR 1)).add ((hst (τ + δ)).mul
            (hA.add ((contMDiffAt_const (c := s)).mul ((hval 1) x))))).prodMk_space
          (((h1 (τ + δ)).mul (hR 2)).add ((hst (τ + δ)).mul hH))))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [blend, extended_val]
  · filter_upwards [(hc2.tendsto (point 0 0 v)).eventually
      (lt_mem_nhds (a := τ + 3 * δ) (by simp; linarith))] with x hx
    have hl : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 3) => (!₂[y 0,
        reading B L (point 0 0 (τ + 3 * δ)) 1 + s * y 1, y 2 - crossing B L τ δ] :
          EuclideanSpace ℝ (Fin 3)) :=
      contDiff_piLp' 2 fun i => by
        fin_cases i
        exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff,
          contDiff_const.add (contDiff_const.mul
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff),
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub contDiff_const]
    exact ((hl.contMDiff.comp (𝓡∂ 3).contMDiff) x).congr_of_eventuallyEq
      ((hc2.continuousAt.eventually (lt_mem_nhds hx)).mono fun y hy =>
        hc.blend_eq_straight hy.le)

/-- Along the straightened line the blended map has an injective differential. -/
theorem exists_hasFDerivWithinAt_blend {v : ℝ} (hv : τ + δ ≤ v) :
    ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (extended fun y : EuclideanHalfSpace 3 => blend B L τ δ s y.1) D halfSet
        (axis v) ∧ Injective D := by
  have hδ := hc.delta_pos
  set q : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) := fun y => blend B L τ δ s y.1
  have hq : ∀ y ∈ halfSet, extended q y = blend B L τ δ s y := fun y hy => by
    show blend B L τ δ s ((𝓡∂ 3).symm y).1 = _
    rw [Manifold.HalfSpace.val_symm (mem_halfSet.1 hy)]
  have hq' : ContDiffWithinAt ℝ ∞ (extended q) halfSet (axis v) := by
    rw [← val_point_axis]
    exact contDiffWithinAt_extended (hc.eventually_contMDiffAt_blend hv).self_of_nhds
  set D := fderivWithin ℝ (extended q) halfSet (axis v)
  have hD : HasFDerivWithinAt (extended q) D halfSet (axis v) :=
    (hq'.differentiableWithinAt (by simp)).hasFDerivWithinAt
  refine ⟨D, hD, ?_⟩
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he0
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1 with he1
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he2
  have hlin : ∀ (w : EuclideanSpace ℝ (Fin 3)) (S : Set ℝ), (∀ t ∈ S, axis v + t • w ∈ halfSet) →
      ∀ i, HasDerivWithinAt (fun t : ℝ => blend B L τ δ s (axis v + t • w) i) (D w i) S 0 := by
    intro w S hS i
    have hl : HasDerivWithinAt (fun t : ℝ => axis v + t • w) w S 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (axis v)).hasDerivWithinAt
    refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0
      (hD.comp_hasDerivWithinAt_of_eq (0 : ℝ) hl hS (by simp))).congr
        (fun t ht => by simp [hq _ (hS t ht)]) ?_
    simp [hq _ (axis_mem v)]
  have hm1 : ∀ t : ℝ, axis v + t • e1 ∈ halfSet := fun t => mem_halfSet.2 (by simp [axis, he1])
  have hm0 : ∀ t ∈ Ici (0 : ℝ), axis v + t • e0 ∈ halfSet := fun t ht =>
    mem_halfSet.2 (by simpa [axis, he0] using ht)
  have d1 : ∀ i, HasDerivAt (fun t : ℝ => blend B L τ δ s (axis v + t • e1) i) (D e1 i) 0 :=
    fun i =>
    (hlin e1 univ (fun t _ => hm1 t) i).hasDerivAt univ_mem
  have d0 : HasDerivWithinAt (fun t : ℝ => blend B L τ δ s (axis v + t • e0) 0) (D e0 0)
      (Ici 0) 0 :=
    hlin e0 _ hm0 0
  have d2 : ∀ i, HasDerivAt (fun w => blend B L τ δ s (axis w) i) (D e2 i) v := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt v
      ((hD.comp_hasDerivWithinAt_of_eq v ((hasDerivAt_axis v).hasDerivWithinAt (s := univ))
        (fun w _ => axis_mem w) rfl).hasDerivAt univ_mem)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [hq _ (axis_mem w)])
  have hax : ∀ᶠ w in 𝓝 v,
      blend B L τ δ s (axis w) = !₂[0, across B L τ δ w, height B L τ δ w] :=
    (Ioi_mem_nhds (show τ < v by linarith) : Ioi τ ∈ 𝓝 v) |> fun h =>
      eventually_of_mem h fun w hw => hc.blend_axis (le_of_lt hw)
  have c20 : D e2 0 = 0 :=
    (d2 0).unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (hax.mono fun w hw => by simp [hw]))
  obtain ⟨dH, hdH, hdH0, hdHD⟩ := hc.exists_hasDerivAt_height (show τ ≤ v by linarith)
  have c22 : D e2 2 = dH :=
    (d2 2).unique (hdH.congr_of_eventuallyEq (hax.mono fun w hw => by simp [hw]))
  rcases lt_or_ge v (τ + 4 * δ) with hv4 | hv4
  · have hmem : v ∈ Icc τ (τ + 4 * δ) := ⟨by linarith, hv4.le⟩
    obtain ⟨R, hR, r1, r2, r0, r22, rdet, rd⟩ := hc.differential v hmem
    obtain ⟨b1, b2, -⟩ := (step_spec (t := τ + δ) hδ).2.1 v
    set k := step (τ + δ) δ v
    have hRl : ∀ (w : EuclideanSpace ℝ (Fin 3)) (S : Set ℝ),
        (∀ t ∈ S, axis v + t • w ∈ halfSet) → ∀ i,
        HasDerivWithinAt (fun t : ℝ => extended (reading B L) (axis v + t • w) i) (R w i) S 0 := by
      intro w S hS i
      have hl : HasDerivWithinAt (fun t : ℝ => axis v + t • w) w S 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (axis v)).hasDerivWithinAt
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt 0
        (hR.comp_hasDerivWithinAt_of_eq (0 : ℝ) hl hS (by simp))
    have hR1 : ∀ i, HasDerivAt (fun t : ℝ => extended (reading B L) (axis v + t • e1) i)
        (R e1 i) 0 :=
      fun i => (hRl e1 univ (fun t _ => hm1 t) i).hasDerivAt univ_mem
    have c10 : D e1 0 = 0 := by
      refine (d1 0).unique
        (HasDerivAt.congr_of_eventuallyEq
          (((hR1 0).const_mul (1 - k)).congr_deriv (by simp [he1, r1]))
          (Eventually.of_forall fun t => ?_))
      simp [blend, axis, he1, k]
    have c11 : D e1 1 = (1 - k) * R e1 1 + k * s := by
      refine (d1 1).unique (HasDerivAt.congr_deriv (((hR1 1).const_mul (1 - k)).add
        ((((hasDerivAt_id (0 : ℝ)).const_mul s).const_add (across B L τ δ v)).const_mul k))
          (by simp) |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      simp [blend, axis, he1, k]
    have c12 : D e1 2 = (1 - k) * R e1 2 := by
      refine (d1 2).unique (((hR1 2).const_mul (1 - k)).add_const (k * height B L τ δ v)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      simp [blend, axis, he1, k]
    have c00 : D e0 0 = (1 - k) * R e0 0 + k := by
      refine ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d0
        ((((hRl e0 _ hm0 0).const_mul (1 - k)).add
        ((hasDerivWithinAt_id (0 : ℝ) _).const_mul k)).congr (fun t _ => ?_) ?_)).trans (by simp)
      all_goals simp [blend, axis, he0, k]
    refine injective_of_plane c10 c20 ?_ ?_
    · rw [c00]
      rcases eq_or_lt_of_le b2 with e | e
      · rw [e]; norm_num
      · nlinarith [mul_pos (sub_pos.2 e) r0]
    · have hs2 : s * s = 1 := by rcases hc.sign with h | h <;> simp [h]
      rw [c11, c12, c22]
      rcases le_or_gt v (τ + 2 * δ) with h2 | h2
      · have hdR := hdHD R (rd 2) h2
        have c21 : D e2 1 = R e2 1 := by
          obtain ⟨hs', -, h0', -⟩ := step_spec (t := τ + 2 * δ) hδ
          have hξ : HasDerivAt (step (τ + 2 * δ) δ) 0 v := by
            have := (hs'.differentiable (by simp) v).hasDerivAt
            rwa [(h0' v h2).2] at this
          refine (d2 1).unique ((((hξ.const_sub 1).mul (rd 1)).add
            (hξ.mul_const (reading B L (point 0 0 (τ + 3 * δ)) 1))).congr_deriv
              (by simp [(h0' v h2).1, he2]) |>.congr_of_eventuallyEq (hax.mono fun w hw => ?_))
          simp [hw, across]
        rw [c21, hdR]
        intro h
        have : 0 < (1 - k) * (s * (R e1 1 * R e2 2 - R e1 2 * R e2 1)) + k * R e2 2 := by
          rcases eq_or_lt_of_le b2 with e | e
          · rw [e]; linarith
          · nlinarith [mul_pos (sub_pos.2 e) rdet]
        have e : (1 - k) * (s * (R e1 1 * R e2 2 - R e1 2 * R e2 1)) + k * R e2 2 = 0 := by
          linear_combination s * h - k * R e2 2 * hs2
        linarith
      · have hk : k = 1 := ((step_spec (t := τ + δ) hδ).2.2.2 v (by linarith)).1
        rw [hk]
        rcases hc.sign with h | h <;> simp [h] <;> linarith
  · have hst : ∀ y : EuclideanSpace ℝ (Fin 3), τ + 3 * δ ≤ y 2 → blend B L τ δ s y =
        !₂[y 0, reading B L (point 0 0 (τ + 3 * δ)) 1 + s * y 1, y 2 - crossing B L τ δ] :=
      fun y hy => hc.blend_eq_straight hy
    have h3 : ∀ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 → ∀ t : ℝ,
        τ + 3 * δ ≤ (axis v + t • w) 2 := fun w hw t => by
      simp [axis, hw]; linarith
    have c10 : D e1 0 = 0 := by
      refine (d1 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_))
      beta_reduce; rw [hst _ (h3 e1 (by simp [he1]) t)]; simp [axis, he1]
    have c11 : D e1 1 = s := by
      refine (d1 1).unique ((((hasDerivAt_id (0 : ℝ)).const_mul s).const_add
        (reading B L (point 0 0 (τ + 3 * δ)) 1)).congr_deriv (by simp)
          |>.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
      beta_reduce; rw [hst _ (h3 e1 (by simp [he1]) t)]; simp [axis, he1]
    have c12 : D e1 2 = 0 := by
      refine (d1 2).unique ((hasDerivAt_const (0 : ℝ) (v - crossing B L τ δ)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_))
      beta_reduce; rw [hst _ (h3 e1 (by simp [he1]) t)]; simp [axis, he1]
    have c00 : D e0 0 = 1 := by
      refine (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ d0
        ((hasDerivWithinAt_id (0 : ℝ) _).congr (fun t _ => ?_) ?_)
      · beta_reduce; rw [hst _ (h3 e0 (by simp [he0]) t)]; simp [axis, he0]
      · beta_reduce; rw [hst _ (h3 e0 (by simp [he0]) 0)]; simp [axis, he0]
    refine injective_of_plane c10 c20 (by rw [c00]; norm_num) ?_
    rw [c11, c12, c22]
    rcases hc.sign with h | h <;> simp [h] <;> linarith

end IsClimb

/-- **The join.**  A lane that ends in a box below height zero, and meets a square there only
inside, is continued to one that runs straight and at unit speed through height zero. -/
theorem exists_join {A a₀ a η b₀ b₁ : ℝ} (hL : IsLaneOn L A a) (hB : IsBox B)
    (hA : A ≤ a₀) (ha : a₀ < a) (hη : 0 < η) (hb : b₀ < b₁) (hb₁ : b₁ < 0)
    (hend : L (point 0 0 a) = B (point 0 0 b₁))
    (hbefore : ∀ v ∈ Icc A a₀, ∀ u h, |u| ≤ η → h ∈ Icc b₀ η →
      L (point 0 0 v) ≠ B (point 0 u h))
    (hside : ∀ v ∈ Icc A a, ∀ u h, |u| ≤ η → h ∈ Icc b₀ η →
      L (point 0 0 v) = B (point 0 u h) → |u| < η / 2 ∧ h < 0) :
    ∃ (L' : EuclideanHalfSpace 3 → M) (c d p θ s : ℝ), a₀ < c ∧ c ≤ d ∧ d < p ∧ |θ| < η ∧
      s ≠ 0 ∧ IsLaneOn L' A (p + η) ∧ (∀ x, x.1 2 < c → L' x = L x) ∧
      (∀ x, d < x.1 2 → L' x = B (point (x.1 0) (θ + s * x.1 1) (x.1 2 - p))) ∧
      ∀ v, A ≤ v → v < p → (∃ w ∈ Icc A a, L' (point 0 0 v) = L (point 0 0 w)) ∨
        ∃ u h, |u| < η ∧ b₀ ≤ h ∧ h < 0 ∧ L' (point 0 0 v) = B (point 0 u h) := by
  obtain ⟨τ, δ, s, hτ₀, hc⟩ := exists_climb hL hB hA ha hη hb hb₁ hend hbefore hside
  have hδ := hc.delta_pos
  set θ := reading B L (point 0 0 (τ + 3 * δ)) 1 with hθ
  set p := IsClimb.crossing B L τ δ with hp
  have hp3 : τ + 3 * δ < p := hc.lt_crossing
  set q : EuclideanHalfSpace 3 → EuclideanSpace ℝ (Fin 3) := fun x =>
    IsClimb.blend B L τ δ s x.1 with hq
  set L' : EuclideanHalfSpace 3 → M := fun x =>
    if x.1 2 < τ then L x else B ((𝓡∂ 3).symm (q x)) with hL'
  have hc2 : Continuous fun x : EuclideanHalfSpace 3 => x.1 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hstraight : ∀ x : EuclideanHalfSpace 3, τ + 3 * δ ≤ x.1 2 →
      L' x = B (point (x.1 0) (θ + s * x.1 1) (x.1 2 - p)) := fun x hx => by
    simp only [hL', hq, if_neg (not_lt.2 (by linarith : τ ≤ x.1 2)), hc.blend_eq_straight hx, point,
      max_eq_left x.2, hθ, hp]
  have hnearL : ∀ v ∈ Icc A (τ + δ), v < τ + δ → L' =ᶠ[𝓝 (point 0 0 v)] L := by
    intro v hv hvt
    rcases lt_or_ge v τ with hvτ | hvτ
    · filter_upwards [hc2.continuousAt.eventually (gt_mem_nhds (by simpa using hvτ))] with x hx
      simp [hL', hx]
    · filter_upwards [hc2.continuousAt.eventually (gt_mem_nhds (by simpa using hvt)),
        hc.smooth v ⟨hvτ, by linarith⟩] with x hx hxr
      simp only [hL']
      split_ifs
      · rfl
      · rw [hq]
        simp only [hc.blend_eq_reading hx.le]
        exact box_reading x hxr.1
  have hfar : ∀ v, τ + δ ≤ v → L' =ᶠ[𝓝 (point 0 0 v)] fun x => B ((𝓡∂ 3).symm (q x)) := by
    intro v hv
    filter_upwards [hc2.continuousAt.eventually
      (lt_mem_nhds (show τ < (point 0 0 v).1 2 by simp; linarith))] with x hx
    simp [hL', not_lt.2 hx.le]
  have hcentral : ∀ v, τ ≤ v → L' (point 0 0 v) =
      B (point 0 (IsClimb.across B L τ δ v) (IsClimb.height B L τ δ v)) := fun v hv => by
    simp only [hL', hq, val_point_axis, hc.blend_axis hv]
    rw [if_neg (by simp [axis]; exact hv)]
    simp [point]
  have hmono := hc.strictMonoOn_height
  have hHτ : IsClimb.height B L τ δ τ = reading B L (point 0 0 τ) 2 := by
    simp [IsClimb.height, ((step_spec (t := τ + 2 * δ) hδ).2.2.1 τ (by linarith)).1]
  have hHp : IsClimb.height B L τ δ p = 0 := by rw [hc.height_eq hp3.le, sub_self]
  have hHη : IsClimb.height B L τ δ (p + η) = η := by
    rw [hc.height_eq (by linarith)]
    ring
  have hτA : τ ∈ Icc A a := hc.mem τ ⟨le_rfl, by linarith⟩
  have hlane : IsLaneOn L' A (p + η) := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
    · rcases lt_or_ge v (τ + δ) with hvt | hvt
      · have hvA : v ∈ Icc A a := ⟨hv.1, by
          rcases le_or_gt v τ with h | h
          · exact h.trans hτA.2
          · exact (hc.mem v ⟨h.le, by linarith⟩).2⟩
        filter_upwards [hL.smooth v hvA, (hnearL v ⟨hv.1, hvt.le⟩ hvt).eventuallyEq_nhds]
          with x h1 h2
        exact h1.congr_of_eventuallyEq h2
      · obtain ⟨D, hD, hinj⟩ := hc.exists_hasFDerivWithinAt_blend hvt
        filter_upwards [(hB.symm_comp_spec (f := q) hc.blend_nonneg
          (hc.eventually_contMDiffAt_blend hvt) (by rwa [val_point_axis]) hinj).1,
          (hfar v hvt).eventuallyEq_nhds] with x h1 h2
        exact h1.congr_of_eventuallyEq h2
    · rcases lt_or_ge v (τ + δ) with hvt | hvt
      · have hvA : v ∈ Icc A a := ⟨hv.1, by
          rcases le_or_gt v τ with h | h
          · exact h.trans hτA.2
          · exact (hc.mem v ⟨h.le, by linarith⟩).2⟩
        filter_upwards [hL.boundary v hvA, hnearL v ⟨hv.1, hvt.le⟩ hvt] with x h1 h2 h0
        rw [h2]
        exact h1 h0
      · rcases lt_or_ge v (τ + 4 * δ) with h4 | h4
        · filter_upwards [hfar v hvt, hc.smooth v ⟨by linarith, h4.le⟩] with x h2 hx h0
          rw [h2]
          refine hB.boundary _ ?_
          rw [Manifold.HalfSpace.val_symm (hc.blend_nonneg x)]
          simp [IsClimb.blend, extended_val, h0, reading_depth hB hx.1 (hx.2.2 h0)]
        · filter_upwards [hc2.continuousAt.eventually
            (lt_mem_nhds (show τ + 3 * δ < (point 0 0 v).1 2 by simp; linarith))] with x hx h0
          rw [hstraight x hx.le]
          exact hB.boundary _ (by simp [h0])
    · rcases lt_or_ge v (τ + δ) with hvt | hvt
      · have hvA : v ∈ Icc A a := ⟨hv.1, by
          rcases le_or_gt v τ with h | h
          · exact h.trans hτA.2
          · exact (hc.mem v ⟨h.le, by linarith⟩).2⟩
        rw [(hnearL v ⟨hv.1, hvt.le⟩ hvt).mfderiv_eq]
        exact hL.bijective v hvA
      · obtain ⟨D, hD, hinj⟩ := hc.exists_hasFDerivWithinAt_blend hvt
        rw [(hfar v hvt).mfderiv_eq]
        exact (hB.symm_comp_spec (f := q) hc.blend_nonneg (hc.eventually_contMDiffAt_blend hvt)
          (by rwa [val_point_axis]) hinj).2
    · have hold : ∀ v < τ, L' (point 0 0 v) = L (point 0 0 v) := fun v hv => by simp [hL', hv]
      have hclash : ∀ v ∈ Icc A (p + η), ∀ w ∈ Icc A (p + η), v < τ → τ ≤ w →
          L' (point 0 0 v) ≠ L' (point 0 0 w) := by
        intro v hv w hw hvτ hwτ
        rw [hold v hvτ, hcentral w hwτ]
        refine hc.earlier v ⟨hv.1, hvτ⟩ _ _ ((hc.abs_across_lt hwτ).le.trans (by linarith)) ?_
        rw [← hHτ]
        exact ⟨hmono.monotoneOn self_mem_Ici hwτ hwτ,
          (hmono.monotoneOn hwτ (show τ ≤ p + η by linarith) hw.2).trans hHη.le⟩
      intro v hv w hw h
      rcases lt_or_ge v τ with hvτ | hvτ <;> rcases lt_or_ge w τ with hwτ | hwτ
      · simp only [hold v hvτ, hold w hwτ] at h
        exact hL.injOn ⟨hv.1, by linarith [hτA.2]⟩ ⟨hw.1, by linarith [hτA.2]⟩ h
      · exact absurd h (hclash v hv w hw hvτ hwτ)
      · exact absurd h.symm (hclash w hw v hv hwτ hvτ)
      · simp only [hcentral v hvτ, hcentral w hwτ] at h
        have e := congrArg (fun z : EuclideanHalfSpace 3 => z.1 2) (hB.isOpenEmbedding.injective h)
        simp at e
        exact hmono.injOn hvτ hwτ e
  refine ⟨L', τ, τ + 3 * δ, p, θ, s, hτ₀, by linarith, hp3, ?_, ?_, hlane,
    fun x hx => by simp [hL', hx], fun x hx => hstraight x hx.le, fun v hvA hvp => ?_⟩
  · linarith [(hc.central (τ + 3 * δ) ⟨by linarith, by linarith⟩).2.2.1]
  · rcases hc.sign with h | h <;> simp [h]
  rcases lt_or_ge v τ with hvτ | hvτ
  · exact Or.inl ⟨v, ⟨hvA, by linarith [hτA.2]⟩, by simp [hL', hvτ]⟩
  · refine Or.inr ⟨_, _, (hc.abs_across_lt hvτ).trans (by linarith), ?_, ?_, hcentral v hvτ⟩
    · have h1 := (hc.central τ ⟨le_rfl, by linarith⟩).2.2.2
      have h2 := hmono.monotoneOn self_mem_Ici hvτ hvτ
      linarith
    · rw [← hHp]
      exact hmono hvτ (show τ ≤ p by linarith) hvp

end Sutured.GoodSurface
