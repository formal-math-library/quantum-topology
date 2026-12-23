/-
A loop at a marked point has the class of a loop with straight ends in a scaled chart.
-/
import Canon.Lemmas.Skein.EdgeClass.Straighten

/-!
# The straight loop of a loop at a marked point

The loop with turned germs is a loop for every amount of the turn, and after the full turn a
change of the parameter makes it a standard loop of the boundary skein relation, in the chart
scaled down to the straight part.

## Main results

* `Skein.EdgeClass.loopCurve_bendCurve`: the turned loop is a loop;
* `Skein.EdgeClass.exists_isStandardLoop`: the standard loop with the same classes.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.EdgeClass

open HalfPlaneBand Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  {z : S → EuclideanSpace ℝ (Fin 2)} {P : Set S} {γ : ℝ → S}
  {q₀ q₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {G₀ G₁ : ℝ → ℝ} {w₀ w₁ δ : ℝ}

/-- The germs are turned only below the distance `8 δ`, where the first is below the second, and
nothing else of the loop comes that near to the marked point. -/
structure IsBendRoom (ψ : EuclideanHalfSpace 2 → S) (z : S → EuclideanSpace ℝ (Fin 2))
    (γ : ℝ → S) (q₀ q₁ : ℝ → EuclideanSpace ℝ (Fin 2)) (G₀ G₁ : ℝ → ℝ) (w₀ w₁ δ : ℝ) : Prop where
  germ₀ : IsGerm ψ z γ q₀ G₀ w₀
  germ₁ : IsGerm ψ z (fun t => γ (1 - t)) q₁ G₁ w₁
  pos : 0 < δ
  small : 8 * δ < 2
  le₀ : 8 * δ ≤ radius q₀ (w₀ / 2)
  le₁ : 8 * δ ≤ radius q₁ (w₁ / 2)
  order : ∀ r ∈ Ioc 0 (8 * δ), G₀ r < G₁ r
  far : ∀ t ∈ Icc w₀ (1 - w₁), γ t ∉ ψ '' {x | ‖x.val‖ ≤ 8 * δ}

variable (hψ : IsOrientedHalfDisc o ψ)
  (hzψ : ∀ x : EuclideanHalfSpace 2, (∀ k, |x.val k| < 2) → z (ψ x) = x.val)
  (hzW : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 0 ≤ z y 0 ∧ ψ (pt (z y 0) (z y 1)) = y ∧
    (y ∈ (𝓡∂ 2).boundary S ↔ z y 0 = 0))
  (hr : IsBendRoom ψ z γ q₀ q₁ G₀ G₁ w₀ w₁ δ)

include hr in
/-- The germs are short. -/
theorem IsBendRoom.bounds : 0 < w₀ ∧ 0 < w₁ ∧ w₀ ≤ 1 / 8 ∧ w₁ ≤ 1 / 8 :=
  ⟨hr.germ₀.pos, hr.germ₁.pos, hr.germ₀.le, hr.germ₁.le⟩

include hr in
omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The first germ in the bend. -/
theorem IsBendRoom.bendCurve_start (l : ℝ) {t : ℝ} (ht : t ∈ Icc 0 w₀) :
    bendCurve ψ γ q₀ q₁ w₀ w₁ δ l t = endCurve ψ q₀ (-straightSlope) δ l t :=
  if_pos ht.2

include hr in
omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The second germ in the bend. -/
theorem IsBendRoom.bendCurve_stop (l : ℝ) {t : ℝ} (ht : 1 - t ∈ Icc 0 w₁) :
    bendCurve ψ γ q₀ q₁ w₀ w₁ δ l t = endCurve ψ q₁ straightSlope δ l (1 - t) := by
  obtain ⟨-, -, h1, h2⟩ : 0 < w₀ ∧ 0 < w₁ ∧ w₀ ≤ 1 / 8 ∧ w₁ ≤ 1 / 8 :=
    ⟨hr.germ₀.pos, hr.germ₁.pos, hr.germ₀.le, hr.germ₁.le⟩
  rw [bendCurve, if_neg (by linarith [ht.2]), if_neg (by linarith [ht.2])]

include hzW hr in
/-- Outside the turn the bend is the loop. -/
theorem IsBendRoom.bendCurve_eq (l : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (h0 : t ≤ w₀ → 7 * δ ≤ radius q₀ t) (h1 : 1 - w₁ ≤ t → 7 * δ ≤ radius q₁ (1 - t)) :
    bendCurve ψ γ q₀ q₁ w₀ w₁ δ l t = γ t := by
  rcases le_or_gt t w₀ with a | a
  · rw [hr.bendCurve_start l ⟨ht.1, a⟩]
    exact endCurve_eq hr.germ₀ hzW ⟨ht.1, a⟩
      (mul_eq_zero_of_right _ (turnAmount_of_ge hr.pos (h0 a)))
  rcases lt_or_ge t (1 - w₁) with b | b
  · rw [bendCurve, if_neg (not_le.2 a), if_pos b]
  · have hb : 1 - t ∈ Icc 0 w₁ := ⟨by linarith [ht.2], by linarith⟩
    rw [hr.bendCurve_stop l hb, endCurve_eq hr.germ₁ hzW hb
      (mul_eq_zero_of_right _ (turnAmount_of_ge hr.pos (h1 b))), sub_sub_cancel]

include hr in
omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- From half of a germ on the germ is not turned. -/
theorem IsBendRoom.half_le₀ {t : ℝ} (ht : t ∈ Icc (w₀ / 2) w₀) : 8 * δ ≤ radius q₀ t :=
  hr.le₀.trans (hr.germ₀.mono.monotoneOn ⟨by linarith [hr.germ₀.pos], by linarith [hr.germ₀.pos]⟩
    ⟨by linarith [ht.1, hr.germ₀.pos], ht.2⟩ ht.1)

include hr in
omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- From half of a germ on the second germ is not turned. -/
theorem IsBendRoom.half_le₁ {t : ℝ} (ht : t ∈ Icc (w₁ / 2) w₁) : 8 * δ ≤ radius q₁ t :=
  hr.le₁.trans (hr.germ₁.mono.monotoneOn ⟨by linarith [hr.germ₁.pos], by linarith [hr.germ₁.pos]⟩
    ⟨by linarith [ht.1, hr.germ₁.pos], ht.2⟩ ht.1)

include hzW hr in
/-- In the middle the bend is the loop. -/
theorem IsBendRoom.bendCurve_middle (l : ℝ) {t : ℝ} (ht : t ∈ Icc (w₀ / 2) (1 - w₁ / 2)) :
    bendCurve ψ γ q₀ q₁ w₀ w₁ δ l t = γ t := by
  obtain ⟨a, b, c, d⟩ := hr.bounds
  refine hr.bendCurve_eq hzW l ⟨by linarith [ht.1], by linarith [ht.2]⟩ (fun h => ?_) fun h => ?_
  · linarith [hr.half_le₀ ⟨ht.1, h⟩, hr.pos]
  · linarith [hr.half_le₁ (t := 1 - t) ⟨by linarith [ht.2], by linarith⟩, hr.pos]

include hψ hzW hr in
/-- The bend is smooth in its amount and the parameter. -/
theorem IsBendRoom.contMDiffOn_bendCurve
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {L T : E → ℝ} (hL : ContDiff ℝ ∞ L) (hT : ContDiff ℝ ∞ T)
    (hs : MapsTo T s (Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, E) (𝓡∂ 2) ∞ (fun x => bendCurve ψ γ q₀ q₁ w₀ w₁ δ (L x) (T x)) s := by
  obtain ⟨a, b, c, d⟩ := hr.bounds
  obtain ⟨hs0, hs1⟩ := straightSlope_mem
  intro x hx
  have hTx : Tendsto T (𝓝[s] x) (𝓝 (T x)) :=
    (hT.continuous.tendsto x).mono_left nhdsWithin_le_nhds
  rcases lt_or_ge (T x) w₀ with h1 | h1
  · have hev : ∀ᶠ y in 𝓝[s] x, T y ∈ Icc 0 w₀ := by
      filter_upwards [self_mem_nhdsWithin, hTx.eventually (Iio_mem_nhds h1)] with y hy hy'
      exact ⟨(hs hy).1, le_of_lt hy'⟩
    have hf := contMDiffOn_endCurve (δ := δ) hr.germ₀ hψ (σ := -straightSlope)
      (abs_lt.2 ⟨by linarith, by linarith⟩) (s := s ∩ T ⁻¹' Icc 0 w₀) hL hT fun y hy => hy.2
    have hmem : s ∩ T ⁻¹' Icc 0 w₀ ∈ 𝓝[s] x := inter_mem self_mem_nhdsWithin hev
    refine ((hf x ⟨hx, (hs hx).1, h1.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
      (hr.bendCurve_start _ ⟨(hs hx).1, h1.le⟩)
    filter_upwards [hev] with y hy using hr.bendCurve_start _ hy
  rcases le_or_gt (T x) (1 - w₁) with h2 | h2
  · have hev : ∀ᶠ y in 𝓝[s] x, T y ∈ Icc (w₀ / 2) (1 - w₁ / 2) :=
      (hTx.eventually (Ioo_mem_nhds (show w₀ / 2 < T x by linarith)
        (show T x < 1 - w₁ / 2 by linarith))).mono fun y hy => Ioo_subset_Icc_self hy
    refine ((hγ.comp hT.contMDiff.contMDiffOn hs) x hx).congr_of_eventuallyEq ?_
      (hr.bendCurve_middle hzW _ ⟨by linarith, by linarith⟩)
    filter_upwards [hev] with y hy using hr.bendCurve_middle hzW _ hy
  · have hev : ∀ᶠ y in 𝓝[s] x, 1 - T y ∈ Icc 0 w₁ := by
      filter_upwards [self_mem_nhdsWithin, hTx.eventually (Ioi_mem_nhds h2)] with y hy hy'
      exact ⟨by linarith [(hs hy).2], by linarith [show 1 - w₁ < T y from hy']⟩
    have hf := contMDiffOn_endCurve (δ := δ) hr.germ₁ hψ (σ := straightSlope)
      (abs_lt.2 ⟨by linarith, hs1⟩) (s := s ∩ (fun y => 1 - T y) ⁻¹' Icc 0 w₁) hL
      (contDiff_const.sub hT) fun y hy => hy.2
    have hmem : s ∩ (fun y => 1 - T y) ⁻¹' Icc 0 w₁ ∈ 𝓝[s] x :=
      inter_mem self_mem_nhdsWithin hev
    have hx' : 1 - T x ∈ Icc 0 w₁ := ⟨by linarith [(hs hx).2], by linarith⟩
    refine ((hf x ⟨hx, hx'⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
      (hr.bendCurve_stop _ hx')
    filter_upwards [hev] with y hy using hr.bendCurve_stop _ hy

include hψ hzW hr in
/-- The bend has nowhere the velocity zero. -/
theorem IsBendRoom.mfderivWithin_bendCurve_ne_zero (hγ : LoopCurve (𝓡∂ 2) P γ) (l : ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (bendCurve ψ γ q₀ q₁ w₀ w₁ δ l) (Icc 0 1) t ≠ 0 := by
  obtain ⟨a, b, c, d⟩ := hr.bounds
  obtain ⟨hs0, hs1⟩ := straightSlope_mem
  have hud : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  rcases lt_or_ge t w₀ with h1 | h1
  · have hn : 𝓝[Icc 0 1] t = 𝓝[Icc 0 w₀] t := by
      refine le_antisymm (nhdsWithin_le_iff.2 ?_)
        (nhdsWithin_mono _ (Icc_subset_Icc le_rfl (by linarith)))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h1)] with s hs hs'
      exact ⟨hs.1, le_of_lt hs'⟩
    have hev : bendCurve ψ γ q₀ q₁ w₀ w₁ δ l =ᶠ[𝓝[Icc 0 1] t]
        endCurve ψ q₀ (-straightSlope) δ l := by
      rw [hn]
      filter_upwards [self_mem_nhdsWithin] with s hs using hr.bendCurve_start l hs
    rw [hev.mfderivWithin_eq (hr.bendCurve_start l ⟨ht.1, h1.le⟩),
      mfderivWithin_congr_set (t := Icc (0 : ℝ) w₀) (nhdsWithin_eq_iff_eventuallyEq.1 hn)]
    exact mfderivWithin_endCurve_ne_zero hr.germ₀ hψ (abs_lt.2 ⟨by linarith, by linarith⟩)
      ⟨ht.1, h1.le⟩
  rcases le_or_gt t (1 - w₁) with h2 | h2
  · have hev : bendCurve ψ γ q₀ q₁ w₀ w₁ δ l =ᶠ[𝓝[Icc 0 1] t] γ := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show w₀ / 2 < t by linarith)
        (show t < 1 - w₁ / 2 by linarith))] with s hs
      exact hr.bendCurve_middle hzW l (Ioo_subset_Icc_self hs)
    rw [hev.mfderivWithin_eq (hr.bendCurve_middle hzW l ⟨by linarith, by linarith⟩)]
    exact hγ.immersed t ht
  · intro h0
    set e₁ := endCurve ψ q₁ straightSlope δ l with he₁
    have ht' : 1 - t ∈ Icc 0 w₁ := ⟨by linarith [ht.2], by linarith⟩
    set N := {s : ℝ | 1 - s ∈ Icc 0 w₁}
    have hN : N ∈ 𝓝[Icc 0 1] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h2)] with s hs hs'
      exact ⟨by linarith [hs.2], by linarith [show 1 - w₁ < s from hs']⟩
    have hsub : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) N t
        (-(ContinuousLinearMap.id ℝ ℝ)) :=
      ((hasFDerivAt_id t).const_sub 1).hasMFDerivAt.hasMFDerivWithinAt
    have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) e₁ (Icc 0 w₁) (1 - t) :=
      (contMDiffOn_endCurve (δ := δ) hr.germ₁ hψ (abs_lt.2 ⟨by linarith, hs1⟩)
        (L := fun _ : ℝ => l) (T := id) contDiff_const contDiff_id (fun _ h => h) _ ht')
        |>.mdifferentiableWithinAt (by simp)
    have hcomp := (hd.hasMFDerivWithinAt.comp t hsub fun s hs => hs).mono_of_mem_nhdsWithin hN
    have hev : bendCurve ψ γ q₀ q₁ w₀ w₁ δ l =ᶠ[𝓝[Icc 0 1] t] e₁ ∘ fun s => 1 - s :=
      Filter.eventuallyEq_of_mem hN fun s hs => hr.bendCurve_stop l hs
    rw [hev.mfderivWithin_eq (hr.bendCurve_stop l ht'),
      hcomp.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hud)] at h0
    refine mfderivWithin_endCurve_ne_zero (l := l) (δ := δ) hr.germ₁ hψ
      (abs_lt.2 ⟨by linarith, hs1⟩) ht' (ContinuousLinearMap.ext fun v => ?_)
    have h := (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L (-v)) h0 :)
    rw [← neg_neg v]
    exact h

include hψ hzψ hzW hr in
/-- **The bend of a loop is a loop.** -/
theorem loopCurve_bendCurve (h0 : γ 0 = ψ 0) (hγ : LoopCurve (𝓡∂ 2) P γ) (l : ℝ) :
    LoopCurve (𝓡∂ 2) P (bendCurve ψ γ q₀ q₁ w₀ w₁ δ l) := by
  obtain ⟨a, b, c, d⟩ := hr.bounds
  obtain ⟨hs0, hs1⟩ := straightSlope_mem
  have hσ₀ : |-straightSlope| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hσ₁ : |straightSlope| < 1 := abs_lt.2 ⟨by linarith, hs1⟩
  have hend : ∀ (q : ℝ → EuclideanSpace ℝ (Fin 2)) (σ : ℝ), endCurve ψ q σ δ l 0 = γ 0 := by
    intro q σ
    rw [h0, endCurve]
    congr 1
    simp only [turnedPoint, radius, zero_mul]
    refine PuncturedHalfPlane.ext_val ?_ ?_
    · rw [pt_val_zero]; simp [HalfPolar.point]; rfl
    · rw [pt_val_one]; simp [HalfPolar.point]; rfl
  have e0 : bendCurve ψ γ q₀ q₁ w₀ w₁ δ l 0 = γ 0 := by
    rw [hr.bendCurve_start l ⟨le_rfl, a.le⟩, hend]
  have e1 : bendCurve ψ γ q₀ q₁ w₀ w₁ δ l 1 = γ 0 := by
    rw [hr.bendCurve_stop l (t := 1) ⟨by norm_num, by linarith⟩, sub_self, hend]
  have hbd : ∀ t ∈ Ioo (0 : ℝ) 1, bendCurve ψ γ q₀ q₁ w₀ w₁ δ l t ∉ (𝓡∂ 2).boundary S := by
    intro t ht hb
    rcases le_or_gt t w₀ with h1 | h1
    · rw [hr.bendCurve_start l ⟨ht.1.le, h1⟩, endCurve, hψ.2.2.2, pt_val_zero] at hb
      linarith [((turnedPoint_props (l := l) (δ := δ) hr.germ₀ hσ₀ ⟨ht.1.le, h1⟩).2.2 ht.1).2.1,
        le_max_left (turnedPoint q₀ (-straightSlope) δ l t 0) 0]
    rcases lt_or_ge t (1 - w₁) with h2 | h2
    · rw [hr.bendCurve_middle hzW l ⟨by linarith, by linarith⟩,
        hγ.boundary_iff t (Ioo_subset_Icc_self ht)] at hb
      rcases hb with e | e <;> linarith [ht.1, ht.2]
    · have ht' : 1 - t ∈ Icc 0 w₁ := ⟨by linarith [ht.2], by linarith⟩
      rw [hr.bendCurve_stop l ht', endCurve, hψ.2.2.2, pt_val_zero] at hb
      linarith [((turnedPoint_props (l := l) (δ := δ) hr.germ₁ hσ₁ ht').2.2
        (by linarith [ht.2])).2.1, le_max_left (turnedPoint q₁ straightSlope δ l (1 - t) 0) 0]
  refine ⟨?_, fun t ht => hr.mfderivWithin_bendCurve_ne_zero hψ hzW hγ l ht, ?_,
    fun t ht => ?_, e0 ▸ hγ.mem, e1.trans e0.symm⟩
  · exact hr.contMDiffOn_bendCurve hψ hzW hγ.smooth (L := fun _ : ℝ => l) (T := id)
      contDiff_const contDiff_id fun _ h => h
  · -- a point of the bend is on a turned germ near the marked point, or it is a point of the loop
    -- away from it
    have key : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∃ x : EuclideanHalfSpace 2, ‖x.val‖ ≤ 8 * δ ∧
          bendCurve ψ γ q₀ q₁ w₀ w₁ δ l t = ψ x ∧
          ((t ∈ Ioc 0 w₀ ∧ ‖x.val‖ = radius q₀ t ∧
              HalfPolar.slope x.val = turnedSlope q₀ (-straightSlope) δ l t) ∨
            (1 - t ∈ Ioc 0 w₁ ∧ ‖x.val‖ = radius q₁ (1 - t) ∧
              HalfPolar.slope x.val = turnedSlope q₁ straightSlope δ l (1 - t)))) ∨
        bendCurve ψ γ q₀ q₁ w₀ w₁ δ l t = γ t ∧ γ t ∉ ψ '' {x | ‖x.val‖ ≤ 8 * δ} := by
      intro t ht
      have hbig : ∀ y ∈ ψ '' {x | ∀ k, |x.val k| < 2}, 8 * δ < ‖z y‖ →
          y ∉ ψ '' {x | ‖x.val‖ ≤ 8 * δ} := by
        rintro y - hy ⟨x, hx, rfl⟩
        rw [hzψ x fun k => lt_of_le_of_lt ((PiLp.norm_apply_le x.val k).trans hx) hr.small] at hy
        exact not_lt.2 hx hy
      have hval : ∀ (q : ℝ → EuclideanSpace ℝ (Fin 2)) (σ s : ℝ), 0 ≤ turnedPoint q σ δ l s 0 →
          (pt (turnedPoint q σ δ l s 0) (turnedPoint q σ δ l s 1)).val =
            turnedPoint q σ δ l s := fun q σ s h => by
        rw [pt_val, max_eq_left h]
        ext i
        fin_cases i <;> rfl
      rcases le_or_gt t w₀ with h1 | h1
      · obtain ⟨hn, hx0, hp⟩ := turnedPoint_props (l := l) (δ := δ) hr.germ₀ hσ₀ ⟨ht.1.le, h1⟩
        rcases le_or_gt (radius q₀ t) (8 * δ) with h3 | h3
        · refine Or.inl ⟨_, ?_, hr.bendCurve_start l ⟨ht.1.le, h1⟩, Or.inl ⟨⟨ht.1, h1⟩, ?_, ?_⟩⟩
          all_goals rw [hval _ _ _ hx0]
          · exact hn.le.trans h3
          · exact hn
          · exact (hp ht.1).2.2
        · refine Or.inr ⟨hr.bendCurve_eq hzW l (Ioo_subset_Icc_self ht)
            (fun _ => by linarith [hr.pos]) (fun h => by linarith), hbig _ (hr.germ₀.mem t
            ⟨ht.1.le, h1⟩) ?_⟩
          rw [hr.germ₀.norm_eq ⟨ht.1.le, h1⟩]
          exact h3
      rcases lt_or_ge t (1 - w₁) with h2 | h2
      · exact Or.inr ⟨hr.bendCurve_middle hzW l ⟨by linarith, by linarith⟩,
          hr.far t ⟨h1.le, h2.le⟩⟩
      · have ht' : 1 - t ∈ Icc 0 w₁ := ⟨by linarith [ht.2], by linarith⟩
        obtain ⟨hn, hx0, hp⟩ := turnedPoint_props (l := l) (δ := δ) hr.germ₁ hσ₁ ht'
        rcases le_or_gt (radius q₁ (1 - t)) (8 * δ) with h3 | h3
        · refine Or.inl ⟨_, ?_, hr.bendCurve_stop l ht',
            Or.inr ⟨⟨by linarith [ht.2], ht'.2⟩, ?_, ?_⟩⟩
          all_goals rw [hval _ _ _ hx0]
          · exact hn.le.trans h3
          · exact hn
          · exact (hp (by linarith [ht.2])).2.2
        · refine Or.inr ⟨hr.bendCurve_eq hzW l (Ioo_subset_Icc_self ht) (fun h => by linarith)
            (fun _ => by linarith [hr.pos]), ?_⟩
          have hm := hr.germ₁.mem _ ht'
          have hn' := hr.germ₁.norm_eq ht'
          simp only [sub_sub_cancel] at hm hn'
          exact hbig _ hm (by rw [hn']; exact h3)
    have horder : ∀ {t t'}, t ∈ Ioc 0 w₀ → t' ∈ Ioc 0 w₁ → radius q₀ t = radius q₁ t' →
        radius q₀ t ≤ 8 * δ →
        turnedSlope q₀ (-straightSlope) δ l t < turnedSlope q₁ straightSlope δ l t' := by
      intro t t' ht ht' he hle
      have hp : 0 < radius q₀ t :=
        mul_pos ht.1 (norm_pos_iff.2 (HalfPolar.ne_zero (hr.germ₀.eq t (Ioc_subset_Icc_self ht)).2))
      have hlt := hr.order _ ⟨hp, hle⟩
      simp only [turnedSlope, (hr.germ₀.slope_eq t ht).1, (hr.germ₁.slope_eq t' ht').1, ← he]
      have ha := turnAmount_mem δ (radius q₀ t)
      have hb : smoothTransition l * turnAmount δ (radius q₀ t) ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (smoothTransition.nonneg _) ha.1,
          mul_le_one₀ (smoothTransition.le_one _) ha.1 ha.2⟩
      rcases hb.2.eq_or_lt with h | h
      · rw [h]; linarith
      · nlinarith [mul_lt_mul_of_pos_left hlt (sub_pos.2 h), mul_nonneg hb.1 hs0.le]
    intro t ht t' ht' he
    rcases key t ht with ⟨x, hx, ex, hc⟩ | ⟨ex, hx⟩ <;>
      rcases key t' ht' with ⟨x', hx', ex', hc'⟩ | ⟨ex', hx'⟩
    · rw [ex, ex'] at he
      have hxx : x.val = x'.val := by
        rw [← hzψ x fun k => lt_of_le_of_lt ((PiLp.norm_apply_le x.val k).trans hx) hr.small, he,
          hzψ x' fun k => lt_of_le_of_lt ((PiLp.norm_apply_le x'.val k).trans hx') hr.small]
      rw [hxx] at hc hx
      rcases hc with ⟨hm, hn, hs⟩ | ⟨hm, hn, hs⟩ <;>
        rcases hc' with ⟨hm', hn', hs'⟩ | ⟨hm', hn', hs'⟩
      · exact hr.germ₀.mono.injOn (Ioc_subset_Icc_self hm) (Ioc_subset_Icc_self hm')
          (hn.symm.trans hn')
      · exact absurd (hs.symm.trans hs') (horder hm hm' (hn.symm.trans hn') (hn ▸ hx)).ne
      · exact absurd (hs'.symm.trans hs) (horder hm' hm (hn'.symm.trans hn) (hn' ▸ hx')).ne
      · linarith [hr.germ₁.mono.injOn (Ioc_subset_Icc_self hm) (Ioc_subset_Icc_self hm')
          (hn.symm.trans hn')]
    · rw [ex, ex'] at he
      exact absurd ⟨x, hx, he⟩ hx'
    · rw [ex, ex'] at he
      exact absurd ⟨x', hx', he.symm⟩ hx
    · rw [ex, ex'] at he
      exact hγ.injOn ht ht' he
  · constructor
    · intro hb
      by_contra hne
      push Not at hne
      exact hbd t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩ hb
    · rintro (rfl | rfl)
      · rw [e0]; exact (hγ.boundary_iff 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
      · rw [e1]; exact (hγ.boundary_iff 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)

end Skein.EdgeClass
