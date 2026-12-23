/-
The clocks of solutions that tend to planes outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCurrent
import Canon.Lemmas.SeibergWitten.MovingPath.ClockForm
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentCurvature
import Canon.Lemmas.SeibergWitten.MovingPath.StaticZeroForm
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormExists

/-!
# The clocks of planes outside a plug

Let the zeros of two sequences of solutions for one field that does not move tend to planes outside
the plug. Then the means of their curvatures differ, in the limit, like the integrals over the two
planes.

## Main result

* `SeibergWitten.HeegaardPlug.tendsto_curvatureMean_sub`: the clocks of two planes.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- All points outside the plug are in the coordinates of each plane. -/
theorem mem_image_planeMap (σ : ℂ) {p : ℝ × M}
    (hp : p.2 ∈ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)}) :
    p ∈ F.planeMap σ '' {x | (σ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2)} := by
  obtain ⟨q, hq, hqp⟩ := hp
  let s : ℂ := ⟨p.1 + F.backHeight q.1, q.2⟩
  have hs : σ + (s - σ) = s := add_sub_cancel _ _
  refine ⟨(q.1, s - σ), ?_, ?_⟩
  · change (σ + (s - σ)).im ∈ Ioo (5 / 2) (T + 1 / 2)
    rw [hs]
    exact hq
  · rw [F.planeMap_eq, hs]
    exact Prod.ext (add_sub_cancel_right _ _) hqp

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {A A' : Set M} {ε D : ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {G : M → Fin 3 → ℝ} {r : ℕ → ℝ}
  {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M} {Q : Fin 2 → PathSequence o}
  (h : ∀ j, IsLargeSequence he u (fun _ _ => G) (fun _ => G) r (z j))
  (hQ : ∀ j, IsFieldSequence F A ε D (Q j)) (hA : IsClosed A') (hFA : F.handles ⊆ A')
  (hAA : A' ⊆ A) (hs : ∀ j, IsSameOn he F.isFrame u (fun x => F.vector ((Q j).direction x) x) G
    F.field A'ᶜ) (hz : ∀ j i, (Q j).path i = scaledPath (r i) (z j i)) {w : ℝ → ℝ}
  {η : M → Fin 3 → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
  (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η) (hT : 6 < T)
  (hηs : tsupport η ⊆ F.back '' {q | q.2 ∈ Ioo (5 / 2) (T + 1 / 2)})

include hQ hAA hT hηs in
omit [CompactSpace M] [T2Space M] in
private theorem notMem_of_mem_tsupport {y : M} (hy : y ∈ tsupport η) : y ∉ A' := fun h1 => by
  obtain ⟨q, hq, rfl⟩ := hηs hy
  have h2 := (F.mem_back_source_of_mem (σ₀ := q.2 * I) (by simpa using hq) hT q.1).1
  rw [im_ofReal_mul, I_im, mul_one] at h2
  exact disjoint_left.1 (hQ 0).disjoint (hAA h1) (.inl (F.back.map_source h2))

include hw hwc hη in
omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Clocks are test forms. -/
theorem isTest_clock : PathForm.IsTest (Y := M) (fun t y => w t • η y, 0) ∧
    PathForm.closedSupport (Y := M) (fun t y => w t • η y, 0) ⊆ tsupport w ×ˢ tsupport η := by
  obtain ⟨R, hR⟩ := hwc.isCompact.isBounded.subset_closedBall 0
  refine ⟨⟨(hw.contMDiff.comp contMDiff_fst).smul (hη.comp contMDiff_snd), contMDiff_const,
    R + 1, fun t ht => ⟨funext fun y => ?_, rfl⟩⟩, closure_minimal (fun p hp => ⟨?_, ?_⟩)
      ((isClosed_tsupport w).prod (isClosed_tsupport η))⟩
  · have h1 : w t = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h2 := hR h
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
      linarith
    simp [h1]
  · exact subset_tsupport w fun h => hp (by simp [h])
  · exact subset_tsupport η fun h => hp (by simp [h])

include hdir hn h hQ hFA hAA hs hz hw hwc hη hT hηs in
/-- The limit currents of both sequences and the clocks. -/
private theorem exists_tendsTo (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (τ : Fin 2 → ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ)
      (Λ : Fin 2 → PathForm M →ₗ[ℝ] ℝ),
      (∀ j, TendsToCurrent e (fun _ => G) U (τ j) (Λ j) ∧
        ∀ᶠ i in (U : Filter ℕ), ∀ p : ℝ × M, p.2 ∉ A' → τ j i p = (Q j).form i p) ∧
      (∀ y ∉ A', G y ⬝ᵥ G y = 1) ∧
      Tendsto (fun i => curvatureMean he u w η (z 0 i) - curvatureMean he u w η (z 1 i)) U
        (𝓝 (4 * π * (Λ 1 (fun t y => w t • η y, 0) - Λ 0 (fun t y => w t • η y, 0)))) := by
  have hr := (h 0).tendsto_strength
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ G :=
    (h 0).smooth_limit.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have hG1 (y : M) (hy : y ∉ A') : G y ⬝ᵥ G y = 1 := by
    rw [(hs 0).field_eq y hy]
    exact F.dotProduct_self y fun h1 => hy (hFA h1)
  choose τ hτ using fun j n => exists_isZeroForm hdir hn (((h j).smooth n).const_smul (r n))
    ((h j).isFlowOn n).1
  choose Λ hΛ _ using fun j => (h j).exists_isPositiveCurrent hdir hn (hτ j) U hU
  refine ⟨τ, Λ, fun j => ⟨hΛ j, ?_⟩, hG1, ?_⟩
  · filter_upwards [hU (hr.eventually_gt_atTop 0)] with i hi p hp
    have h1 := (Q j).isWindingForm i
    rw [(hQ j).field_eq i, hz] at h1
    exact (hs j).eq_of_isZeroForm hdir hn hG hG1 (fun _ _ _ => rfl) hi (hτ j i) h1 hp
  · refine ((h 0).tendsto_integral_starCurvature_sub hdir hn (hτ 0) hU (hΛ 0) (h 1) (hτ 1) (hΛ 1)
      (isTest_clock hw hwc hη).1 ⟨1, one_pos, fun t y hy => ?_⟩).congr fun i => ?_
    · have h1 : η y = 0 := image_eq_zero_of_notMem_tsupport fun h1 =>
        hy.ne (hG1 y (notMem_of_mem_tsupport hQ hAA hT hηs h1))
      simp [h1]
    · obtain ⟨i0, e0⟩ := curvatureMean_eq_integral hdir hw.continuous hwc hη.continuous
        ((h 0).isFlowOn i).1
      obtain ⟨i1, e1⟩ := curvatureMean_eq_integral hdir hw.continuous hwc hη.continuous
        ((h 1).isFlowOn i).1
      rw [e0, e1, ← integral_sub i0 i1]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [smul_dotProduct, dotProduct_sub, smul_eq_mul]

include hQ hA hAA hs hw hwc hη hT hηs in
/-- The limit current of a plane at the clock. -/
private theorem apply_eq {j : Fin 2} {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop)
    {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ} {Λ : PathForm M →ₗ[ℝ] ℝ}
    (hΛ : TendsToCurrent e (fun _ => G) l τ Λ)
    (hτ : ∀ᶠ i in l, ∀ p : ℝ × M, p.2 ∉ A' → τ i p = (Q j).form i p)
    (hG1 : ∀ y ∉ A', G y ⬝ᵥ G y = 1) {σ : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2))
    (hp : ∀ x : ℂ × ℂ, (σ + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
      (Q j).TendstoAt (F.planeMap σ) (fun _ z => if z = 0 then 1 else 0) x) :
    Λ (fun t y => w t • η y, 0) = F.planeIntegral he (fun t y => w t • η y, 0) σ :=
  (hQ j).apply_eq_planeIntegral hT hσ hp (isTest_clock hw hwc hη).1
    (fun _ hp => mem_image_planeMap σ (hηs ((isTest_clock hw hwc hη).2 hp).2)) hA hAA he
    (fun x hx k => (hs j).frame_eq x hx k) hτ hl (fun _ => hG1) hΛ

include hdir hn h hQ hA hFA hAA hs hz hw hwc hη hT hηs

/-- **The clocks of two planes**: the means of the curvature differ like the integrals over the
planes. -/
theorem tendsto_curvatureMean_sub {σ : Fin 2 → ℂ}
    (hσ : ∀ j, (σ j).im ∈ Ioo (5 / 2) (T + 1 / 2))
    (hp : ∀ j, ∀ x : ℂ × ℂ, (σ j + x.2).im ∈ Ioo (5 / 2) (T + 1 / 2) →
      (Q j).TendstoAt (F.planeMap (σ j)) (fun _ z => if z = 0 then 1 else 0) x) :
    Tendsto (fun i => curvatureMean he u w η (z 0 i) - curvatureMean he u w η (z 1 i)) atTop
      (𝓝 (4 * π * (F.planeIntegral he (fun t y => w t • η y, 0) (σ 1) -
        F.planeIntegral he (fun t y => w t • η y, 0) (σ 0)))) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨τ, Λ, h1, h2, h3⟩ := exists_tendsTo hdir hn h hQ hFA hAA hs hz hw hwc hη hT hηs U hU
  have h4 (j : Fin 2) := apply_eq hQ hA hAA hs hw hwc hη hT hηs hU (h1 j).1
    (h1 j).2 h2 (hσ j) (hp j)
  rwa [h4, h4] at h3

end SeibergWitten.HeegaardPlug
