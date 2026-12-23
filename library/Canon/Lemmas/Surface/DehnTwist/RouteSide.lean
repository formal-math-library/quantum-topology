/-
The part of a side of a triangle along which a two-segment route runs near its ends.
-/
import Canon.Lemmas.Surface.DehnTwist.Route
import Canon.Lemmas.Surface.NormalCurve.ParallelLoop

/-!
# The ends of a route through a corner

A route (`Surface.route`) of a closed triangle which joins a point of a side to a corner at
which this side starts or ends runs along the side.  So if the images in the surface of the
points of a side `e` of a triangle `h` just before its point `sideAt e u₄`, or just after it,
lie in a set `X`, then so do the images of the points near the end of a route which arrives at
that point along the side, or leaves from it; and the same holds for a route of the triangle
glued to `h` along the side `e`.  These are the four statements of this file: a route may
arrive or leave, in the triangle `h` along the part `u < u₄` of the side, or in the glued
triangle along the part `u > u₄`.

## Main statements

* `Surface.PuncturedIdealTriangulation.eventually_route_right_of_lt`,
  `Surface.PuncturedIdealTriangulation.eventually_route_left_of_lt`: a route of the triangle
  `h` which arrives at the point `sideAt e u₄` from the corner `e`, or leaves it towards that
  corner, runs along the part `u < u₄` of the side.
* `Surface.PuncturedIdealTriangulation.eventually_route_right_of_gt`,
  `Surface.PuncturedIdealTriangulation.eventually_route_left_of_gt`: a route of the glued
  triangle which arrives at the corresponding point of its side `k` from the corner `k`, or
  leaves it towards that corner, runs along the part `u > u₄` of the side `e` of `h`.
-/

open Set Filter Topology

namespace Surface

/-! ### Segments of a side -/

/-- The segment from the corner at which a side starts to a point of the side. -/
theorem smul_single_add_smul_sideAt (e : Fin 3) (u c : ℝ) :
    (1 - c) • (Pi.single e 1 : Fin 3 → ℝ) + c • sideAt e u = sideAt e (c * u) := by
  funext i
  fin_cases e <;> fin_cases i <;> simp [sideAt] <;> ring

/-- The segment from a point of a side to the corner at which the side starts. -/
theorem smul_sideAt_add_smul_single (e : Fin 3) (u c : ℝ) :
    (1 - c) • sideAt e u + c • (Pi.single e 1 : Fin 3 → ℝ) = sideAt e ((1 - c) * u) := by
  funext i
  fin_cases e <;> fin_cases i <;> simp [sideAt] <;> ring

/-- The segment from a point of a side to the corner at which the side ends. -/
theorem smul_sideAt_add_smul_single_succ (e : Fin 3) (u c : ℝ) :
    (1 - c) • sideAt e u + c • (Pi.single (e + 1) 1 : Fin 3 → ℝ) =
      sideAt e (u + c * (1 - u)) := by
  funext i
  fin_cases e <;> fin_cases i <;> simp [sideAt] <;> ring

/-! ### The affine parameter of an interval -/

/-- The affine parameter of an interval tends to `0` from the right at the left end. -/
theorem tendsto_div_sub_nhdsGT {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    Tendsto (fun s => (s - t₀) / (t₁ - t₀)) (𝓝[>] t₀) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact (Continuous.tendsto' (f := fun s => (s - t₀) / (t₁ - t₀)) (by fun_prop) t₀ 0
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact div_pos (sub_pos.2 hs) (sub_pos.2 ht)

/-- The affine parameter of an interval tends to `1` from the left at the right end. -/
theorem tendsto_div_sub_nhdsLT {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    Tendsto (fun s => (s - t₀) / (t₁ - t₀)) (𝓝[<] t₁) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact (Continuous.tendsto' (f := fun s => (s - t₀) / (t₁ - t₀)) (by fun_prop) t₁ 1
      (div_self (sub_pos.2 ht).ne')).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (div_lt_one (sub_pos.2 ht)).2 (sub_lt_sub_right hs _)

namespace PuncturedIdealTriangulation

variable {S : Type*} [TopologicalSpace S] {V : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S V F E)

/-- **The segment to a corner, seen from the glued triangle.**  If the point `Bg` of the side
`k` of the triangle `g` corresponds to the point `sideAt e u₄` of the side `e` of the triangle
`h` glued to it, then the points of the segment from `Bg` to the corner at which the side `k`
starts have the images of the points of the side `e` after `sideAt e u₄`. -/
theorem faceMapD_segment_eq_of_isSideFlip (x₀ : S) {g h : F} {k e : Fin 3}
    (hne : (g, k) ≠ (h, e)) (hside : T.side g k = T.side h e) {u₄ : ℝ}
    (hu₄ : u₄ ∈ Icc (0 : ℝ) 1) {Bg : Fin 3 → ℝ} (hflip : IsSideFlip k e Bg (sideAt e u₄))
    (hBg : Bg ∈ stdSimplex ℝ (Fin 3)) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    T.faceMapD x₀ g ((1 - c) • Bg + c • Pi.single k 1) =
      T.faceMapD x₀ h (sideAt e (u₄ + c * (1 - u₄))) := by
  have hx : (1 - c) • Bg + c • Pi.single k 1 ∈ stdSimplex ℝ (Fin 3) :=
    convex_stdSimplex ℝ (Fin 3) hBg (single_mem_stdSimplex ℝ k) (sub_nonneg.2 h1) h0 (by ring)
  have hz : sideAt e (u₄ + c * (1 - u₄)) ∈ stdSimplex ℝ (Fin 3) :=
    sideAt_mem_stdSimplex e (by nlinarith [hu₄.1, hu₄.2]) (by nlinarith [hu₄.1, hu₄.2])
  rw [T.faceMapD_eq x₀ g hx, T.faceMapD_eq x₀ h hz]
  refine T.faceMap_eq_of_isSideFlip hne hside ?_ hx hz
  have h2 := hflip.combo (isSideFlip_single k e) c
  rwa [smul_sideAt_add_smul_single_succ] at h2

/-- A route which arrives at the point `sideAt e u₄` of the side `e` from the corner at which
this side starts runs, towards its end, along the part `u < u₄` of the side. -/
theorem eventually_route_right_of_lt (x₀ : S) (h : F) (e : Fin 3) {u₄ : ℝ}
    (hu₄ : u₄ ∈ Ioo (0 : ℝ) 1) (A : Fin 3 → ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {X : Set S}
    (hX : ∀ᶠ u in 𝓝[<] u₄, T.faceMapD x₀ h (sideAt e u) ∈ X) :
    ∀ᶠ s in 𝓝[<] t₁,
      T.faceMapD x₀ h (route A (Pi.single e 1) (sideAt e u₄) t₀ t₁ s) ∈ X := by
  have hq : Tendsto (fun θ : ℝ => (2 * θ - 1) * u₄) (𝓝[<] 1) (𝓝[<] u₄) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Continuous.tendsto' (by fun_prop) 1 u₄ (by ring)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have h1 : θ < 1 := hθ
      show (2 * θ - 1) * u₄ < u₄
      nlinarith [hu₄.1]
  have key : ∀ᶠ θ in 𝓝[<] (1 : ℝ), T.faceMapD x₀ h
      (if θ ≤ 1 / 2 then (1 - 2 * θ) • A + (2 * θ) • (Pi.single e 1 : Fin 3 → ℝ)
        else (2 - 2 * θ) • (Pi.single e 1 : Fin 3 → ℝ) + (2 * θ - 1) • sideAt e u₄) ∈ X := by
    filter_upwards [hq.eventually hX, Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)]
      with θ h1 h2
    have e1 := smul_single_add_smul_sideAt e u₄ (2 * θ - 1)
    rw [show 1 - (2 * θ - 1) = 2 - 2 * θ by ring] at e1
    rw [if_neg (not_le.2 h2.1), e1]
    exact h1
  exact (tendsto_div_sub_nhdsLT ht).eventually key

/-- A route which leaves the point `Bg` of the side `k` of `g`, glued to the point
`sideAt e u₄` of the side `e` of `h`, towards the corner at which the side `k` starts runs, at
its start, along the part `u > u₄` of the side `e` of `h`. -/
theorem eventually_route_left_of_gt (x₀ : S) {g h : F} {k e : Fin 3} (hne : (g, k) ≠ (h, e))
    (hside : T.side g k = T.side h e) {u₄ : ℝ} (hu₄ : u₄ ∈ Ioo (0 : ℝ) 1) {Bg : Fin 3 → ℝ}
    (hflip : IsSideFlip k e Bg (sideAt e u₄)) (hBg : Bg ∈ stdSimplex ℝ (Fin 3))
    (B : Fin 3 → ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {X : Set S}
    (hX : ∀ᶠ u in 𝓝[>] u₄, T.faceMapD x₀ h (sideAt e u) ∈ X) :
    ∀ᶠ s in 𝓝[>] t₀, T.faceMapD x₀ g (route Bg (Pi.single k 1) B t₀ t₁ s) ∈ X := by
  have hq : Tendsto (fun θ : ℝ => u₄ + 2 * θ * (1 - u₄)) (𝓝[>] 0) (𝓝[>] u₄) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Continuous.tendsto' (by fun_prop) 0 u₄ (by ring)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have h1 : 0 < θ := hθ
      show u₄ < u₄ + 2 * θ * (1 - u₄)
      nlinarith [hu₄.2]
  have key : ∀ᶠ θ in 𝓝[>] (0 : ℝ), T.faceMapD x₀ g
      (if θ ≤ 1 / 2 then (1 - 2 * θ) • Bg + (2 * θ) • (Pi.single k 1 : Fin 3 → ℝ)
        else (2 - 2 * θ) • (Pi.single k 1 : Fin 3 → ℝ) + (2 * θ - 1) • B) ∈ X := by
    filter_upwards [hq.eventually hX, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with θ h1 h2
    rw [if_pos h2.2.le, T.faceMapD_segment_eq_of_isSideFlip x₀ hne hside
      ⟨hu₄.1.le, hu₄.2.le⟩ hflip hBg (by linarith [h2.1]) (by linarith [h2.2])]
    exact h1
  exact (tendsto_div_sub_nhdsGT ht).eventually key

/-- A route which arrives at the point `Bg` of the side `k` of `g`, glued to the point
`sideAt e u₄` of the side `e` of `h`, from the corner at which the side `k` starts runs,
towards its end, along the part `u > u₄` of the side `e` of `h`. -/
theorem eventually_route_right_of_gt (x₀ : S) {g h : F} {k e : Fin 3} (hne : (g, k) ≠ (h, e))
    (hside : T.side g k = T.side h e) {u₄ : ℝ} (hu₄ : u₄ ∈ Ioo (0 : ℝ) 1) {Bg : Fin 3 → ℝ}
    (hflip : IsSideFlip k e Bg (sideAt e u₄)) (hBg : Bg ∈ stdSimplex ℝ (Fin 3))
    (A : Fin 3 → ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {X : Set S}
    (hX : ∀ᶠ u in 𝓝[>] u₄, T.faceMapD x₀ h (sideAt e u) ∈ X) :
    ∀ᶠ s in 𝓝[<] t₁, T.faceMapD x₀ g (route A (Pi.single k 1) Bg t₀ t₁ s) ∈ X := by
  have hq : Tendsto (fun θ : ℝ => u₄ + (2 - 2 * θ) * (1 - u₄)) (𝓝[<] 1) (𝓝[>] u₄) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Continuous.tendsto' (by fun_prop) 1 u₄ (by ring)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have h1 : θ < 1 := hθ
      show u₄ < u₄ + (2 - 2 * θ) * (1 - u₄)
      nlinarith [hu₄.2]
  have key : ∀ᶠ θ in 𝓝[<] (1 : ℝ), T.faceMapD x₀ g
      (if θ ≤ 1 / 2 then (1 - 2 * θ) • A + (2 * θ) • (Pi.single k 1 : Fin 3 → ℝ)
        else (2 - 2 * θ) • (Pi.single k 1 : Fin 3 → ℝ) + (2 * θ - 1) • Bg) ∈ X := by
    filter_upwards [hq.eventually hX, Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)]
      with θ h1 h2
    have e1 := T.faceMapD_segment_eq_of_isSideFlip x₀ hne hside ⟨hu₄.1.le, hu₄.2.le⟩ hflip hBg
      (c := 2 - 2 * θ) (by linarith [h2.2]) (by linarith [h2.1])
    rw [show 1 - (2 - 2 * θ) = 2 * θ - 1 by ring] at e1
    rw [if_neg (not_le.2 h2.1), add_comm, e1]
    exact h1
  exact (tendsto_div_sub_nhdsLT ht).eventually key

/-- A route which leaves the point `sideAt e u₄` of the side `e` towards the corner at which
this side starts runs, at its start, along the part `u < u₄` of the side. -/
theorem eventually_route_left_of_lt (x₀ : S) (h : F) (e : Fin 3) {u₄ : ℝ}
    (hu₄ : u₄ ∈ Ioo (0 : ℝ) 1) (B : Fin 3 → ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) {X : Set S}
    (hX : ∀ᶠ u in 𝓝[<] u₄, T.faceMapD x₀ h (sideAt e u) ∈ X) :
    ∀ᶠ s in 𝓝[>] t₀,
      T.faceMapD x₀ h (route (sideAt e u₄) (Pi.single e 1) B t₀ t₁ s) ∈ X := by
  have hq : Tendsto (fun θ : ℝ => (1 - 2 * θ) * u₄) (𝓝[>] 0) (𝓝[<] u₄) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Continuous.tendsto' (by fun_prop) 0 u₄ (by ring)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      have h1 : 0 < θ := hθ
      show (1 - 2 * θ) * u₄ < u₄
      nlinarith [hu₄.1]
  have key : ∀ᶠ θ in 𝓝[>] (0 : ℝ), T.faceMapD x₀ h
      (if θ ≤ 1 / 2 then (1 - 2 * θ) • sideAt e u₄ + (2 * θ) • (Pi.single e 1 : Fin 3 → ℝ)
        else (2 - 2 * θ) • (Pi.single e 1 : Fin 3 → ℝ) + (2 * θ - 1) • B) ∈ X := by
    filter_upwards [hq.eventually hX, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
      with θ h1 h2
    rw [if_pos h2.2.le, smul_sideAt_add_smul_single]
    exact h1
  exact (tendsto_div_sub_nhdsGT ht).eventually key

end PuncturedIdealTriangulation

end Surface
