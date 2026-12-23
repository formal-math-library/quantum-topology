/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.VertexCurves

/-!
# Straight edges at a standard vertex

Near a standard vertex the germs of the edges are replaced by their tangent lines and the framing
by the height axis, through segments of patches: all convex combinations have velocities near
those of the germs, so their slopes in height stay apart.

## Main results

* `Skein.SLnCut.IsVertexStart.exists_linear`: the germs are joined to straight lines.
-/

open scoped ContDiff Topology
open Set Filter Real

noncomputable section

namespace Skein.SLnCut

variable {n : ℕ} {γ φ : Fin n → ℝ → Coords} {ρ R d : ℝ} {B : Set Coords} {z : Coords}
  {k s t : Fin n → ℝ}

/-- The tilt determinant is affine in its field along a segment. -/
theorem tiltDet_segment (F G v w : Coords) (a : ℝ) :
    tiltDet ((1 - a) • F + a • G) v w = (1 - a) * tiltDet F v w + a * tiltDet G v w := by
  simp [tiltDet]
  ring

/-- For the height axis the tilt of two graphs is the difference of their slopes. -/
theorem tiltDet_single_two (a b a' b' : ℝ) :
    tiltDet (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) !₂[1, a, b] !₂[1, a', b'] = a' - a := by
  simp [tiltDet]

/-- The tilt changes sign when the velocities are exchanged. -/
theorem tiltDet_swap (F v w : Coords) : tiltDet F w v = -tiltDet F v w := by
  simp only [tiltDet]
  ring

/-- Adding a multiple of the second velocity to the first keeps the tilt. -/
theorem tiltDet_smul_add (F v : Coords) (a : ℝ) (w : Coords) :
    tiltDet F (a • w + v) w = tiltDet F v w := by
  simp [tiltDet]
  ring

/-- A velocity along the field has no tilt against any other. -/
theorem tiltDet_smul_left (F v : Coords) (a : ℝ) : tiltDet F (a • F) v = 0 := by
  simp [tiltDet]
  ring

/-- Along the curves `x` increases. -/
theorem IsVertexCurves.strictMonoOn_zero {Γ Φ : Fin n → ℝ → Coords}
    (h : IsVertexCurves γ φ ρ R B Γ Φ) (i : Fin n) :
    StrictMonoOn (fun u => Γ i u 0) (Ico 0 ρ) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 ρ)
    ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).continuous.comp_continuousOn
      (h.contDiffOn i).continuousOn) (fun u hu => ?_)
    fun u hu => h.forward i u (interior_subset hu)
  exact ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u
    (((h.contDiffOn i).differentiableOn (by simp) u
      (interior_subset hu)).hasDerivWithinAt)).mono interior_subset

namespace IsVertexStart

variable (h : IsVertexStart γ φ ρ R B z k s t)
include h

/-- The length of the germs at a vertex start is positive. -/
theorem pos : 0 < ρ :=
  h.radius_pos.trans h.lt

/-- Zero is a time of the germs. -/
theorem zero_mem : (0 : ℝ) ∈ Ico 0 ρ :=
  ⟨le_rfl, h.pos⟩

/-- The germs have their one-sided derivatives within their interval. -/
theorem hasDerivWithinAt (i : Fin n) {u : ℝ} (hu : u ∈ Ico 0 ρ) :
    HasDerivWithinAt (γ i) (derivWithin (γ i) (Ico 0 ρ) u) (Ico 0 ρ) u :=
  ((h.curves.contDiffOn i).differentiableOn (by simp) u hu).hasDerivWithinAt

/-- The framings on the segment to the height axis stay off the planes of two edges. -/
theorem tiltDet_ne_zero {i j : Fin n} (hij : i ≠ j) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    tiltDet ((1 - a) • φ i 0 + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      !₂[1, s i, t i] !₂[1, s j, t j] ≠ 0 := by
  have key : ∀ p q, p < q → 0 < tiltDet ((1 - a) • φ p 0 +
      a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) !₂[1, s p, t p] !₂[1, s q, t q] := by
    intro p q hpq
    rw [tiltDet_segment, tiltDet_single_two]
    rcases ha.2.eq_or_lt with rfl | ha1
    · have := h.strictMono_s hpq
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ha1) (h.tilt p q hpq))
        (mul_nonneg ha.1 (sub_nonneg.2 (h.strictMono_s hpq).le))
  rcases hij.lt_or_gt with hlt | hgt
  · exact (key i j hlt).ne'
  · rw [(h.curves.frame i j).2, tiltDet_swap, neg_ne_zero]
    exact (key j i hgt).ne'

/-- On the segment to the height axis the framings are not along the edges. -/
theorem linearIndependent_segment (hn : 2 ≤ n) (i : Fin n) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![k i • !₂[1, s i, t i],
      (1 - a) • φ i 0 + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j, hj⟩ := exists_ne i
  have hv : (k i • !₂[1, s i, t i] : Coords) ≠ 0 := fun h0 =>
    (h.speed_pos i).ne' (by simpa using congrArg (fun w : Coords => w 0) h0)
  refine (LinearIndependent.pair_iff' hv).2 fun c hc => h.tiltDet_ne_zero hj.symm ha ?_
  rw [← hc]
  simp [tiltDet]
  ring

/-- On the segment to the height axis the edges leave on different rays. -/
theorem rays_segment {i j : Fin n} (hij : i ≠ j) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (b r : ℝ) :
    k i • !₂[1, s i, t i] ≠ b • (k j • !₂[1, s j, t j]) +
      r • ((1 - a) • φ j 0 + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  intro h0
  rw [← (h.curves.frame i j).2] at h0
  refine h.tiltDet_ne_zero hij ha ?_
  set F := (1 - a) • φ i 0 + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hk := (h.speed_pos i).ne'
  have h1 : (!₂[1, s i, t i] : Coords) =
      ((k i)⁻¹ * (b * k j)) • !₂[1, s j, t j] + ((k i)⁻¹ * r) • F := by
    rw [← inv_smul_smul₀ hk (!₂[1, s i, t i] : Coords), h0]
    module
  rw [h1, tiltDet_smul_add, tiltDet_smul_left]

/-- Velocities so near those of the germs have `x` increasing and slopes in height which are
apart. -/
theorem exists_pos_slopes : ∃ η > 0, ∀ i : Fin n, ∀ a : Coords, ‖a - k i • !₂[1, s i, t i]‖ ≤ η →
    0 < a 0 ∧ |a 2 / a 0 - t i| < 1 ∧ ∀ j, j ≠ i → ∀ b : Coords,
      ‖b - k j • !₂[1, s j, t j]‖ ≤ η → a 2 / a 0 ≠ b 2 / b 0 := by
  obtain ⟨g, hg0, hg⟩ : ∃ g > 0, g ≤ 1 ∧ ∀ i j, i ≠ j → 2 * g ≤ |t i - t j| := by
    have hev : ∀ᶠ g in 𝓝[>] (0 : ℝ), 0 < g ∧ g ≤ 1 ∧ ∀ i j, i ≠ j → 2 * g ≤ |t i - t j| := by
      refine eventually_and.2 ⟨self_mem_nhdsWithin, Filter.Eventually.filter_mono
        nhdsWithin_le_nhds ((eventually_le_nhds one_pos).and (eventually_all.2 fun i =>
          eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hij => ?_))⟩
      exact (((continuous_const.mul continuous_id).tendsto (0 : ℝ)).eventually
        (eventually_le_nhds (show (2 : ℝ) * id 0 < |t i - t j| by
          simpa [sub_eq_zero] using h.strictMono_t.injective.ne hij)))
    obtain ⟨g, h1, h2⟩ := hev.exists
    exact ⟨g, h1, h2⟩
  have hev : ∀ i : Fin n, ∀ᶠ a in 𝓝 (k i • !₂[1, s i, t i] : Coords),
      0 < a 0 ∧ |a 2 / a 0 - t i| < g := fun i => by
    have h0 : (k i • !₂[1, s i, t i] : Coords) 0 = k i := by simp
    have hc : ContinuousAt (fun a : Coords => |a 2 / a 0 - t i|) (k i • !₂[1, s i, t i]) := by
      refine ((ContinuousAt.div ?_ ?_ (by rw [h0]; exact (h.speed_pos i).ne')).sub
        continuousAt_const).abs <;> exact (PiLp.continuous_apply 2 _ _).continuousAt
    have hc0 : ContinuousAt (fun a : Coords => a 0) (k i • !₂[1, s i, t i]) :=
      (PiLp.continuous_apply 2 _ 0).continuousAt
    refine (hc0.eventually_const_lt (show (0 : ℝ) < (k i • !₂[1, s i, t i] : Coords) 0 by
      rw [h0]; exact h.speed_pos i)).and (hc.eventually_lt_const ?_)
    simpa [(h.speed_pos i).ne'] using hg0
  have hall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, ∀ a : Coords, ‖a - k i • !₂[1, s i, t i]‖ ≤ η →
      0 < a 0 ∧ |a 2 / a 0 - t i| < g := eventually_all.2 fun i => by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev i)
    filter_upwards [Ioo_mem_nhdsGT hδ] with η hη a ha
    exact hball (by rw [dist_eq_norm]; exact ha.trans_lt hη.2)
  obtain ⟨η, hη, hη0⟩ := (hall.and self_mem_nhdsWithin).exists
  refine ⟨η, hη0, fun i a ha => ⟨(hη i a ha).1, (hη i a ha).2.trans_le hg.1,
    fun j hji b hb heq => ?_⟩⟩
  have h1 := (hη i a ha).2
  have h2 := (hη j b hb).2
  rw [heq] at h1
  linarith [hg.2 i j hji.symm, abs_sub_le (t i) (b 2 / b 0) (t j), abs_sub_comm (t i) (b 2 / b 0)]

/-- Velocities and framings so near those at the vertex stay independent along the segment to
the height axis. -/
theorem exists_pos_indep (hn : 2 ≤ n) : ∃ η > 0, ∀ (i : Fin n) (w F : Coords),
    ‖w - k i • !₂[1, s i, t i]‖ ≤ η → ‖F - φ i 0‖ ≤ η → ∀ a ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![w, (1 - a) • F + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := by
  have hev : ∀ i : Fin n, ∀ᶠ p : Coords × Coords in 𝓝 (k i • !₂[1, s i, t i], φ i 0),
      ∀ a ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![p.1, (1 - a) • p.2 + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] := fun i => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
    have hcont : Continuous fun q : (Coords × Coords) × ℝ =>
        (![q.1.1, (1 - q.2) • q.1.2 + q.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] :
          Fin 2 → Coords) := by
      refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · show Continuous fun q : (Coords × Coords) × ℝ => q.1.1
        fun_prop
      · show Continuous fun q : (Coords × Coords) × ℝ =>
          (1 - q.2) • q.1.2 + q.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
        fun_prop
    exact (hcont.isOpen_preimage _ isOpen_setOfPred_linearIndependent).mem_nhds
      (x := ((k i • !₂[1, s i, t i], φ i 0), a)) (h.linearIndependent_segment hn i ha)
  have hall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, ∀ w F : Coords, ‖w - k i • !₂[1, s i, t i]‖ ≤ η →
      ‖F - φ i 0‖ ≤ η → ∀ a ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![w, (1 - a) • F + a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)] :=
    eventually_all.2 fun i => by
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hev i)
      filter_upwards [Ioo_mem_nhdsGT hδ] with η hη w F hw hF
      refine hball (y := (w, F)) ?_
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
      exact ⟨hw.trans_lt hη.2, hF.trans_lt hη.2⟩
  obtain ⟨η, hη, hη0⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨η, hη0, hη⟩

/-- A time up to which the germs are near their tangent lines and the framings near that at the
vertex. -/
theorem exists_time_near {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ r₁ ∈ Ioo 0 R, ∀ i : Fin n, ∀ u ∈ Icc 0 r₁,
      ‖derivWithin (γ i) (Ico 0 ρ) u - k i • !₂[1, s i, t i]‖ ≤ η ∧ ‖φ i u - φ i 0‖ ≤ η ∧
      ‖γ i u - z - u • (k i • !₂[1, s i, t i])‖ ≤ ε * u := by
  have hev : ∀ᶠ u in 𝓝[Ico 0 ρ] (0 : ℝ), ∀ i : Fin n,
      ‖derivWithin (γ i) (Ico 0 ρ) u - k i • !₂[1, s i, t i]‖ ≤ η ∧ ‖φ i u - φ i 0‖ ≤ η ∧
      ‖γ i u - z - u • (k i • !₂[1, s i, t i])‖ ≤ ε * u := eventually_all.2 fun i => by
    have h1 := ((h.curves.contDiffOn i).continuousOn_derivWithin (uniqueDiffOn_Ico 0 ρ)
      (by simp)) 0 h.zero_mem
    have h2 := h.curves.continuousOn i 0 h.zero_mem
    have h3 := (h.hasDerivWithinAt i h.zero_mem).isLittleO.def hε
    rw [h.velocity i, h.apply_zero] at h3
    filter_upwards [h1.eventually (Metric.closedBall_mem_nhds _ hη),
      h2.eventually (Metric.closedBall_mem_nhds _ hη), h3, self_mem_nhdsWithin] with u a b c hu
    rw [h.velocity i, dist_eq_norm] at a
    refine ⟨a, by rwa [dist_eq_norm] at b, ?_⟩
    rwa [sub_zero, Real.norm_eq_abs, abs_of_nonneg hu.1] at c
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨min (δ / 2) (R / 2), ⟨lt_min (half_pos hδ) (half_pos h.radius_pos),
    (min_le_right _ _).trans_lt (half_lt_self h.radius_pos)⟩, fun i u hu => ?_⟩
  refine hball ⟨?_, hu.1, ?_⟩ i
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    linarith [hu.2, min_le_left (δ / 2) (R / 2)]
  · linarith [hu.2, min_le_right (δ / 2) (R / 2), h.radius_pos, h.lt]

/-- **Straight edges at a standard vertex.**  The germs are joined by a segment of patches, at all
levels near the vertex, to straight lines with upward framing. -/
theorem exists_linear (hn : 2 ≤ n) (hd : 0 < d) :
    ∃ r P Φ, IsLinearVertex γ φ ρ R B z k s t r P Φ ∧
      ∀ᶠ v in 𝓝[≠] (0 : ℝ), VertexStep γ φ ρ R B z d (v, γ, φ) (v, P, Φ) := by
  obtain ⟨η₁, hη₁, hslope⟩ := h.exists_pos_slopes
  obtain ⟨η₂, hη₂, hindep⟩ := h.exists_pos_indep hn
  obtain ⟨C, hC0, hC⟩ := exists_deriv_foldBump_bound
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  set ε := η / (2 * (C + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεη : ε ≤ η := div_le_self hη.le (by linarith)
  obtain ⟨r₁, hr₁, hnear⟩ := h.exists_time_near (half_pos hη) hε
  have hr₁ρ : r₁ ∈ Ico 0 ρ := ⟨hr₁.1.le, hr₁.2.trans h.lt⟩
  -- the target lines
  set L : Fin n → ℝ → Coords := fun i u => z + u • (k i • !₂[1, s i, t i]) with hL
  have hLs : ∀ i, ContDiff ℝ ∞ (L i) := fun i =>
    contDiff_const.add (contDiff_id.smul contDiff_const)
  -- the radius of the changes
  have hfar : ∀ i, 0 < γ i r₁ 0 := fun i => by
    have h1 : γ i 0 0 < γ i r₁ 0 := h.curves.strictMonoOn_zero i h.zero_mem hr₁ρ hr₁.1
    rwa [h.apply_zero, h.level] at h1
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ r₁ ∧
      (∀ i, ∀ u ∈ Icc 0 r, L i u ∈ B) ∧ ∀ i j, r * (k i + η) < γ j r₁ 0 := by
    refine eventually_and.2 ⟨self_mem_nhdsWithin, Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((eventually_le_nhds hr₁.1).and ((eventually_all.2 fun i => ?_).and
        (eventually_all.2 fun i => eventually_all.2 fun j => ?_)))⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hLs i).continuous.continuousAt
        (x := (0 : ℝ)) |>.preimage_mem_nhds (show B ∈ 𝓝 (L i 0) by simpa [hL] using h.mem_nhds))
      filter_upwards [eventually_lt_nhds hδ] with r hr u hu
      exact hball (show u ∈ Metric.ball (0 : ℝ) δ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])
    · exact ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).eventually
        (eventually_lt_nhds (show id (0 : ℝ) * (k i + η) < γ j r₁ 0 by simpa using hfar j))
  obtain ⟨r, hr, hrr₁, hLB, hsep⟩ := hev.exists
  have hrR : r < R := hrr₁.trans_lt hr₁.2
  -- the segment
  set e2 : Coords := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set Γ : ℝ → Fin n → ℝ → Coords := fun a i u =>
    γ i u + (a * foldBump r u) • (L i u - γ i u) with hΓ
  set Ψ : ℝ → Fin n → ℝ → Coords := fun a i u =>
    φ i u + (a * foldBump r u) • (e2 - φ i u) with hΨ
  have hweight : ∀ a ∈ Icc (0 : ℝ) 1, ∀ u, a * foldBump r u ∈ Icc (0 : ℝ) 1 := fun a ha u =>
    ⟨mul_nonneg ha.1 (foldBump_mem r u).1, mul_le_one₀ ha.2 (foldBump_mem r u).1
      (foldBump_mem r u).2⟩
  have hsm : ∀ a i, ContDiffOn ℝ ∞ (Γ a i) (Ico 0 ρ) := fun a i =>
    (h.curves.contDiffOn i).add ((contDiff_const.mul (contDiff_foldBump r)).contDiffOn.smul
      ((hLs i).contDiffOn.sub (h.curves.contDiffOn i)))
  have hout : ∀ a i u, r ≤ u → Γ a i u = γ i u ∧ Ψ a i u = φ i u := fun a i u hu => by
    simp [hΓ, hΨ, foldBump_eq_zero hr (hu.trans (le_abs_self u))]
  have hzero : ∀ a i, Γ a i 0 = z := fun a i => by simp [hΓ, hL, h.apply_zero]
  have hframe0 : ∀ a i, Ψ a i 0 = (1 - a) • φ i 0 + a • e2 := fun a i => by
    simp only [hΨ, foldBump_eq_one (s := (0 : ℝ)) hr (by simpa using (half_pos hr).le)]
    module
  have hdout : ∀ a i, ∀ u, r ≤ u →
      derivWithin (Γ a i) (Ico 0 ρ) u = derivWithin (γ i) (Ico 0 ρ) u := fun a i u hu => by
    refine EventuallyEq.derivWithin_eq ?_ (hout a i u hu).1
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_abs
      ).mem_nhds (show 3 / 4 * r < |u| by rw [abs_of_nonneg (hr.le.trans hu)]; linarith))]
      with x hx
    simp [hΓ, foldBump_eq_zero_of_three_quarters hr (le_of_lt hx)]
  have hvel : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Icc 0 r₁,
      ‖derivWithin (Γ a i) (Ico 0 ρ) u - k i • !₂[1, s i, t i]‖ ≤ η := by
    intro a ha i u hu
    have huρ : u ∈ Ico 0 ρ := ⟨hu.1, hu.2.trans_lt hr₁ρ.2⟩
    have hD : HasDerivWithinAt (Γ a i) (derivWithin (γ i) (Ico 0 ρ) u +
        ((a * foldBump r u) • (k i • !₂[1, s i, t i] - derivWithin (γ i) (Ico 0 ρ) u) +
          (a * deriv (foldBump r) u) • (L i u - γ i u))) (Ico 0 ρ) u :=
      (h.hasDerivWithinAt i huρ).add
        ((((contDiff_foldBump r).differentiable (by simp) u).hasDerivAt.const_mul
          a).hasDerivWithinAt.smul ((((hasDerivWithinAt_id u _).smul_const
            (k i • !₂[1, s i, t i])).const_add z |>.congr_deriv (one_smul ℝ _)).sub
              (h.hasDerivWithinAt i huρ)))
    rw [hD.derivWithin (uniqueDiffOn_Ico 0 ρ u huρ)]
    obtain ⟨h1, -, h3⟩ := hnear i u hu
    have herr : ‖(a * deriv (foldBump r) u) • (L i u - γ i u)‖ ≤ η / 2 := by
      rcases le_or_gt u r with hur | hur
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ha.1, norm_sub_rev,
          show γ i u - L i u = γ i u - z - u • (k i • !₂[1, s i, t i]) by simp [hL]; abel,
          mul_assoc]
        calc a * (|deriv (foldBump r) u| * ‖γ i u - z - u • (k i • !₂[1, s i, t i])‖)
            ≤ 1 * (|deriv (foldBump r) u| * (ε * r)) := by
              refine mul_le_mul ha.2 ?_ (by positivity) zero_le_one
              exact mul_le_mul_of_nonneg_left
                (h3.trans (mul_le_mul_of_nonneg_left hur hε.le)) (abs_nonneg _)
          _ = ε * (|deriv (foldBump r) u| * r) := by ring
          _ ≤ ε * (C + 1) := mul_le_mul_of_nonneg_left ((hC r hr u).2.trans (by linarith)) hε.le
          _ = η / 2 := by rw [hεdef]; field_simp
      · have hz : foldBump r =ᶠ[𝓝 u] fun _ => 0 := by
          filter_upwards [eventually_gt_nhds hur] with x hx
          exact foldBump_eq_zero hr (hx.le.trans (le_abs_self x))
        rw [hz.deriv_eq, deriv_const, mul_zero, zero_smul, norm_zero]
        positivity
    have hw := hweight a ha u
    calc _ = ‖(1 - a * foldBump r u) •
          (derivWithin (γ i) (Ico 0 ρ) u - k i • !₂[1, s i, t i]) +
          (a * deriv (foldBump r) u) • (L i u - γ i u)‖ := by
          congr 1; module
      _ ≤ ‖derivWithin (γ i) (Ico 0 ρ) u - k i • !₂[1, s i, t i]‖ +
          ‖(a * deriv (foldBump r) u) • (L i u - γ i u)‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hw.2)]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hw.1])
      _ ≤ η := by linarith
  have hpos : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Icc 0 r₁,
      ‖Γ a i u - z - u • (k i • !₂[1, s i, t i])‖ ≤ η * u := fun a ha i u hu => by
    rw [show Γ a i u - z - u • (k i • !₂[1, s i, t i]) = (1 - a * foldBump r u) •
      (γ i u - z - u • (k i • !₂[1, s i, t i])) by simp only [hΓ, hL]; module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hweight a ha u).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hweight a ha u).1])).trans
      ((hnear i u hu).2.2.trans (mul_le_mul_of_nonneg_right hεη hu.1))
  -- the slopes of the chords
  have hchord : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Ioc 0 r₁, ∃ w : Coords,
      ‖w - k i • !₂[1, s i, t i]‖ ≤ η ∧ Γ a i u = z + u • w := fun a ha i u hu => by
    refine ⟨u⁻¹ • (Γ a i u - z), ?_, by rw [smul_inv_smul₀ hu.1.ne']; abel⟩
    rw [show u⁻¹ • (Γ a i u - z) - k i • !₂[1, s i, t i] =
      u⁻¹ • (Γ a i u - z - u • (k i • !₂[1, s i, t i])) by
        rw [smul_sub u⁻¹ (Γ a i u - z), inv_smul_smul₀ hu.1.ne'], norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hu.1, inv_mul_le_iff₀ hu.1, mul_comm]
    exact hpos a ha i u ⟨hu.1.le, hu.2⟩
  have hforward : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Ico 0 ρ,
      0 < derivWithin (Γ a i) (Ico 0 ρ) u 0 := fun a ha i u hu => by
    rcases le_or_gt u r₁ with hur | hur
    · exact (hslope i _ ((hvel a ha i u ⟨hu.1, hur⟩).trans (min_le_left _ _))).1
    · rw [hdout a i u (hrr₁.trans hur.le)]
      exact h.curves.forward i u hu
  have hmono : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, StrictMonoOn (fun u => Γ a i u 0) (Ico 0 ρ) := by
    intro a ha i
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 ρ)
      ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).continuous.comp_continuousOn
        (hsm a i).continuousOn) (fun u hu => ?_) fun u hu => hforward a ha i u (interior_subset hu)
    exact ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      ((hsm a i).differentiableOn (by simp) u (interior_subset hu)).hasDerivWithinAt).mono
        interior_subset
  have hx0 : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ u ∈ Ico 0 ρ, 0 < u → 0 < Γ a i u 0 := by
    intro a ha i u hu hu0
    have h1 : Γ a i 0 0 < Γ a i u 0 := hmono a ha i h.zero_mem hu hu0
    rwa [hzero, h.level] at h1
  have hheight : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ u ∈ Ioc 0 r₁, ∀ u' ∈ Ioc 0 r₁,
      Γ a i u 0 = Γ a j u' 0 → Γ a i u 2 = Γ a j u' 2 → i = j ∧ u = u' := by
    intro a ha i j u hu u' hu' e0 e2'
    have hij : i = j := by
      by_contra hne
      obtain ⟨w, hw, ew⟩ := hchord a ha i u hu
      obtain ⟨w', hw', ew'⟩ := hchord a ha j u' hu'
      obtain ⟨p, -, hsl⟩ := hslope i w (hw.trans (min_le_left _ _))
      obtain ⟨p', -, -⟩ := hslope j w' (hw'.trans (min_le_left _ _))
      refine hsl j (Ne.symm hne) w' (hw'.trans (min_le_left _ _)) ?_
      rw [ew, ew'] at e0 e2'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_right_inj] at e0 e2'
      rw [div_eq_div_iff p.ne' p'.ne']
      refine mul_left_cancel₀ hu.1.ne' ?_
      linear_combination (w' 0) * e2' - (w' 2) * e0
    subst hij
    exact ⟨rfl, (hmono a ha i).injOn ⟨hu.1.le, hu.2.trans_lt hr₁ρ.2⟩
      ⟨hu'.1.le, hu'.2.trans_lt hr₁ρ.2⟩ e0⟩
  have hlate : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ u ∈ Icc 0 r, ∀ u' ∈ Ico 0 ρ, r₁ < u' →
      Γ a i u 0 < Γ a j u' 0 := by
    intro a ha i j u hu u' hu' hlt
    rw [(hout a j u' (hrr₁.trans hlt.le)).1]
    refine lt_trans ?_ (h.curves.strictMonoOn_zero j hr₁ρ hu' hlt)
    refine lt_of_le_of_lt ?_ (hsep i j)
    have h1 := (abs_le.1 ((PiLp.norm_apply_le _ (0 : Fin 3)).trans
      (hpos a ha i u ⟨hu.1, hu.2.trans hrr₁⟩))).2
    simp [h.level] at h1
    nlinarith [hu.2, hu.1, h.speed_pos i]
  have hcurves : ∀ a ∈ Icc (0 : ℝ) 1, IsVertexCurves γ φ ρ R B (Γ a) (Ψ a) := by
    intro a ha
    refine ⟨hsm a, fun i => (h.curves.continuousOn i).add
      ((continuous_const.mul (contDiff_foldBump r).continuous).continuousOn.smul
        (continuousOn_const.sub (h.curves.continuousOn i))), hforward a ha, fun i u hu => ?_,
      fun i u _ hu => hout a i u (hrR.le.trans hu), fun i u hu => ?_,
      fun i j u hu u' hu' e => ?_,
      fun i j => ⟨by rw [hzero, hzero], by rw [hframe0, hframe0, (h.curves.frame i j).2]⟩,
      fun i j hij b q _ => ?_⟩
    · rcases le_or_gt u r₁ with hur | hur
      · rw [show Ψ a i u = (1 - a * foldBump r u) • φ i u + (a * foldBump r u) • e2 by
          simp only [hΨ]; module]
        exact hindep i _ _ ((hvel a ha i u ⟨hu.1, hur⟩).trans (min_le_right _ _))
          (((hnear i u ⟨hu.1, hur⟩).2.1.trans (half_le_self hη.le)).trans (min_le_right _ _))
          _ (hweight a ha u)
      · rw [hdout a i u (hrr₁.trans hur.le), (hout a i u (hrr₁.trans hur.le)).2]
        exact h.curves.indep i u hu
    · rcases le_or_gt r u with hur | hur
      · rw [(hout a i u hur).1]
        exact h.curves.mem i u hu
      · have hw := hweight a ha u
        have h1 := h.convex (h.curves.mem i u hu) (hLB i u ⟨hu.1, hur.le⟩) (sub_nonneg.2 hw.2)
          hw.1 (sub_add_cancel 1 _)
        refine Eq.mp (congrArg (· ∈ B) ?_) h1
        simp only [hΓ]
        module
    · have key : ∀ i j, ∀ u ∈ Ico 0 ρ, ∀ u' ∈ Ico 0 ρ, u ≤ r₁ → Γ a i u = Γ a j u' →
          (i = j ∧ u = u') ∨ (u = 0 ∧ u' = 0) := by
        intro i j u hu u' hu' hur e
        have e0 : Γ a i u 0 = Γ a j u' 0 := by rw [e]
        rcases hu.1.eq_or_lt with rfl | hu0
        · refine .inr ⟨rfl, by_contra fun hne => ?_⟩
          have := hx0 a ha j u' hu' (lt_of_le_of_ne hu'.1 (Ne.symm hne))
          rw [hzero, h.level] at e0
          linarith
        rcases hu'.1.eq_or_lt with rfl | hu0'
        · have := hx0 a ha i u hu hu0
          rw [hzero, h.level] at e0
          linarith
        rcases le_or_gt u' r₁ with hur' | hur'
        · exact .inl (hheight a ha i j u ⟨hu0, hur⟩ u' ⟨hu0', hur'⟩ e0 (by rw [e]))
        rcases le_or_gt u r with hle | hle
        · exact absurd e0 (hlate a ha i j u ⟨hu.1, hle⟩ u' hu' hur').ne
        · rw [(hout a i u hle.le).1, (hout a j u' (hrr₁.trans hur'.le)).1] at e
          exact h.curves.injOn i j u hu u' hu' e
      rcases le_or_gt u r₁ with hur | hur
      · exact key i j u hu u' hu' hur e
      rcases le_or_gt u' r₁ with hur' | hur'
      · exact (key j i u' hu' u hu hur' e.symm).imp (fun p => ⟨p.1.symm, p.2.symm⟩) And.symm
      · rw [(hout a i u (hrr₁.trans hur.le)).1, (hout a j u' (hrr₁.trans hur'.le)).1] at e
        exact h.curves.injOn i j u hu u' hu' e
    · have hd0 : ∀ i, derivWithin (Γ a i) (Ico 0 ρ) 0 = k i • !₂[1, s i, t i] := fun i => by
        have hev : Γ a i =ᶠ[𝓝[Ico 0 ρ] 0] fun u => (1 - a) • γ i u + a • L i u := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_foldBump_eq_one (s := (0 : ℝ)) hr
            (by simpa using half_pos hr))] with u hu
          simp only [hΓ, hu, mul_one]
          module
        have hD : HasDerivWithinAt (fun u => (1 - a) • γ i u + a • L i u)
            ((1 - a) • (k i • !₂[1, s i, t i]) + a • (k i • !₂[1, s i, t i])) (Ico 0 ρ) 0 :=
          ((h.velocity i ▸ h.hasDerivWithinAt i h.zero_mem).const_smul (1 - a)).add
            ((((hasDerivWithinAt_id (0 : ℝ) _).smul_const (k i • !₂[1, s i, t i])).const_add z
              |>.congr_deriv (one_smul ℝ _)).const_smul a)
        rw [hev.derivWithin_eq_of_mem h.zero_mem,
          hD.derivWithin (uniqueDiffOn_Ico 0 ρ 0 h.zero_mem)]
        module
      rw [hd0, hd0, hframe0]
      exact h.rays_segment hij ha b q
  -- the shorter length of the lines
  obtain ⟨r', hr', hr'k⟩ : ∃ r' > 0, ∀ i, r' ≤ k i * (r / 2) := by
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ ∀ i, x ≤ k i * (r / 2) :=
      eventually_and.2 ⟨self_mem_nhdsWithin, Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_all.2 fun i => eventually_le_nhds (mul_pos (h.speed_pos i) (half_pos hr)))⟩
    obtain ⟨x, h1, h2⟩ := hev.exists
    exact ⟨x, h1, h2⟩
  refine ⟨r', Γ 1, Ψ 1, ⟨hcurves 1 (right_mem_Icc.2 zero_le_one), hr', fun i => ?_,
    fun i u hu hku => ?_⟩, ?_⟩
  · exact (hr'k i).trans_lt (mul_lt_mul_of_pos_left (by linarith) (h.speed_pos i))
  · have hb : foldBump r u = 1 := foldBump_eq_one hr (by
      rw [abs_of_nonneg hu]
      exact le_of_mul_le_mul_left (hku.trans (hr'k i)) (h.speed_pos i))
    simp only [hΓ, hΨ, hL, hb, mul_one, one_smul, add_sub_cancel]
    exact ⟨by rw [smul_smul, mul_comm], rfl⟩
  have hsmall : ∀ᶠ v in 𝓝 (0 : ℝ), |v| < d ∧ ∀ i, |v| < γ i r₁ 0 ∧ |v| * (|t i| + 1) < d := by
    refine ((continuous_abs.tendsto (0 : ℝ)).eventually (eventually_lt_nhds (by simpa using hd))
      ).and (eventually_all.2 fun i => ((continuous_abs.tendsto (0 : ℝ)).eventually
        (eventually_lt_nhds (by simpa using hfar i))).and ?_)
    exact ((continuous_abs.mul continuous_const).tendsto (0 : ℝ)).eventually
      (eventually_lt_nhds (show |(0 : ℝ)| * (|t i| + 1) < d by simpa using hd))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv0 a ha
  have hpair : (1 - a) • ((v, γ, φ) : VertexData n) + a • (v, Γ 1, Ψ 1) = (v, Γ a, Ψ a) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 - a) * v + a * v = v
      ring
    · funext i u
      show (1 - a) • γ i u + a • Γ 1 i u = Γ a i u
      simp only [hΓ]
      module
    · funext i u
      show (1 - a) • φ i u + a • Ψ 1 i u = Ψ a i u
      simp only [hΨ]
      module
  rw [hpair]
  -- the crossings are early
  have hearly : ∀ i, ∀ u ∈ Ioo 0 ρ, Γ a i u 0 + v = 0 → u ∈ Ioc 0 r₁ := by
    intro i u hu e
    refine ⟨hu.1, not_lt.1 fun hlt => ?_⟩
    have h1 := h.curves.strictMonoOn_zero i hr₁ρ ⟨hu.1.le, hu.2⟩ hlt
    rw [(hout a i u (hrr₁.trans hlt.le)).1] at e
    simp only at h1
    linarith [(hv.2 i).1, neg_abs_le v]
  refine ⟨hcurves a ha, ⟨fun i => ?_, fun i u hu e => ?_, fun i j u hu u' hu' e e' e2' => ?_⟩,
    hv.1⟩
  · show Γ a i 0 0 + v ≠ 0
    rw [hzero, h.level, zero_add]
    exact hv0
  · obtain ⟨w, hw, ew⟩ := hchord a ha i u (hearly i u hu e)
    obtain ⟨p, hsl, -⟩ := hslope i w (hw.trans (min_le_left _ _))
    show |Γ a i u 2 - z 2| < d
    have e' : u * w 0 = -v := by
      have : Γ a i u 0 + v = 0 := e
      rw [ew] at this
      simp [h.level] at this
      linarith
    rw [ew]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [show u * w 2 = u * w 0 * (w 2 / w 0) by rw [mul_assoc, mul_div_cancel₀ _ p.ne'], e',
      abs_mul, abs_neg]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v)) (hv.2 i).2
    linarith [abs_sub_abs_le_abs_sub (w 2 / w 0) (t i)]
  · exact hheight a ha i j u (hearly i u hu e) u' (hearly j u' hu' e')
      (add_right_cancel (e.trans e'.symm)) e2'

end IsVertexStart

end Skein.SLnCut
