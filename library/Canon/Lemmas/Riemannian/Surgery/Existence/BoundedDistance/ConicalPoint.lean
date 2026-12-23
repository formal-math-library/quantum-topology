/-
A neck that is nearly a piece of a cone, from curvature unbounded at bounded distance.
-/
import Canon.Lemmas.Riemannian.Surgery.DistanceDistortion
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.Cone

/-!
# A nearly conical neck

If the curvature passes `K Q` at distance `A/√Q` from a point where it is at most `Q`, for `K`
large and sectional curvature at least `-δ Q` for `δ` small, then some neck centre of large
curvature is at distance at most `Λ(A)` times its radius from a point from which the squared
distance is nearly quadratic on the neck.

* `Riemannian.Surgery.exists_conical_point`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Metric ConicalScale
open LocalModels (IsSeg)
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian.Surgery

open Coord (Space)

universe u

variable {M : Type u} [MetricSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}

/-- The part up to the first point where the curvature is `lev`, of a segment from a point below
that level to one above it, read backwards from that point. -/
theorem exists_segment_first {x w : M} {σ : ℝ → M} (hσ : IsSeg σ x w) {lev : ℝ}
    (hx : Global.scal g x < lev) (hw : lev < Global.scal g w) :
    ∃ (γ : ℝ → M) (L : ℝ), 0 ≤ L ∧ L ≤ dist x w ∧ γ L = x ∧ Global.scal g (γ 0) = lev ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (γ s) (γ t) = |s - t|) ∧
      ∀ t ∈ Icc 0 L, Global.scal g (γ t) ≤ lev := by
  have hd0 : 0 < dist x w := dist_pos.2 fun h => by rw [h] at hx; linarith
  have hcont : ContinuousOn (fun v => Global.scal g (σ v)) (Icc 0 1) :=
    (Global.contMDiff_scal g).continuous.comp_continuousOn hσ.continuousOn
  set S := {v ∈ Icc (0 : ℝ) 1 | lev ≤ Global.scal g (σ v)}
  have hSne : S.Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, by rw [hσ.2.1]; exact hw.le⟩
  have hSb : BddBelow S := ⟨0, fun v hv => hv.1.1⟩
  obtain ⟨hv₁, hge⟩ := (isClosed_Icc.isClosed_le continuousOn_const hcont).csInf_mem hSne hSb
  set v₁ := sInf S
  have hbefore : ∀ v ∈ Icc 0 v₁, Global.scal g (σ v) ≤ lev := by
    intro v hv
    by_contra hlt
    rcases hv.2.eq_or_lt with he | he
    · obtain ⟨v', hv', hv'e⟩ := intermediate_value_Icc hv₁.1
        (hcont.mono (Icc_subset_Icc le_rfl hv₁.2))
        (show lev ∈ Icc (Global.scal g (σ 0)) (Global.scal g (σ v₁)) from
          ⟨by rw [hσ.1]; exact hx.le, hge⟩)
      have h1 := csInf_le hSb (show v' ∈ S from ⟨⟨hv'.1, hv'.2.trans hv₁.2⟩, hv'e.ge⟩)
      rw [le_antisymm hv'.2 h1] at hv'e
      exact hlt (by rw [he]; exact hv'e.le)
    · exact absurd (csInf_le hSb (show v ∈ S from
        ⟨⟨hv.1, hv.2.trans hv₁.2⟩, (not_le.1 hlt).le⟩)) (not_le.2 he)
  have hI : ∀ t ∈ Icc 0 (v₁ * dist x w), v₁ - t / dist x w ∈ Icc 0 v₁ := fun t ht =>
    ⟨sub_nonneg.2 ((div_le_iff₀ hd0).2 ht.2), sub_le_self _ (div_nonneg ht.1 hd0.le)⟩
  refine ⟨fun t => σ (v₁ - t / dist x w), v₁ * dist x w, mul_nonneg hv₁.1 hd0.le,
    mul_le_of_le_one_left hd0.le hv₁.2, ?_, ?_, fun s hs t ht => ?_,
    fun t ht => hbefore _ (hI t ht)⟩
  · simp [hd0.ne', hσ.1]
  · simp only [zero_div, sub_zero]
    exact le_antisymm (hbefore v₁ ⟨hv₁.1, le_rfl⟩) hge
  · rw [hσ.2.2 _ (Icc_subset_Icc le_rfl hv₁.2 (hI s hs)) _
      (Icc_subset_Icc le_rfl hv₁.2 (hI t ht)),
      show v₁ - s / dist x w - (v₁ - t / dist x w) = (t - s) / dist x w by ring, abs_div,
      abs_of_pos hd0, div_mul_cancel₀ _ hd0.ne', abs_sub_comm]

/-- **The width below a neck.** If `γ T` is the centre of a neck of radius `U`, the width at
`c + s` is at least a multiple of `s` fixed by `U`, the curvature bound and `D ≥ T + 9 U`. -/
theorem le_width_of_neck [ProperSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {O : Set M} (hO : IsOpen O) {k : ℝ}
    (hK : ∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : Space 3,
      LinearIndependent ℝ ![u, v] → -k ≤ sectionalCurvature (chartMetric g.inner e) y u v)
    (hk : 0 < k) {γ : ℝ → M} {u : ℝ → ℝ} {a b : ℝ} (h : IsSpine γ u a b)
    (hin : ∀ z, InTube γ u a b z → z ∈ O) {ε Qn T U : ℝ} {φ : Space 3 → M} {v₀ : Space 3}
    (hφ : IsNeck g ε Qn φ) (hε : ε ≤ 1 / 100) (hv₀ : ‖v₀‖ = 1) (hφv : φ v₀ = γ T) (huT : u T = U)
    (hun : |U * √Qn - 1| ≤ 1 / 100) (hu : ∀ l ∈ Icc a b, 18 * u l ≤ 36 * U) {c D : ℝ}
    (hc : 4 * a ≤ c) (hcT : 2 * c + 9 * U ≤ T) (hb : T + 500 * U ≤ b) (hD : T + 9 * U ≤ D) :
    ∀ s ∈ Icc c (T - c - 9 * U),
      s * (Real.exp (-((2 * k * D + √(2 * k)) * D)) * U / (266 * D)) ≤ u (c + s) := by
  intro s hs
  have ha := h.pos
  have hQn : 0 < √Qn := Real.sqrt_pos.2 hφ.scale_pos
  obtain ⟨hun1, hun2⟩ := abs_le.1 hun
  have hU : 0 < U := by
    by_contra hU
    linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hU) hQn.le]
  have hTI : T ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨v, hv, hveq, hvd⟩ := hφ.exists_antipodes hd (by linarith) (γ c)
  have hε10 : 10 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hφ.quality_pos]
    linarith
  have hpt : ∀ v', ‖v'‖ = 1 → InTube γ u a b (φ v') ∧
      |dist (γ c) (φ v') - (T - c)| ≤ 9 * U := fun v' hv' => by
    have h8 := hφ.dist_le_of_norm_eq hd (by linarith) (norm_pos_iff.1 (hv₀ ▸ one_pos))
      (hv'.trans hv₀.symm) (by rw [hv₀, Real.log_one, abs_zero]; linarith)
    rw [hφv] at h8
    have h9 : dist (γ T) (φ v') ≤ 9 * U := h8.trans (by rw [div_le_iff₀ hQn]; linarith)
    have h0 := h.dist_start ⟨ha.le.trans hTI.1, hTI.2⟩
    have h1 := abs_le.1 (abs_dist_sub_le (φ v') (γ T) (γ 0))
    rw [dist_comm (γ T) (γ 0), h0, dist_comm (φ v') (γ T), dist_comm (φ v') (γ 0)] at h1
    refine ⟨h.inTube_of_dist_le hTI (by rw [huT]; linarith) ⟨by linarith, by linarith⟩, ?_⟩
    have h2 : dist (γ T) (γ c) = T - c := by
      rw [h.isometric T ⟨ha.le.trans hTI.1, hTI.2⟩ c ⟨by linarith, by linarith⟩,
        abs_of_nonneg (by linarith)]
    have h3 := abs_dist_sub_le (φ v') (γ T) (γ c)
    rw [h2, dist_comm (φ v') (γ T), dist_comm (φ v') (γ c)] at h3
    exact h3.trans h9
  set T' := dist (γ c) (φ v) with hT'def
  obtain ⟨z, hz, hzT, hzd⟩ : ∃ z, InTube γ u a b z ∧ dist (γ c) z = T' ∧
      U / 7 ≤ dist (γ (c + T')) z := by
    have h7 : 2 * (U / 7) ≤ 1 / (3 * √Qn) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rcases le_or_gt (U / 7) (dist (γ (c + T')) (φ v)) with hle | hle
    · exact ⟨φ v, (hpt v hv).1, rfl, hle⟩
    · refine ⟨φ (-v), (hpt _ (by rw [norm_neg, hv])).1, hveq.symm, ?_⟩
      linarith [dist_triangle_left (φ v) (φ (-v)) (γ (c + T'))]
  have hT'b := abs_le.1 (hpt v hv).2
  rw [← hT'def] at hT'b
  have h1 := le_width_of_ray g hd hO hK hk h hin (c := c) (e := 36 * U) hc hu hz
    (by rw [hzT]; linarith) (by rw [hzT]; linarith) (s := s)
    (by rw [hzT]; exact ⟨hs.1, by linarith [hs.2]⟩)
  rw [hzT] at h1
  have hT'0 : 0 < T' := by linarith
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hT'D : T' ≤ D := by linarith
  have hD0 : 0 < D := by linarith
  have h4 : s / D * Real.exp (-((2 * k * D + √(2 * k)) * D)) * (U / 7) ≤ 38 * u (c + s) := by
    refine le_trans ?_ h1
    gcongr
  calc s * (Real.exp (-((2 * k * D + √(2 * k)) * D)) * U / (266 * D))
      = s / D * Real.exp (-((2 * k * D + √(2 * k)) * D)) * (U / 7) / 38 := by ring
    _ ≤ u (c + s) := by linarith

/-- Near the centre of a neck the width is the radius of the neck and the curvature is less than
twice that at the centre. -/
theorem IsNeck.width_and_scal_near
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {ε Qn l : ℝ} {φ : Space 3 → M} (hφ : IsNeck g ε Qn φ) (hε : 10000 ≤ ε⁻¹ ∧ ε ≤ 1 / 100)
    (hs : ∀ z ∈ shell 3 ε⁻¹, |Global.scal g (φ z) - Qn| ≤ 1 / 100 * Qn) {v : Space 3}
    (hv : ‖v‖ = 1) {γ : ℝ → M} (hφv : φ v = γ l) :
    |neckWidth g γ l * √Qn - 1| ≤ 1 / 100 ∧
      ∀ z, dist (γ l) z ≤ 18 * neckWidth g γ l → Global.scal g z < 2 * Global.scal g (γ l) := by
  have hall : ∀ z, √Qn * dist (γ l) z ≤ 50 → |Global.scal g z - Qn| ≤ 1 / 100 * Qn := fun z hz =>
    hφ.scal_near_of_dist_lt hd (hε.2.trans (by norm_num)) hs hv (by rw [hφv]; linarith [hε.1])
  have h0 := hall (γ l) (by simp)
  have h1 := neckWidth_mul_sqrt_near hφ.scale_pos h0
  refine ⟨h1, fun z hz => ?_⟩
  have h2 := hall z (by
    linarith [mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg Qn), (abs_le.1 h1).2])
  linarith [(abs_le.1 h2).2, (abs_le.1 h0).1, hφ.scale_pos]

/-- A width linear in the distance `3 s / 4`, in units of the width. -/
theorem scaled_of_width {κ η s R : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hR : 0 < R) (hs : 0 ≤ s)
    (h : κ * (3 * s / 4) ≤ 1 / √R) :
    3 * s / 4 * √R ≤ 1 / κ ∧ η * (3 * κ / 4) ^ 2 * s ^ 2 ≤ η / R := by
  have h1 : √R * (κ * (3 * s / 4)) ≤ 1 := by rwa [mul_comm, ← le_div_iff₀ (Real.sqrt_pos.2 hR)]
  refine ⟨by rw [le_div_iff₀ hκ]; linarith, ?_⟩
  rw [le_div_iff₀ hR]
  calc η * (3 * κ / 4) ^ 2 * s ^ 2 * R = η * (√R * (κ * (3 * s / 4))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hR.le]; ring
    _ ≤ η * 1 ^ 2 := by gcongr
    _ = η := by ring

/-- The rate of growth of the width, in units of `1/√Q`. -/
theorem exp_width_le {A Q δ r : ℝ} (hA : 0 < A) (hQ : 0 < Q) (hδ1 : δ ≤ 1)
    (hr : 0 < r) :
    Real.exp (-(2 * A ^ 2 + 2 * A)) / (266 * A * r) ≤
      Real.exp (-((2 * (δ * Q) * (A / √Q) + √(2 * (δ * Q))) * (A / √Q))) * (1 / (r * √Q)) /
        (266 * (A / √Q)) := by
  have hq := Real.sqrt_pos.2 hQ
  have h3 : 2 * (δ * Q) * (A / √Q) + √(2 * (δ * Q)) ≤ (2 * A + 2) * √Q := by
    have h2 : √(2 * (δ * Q)) ≤ 2 * √Q := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 * √Q by positivity), mul_pow, Real.sq_sqrt hQ.le]
      exact Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hδ1 hQ.le])
    have h4 : 2 * (δ * Q) * (A / √Q) = 2 * δ * A * √Q := by
      rw [show 2 * (δ * Q) * (A / √Q) = 2 * δ * A * (Q / √Q) by ring, Real.div_sqrt]
    rw [h4]
    linarith [mul_le_mul_of_nonneg_right hδ1 (by positivity : 0 ≤ 2 * A * √Q)]
  calc Real.exp (-(2 * A ^ 2 + 2 * A)) / (266 * A * r)
      = Real.exp (-((2 * A + 2) * √Q * (A / √Q))) * (1 / (r * √Q)) / (266 * (A / √Q)) := by
        rw [show (2 * A + 2) * √Q * (A / √Q) = 2 * A ^ 2 + 2 * A by field_simp]
        field_simp
    _ ≤ _ := by gcongr

/-- At scales of order `1/√Q` the excess of a curvature `δ Q` is of order `δ`. -/
theorem excess_scale_le {τ Q δ θ : ℝ} {m : ℕ} (hτ : 0 < τ) (hQ : 0 < Q)
    (h : δ ≤ θ / (16 * τ ^ 2 * 4 ^ m)) : 16 * (δ * Q) * (τ / √Q) ^ 2 * 4 ^ m ≤ θ := by
  rw [le_div_iff₀ (by positivity)] at h
  refine le_of_eq_of_le ?_ h
  rw [div_pow, Real.sq_sqrt hQ.le]
  field_simp

/-- The curvature between a point of the spine and a neck beyond it, from the width: `u` is at
least `κ w`, at most `w/500` at the point, and constant near the neck. -/
theorem scal_le_of_width {κ w R R' : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hR' : 0 < R')
    (hu : 1 / √R ≤ w / 500) (hu' : κ * w ≤ 1 / √R') : R' ≤ (1 / (500 * κ)) ^ 2 * R := by
  have hs := Real.sqrt_pos.2 hR
  have hs' := Real.sqrt_pos.2 hR'
  have h1 : 500 * κ * √R' ≤ √R := by
    have h2 : 500 ≤ w * √R := by
      rw [div_le_div_iff₀ hs (by norm_num)] at hu
      linarith
    have h3 : κ * w * √R' ≤ 1 := (le_div_iff₀ hs').1 hu'
    calc 500 * κ * √R' ≤ w * √R * κ * √R' := by gcongr
      _ = κ * w * √R' * √R := by ring
      _ ≤ 1 * √R := mul_le_mul_of_nonneg_right h3 hs.le
      _ = √R := one_mul _
  have h4 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt hR.le, Real.sq_sqrt hR'.le] at h4
  rw [one_div_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- A segment is a `C¹` path of length at most the distance of its ends. -/
theorem exists_path_of_isSeg [ProperSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {σ : ℝ → M} {x z : M} (hσ : IsSeg σ x z) :
    ∃ c : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 c (Icc 0 1) ∧ EqOn c σ (Icc 0 1) ∧
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
       Manifold.pathELength (𝓡 3) c 0 1) ≤ ENNReal.ofReal (dist x z) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨c, hc, hgeo⟩ := exists_geodesic_of_isSeg g hd hσ
  have hv : ∀ v ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) (𝓡 3) 1 c v ∧
      g.inner (c v) (mfderiv 𝓘(ℝ) (𝓡 3) c v 1) (mfderiv 𝓘(ℝ) (𝓡 3) c v 1) = dist x z ^ 2 :=
    fun v hv => by
      obtain ⟨⟨e, he, J, hvJ, hm, hJ⟩, hspeed⟩ := hgeo v hv
      exact ⟨(inner_velocity_eq g he hm hJ hvJ).1,
        (inner_velocity_eq g he hm hJ hvJ).2.trans (hspeed e he (hm hvJ))⟩
  refine ⟨c, fun v hv' => (hv v hv').1.contMDiffWithinAt, hc, ?_⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  refine (MeasureTheory.setLIntegral_mono' measurableSet_Icc
    (g := fun _ => ENNReal.ofReal (dist x z)) fun v hv' => ?_).trans (by simp)
  exact (enorm_tangentSpace_eq g _).trans_le
    (le_of_eq (by rw [(hv v hv').2, Real.sqrt_sq dist_nonneg]))

/-- The curvature along the spine from `γ l` to the centre `γ T` of a neck, where the width is at
least linear in the distance from `γ c` on the way. -/
theorem scal_le_back {γ : ℝ → M} {a b : ℝ} (h : IsSpine γ (neckWidth g γ) a b) {κ c T l : ℝ}
    (hκ : 0 < κ) (hT : T ∈ Icc a b) (hl : a ≤ l) (hcl : 2 * c ≤ l)
    (hwidth : ∀ w ∈ Icc c (T - c - 9 * neckWidth g γ T), κ * w ≤ neckWidth g γ (c + w))
    (hRT : Global.scal g (γ T) ≤ 4 * Global.scal g (γ l))
    (hpos : ∀ m ∈ Icc a b, 0 < Global.scal g (γ m)) {m : ℝ} (hm : m ∈ Icc l T) :
    Global.scal g (γ m) ≤ max 5 ((1 / (500 * κ)) ^ 2) * Global.scal g (γ l) := by
  have hlI : l ∈ Icc a b := ⟨hl, hm.1.trans (hm.2.trans hT.2)⟩
  have hmI : m ∈ Icc a b := ⟨hl.trans hm.1, hm.2.trans hT.2⟩
  have hRl := hpos l hlI
  have hRm := hpos m hmI
  have hl0 : 0 < l := h.pos.trans_le hl
  have hU := h.width_pos T hT
  rcases le_or_gt m (T - 9 * neckWidth g γ T) with hm9 | hm9
  · refine (scal_le_of_width hκ (w := m - c) hRl hRm ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hRl.le)
    · change neckWidth g γ l ≤ _
      linarith [h.width_le l hlI, hm.1]
    · have h1 := hwidth (m - c) ⟨by linarith [hm.1], by linarith⟩
      rwa [add_sub_cancel] at h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hRl.le)
    have h1 := (abs_le.1 (h.width_near T hT m hmI
      (by rw [abs_of_nonneg (by linarith [hm.2])]; linarith))).1
    have hRT0 := hpos T hT
    have h2 : 19 / 20 * (1 / √(Global.scal g (γ T))) ≤ 1 / √(Global.scal g (γ m)) := by
      change 19 / 20 * neckWidth g γ T ≤ neckWidth g γ m
      linarith
    rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 hRT0) (Real.sqrt_pos.2 hRm), one_mul] at h2
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, Real.sq_sqrt hRm.le, Real.sq_sqrt hRT0.le] at h3
    linarith

/-- The part of a minimal segment `γ` from `γ L` back to `γ l` is a `C¹` path of length `L - l`. -/
theorem exists_path_back [ProperSpace M]
    (hd : letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y))
    {γ : ℝ → M} {l L : ℝ} (hl : l ≤ L)
    (hγ : ∀ s ∈ Icc l L, ∀ t ∈ Icc l L, dist (γ s) (γ t) = |s - t|) :
    ∃ c : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 c (Icc 0 1) ∧ c 0 = γ L ∧ c 1 = γ l ∧
      (∀ v ∈ Icc (0 : ℝ) 1, c v ∈ γ '' Icc l L) ∧
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
       Manifold.pathELength (𝓡 3) c 0 1) ≤ ENNReal.ofReal (L - l) := by
  have hm : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → L - v * (L - l) ∈ Icc l L := fun {v} hv =>
    ⟨by linarith [mul_le_of_le_one_left (sub_nonneg.2 hl) hv.2],
      by linarith [mul_nonneg hv.1 (sub_nonneg.2 hl)]⟩
  have hLl : dist (γ L) (γ l) = L - l := by
    rw [hγ L ⟨hl, le_rfl⟩ l ⟨le_rfl, hl⟩, abs_of_nonneg (sub_nonneg.2 hl)]
  have hP : IsSeg (fun v => γ (L - v * (L - l))) (γ L) (γ l) := ⟨by simp, by simp,
    fun v hv v' hv' => by
      rw [hγ _ (hm hv) _ (hm hv'), hLl,
        show L - v * (L - l) - (L - v' * (L - l)) = (v' - v) * (L - l) by ring,
        abs_mul, abs_sub_comm v' v, abs_of_nonneg (sub_nonneg.2 hl)]⟩
  obtain ⟨c, hc, hcP, hlen⟩ := exists_path_of_isSeg hd hP
  exact ⟨c, hc, (hcP ⟨le_rfl, zero_le_one⟩).trans hP.1, (hcP ⟨zero_le_one, le_rfl⟩).trans hP.2.1,
    fun v hv => ⟨_, hm hv, (hcP hv).symm⟩, hLl ▸ hlen⟩

/-- **A nearly conical neck.** -/
theorem exists_conical_point :
    ∃ ε₀ > 0, ∀ ε C : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → ∃ d > (0 : ℝ), ∀ A : ℝ, ∃ Λ : ℝ, ∀ K' : ℝ,
      ∃ Λ' ≥ (1 : ℝ), ∀ η > 0, ∃ K ≥ 1, ∃ δ > 0, ∀ {M : Type u} [MetricSpace M] [ProperSpace M]
        [PreconnectedSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
        {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)},
        (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
          ∀ x y : M, Manifold.riemannianEDist (𝓡 3) x y = ENNReal.ofReal (dist x y)) →
        ∀ {x : M} {Q : ℝ}, 0 < Q → Global.scal g x ≤ Q →
        (∀ z, dist x z < (A - d) / √Q → Global.scal g z ≤ K' * Q) →
        (∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, dist x (e.symm y) < (A + 1) / √Q →
          Global.scal g (e.symm y) ≤ K * Q → ∀ u v : Space 3, LinearIndependent ℝ ![u, v] →
            -(δ * Q) ≤ sectionalCurvature (chartMetric g.inner e) y u v) →
        (∀ z, dist x z < (A + 1) / √Q → Q ≤ Global.scal g z → Global.scal g z ≤ K * Q →
          IsCanonicalAt g ε C z) →
        ∀ {w : M}, dist x w < A / √Q → K * Q < Global.scal g w →
          ∃ z p : M, IsNeckCentre g (2 * ε) z ∧ Q ≤ Global.scal g z ∧
            Λ' * Global.scal g z ≤ K * Q ∧
            (∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = z ∧
              (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
               Manifold.pathELength (𝓡 3) γ 0 1) < ENNReal.ofReal ((A + 1) / √Q) ∧
              ∀ v ∈ Icc (0 : ℝ) 1, Global.scal g (γ v) ≤ Λ' * Global.scal g z) ∧
            dist p z * √(Global.scal g z) ≤ Λ ∧
            ∀ x₁ ∈ Metric.ball z (1 / √(Global.scal g z)),
            ∀ w₁ ∈ Metric.ball z (1 / √(Global.scal g z)),
            ∀ b ∈ Metric.ball z (1 / √(Global.scal g z)),
              dist x₁ b + dist b w₁ = dist x₁ w₁ →
              |dist x₁ w₁ * dist p b ^ 2 - dist b w₁ * dist p x₁ ^ 2 -
                  dist x₁ b * dist p w₁ ^ 2 + dist x₁ b * dist b w₁ * dist x₁ w₁| ≤
                η / Global.scal g z * dist x₁ w₁ := by
  obtain ⟨ε₀, hε₀, hwin⟩ := exists_isSpine.{u}
  refine ⟨min ε₀ (1 / 20000), lt_min hε₀ (by norm_num), fun ε C hε hεε' hC => ?_⟩
  have hεε : ε ≤ ε₀ := hεε'.trans (min_le_left _ _)
  have hε5 : ε ≤ 1 / 20000 := hεε'.trans (min_le_right _ _)
  have hεW : (10000 : ℝ) ≤ (2 * ε)⁻¹ ∧ 2 * ε ≤ 1 / 100 := by
    refine ⟨?_, by linarith⟩
    rw [le_inv_comm₀ (by norm_num) (by linarith)]
    linarith
  set Θ : ℝ := 400 * C ^ 2 with hΘdef
  have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC
  have hΘ : 400 ≤ Θ := by linarith
  obtain ⟨c, hc1, K₀, hwinK⟩ := hwin ε C Θ hε hεε hC (by linarith)
  refine ⟨500 / √(4 * Θ), by positivity, fun A => ?_⟩
  set A' := |A| + 1
  have hA' : 0 < A' := by positivity
  set κ := Real.exp (-(2 * A' ^ 2 + 2 * A')) / (266 * A' * √(4 * Θ)) with hκdef
  have hκ : 0 < κ := by positivity
  refine ⟨1 / κ, fun K' => ?_⟩
  set Λ' := max (max 5 ((1 / (500 * κ)) ^ 2)) K'
  have hΛ5 : 5 ≤ Λ' := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨Λ', by linarith, fun η hη => ?_⟩
  set ηs := η * (3 * κ / 4) ^ 2
  obtain ⟨m, θ, hθ, hscale⟩ := exists_spine_scale.{u} (η := ηs) (by positivity)
  set τ₀ := 50 / √(4 * Θ)
  have hτ₀ : 0 < τ₀ := by positivity
  set δ := min 1 (θ / (16 * τ₀ ^ 2 * 4 ^ m)) with hδdef
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  set K₁ := max (max K₀ 2) ((32 * c * 2 ^ m / τ₀) ^ 2)
  have hK₁2 : 2 ≤ K₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hK₁ : 2 * K₁ ≤ 2 * Λ' * K₁ := by
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ Λ' by linarith) (show 0 ≤ K₁ by linarith)]
  refine ⟨2 * Λ' * K₁, by linarith, δ, hδ,
    fun {M} _ _ _ _ _ {g} hd {x Q} hQ hx hprev hsec hcn {w} hw hRw => ?_⟩
  have hKQ := mul_le_mul_of_nonneg_right hK₁ hQ.le
  set q := √Q
  have hq : 0 < q := Real.sqrt_pos.2 hQ
  have hK₁Q : Q < K₁ * Q := lt_mul_of_one_lt_left hQ (by linarith)
  obtain ⟨σ, hσ⟩ := exists_isSeg g hd x w
  obtain ⟨γ, L, hL0, hLw, hγL, hγ0, hγ, hγR⟩ :=
    exists_segment_first (g := g) hσ (lev := K₁ * Q) (by linarith) (by linarith)
  have hA : 0 ≤ A := by
    by_contra hA
    linarith [dist_nonneg (x := x) (y := w), div_neg_of_neg_of_pos (not_le.1 hA) hq]
  have hAA : A' = A + 1 := by simp only [A', abs_of_nonneg hA]
  have hxγ : ∀ t ∈ Icc 0 L, dist x (γ t) = L - t := fun t ht => by
    rw [← hγL, dist_comm, hγ t ht L ⟨hL0, le_rfl⟩, abs_of_nonpos (by linarith [ht.2]), neg_sub]
  have hA1 : A / q + 1 / q = (A + 1) / q := (add_div _ _ _).symm
  obtain ⟨T, b, hT, hb, hT500, hRT, hbT, hspine, hneck⟩ :=
    hwinK hd hQ ((le_max_left _ _).trans (le_max_left _ _)) hL0 hγ hγ0 (hγL.symm ▸ hx)
      fun t ht hRt => hcn _ (by
        rw [hxγ t ht]
        linarith [ht.1, div_pos one_pos hq]) hRt ((hγR t ht).trans (by linarith))
  set u := neckWidth g γ with hudef
  set a := c / √(K₁ * Q) with hadef
  have ha := hspine.pos
  have hqΘ : ∀ s : ℝ, 0 ≤ s → √(s * Q) = √s * q := fun s hs => Real.sqrt_mul hs Q
  have h2Θ : √(4 * Θ) = 2 * √Θ := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hΘ20 : 20 ≤ √Θ := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsΘ : 0 < √(4 * Θ) := by linarith
  set U := 1 / (√(4 * Θ) * q) with hUdef
  have hU : 0 < U := by positivity
  have hU500 : 500 / √(4 * Θ * Q) = 500 * U := by rw [hqΘ _ (by linarith), hUdef]; ring
  rw [hU500] at hT500 hbT
  -- the tube is within reach
  have huU : ∀ l ∈ Icc a b, 18 * u l ≤ 36 * U := fun l hl => by
    have h1 := Real.sqrt_le_sqrt (hneck l ⟨ha.le.trans hl.1, hl.2⟩).1
    rw [hqΘ _ (by linarith)] at h1
    calc 18 * u l ≤ 18 * (1 / (√Θ * q)) := by
          rw [hudef, neckWidth]; gcongr
      _ = 36 * U := by rw [hUdef, h2Θ]; ring
  have h36 : 36 * U < 1 / q := by
    rw [hUdef, h2Θ, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) hq]
    linarith [mul_le_mul_of_nonneg_right hΘ20 hq.le]
  have hnear : ∀ l ∈ Icc a b, ∃ (Qn : ℝ) (φ : Space 3 → M) (v : Space 3),
      IsNeck g (2 * ε) Qn φ ∧ ‖v‖ = 1 ∧ φ v = γ l ∧ |u l * √Qn - 1| ≤ 1 / 100 ∧
      ∀ z, dist (γ l) z ≤ 18 * u l → Global.scal g z < 2 * Global.scal g (γ l) := fun l hl => by
    obtain ⟨Qn, φ, v, hφ, hv, hφv, hs, -, -⟩ := (hneck l ⟨ha.le.trans hl.1, hl.2⟩).2 hl.1
    obtain ⟨h1, h2⟩ := hφ.width_and_scal_near hd hεW hs hv hφv
    exact ⟨Qn, φ, v, hφ, hv, hφv, h1, h2⟩
  set O := {z | dist x z < (A + 1) / q ∧ Global.scal g z < 2 * K₁ * Q} with hOdef
  have hO : IsOpen O := (isOpen_lt (continuous_const.dist continuous_id) continuous_const).inter
    (isOpen_lt (Global.contMDiff_scal g).continuous continuous_const)
  have hin : ∀ z, InTube γ u a b z → z ∈ O := fun z hz => by
    set l := dist (γ 0) z
    obtain ⟨Qn, φ, v, -, -, -, -, hall⟩ := hnear l hz.1
    have hlL : l ∈ Icc 0 L := ⟨dist_nonneg, hz.1.2.trans hb.2⟩
    refine ⟨?_, ?_⟩
    · calc dist x z ≤ dist x (γ l) + dist (γ l) z := dist_triangle _ _ _
        _ ≤ L + 36 * U := by
          rw [hxγ l hlL, dist_comm (γ l)]
          linarith [hz.2, huU l hz.1, hlL.1]
        _ < A / q + 1 / q := by linarith
        _ = (A + 1) / q := hA1
    · linarith [hall z (by rw [dist_comm]; exact hz.2), hγR l hlL]
  have hK : ∀ e ∈ atlas (Space 3) M, ∀ y ∈ e.target, e.symm y ∈ O → ∀ u v : Space 3,
      LinearIndependent ℝ ![u, v] →
        -(δ * Q) ≤ sectionalCurvature (chartMetric g.inner e) y u v :=
    fun e he y hy hyO => hsec e he y hy hyO.1 (hyO.2.le.trans hKQ)
  -- the scales
  set t := τ₀ / q with htdef
  have ht : 0 < t := div_pos hτ₀ hq
  have htU : t ≤ 50 * U := by
    rw [htdef, hUdef, show 50 * (1 / (√(4 * Θ) * q)) = 50 / √(4 * Θ) / q by ring]
  have hρ : 32 * a ≤ t / 2 ^ m := by
    have h1 : 32 * c * 2 ^ m / τ₀ ≤ √K₁ := Real.le_sqrt_of_sq_le (le_max_right _ _)
    rw [hadef, htdef, hqΘ _ (by linarith)]
    rw [div_le_iff₀ hτ₀] at h1
    rw [show 32 * (c / (√K₁ * q)) = 32 * c / (√K₁ * q) by ring, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc 32 * c * (q * 2 ^ m) = 32 * c * 2 ^ m * q := by ring
      _ ≤ √K₁ * τ₀ * q := mul_le_mul_of_nonneg_right h1 hq.le
      _ = τ₀ * (√K₁ * q) := by ring
  have hρt : t / 2 ^ m ≤ t := div_le_self ht.le (one_le_pow₀ one_le_two)
  set c₁ := 8 * a with hc₁
  -- two points at the parameter `T`
  have haT : a ≤ T - 9 * U := by linarith
  have hTI : T ∈ Icc a b := ⟨by linarith, by linarith⟩
  obtain ⟨Qn, φ, v₀, hφ, hv₀, hφv, hun, -⟩ := hnear T hTI
  have huT : u T = U := by
    rw [hudef, neckWidth, hRT, hqΘ _ (by linarith)]
  rw [huT] at hun
  have hwidth : ∀ s ∈ Icc c₁ (T - c₁ - 9 * U), κ * s ≤ u (c₁ + s) := by
    intro s hs
    have hD : T + 9 * U ≤ A' / q := by
      rw [hAA, ← hA1]
      linarith [hT.2]
    refine le_trans ?_
      (le_width_of_neck hd hO hK (mul_pos hδ hQ) hspine hin hφ hεW.2 hv₀ hφv huT hun huU
        (c := c₁) (by linarith) (by linarith) hbT hD s hs)
    rw [mul_comm κ]
    exact mul_le_mul_of_nonneg_left
      (exp_width_le hA' hQ (min_le_left _ _) hsΘ) (by linarith [hs.1])
  have hkt : 16 * (δ * Q) * t ^ 2 * 4 ^ m ≤ θ :=
    excess_scale_le hτ₀ hQ (min_le_right _ _)
  obtain ⟨s, hs, hlaw⟩ := hscale hd hO (mul_pos hδ hQ).le hK hspine hin
    (fun l hl => by
      obtain ⟨Q', φ', v', h1, h2, h3, h4, -⟩ := hnear l hl
      exact ⟨2 * ε, Q', φ', v', h1, by linarith [hεW.2], by linarith [hεW.1], h2, h3, h4⟩)
    (c := c₁) (t := t) le_rfl (by linarith) (by linarith) hkt
  set l := c₁ + 3 * s / 4 with hldef
  have hlI : l ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlL : l ∈ Icc 0 L := ⟨ha.le.trans hlI.1, hlI.2.trans hb.2⟩
  set R := Global.scal g (γ l) with hRdef
  have hRge : Θ * Q ≤ R := (hneck l ⟨hlL.1, hlI.2⟩).1
  have hΘQ : 400 * Q ≤ Θ * Q := mul_le_mul_of_nonneg_right hΘ hQ.le
  have hR0 : 0 < R := by linarith
  have hul : u l = 1 / √R := rfl
  have hdist : dist (γ c₁) (γ l) = 3 * s / 4 := by
    rw [hspine.isometric c₁ ⟨by linarith, by linarith⟩ l ⟨hlL.1, hlI.2⟩,
      abs_of_nonpos (by linarith [hs.1])]
    ring
  have hκs : κ * (3 * s / 4) ≤ 1 / √R := hwidth _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hRle : Λ' * R ≤ 2 * Λ' * K₁ * Q :=
    (mul_le_mul_of_nonneg_left (hγR l hlL) (by linarith)).trans
      (by linarith [mul_nonneg (show 0 ≤ Λ' by linarith) (show 0 ≤ K₁ * Q by linarith)])
  -- the curvature on the segment back to `x`
  have hback : ∀ m ∈ Icc l L, Global.scal g (γ m) ≤ Λ' * R := fun m hm => by
    rcases le_or_gt T m with hTm | hTm
    · have h500 : 500 / √(4 * Θ) / q = 500 * U := by rw [hUdef]; ring
      refine (hprev _ ?_).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
      rw [hxγ m ⟨hlL.1.trans hm.1, hm.2⟩, sub_div, h500]
      linarith
    · exact (scal_le_back hspine hκ hTI hlI.1 (c := c₁) (by linarith [hs.1]) (by rw [show neckWidth g γ T = U from huT]; exact hwidth)
        (by rw [hRT]; linarith) (fun m' hm' => (mul_pos (by linarith) hQ).trans_le
          (hneck m' ⟨ha.le.trans hm'.1, hm'.2⟩).1) ⟨hm.1, hTm.le⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hR0.le)
  obtain ⟨σ', hσ', hσ'0, hσ'1, hσ'mem, hσ'len⟩ := exists_path_back hd hlL.2 fun s hs t ht =>
    hγ s ⟨hlL.1.trans hs.1, hs.2⟩ t ⟨hlL.1.trans ht.1, ht.2⟩
  refine ⟨γ l, γ c₁, ?_, by linarith, hRle, ⟨σ', hσ', hσ'0.trans hγL, hσ'1, ?_, fun v hv => ?_⟩,
    ?_, fun x₁ hx₁ w₁ hw₁ b₁ hb₁ hsum => ?_⟩
  · obtain ⟨Q', φ', v', h1, h2, h3, -⟩ := hnear l hlI
    exact ⟨Q', φ', h1, v', h2, h3⟩
  · refine hσ'len.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    linarith [hlL.1, div_pos one_pos hq]
  · obtain ⟨m, hm, hme⟩ := hσ'mem v hv
    exact hme ▸ hback m hm
  · rw [hdist]
    exact (scaled_of_width hκ hη hR0 (by linarith [hs.1]) hκs).1
  · exact (hlaw x₁ hx₁ w₁ hw₁ b₁ hb₁ hsum).trans (mul_le_mul_of_nonneg_right
      (scaled_of_width hκ hη hR0 (by linarith [hs.1]) hκs).2 dist_nonneg)

end Riemannian.Surgery
