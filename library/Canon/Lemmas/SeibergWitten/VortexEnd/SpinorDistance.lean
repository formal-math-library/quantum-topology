/-
The spinors of approximate solutions along a surface bound the distance from the surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SmallSpinor
import Canon.Lemmas.SeibergWitten.VortexEnd.StartLength
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceDistance
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# The distance from a surface and the spinor

Consider approximate solutions of the Seiberg-Witten equations along a surface that may end on the
zeros of a field. Away from these zeros and from the closed orbits the spinor at a point is of the
size `ρ² d` or `ρ`, where `d` is the distance of the point from the surface.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_min_le_norm_spinor`
-/

open Complex Filter Manifold SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.ZeroLine Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {F : Y → Fin 3 → ℝ} (Z : FlatChart he u F)

/-- Near a point of the flat coordinates off the zeros of the spinor. -/
private theorem FlatChart.exists_mul_le_norm_spinor {p₀ : ℝ × ℂ} (hp₀ : p₀ ∈ Z.region)
    (h0 : p₀.2 ≠ 0 ∨ Z.length p₀.1 < 0) : ∃ c > 0, ∀ᶠ p in 𝓝 p₀, ∀ {ρ ε : ℝ} {g : ℝ → ℂ → ℝ}
      {A φ : ℝ → Y → ℍ[ℝ]}, 1 ≤ ρ → ε ≤ 1 / 32 →
      IsNearSlices he u Z.line Z.side Z.spin Z.turn Z.region Z.toFun (1 / 2) ε (ρ ^ 2 * Z.rate)
        (fun t => ρ ^ 2 * Z.length t) g A φ → ∀ t, c * ρ ≤ ‖φ t (Z.toFun p)‖ := by
  have hr := norm_pos_iff.2 Z.isFlatLine.rate_ne_zero
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ᶠ p : ℝ × ℂ in 𝓝 p₀, δ < ‖Z.rate‖ * ‖p.2‖ ∨
      Z.length p.1 < -δ := by
    rcases h0 with h0 | h0
    · have h1 := mul_pos hr (norm_pos_iff.2 h0)
      refine ⟨_, half_pos h1, ?_⟩
      filter_upwards [(continuous_const.mul continuous_snd.norm).continuousAt.eventually
        (lt_mem_nhds (half_lt_self h1))] with p hp using .inl hp
    · refine ⟨-(Z.length p₀.1 / 2), by linarith, ?_⟩
      filter_upwards [(Z.isFlatLine.contDiff.continuous.comp continuous_fst).continuousAt.eventually
        (gt_mem_nhds (by linarith : Z.length p₀.1 < Z.length p₀.1 / 2))] with p hp
      exact .inr (by simpa using hp)
  refine ⟨√(δ / 2), by positivity, ?_⟩
  filter_upwards [h1, Z.isOpen_region.mem_nhds hp₀] with p hp hpZ ρ ε g A φ hρ hε h t
  have hρ0 : 0 < ρ := by linarith
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  refine le_trans ?_ (h.le_norm_sq hε t hpZ)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  rcases hp with hp | hp
  · have h2 : ‖profileSection (g p.1) p.2‖ * ‖betaSection (ρ ^ 2 * Z.rate) (g p.1) p.2‖ =
        ρ ^ 2 * (‖Z.rate‖ * ‖p.2‖) := by
      rw [profileSection, betaSection, ← norm_mul, mul_mul_mul_comm, ← ofReal_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, ofReal_one, mul_one, norm_mul, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg hρ0.le]
      ring
    have h3 := mul_lt_mul_of_pos_left hp (pow_pos hρ0 2)
    have h4 := sq_nonneg (‖profileSection (g p.1) p.2‖ -
      ‖betaSection (ρ ^ 2 * Z.rate) (g p.1) p.2‖)
    nlinarith
  · have h2 := (h.isPotential p.1).neg_le_norm_betaSection_sq one_half_pos h.rate_ne_zero
      (mul_neg_of_pos_of_neg (pow_pos hρ0 2) (by linarith)) p.2
    have h3 := mul_lt_mul_of_pos_left hp (pow_pos hρ0 2)
    nlinarith [sq_nonneg ‖profileSection (g p.1) p.2‖]

/-- Near a point of a line on which the field has the direction of the line. -/
private theorem FlatChart.exists_min_le_norm_spinor {s : ℝ} (hs : (s, 0) ∈ Z.region)
    (hs0 : 0 < Z.length s) : ∃ c > 0, ∀ᶠ p in 𝓝 (s, (0 : ℂ)), ∀ {ρ ε : ℝ} {g : ℝ → ℂ → ℝ}
      {A φ : ℝ → Y → ℍ[ℝ]}, 1 ≤ ρ → ε ≤ 1 / 32 →
      IsNearSlices he u Z.line Z.side Z.spin Z.turn Z.region Z.toFun (1 / 2) ε (ρ ^ 2 * Z.rate)
        (fun t => ρ ^ 2 * Z.length t) g A φ → ∀ t,
          c * (ρ * min 1 (ρ * ‖p.2‖)) ≤ ‖φ t (Z.toFun p)‖ := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Z.length s / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  refine ⟨√(δ ^ 2 / (4 * (8 + δ))), by positivity, ?_⟩
  have h0 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, 0), δ < Z.length p.1 :=
    (Z.isFlatLine.contDiff.continuous.comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (by simpa [hδ] using hs0))
  filter_upwards [Z.isOpen_region.mem_nhds hs, h0] with p hpZ hp ρ ε g A φ hρ hε h t
  have hρ0 : 0 < ρ := by linarith
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  refine le_trans ?_ (h.le_norm_sq hε t hpZ)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hl : 0 < Z.length p.1 := hδ0.trans hp
  have h1 := (le_growth _ _ _).trans ((div_le_iff₀ (by positivity)).1
    ((h.isPotential p.1).le_exp one_half_pos h.rate_ne_zero (by positivity) p.2))
  have h2 : ‖profileSection (g p.1) p.2‖ ^ 2 = ‖p.2‖ ^ 2 * Real.exp (2 * g p.1 p.2) := by
    rw [profileSection, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul, Nat.cast_two]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (2 * g p.1 p.2) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ρ * ‖p.2‖ := ⟨_, rfl⟩
  rw [h2, ← hE, ← hx]
  rw [← hE] at h1
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hx0 : 0 ≤ x := hx ▸ by positivity
  obtain ⟨y, hy0, hy1, hyx, hy⟩ : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ y ≤ x ∧ y = min 1 x :=
    ⟨_, by positivity, min_le_left _ _, min_le_right _ _, rfl⟩
  rw [← hy]
  generalize Z.length p.1 = l at *
  have h3 : (ρ ^ 2 * l) ^ 2 ≤ 2 * E * (8 + l * x ^ 2) := by
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ρ ^ 2 * l)
    rw [← sq] at h3
    refine h3.trans_eq ?_
    rw [hx]
    field_simp
    ring
  have h4 : δ ^ 2 * y ^ 2 * (8 + l * x ^ 2) ≤ (8 + δ) * (l ^ 2 * x ^ 2) := by
    have h4 : δ ^ 2 * y ^ 2 ≤ l ^ 2 * x ^ 2 := by gcongr
    have h5 : δ * y ^ 2 ≤ l := (mul_le_of_le_one_right hδ0.le (pow_le_one₀ hy0 hy1)).trans hp.le
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ δ * (l * x ^ 2))
    linarith
  have h5 : δ ^ 2 * (ρ * y) ^ 2 ≤ 2 * (8 + δ) * (‖p.2‖ ^ 2 * E) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 8 + l * x ^ 2)
    calc δ ^ 2 * (ρ * y) ^ 2 * (8 + l * x ^ 2)
      _ = ρ ^ 2 * (δ ^ 2 * y ^ 2 * (8 + l * x ^ 2)) := by ring
      _ ≤ ρ ^ 2 * ((8 + δ) * (l ^ 2 * x ^ 2)) := by gcongr
      _ = (8 + δ) * ‖p.2‖ ^ 2 * (ρ ^ 2 * l) ^ 2 := by rw [hx]; ring
      _ ≤ (8 + δ) * ‖p.2‖ ^ 2 * (2 * E * (8 + l * x ^ 2)) := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h6 : 0 ≤ (8 + δ) * ‖betaSection (ρ ^ 2 * Z.rate) (g p.1) p.2‖ ^ 2 := by positivity
  have h7 : 0 ≤ (8 + δ) * (‖p.2‖ ^ 2 * E) := by positivity
  linarith

/-- Spinors and distances in terms of another size `D`. -/
private theorem div_mul_min_le {c L ρ D x φ : ℝ} (hc : 0 < c) (hL : 1 ≤ L) (hρ : 1 ≤ ρ)
    (h : x ≤ L * D ∨ 1 ≤ L * D) (hφ : c * (ρ * min 1 (ρ * D)) ≤ φ) :
    c / L * min ρ (ρ ^ 2 * x) ≤ φ := by
  have hL0 : 0 < L := by linarith
  refine le_trans ?_ hφ
  rw [div_mul_eq_mul_div, div_le_iff₀ hL0, mul_assoc]
  gcongr
  rcases le_total 1 (ρ * D) with h1 | h1
  · rw [min_eq_left h1, mul_one]
    exact (min_le_left _ _).trans (le_mul_of_one_le_right (by linarith) hL)
  rw [min_eq_right h1]
  rcases h with h | h
  · refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left h (sq_nonneg ρ)).trans_eq ?_)
    ring
  · refine (min_le_left _ _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hρ h) (by linarith : 0 ≤ ρ)
    linarith

variable [T2Space Y] [CompactSpace Y] {J ι : Type*} [Finite ι] {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ}
  {V : Set Y} {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ}
  {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ₀ : ℝ → Y → ℍ[ℝ]}

/-- **The spinor of the start** is not smaller than the distance from the surface, up to factors. -/
theorem StillSet.HasSurface.exists_min_le_norm_spinor
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ₀) {f : ℂ → ℝ} (hf : IsProfile (1 / 2) f) {n : ℕ}
    {κ : Y → EuclideanSpace ℝ (Fin n)} (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ κ)
    (hS : (N.surface V Z).Nonempty) :
    ∃ S₀ : ℝ, ∀ {S l r ε ε' K d : ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y}
      {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]},
      let Ω := simpleRegion T k m m' (S + l) r (1 / 2) \ {p | p.2 ∈ interior N.carrier}
      S₀ ≤ S → 0 < l → 0 < r → (∀ i, 2 * r ≤ (T i).radius) → ε ≤ 1 / 32 → ε' ≤ 1 →
      IsCurveSetting he u v Ω σ P B d foot R → IsPositiveMultiple Ω ε' σ₀ σ →
      ∀ A, IsCompact A → A ⊆ N.offZeros T → ∃ c ρ₀ : ℝ, 0 < c ∧ ∀ ρ, ρ₀ ≤ ρ →
        ∀ B' φ : ℝ → Y → ℍ[ℝ],
          IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r 1 ε ε' K f σ P B a a' B' φ →
          ∀ t, ∀ y ∈ A, ∃ q ∈ N.surface V Z,
            c * min ρ (ρ ^ 2 * dist (t, κ y) (q.1, κ q.2)) ≤ ‖φ t y‖ + c⁻¹ := by
  by_cases hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1
  swap
  · exact ⟨0, fun _ _ _ _ _ _ hR => absurd (fun y =>
      dotProduct_direction_self he u (hR.field_ne_zero y)) hn1⟩
  obtain ⟨S₀, hS₀⟩ := h.exists_min_le_norm_add_one hn1 one_half_pos hf
  refine ⟨S₀, fun {S l r ε ε' K d σ P B foot R} => ?_⟩
  intro Ω hS' hl hr0 hr hε hε' hR hp A hA hAN
  obtain ⟨q₀, hq₀⟩ := hS
  let Q (U : Set Y) : Prop := ∃ c > 0, ∀ᶠ ρ in atTop, ∀ B' φ : ℝ → Y → ℍ[ℝ],
    IsSurfaceStart N v μ T k m m' ν (1 / 2) ρ S l r 1 ε ε' K f σ P B a a' B' φ →
      ∀ t, ∀ y ∈ U, ∃ q ∈ N.surface V Z,
        c * min ρ (ρ ^ 2 * dist (t, κ y) (q.1, κ q.2)) ≤ ‖φ t y‖ + 1
  have hQ : Q A := by
    refine hA.induction_on ⟨1, one_pos, .of_forall fun ρ B' φ _ t y hy => hy.elim⟩
      (fun U U' hU ⟨c, hc, h⟩ => ⟨c, hc, h.mono fun ρ h B' φ hst t y hy => h B' φ hst t y (hU hy)⟩)
      (fun U U' ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => ⟨min c c', lt_min hc hc', ?_⟩) fun y hy => ?_
    · filter_upwards [h, h', eventually_ge_atTop 0] with ρ h h' hρ B' φ hst t y hy
      rcases hy with hy | hy
      · obtain ⟨q, hq, h⟩ := h B' φ hst t y hy
        refine ⟨q, hq, le_trans ?_ h⟩
        gcongr
        exact min_le_left _ _
      · obtain ⟨q, hq, h⟩ := h' B' φ hst t y hy
        refine ⟨q, hq, le_trans ?_ h⟩
        gcongr
        exact min_le_right _ _
    · suffices h1 : ∃ U ∈ 𝓝 y, Q U by
        obtain ⟨U, hU, hQ⟩ := h1
        exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hQ⟩
      have hyN := hAN hy
      by_cases hyc : y ∈ N.carrier
      · obtain hyc | hyj := N.carrier_subset hyc
        · -- the core
          have h0 := N.eventually_vacuum.self_of_nhdsSet
          obtain ⟨c, hc, h1⟩ := N.isCompact_core.exists_forall_le' (a := 0)
            (fun z hz => (h0 z hz).2.1.continuousAt.norm.continuousWithinAt)
            fun z hz => norm_pos_iff.2 (h0 z hz).2.2.1
          refine ⟨N.core, mem_interior_iff_mem_nhds.1 hyc, c, hc, ?_⟩
          filter_upwards [eventually_ge_atTop 0] with ρ hρ B' φ hst t z hz
          refine ⟨q₀, hq₀, ?_⟩
          have h2 := norm_le_norm_add_norm_sub (φ t z) ((ρ * √(2 * (1 / 2))) • N.vacuum z)
          rw [norm_smul, mul_one_div_cancel two_ne_zero, Real.sqrt_one, mul_one,
            Real.norm_of_nonneg hρ] at h2
          have h3 := (hst.norm_sub_vacuum_le t z hz).2
          rw [mul_one_div_cancel two_ne_zero, Real.sqrt_one, mul_one] at h3
          calc _ ≤ ‖N.vacuum z‖ * ρ := by
                gcongr
                exacts [h1 z hz, min_le_left _ _]
            _ ≤ _ := by linarith
        · -- the flat coordinates
          obtain ⟨j, p₀, hp₀, rfl⟩ := mem_iUnion.1 hyj
          have hp₀' := (N.chart j).closure_subset (subset_closure hp₀)
          have hj := (N.chart j).isFlatLine
          have hmap := (hj.isFlatRegion.isLocalDiffeomorphAt (he := he) hp₀').map_nhds_eq'
          by_cases h0 : p₀.2 ≠ 0 ∨ (N.chart j).length p₀.1 < 0
          · obtain ⟨c, hc, h1⟩ := (N.chart j).exists_mul_le_norm_spinor hp₀ h0
            refine ⟨_, hmap ▸ image_mem_map h1, c, hc, ?_⟩
            filter_upwards [eventually_ge_atTop 1] with ρ hρ B' φ hst t
            rintro _ ⟨p, hp, rfl⟩
            obtain ⟨g, hg⟩ := hst.exists_isNearSlices j
            refine ⟨q₀, hq₀, ?_⟩
            have h2 := hp hρ hε hg t
            have h3 := mul_le_mul_of_nonneg_left (min_le_left ρ (ρ ^ 2 * dist
              (t, κ ((N.chart j).toFun p)) (q₀.1, κ q₀.2))) hc.le
            linarith
          · push Not at h0
            obtain ⟨s, z⟩ := p₀
            obtain ⟨rfl, hs⟩ : z = 0 ∧ 0 ≤ (N.chart j).length s := h0
            have hs0 : 0 < (N.chart j).length s := hs.lt_of_ne' fun h0 =>
              hyN.1 (.inr (mem_iUnion.2 ⟨j, _, subset_closure hp₀, rfl⟩)) (by
                rw [hj.field_apply _ hp₀']
                simp [acrossField, h0])
            obtain ⟨c, hc, h1⟩ := (N.chart j).exists_min_le_norm_spinor hp₀ hs0
            have h2 : ContDiffAt ℝ 1 (fun p => κ ((N.chart j).toFun p)) (s, 0) :=
              (hκ.contMDiffAt.comp _ (hj.isFlatRegion.contMDiffOn.contMDiffAt
                (hj.isFlatRegion.isOpen.mem_nhds hp₀'))).contDiffAt.of_le (by simp)
            obtain ⟨L, W, hW, hL⟩ := h2.exists_lipschitzOnWith
            have h3 : Tendsto (fun p : ℝ × ℂ => (p.1, (0 : ℂ))) (𝓝 (s, 0)) (𝓝 (s, 0)) :=
              Continuous.tendsto' (by fun_prop) _ _ rfl
            have h4 : ∀ᶠ p : ℝ × ℂ in 𝓝 (s, 0), 0 < (N.chart j).length p.1 :=
              (hj.contDiff.continuous.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hs0)
            refine ⟨_, hmap ▸ image_mem_map (h1.and (h4.and ((h3.eventually
              ((N.chart j).isOpen_region.mem_nhds hp₀)).and ((eventually_mem_set.2 hW).and
                (h3.eventually hW))))), c / (L + 1), by positivity, ?_⟩
            filter_upwards [eventually_ge_atTop 1] with ρ hρ B' φ hst t
            rintro _ ⟨p, ⟨hp, hp1, hp2, hp3, hp4⟩, rfl⟩
            obtain ⟨g, hg⟩ := hst.exists_isNearSlices j
            refine ⟨(t, (N.chart j).toFun (p.1, 0)), .inr ⟨j, p.1, hp2, hp1, rfl⟩,
              div_mul_min_le hc (by simp) hρ (.inl ?_) ((hp hρ hε hg t).trans (by linarith))⟩
            have h5 := hL.dist_le_mul p hp3 (p.1, 0) hp4
            rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)] at h5
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            linarith [norm_nonneg p.2]
      · -- the rest
        obtain ⟨U, hU, hyU, hUN⟩ := exists_compact_subset
          (N.isClosed_carrier.isOpen_compl.inter (isOpen_notMem_core T)) ⟨hyc, hyN.2⟩
        refine ⟨U, mem_interior_iff_mem_nhds.1 hyU, ?_⟩
        obtain ⟨c, hc, h1⟩ := hS₀ hS' hl hr hR.isNormalSection hp hε' U hU.isClosed
          fun z hz => (hUN hz).2
        obtain ⟨C, hC, h2⟩ := h.exists_dist_le hdir hn1 hκ hU.isClosed fun z hz =>
          ⟨fun hzV => (hUN hz).1 (interior_subset (h.subset_interior hzV)), (hUN hz).2⟩
        refine ⟨c / C, by positivity, ?_⟩
        filter_upwards [h1, eventually_ge_atTop 1] with ρ h1 hρ B' φ hst t z hz
        have h3 := h1 B' φ hst t z hz fun hzN => (hUN hz).1 (interior_subset hzN)
        by_cases h4 : C * ‖σ₀ t z‖ < 1
        · obtain ⟨q, hq, h5⟩ := h2 t z hz h4
          exact ⟨q, hq, div_mul_min_le hc hC hρ (.inl h5) h3⟩
        · exact ⟨q₀, hq₀, div_mul_min_le hc hC hρ (.inr (not_lt.1 h4)) h3⟩
  obtain ⟨c, hc, h1⟩ := hQ
  obtain ⟨ρ₀, h1⟩ := eventually_atTop.1 (h1.and (eventually_ge_atTop 0))
  refine ⟨min c 1, ρ₀, by positivity, fun ρ hρ B' φ hst t y hy => ?_⟩
  obtain ⟨q, hq, h2⟩ := (h1 ρ hρ).1 B' φ hst t y hy
  have hρ0 := (h1 ρ hρ).2
  refine ⟨q, hq, le_trans ?_ (h2.trans ?_)⟩
  · gcongr
    exact min_le_left _ _
  · gcongr
    exact (one_le_inv₀ (by positivity)).2 (min_le_right _ _)

end SeibergWitten.VortexEnd
