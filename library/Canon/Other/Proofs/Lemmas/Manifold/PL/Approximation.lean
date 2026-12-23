import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.Compact

/-!
# Piecewise-linear approximation of discs

A continuous disc in a piecewise-linear manifold which is piecewise linear on its rim may be
replaced by a piecewise-linear disc with the same rim: a fine grid is filled in skeleton by
skeleton, edges by segments and squares by cones, all inside convex chart domains.
-/

open Set Topology Metric Filter
open scoped Manifold

namespace Canon

section Affine

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cone from a point over a piecewise-affine map of the surface of a cube is piecewise affine
on the cube, and stays in any convex set containing the point and the values on the surface. -/
theorem exists_cone {d : ℕ} {c : Fin d → ℝ} {h : ℝ} (hh : 0 < h) {L : (Fin d → ℝ) → F}
    (hL : IsPiecewiseAffineOn L (sphere c h)) {C : Set F} (hC : Convex ℝ C) {a : F} (ha : a ∈ C)
    (hLC : MapsTo L (sphere c h) C) :
    ∃ G : (Fin d → ℝ) → F, IsPiecewiseAffineOn G (closedBall c h) ∧
      MapsTo G (closedBall c h) C ∧ EqOn G L (sphere c h) := by
  let t : (Fin d → ℝ) → ℝ := fun y ↦ ‖y - c‖ / h
  let π : (Fin d → ℝ) → Fin d → ℝ := fun y ↦ c + (t y)⁻¹ • (y - c)
  let G : (Fin d → ℝ) → F := fun y ↦ a + t y • (L (π y) - a)
  have ht0 : ∀ y, y ≠ c → 0 < t y := fun y hy ↦
    div_pos (norm_pos_iff.2 (sub_ne_zero.2 hy)) hh
  have hπ : ∀ y, y ≠ c → π y ∈ sphere c h := fun y hy ↦ by
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (ht0 y hy).le)]
    simp only [t, inv_div]
    exact div_mul_cancel₀ h (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
  have hGc : G c = a := by simp [G, t]
  have hsub : ∀ y ∈ sphere c h, G y = L y := fun y hy ↦ by
    rw [mem_sphere_iff_norm] at hy
    simp [G, π, t, hy, hh.ne']
  have hcont : ContinuousOn G (closedBall c h) := by
    obtain ⟨K, hK⟩ := (isCompact_sphere c h).exists_bound_of_continuousOn
      (hL.1.sub (continuousOn_const (c := a)))
    intro y _
    rcases eq_or_ne y c with rfl | hy
    · refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hGc, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (g := fun z ↦ t z * max K 0) (fun z ↦ ?_) ?_
      · rcases eq_or_ne z y with rfl | hz
        · simp [hGc, t]
        · simp only [G, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht0 z hz).le]
          exact mul_le_mul_of_nonneg_left ((hK _ (hπ z hz)).trans (le_max_left _ _))
            (ht0 z hz).le
      · have hcz : Continuous fun z ↦ t z * max K 0 := by fun_prop
        simpa [t] using hcz.tendsto y
    · have htc : ContinuousAt t y := by fun_prop
      have hπc : ContinuousWithinAt π {z | z ≠ c} y :=
        (continuousAt_const.add ((htc.inv₀ (ht0 y hy).ne').smul
          (continuousAt_id.sub continuousAt_const))).continuousWithinAt
      have h1 : ContinuousWithinAt (fun z ↦ L (π z)) {z | z ≠ c} y :=
        (hL.1 (π y) (hπ y hy)).comp hπc fun z hz ↦ hπ z hz
      have h2 : ContinuousAt (fun z ↦ L (π z)) y :=
        h1.continuousAt (isOpen_ne.mem_nhds hy)
      exact (continuousAt_const.add
        (htc.smul (h2.sub continuousAt_const))).continuousWithinAt
  refine ⟨G, ?_, fun y hy ↦ ?_, hsub⟩
  · obtain ⟨A, hA, hAL⟩ := hL.exists_finite_selection (isCompact_sphere c h)
    obtain ⟨N, hN, hNu⟩ := exists_finite_selection_norm d
    let aff : (Fin d → ℝ) →ᴬ[ℝ] Fin d → ℝ :=
      ContinuousAffineMap.id ℝ _ - ContinuousAffineMap.const ℝ (Fin d → ℝ) c
    let B : ((Fin d → ℝ) →ᴬ[ℝ] F) → ((Fin d → ℝ) →ᴬ[ℝ] ℝ) → (Fin d → ℝ) →ᴬ[ℝ] F := fun g m ↦
      ContinuousAffineMap.const ℝ (Fin d → ℝ) a + g.contLinear.toContinuousAffineMap.comp aff +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (g c - a)).toContinuousAffineMap.comp
          (h⁻¹ • m.comp aff)
    refine isPiecewiseAffineOn_of_selection hcont
      (insert (ContinuousAffineMap.const ℝ (Fin d → ℝ) a) (image2 B A N))
      ((hA.image2 _ hN).insert _) fun y _ ↦ ?_
    rcases eq_or_ne y c with rfl | hy
    · exact ⟨_, mem_insert _ _, by simp [hGc]⟩
    obtain ⟨g, hg, hLg⟩ := hAL (π y) (hπ y hy)
    obtain ⟨m, hm, hym⟩ := hNu (y - c)
    refine ⟨B g m, mem_insert_of_mem _ (mem_image2_of_mem hg hm), ?_⟩
    have hg' : g (π y) = g c + (t y)⁻¹ • g.contLinear (y - c) := by
      have h : ∀ z, g z = g.contLinear z + g 0 := fun z ↦ congrFun g.decomp z
      rw [h (π y), h c, map_add, map_smul]
      abel
    have : B g m y = a + g.contLinear (y - c) + t y • (g c - a) := by
      simp [B, aff, t, ← hym, div_eq_inv_mul]
    rw [this]
    simp only [G, hLg, hg', smul_sub, smul_add, smul_smul, mul_inv_cancel₀ (ht0 y hy).ne',
      one_smul]
    abel
  · rcases eq_or_ne y c with rfl | hyc
    · rwa [hGc]
    rw [mem_closedBall, dist_eq_norm] at hy
    exact hC.add_smul_sub_mem ha (hLC (hπ y hyc)) ⟨(ht0 y hyc).le, (div_le_one hh).2 hy⟩

/-- Adjacent grid intervals meet only in their common end, so compatible end values suffice to
paste. -/
theorem grid_overlap {M : Type*} {h : ℝ} (hh : 0 < h) {n : ℕ} {γ : Fin n → ℝ → M} {w : ℕ → M}
    {a b : Fin n} {u : ℝ} (hab : (a : ℕ) < b)
    (hua : u ∈ closedBall (-1 + 2 * h * (a : ℕ) + h) h)
    (hub : u ∈ closedBall (-1 + 2 * h * (b : ℕ) + h) h)
    (h0 : ∀ k : Fin n, γ k (-1 + 2 * h * (k : ℕ)) = w k)
    (h1 : ∀ k : Fin n, γ k (-1 + 2 * h * ((k + 1 : ℕ) : ℝ)) = w (k + 1)) : γ a u = γ b u := by
  rw [mem_closedBall, Real.dist_eq, abs_le] at hua hub
  have hcast : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hab
  have hu : u = -1 + 2 * h * (b : ℕ) := by nlinarith
  have he : ((b : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have he' : (b : ℕ) = a + 1 := Nat.cast_injective he
  calc γ a u = γ a (-1 + 2 * h * ((a + 1 : ℕ) : ℝ)) := by rw [hu, he]
    _ = w (a + 1) := h1 a
    _ = γ b u := by rw [← he', hu, h0 b]

/-- A grid interval which contains a point in its interior is the only one containing it. -/
theorem grid_center_inj {h : ℝ} (hh : 0 < h) {n : ℕ} {a b : Fin n} {u : ℝ}
    (hua : dist u (-1 + 2 * h * (a : ℕ) + h) < h)
    (hub : u ∈ closedBall (-1 + 2 * h * (b : ℕ) + h) h) : a = b := by
  rw [Real.dist_eq, abs_lt] at hua
  rw [mem_closedBall, Real.dist_eq, abs_le] at hub
  rcases lt_trichotomy (a : ℕ) b with hlt | heq | hlt
  · have : ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := by exact_mod_cast hlt
    nlinarith
  · exact Fin.ext heq
  · have : ((b : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast hlt
    nlinarith

/-- The affine parametrisation of a segment of the line. -/
theorem exists_segment_map (c : ℝ) {h : ℝ} (hh : 0 < h) (p q : F) :
    ∃ G : ℝ →ᴬ[ℝ] F, G (c - h) = p ∧ G (c + h) = q ∧
      MapsTo G (closedBall c h) (segment ℝ p q) := by
  let G : ℝ →ᴬ[ℝ] F := ((ContinuousLinearMap.id ℝ ℝ).smulRight
    ((2 * h)⁻¹ • (q - p))).toContinuousAffineMap.comp
      (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (c - h)) +
      ContinuousAffineMap.const ℝ ℝ p
  have hG : ∀ u, G u = ((u - (c - h)) / (2 * h)) • (q - p) + p := fun u ↦ by
    simp [G, smul_smul, div_eq_mul_inv]
    rw [← sub_smul, ← sub_mul]
  refine ⟨G, by simp [hG], ?_, fun u hu ↦ ?_⟩
  · rw [hG, show (c + h - (c - h)) / (2 * h) = 1 by field_simp; ring, one_smul, sub_add_cancel]
  · rw [mem_closedBall, Real.dist_eq, abs_le] at hu
    rw [hG, segment_eq_image']
    exact ⟨(u - (c - h)) / (2 * h), ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩, add_comm _ _⟩

end Affine

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- Every point of a manifold has an open neighbourhood inside any given one which a chart maps
onto a convex set. -/
theorem exists_convex_chart_nhds {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (p : M)
    {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧ ∃ e ∈ atlas H M, U ⊆ e.source ∧
      Convex ℝ (e.extend I '' U) := by
  have hV' : (extChartAt I p).symm ⁻¹' V ∩ (extChartAt I p).target ∈
      𝓝[range I] extChartAt I p p := by
    refine inter_mem ?_ (extChartAt_target_mem_nhdsWithin p)
    rw [← nhdsWithin_univ] at hV
    simpa using extChartAt_preimage_mem_nhdsWithin (I := I) hV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hV'
  refine ⟨(chartAt H p).source ∩ extChartAt I p ⁻¹' ball (extChartAt I p p) r, ?_,
    ⟨mem_chart_source H p, mem_ball_self hr⟩, fun y hy ↦ ?_, chartAt H p, chart_mem_atlas H p,
    inter_subset_left, ?_⟩
  · rw [← extChartAt_source I]
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  · have hys : y ∈ (extChartAt I p).source := by simpa using hy.1
    have := (hball ⟨hy.2, extChartAt_target_subset_range (I := I) p
      ((extChartAt I p).map_source hys)⟩).1
    rwa [mem_preimage, (extChartAt I p).left_inv hys] at this
  · have : extChartAt I p '' ((chartAt H p).source ∩
        extChartAt I p ⁻¹' ball (extChartAt I p p) r) = ball (extChartAt I p p) r ∩ range I := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy.2, extChartAt_target_subset_range (I := I) p
          ((extChartAt I p).map_source (by simpa using hy.1))⟩
      · rintro hz
        have ht := (hball hz).2
        exact ⟨(extChartAt I p).symm z, ⟨by simpa using (extChartAt I p).map_target ht,
          by rw [mem_preimage, (extChartAt I p).right_inv ht]; exact hz.1⟩,
          (extChartAt I p).right_inv ht⟩
    change Convex ℝ (extChartAt I p '' _)
    rw [this]
    exact (convex_ball _ _).inter I.convex_range

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsPLManifold I M]

/-- A continuous square which is piecewise linear on its rim has a piecewise-linear square with
the same rim, in a manifold with a metric. -/
theorem exists_isPLMapOn_eqOn_rim_of_metric {f : (Fin 2 → ℝ) → M}
    (hf : ContinuousOn f (plBall 2)) (hrim : IsPLMapOn I f (plSphere 1)) :
    ∃ g, IsPLMapOn I g (plBall 2) ∧ EqOn g f (plSphere 1) := by
  have : Nonempty M := ⟨f 0⟩
  have hball := plBall_eq_closedBall 2
  have hcpt : IsCompact (plBall 2) := hball ▸ isCompact_closedBall _ _
  have himg := hcpt.image_of_continuousOn hf
  -- two scales of convex chart domains
  choose U hUo hUp hU using fun p : M ↦ exists_convex_chart_nhds (I := I) p (V := univ) univ_mem
  obtain ⟨δ, hδ, hδU⟩ :=
    lebesgue_number_lemma_of_metric himg hUo fun y _ ↦ mem_iUnion.2 ⟨y, hUp y⟩
  choose W hWo hWp hWV hW using fun p : M ↦
    exists_convex_chart_nhds (I := I) p (ball_mem_nhds p (show 0 < δ / 7 by linarith))
  obtain ⟨η, hη, hηW⟩ :=
    lebesgue_number_lemma_of_metric himg hWo fun y _ ↦ mem_iUnion.2 ⟨y, hWp y⟩
  obtain ⟨ε, hε, hεf⟩ := Metric.uniformContinuousOn_iff.1
    (hcpt.uniformContinuousOn_of_continuous hf)
    (min η (δ / 7)) (lt_min hη (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  -- the grid
  let h : ℝ := 1 / n
  have hh : 0 < h := by positivity
  have hhε : 2 * h < ε := by
    rw [div_lt_iff₀ hε] at hn
    rw [mul_one_div, div_lt_iff₀ hn0]
    linarith
  have hnh : (n : ℝ) * h = 1 := mul_one_div_cancel hn0.ne'
  let v : ℕ → ℝ := fun k ↦ -1 + 2 * h * k
  let c : ℕ → ℝ := fun k ↦ -1 + 2 * h * k + h
  have hv : ∀ k ≤ n, |v k| ≤ 1 := fun k hk ↦ by
    have : (k : ℝ) ≤ n := Nat.cast_le.2 hk
    exact abs_le.2 ⟨by simp only [v]; nlinarith, by simp only [v]; nlinarith⟩
  have hvn : v n = 1 := by simp only [v]; linarith
  have hv0 : v 0 = -1 := by simp [v]
  have hcv : ∀ k, c k - h = v k ∧ c k + h = v (k + 1) := fun k ↦
    ⟨by simp [c, v], by simp only [c, v]; push_cast; ring⟩
  have hint : ∀ k < n, ∀ u ∈ closedBall (c k) h, |u| ≤ 1 := fun k hk u hu ↦ by
    rw [mem_closedBall, Real.dist_eq, abs_le] at hu
    have h1 := (abs_le.1 (hv k hk.le)).1
    have h2 := (abs_le.1 (hv (k + 1) hk)).2
    have := hcv k
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hcover : ∀ u : ℝ, |u| ≤ 1 → ∃ k < n, u ∈ closedBall (c k) h := fun u hu ↦ by
    rw [abs_le] at hu
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · refine ⟨n - 1, Nat.sub_lt (by exact_mod_cast hn0) one_pos, ?_⟩
      rw [mem_closedBall, Real.dist_eq]
      have : (((n - 1 : ℕ) : ℝ)) = n - 1 := by
        rw [Nat.cast_sub (by exact_mod_cast hn0 : 1 ≤ n)]; simp
      simp only [c, this]
      rw [show (1 : ℝ) - (-1 + 2 * h * (n - 1) + h) = h by linarith, abs_of_pos hh]
    · have hpos : 0 ≤ (u + 1) / (2 * h) := div_nonneg (by linarith) (by linarith)
      refine ⟨⌊(u + 1) / (2 * h)⌋₊, (Nat.floor_lt hpos).2 ?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        nlinarith
      · have h1 := Nat.floor_le hpos
        have h2 := Nat.lt_floor_add_one ((u + 1) / (2 * h))
        rw [le_div_iff₀ (by positivity)] at h1
        rw [div_lt_iff₀ (by positivity)] at h2
        rw [mem_closedBall, Real.dist_eq, abs_le]
        simp only [c]
        constructor <;> linarith
  have hmem : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → ![a, b] ∈ plBall 2 := fun a b ha hb i ↦ by
    fin_cases i <;> assumption
  -- lines of the grid: `σ true` runs horizontally, `σ false` vertically
  let σ : Bool → ℝ → ℝ → Fin 2 → ℝ := fun o s u ↦ if o then ![u, s] else ![s, u]
  have hσmem : ∀ o s u, |s| ≤ 1 → |u| ≤ 1 → σ o s u ∈ plBall 2 := fun o s u hs hu ↦ by
    cases o
    · exact hmem s u hs hu
    · exact hmem u s hu hs
  have hσdist : ∀ o s u u', dist (σ o s u) (σ o s u') = dist u u' := fun o s u u' ↦ by
    cases o <;> simp [σ, dist_eq_norm, Pi.norm_def, Fin.univ_succ]
  -- the segment of a piece of a line, inside a small convex chart domain
  have hedge : ∀ o, ∀ j ≤ n, ∀ k < n, ∃ γ : ℝ → M, IsPLMapOn I γ (closedBall (c k) h) ∧
      γ (v k) = f (σ o (v j) (v k)) ∧ γ (v (k + 1)) = f (σ o (v j) (v (k + 1))) ∧
      ∀ u ∈ closedBall (c k) h, dist (γ u) (f (σ o (v j) u)) < 3 * (δ / 7) := by
    intro o j hj k hk
    have hin := fun u hu ↦ hσmem o _ u (hv j hj) (hint k hk u hu)
    have hk0 : v k ∈ closedBall (c k) h := by
      rw [mem_closedBall, Real.dist_eq, ← (hcv k).1, sub_sub_cancel_left, abs_neg, abs_of_pos hh]
    have hk1 : v (k + 1) ∈ closedBall (c k) h := by
      rw [mem_closedBall, Real.dist_eq, ← (hcv k).2, add_sub_cancel_left, abs_of_pos hh]
    have hdiam : ∀ u ∈ closedBall (c k) h,
        dist (f (σ o (v j) u)) (f (σ o (v j) (v k))) < min η (δ / 7) := fun u hu ↦ by
      refine hεf _ (hin u hu) _ (hin _ hk0) ?_
      rw [hσdist]
      linarith [dist_triangle_right u (v k) (c k), mem_closedBall.1 hu, mem_closedBall.1 hk0]
    obtain ⟨p, hp⟩ := hηW _ ⟨_, hin _ hk0, rfl⟩
    obtain ⟨e, he, heW, hconv⟩ := hW p
    have hWf : ∀ u ∈ closedBall (c k) h, f (σ o (v j) u) ∈ W p := fun u hu ↦
      hp ((hdiam u hu).trans_le (min_le_left _ _))
    obtain ⟨L, hLp, hLq, hLseg⟩ := exists_segment_map (c k) hh
      (e.extend I (f (σ o (v j) (v k)))) (e.extend I (f (σ o (v j) (v (k + 1)))))
    have hLW : MapsTo L (closedBall (c k) h) (e.extend I '' W p) := fun u hu ↦
      hconv.segment_subset (mem_image_of_mem _ (hWf _ hk0)) (mem_image_of_mem _ (hWf _ hk1))
        (hLseg hu)
    have hback : ∀ u ∈ closedBall (c k) h,
        (e.extend I).symm (L u) ∈ W p ∧ e.extend I ((e.extend I).symm (L u)) = L u := by
      intro u hu
      obtain ⟨y, hy, hyu⟩ := hLW hu
      rw [← hyu, e.extend_left_inv (heW hy)]
      exact ⟨hy, rfl⟩
    refine ⟨fun u ↦ (e.extend I).symm (L u), isPLMapOn_of_chart he
      (fun u hu ↦ heW (hback u hu).1) (e.continuousOn_extend_symm.comp L.continuous.continuousOn
        fun u hu ↦ ?_) ((isPiecewiseAffineOn_continuousAffineMap L _).congr
          fun u hu ↦ (hback u hu).2), ?_, ?_, fun u hu ↦ ?_⟩
    · obtain ⟨y, hy, hyu⟩ := hLW hu
      exact hyu ▸ (e.extend I).map_source (by simpa using heW hy)
    · rw [(hcv k).1] at hLp
      simp only [hLp, e.extend_left_inv (heW (hWf _ hk0))]
    · rw [(hcv k).2] at hLq
      simp only [hLq, e.extend_left_inv (heW (hWf _ hk1))]
    · have h1 := mem_ball.1 (hWV p (hback u hu).1)
      have h2 := mem_ball.1 (hWV p (hWf u hu))
      linarith [dist_triangle_right ((e.extend I).symm (L u)) (f (σ o (v j) u)) p]
  -- one map on each line, `f` on the rim
  have hline : ∀ x : Bool × Fin (n + 1), ∃ g : (Fin 2 → ℝ) → M,
      IsPLMapOn I g (σ x.1 (v x.2) '' Icc (-1) 1) ∧
      (∀ k ≤ n, g (σ x.1 (v x.2) (v k)) = f (σ x.1 (v x.2) (v k))) ∧
      (∀ y ∈ σ x.1 (v x.2) '' Icc (-1) 1, dist (g y) (f y) < 3 * (δ / 7)) ∧
      ((x.2 : ℕ) = 0 ∨ (x.2 : ℕ) = n → EqOn g f (σ x.1 (v x.2) '' Icc (-1) 1)) := by
    rintro ⟨o, j, hj⟩
    replace hj : j ≤ n := Nat.lt_succ_iff.1 hj
    by_cases hend : j = 0 ∨ j = n
    · have hs : |v j| = 1 := by rcases hend with rfl | rfl <;> simp [hv0, hvn]
      have hsub : σ o (v j) '' Icc (-1) 1 ⊆ plSphere 1 := by
        rintro _ ⟨u, hu, rfl⟩
        refine ⟨hσmem o _ u hs.le (abs_le.2 hu), ?_⟩
        cases o
        · exact ⟨0, by simp [σ, hs]⟩
        · exact ⟨1, by simp [σ, hs]⟩
      exact ⟨f, hrim.mono hsub, fun _ _ ↦ rfl, fun y _ ↦ by simpa using hδ, fun _ _ _ ↦ rfl⟩
    choose γ hγ hγ0 hγ1 hγd using fun k : Fin n ↦ hedge o j hj k k.2
    obtain ⟨γ', hγ', hγ'eq⟩ := exists_isPLMapOn_glue (s := fun k : Fin n ↦ closedBall (c k) h)
      (fun _ ↦ isClosed_closedBall) hγ (fun a b u hua hub ↦ by
        rcases lt_trichotomy (a : ℕ) b with hab | hab | hab
        · exact grid_overlap (w := fun m ↦ f (σ o (v j) (v m))) hh hab hua hub hγ0 hγ1
        · rw [Fin.ext hab]
        · exact (grid_overlap (w := fun m ↦ f (σ o (v j) (v m))) hh hab hub hua hγ0 hγ1).symm)
    let π : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      (if o then 0 else 1)).toContinuousAffineMap
    have hπσ : ∀ u, π (σ o (v j) u) = u := fun u ↦ by cases o <;> simp [π, σ]
    have hπmem : MapsTo π (σ o (v j) '' Icc (-1) 1) (⋃ k : Fin n, closedBall (c k) h) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨k, hk, hku⟩ := hcover u (abs_le.2 hu)
      exact mem_iUnion.2 ⟨⟨k, hk⟩, by rwa [hπσ]⟩
    refine ⟨γ' ∘ π, hγ'.comp_affine π hπmem, fun k hk ↦ ?_, ?_, fun h ↦ absurd h hend⟩
    · simp only [Function.comp_apply, hπσ]
      rcases hk.eq_or_lt with rfl | hk'
      · have hn1 : k - 1 + 1 = k := Nat.sub_add_cancel (by exact_mod_cast hn0)
        rw [hγ'eq ⟨k - 1, by omega⟩ (by
          rw [mem_closedBall, Real.dist_eq]
          simp only [← congrArg v hn1]
          rw [← (hcv (k - 1)).2, add_sub_cancel_left, abs_of_pos hh])]
        have := hγ1 ⟨k - 1, by omega⟩
        rwa [hn1] at this
      · rw [hγ'eq ⟨k, hk'⟩ (by
          rw [mem_closedBall, Real.dist_eq, ← (hcv k).1, sub_sub_cancel_left, abs_neg,
            abs_of_pos hh])]
        exact hγ0 ⟨k, hk'⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨k, hk, hku⟩ := hcover u (abs_le.2 hu)
      rw [Function.comp_apply, hπσ, hγ'eq ⟨k, hk⟩ hku]
      exact hγd ⟨k, hk⟩ u hku
  choose g₁ hg₁ hg₁v hg₁d hg₁rim using hline
  obtain ⟨G₁, hG₁, hG₁eq⟩ := exists_isPLMapOn_glue
    (s := fun x : Bool × Fin (n + 1) ↦ σ x.1 (v x.2) '' Icc (-1) 1)
    (fun x ↦ (isCompact_Icc.image (by
      rcases x with ⟨o, j⟩
      cases o <;> simp only [σ, Bool.false_eq_true, if_false, if_true] <;> fun_prop)).isClosed)
    hg₁ (by
      rintro ⟨o, a⟩ ⟨o', b⟩ y ⟨u, hu, rfl⟩ ⟨u', hu', heq⟩
      have hvinj : v a = v b → a = b := fun h ↦ by
        simp only [v, add_right_inj] at h
        exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ (by positivity) h))
      cases o <;> cases o'
      · rw [show a = b from hvinj (by simpa [σ] using (congrFun heq 0).symm)]
      · have h0 : u' = v a := by simpa [σ] using congrFun heq 0
        have h1 : v b = u := by simpa [σ] using congrFun heq 1
        subst h0 h1
        rw [hg₁v (false, a) b (Nat.lt_succ_iff.1 b.2)]
        exact (hg₁v (true, b) a (Nat.lt_succ_iff.1 a.2)).symm
      · have h0 : v b = u := by simpa [σ] using congrFun heq 0
        have h1 : u' = v a := by simpa [σ] using congrFun heq 1
        subst h0 h1
        rw [hg₁v (true, a) b (Nat.lt_succ_iff.1 b.2)]
        exact (hg₁v (false, b) a (Nat.lt_succ_iff.1 a.2)).symm
      · rw [show a = b from hvinj (by simpa [σ] using (congrFun heq 1).symm)])
  -- the squares
  let cc : Fin n × Fin n → Fin 2 → ℝ := fun q ↦ ![c q.1, c q.2]
  have hsq : ∀ q (y : Fin 2 → ℝ), y ∈ closedBall (cc q) h ↔
      y 0 ∈ closedBall (c q.1) h ∧ y 1 ∈ closedBall (c q.2) h := fun q y ↦ by
    simp [mem_closedBall, dist_pi_le_iff hh.le, Fin.forall_fin_two, cc]
  have hsqmem : ∀ q, ∀ y ∈ closedBall (cc q) h, y ∈ plBall 2 := fun q y hy i ↦ by
    obtain ⟨h0, h1⟩ := (hsq q y).1 hy
    fin_cases i
    · exact hint _ q.1.2 _ h0
    · exact hint _ q.2.2 _ h1
  have hskel : ∀ q, ∀ y ∈ sphere (cc q) h,
      ∃ x : Bool × Fin (n + 1), y ∈ σ x.1 (v x.2) '' Icc (-1) 1 := by
    intro q y hy
    obtain ⟨h0, h1⟩ := (hsq q y).1 (sphere_subset_closedBall hy)
    have hy' : dist (y 0) (c q.1) = h ∨ dist (y 1) (c q.2) = h := by
      by_contra! hlt
      refine (mem_sphere.1 hy).not_lt ((dist_pi_lt_iff hh).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · exact lt_of_le_of_ne (mem_closedBall.1 h0) hlt.1
      · exact lt_of_le_of_ne (mem_closedBall.1 h1) hlt.2
    have key : ∀ (k : Fin n) (r : ℝ), dist r (c k) = h → ∃ m : Fin (n + 1), r = v m := by
      intro k r hr
      rcases (abs_eq hh.le).1 ((Real.dist_eq r (c k)).symm.trans hr) with hr' | hr'
      · exact ⟨⟨k + 1, by omega⟩, by rw [← (hcv k).2]; linarith⟩
      · exact ⟨⟨k, by omega⟩, by rw [← (hcv k).1]; linarith⟩
    rcases hy' with hy' | hy'
    · obtain ⟨m, hm⟩ := key q.1 _ hy'
      exact ⟨(false, m), y 1, abs_le.1 (hint _ q.2.2 _ h1),
        funext (Fin.forall_fin_two.2 ⟨hm.symm, rfl⟩)⟩
    · obtain ⟨m, hm⟩ := key q.2 _ hy'
      exact ⟨(true, m), y 0, abs_le.1 (hint _ q.1.2 _ h0),
        funext (Fin.forall_fin_two.2 ⟨rfl, hm.symm⟩)⟩
  have hfill : ∀ q, ∃ g : (Fin 2 → ℝ) → M, IsPLMapOn I g (closedBall (cc q) h) ∧
      EqOn g G₁ (sphere (cc q) h) := by
    intro q
    obtain ⟨p, hp⟩ := hδU _ ⟨_, hsqmem q _ (mem_closedBall_self hh.le), rfl⟩
    obtain ⟨-, e, he, heU, hconv⟩ := hU p
    have hfU : f (cc q) ∈ U p := hp (mem_ball_self hδ)
    have hG₁U : MapsTo G₁ (sphere (cc q) h) (U p) := fun y hy ↦ by
      obtain ⟨x, hx⟩ := hskel q y hy
      refine hp (mem_ball.2 ?_)
      have h1 := hg₁d x y hx
      have h2 := hεf _ (hsqmem q y (sphere_subset_closedBall hy)) _
        (hsqmem q _ (mem_closedBall_self hh.le)) (by rw [mem_sphere.1 hy]; linarith)
      rw [hG₁eq x hx]
      linarith [dist_triangle (g₁ x y) (f y) (f (cc q)), h2.trans_le (min_le_right _ _)]
    have hL : IsPiecewiseAffineOn (e.extend I ∘ G₁) (sphere (cc q) h) :=
      (hG₁.isPiecewiseAffineOn_chart he).mono fun y hy ↦
        ⟨mem_iUnion.2 (hskel q y hy), heU (hG₁U hy)⟩
    obtain ⟨G, hG, hGC, hGL⟩ := exists_cone hh hL hconv (mem_image_of_mem _ hfU)
      fun y hy ↦ mem_image_of_mem _ (hG₁U hy)
    have hback : ∀ y ∈ closedBall (cc q) h,
        (e.extend I).symm (G y) ∈ U p ∧ e.extend I ((e.extend I).symm (G y)) = G y := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := hGC hy
      rw [← hzy, e.extend_left_inv (heU hz)]
      exact ⟨hz, rfl⟩
    refine ⟨fun y ↦ (e.extend I).symm (G y), isPLMapOn_of_chart he
      (fun y hy ↦ heU (hback y hy).1) (e.continuousOn_extend_symm.comp hG.1 fun y hy ↦ ?_)
      (hG.congr fun y hy ↦ (hback y hy).2), fun y hy ↦ ?_⟩
    · obtain ⟨z, hz, hzy⟩ := hGC hy
      exact hzy ▸ (e.extend I).map_source (by simpa using heU hz)
    · simp only [hGL hy, Function.comp_apply, e.extend_left_inv (heU (hG₁U hy))]
  choose g₂ hg₂ hg₂eq using hfill
  obtain ⟨G, hG, hGeq⟩ := exists_isPLMapOn_glue (fun _ ↦ isClosed_closedBall) hg₂ (by
    intro a b y hya hyb
    by_cases hab : a = b
    · rw [hab]
    have hs : ∀ a b : Fin n × Fin n, a ≠ b → y ∈ closedBall (cc a) h → y ∈ closedBall (cc b) h →
        y ∈ sphere (cc a) h := by
      intro a b hab hya hyb
      refine mem_sphere.2 (le_antisymm (mem_closedBall.1 hya) (not_lt.1 fun hlt ↦ hab ?_))
      have hlt' := Fin.forall_fin_two.1 ((dist_pi_lt_iff hh).1 hlt)
      obtain ⟨h0, h1⟩ := (hsq b y).1 hyb
      exact Prod.ext (grid_center_inj hh hlt'.1 h0) (grid_center_inj hh hlt'.2 h1)
    rw [hg₂eq a (hs a b hab hya hyb), hg₂eq b (hs b a (Ne.symm hab) hyb hya)])
  have hU' : plBall 2 ⊆ ⋃ q, closedBall (cc q) h := fun y hy ↦ by
    obtain ⟨a, ha, hya⟩ := hcover _ (hy 0)
    obtain ⟨b, hb, hyb⟩ := hcover _ (hy 1)
    exact mem_iUnion.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), (hsq _ y).2 ⟨hya, hyb⟩⟩
  refine ⟨G, hG.mono hU', fun y hy ↦ ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.1 (hU' hy.1)
  obtain ⟨i, hi⟩ := hy.2
  have hsph : y ∈ sphere (cc q) h := by
    obtain ⟨h0, h1⟩ := (hsq q y).1 hq
    refine mem_sphere.2 (le_antisymm (mem_closedBall.1 hq) (not_lt.1 fun hlt ↦ ?_))
    have hlt' := (dist_pi_lt_iff hh).1 hlt i
    have : ∀ (k : Fin n) (r : ℝ), |r| = 1 → dist r (c k) < h → False := fun k r hr hd ↦ by
      rw [Real.dist_eq, abs_lt] at hd
      have h1 := (abs_le.1 (hv k k.2.le)).1
      have h2 := (abs_le.1 (hv (k + 1) k.2)).2
      have h3 := hcv k
      rcases (abs_eq zero_le_one).1 hr with rfl | rfl <;> linarith
    fin_cases i
    · exact this q.1 _ hi hlt'
    · exact this q.2 _ hi hlt'
  rw [hGeq q hq, hg₂eq q hsph]
  have hends : ∀ r : ℝ, |r| = 1 → ∃ m : Fin (n + 1), ((m : ℕ) = 0 ∨ (m : ℕ) = n) ∧ v m = r := by
    intro r hr
    rcases (abs_eq zero_le_one).1 hr with rfl | rfl
    · exact ⟨Fin.last n, .inr rfl, hvn⟩
    · exact ⟨0, .inl rfl, hv0⟩
  obtain ⟨m, hm, hmr⟩ := hends _ hi
  obtain ⟨x, hx2, hx⟩ : ∃ x : Bool × Fin (n + 1),
      x.2 = m ∧ y ∈ σ x.1 (v x.2) '' Icc (-1) 1 := by
    fin_cases i
    · exact ⟨(false, m), rfl, y 1, abs_le.1 (hy.1 1), funext (Fin.forall_fin_two.2 ⟨hmr, rfl⟩)⟩
    · exact ⟨(true, m), rfl, y 0, abs_le.1 (hy.1 0), funext (Fin.forall_fin_two.2 ⟨rfl, hmr⟩)⟩
  rw [hG₁eq x hx, hg₁rim x (hx2 ▸ hm) hx]

/-- A continuous square in a piecewise-linear manifold which is piecewise linear on its rim has a
piecewise-linear square with the same rim. -/
theorem exists_isPLMapOn_eqOn_rim {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [LocallyCompactSpace M] [IsPLManifold I M] {f : (Fin 2 → ℝ) → M}
    (hf : ContinuousOn f (plBall 2)) (hrim : IsPLMapOn I f (plSphere 1)) :
    ∃ g, IsPLMapOn I g (plBall 2) ∧ EqOn g f (plSphere 1) := by
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  exact exists_isPLMapOn_eqOn_rim_of_metric hf hrim

end Manifold

end Canon
