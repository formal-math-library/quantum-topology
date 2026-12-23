/-
The real lift of a transverse pair of maps to the circle to a covering space.
-/
import Canon.Lemmas.CircleFibration.TransversePair
import Canon.Lemmas.Topology.Grid.LocalModel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.Basic

/-!
# The lift of a transverse pair is a regular grid map

Let the fibres over one of two smooth maps of a three-manifold with boundary to the circle be
regular and transverse, also in the boundary, and let `τ` lift the two maps to the plane over a
covering space.  In suitable charts the coordinates of `τ` next to an integer are coordinates of
the half-space, so the squares and corners are convex there and `τ` is regular.

## Main results

* `Circle.IsTransversePair.exists_chart`
* `Circle.IsTransversePair.exists_gridChart`
* `Circle.IsTransversePair.isRegular_lift`
* `Circle.IsTransversePair.exists_cornerChart`
-/

open scoped Topology Manifold ContDiff Real
open Set Filter

namespace Circle

section Coordinate

variable {X : Type*} [TopologicalSpace X] {u : X → ℝ} {G : X → Circle}

/-- The imaginary part of a map to the circle has the sign of its lift next to an integer. -/
private theorem eventually_near_int (hu : Continuous u)
    (hG : ∀ y, Circle.exp (2 * π * u y) = G y) {x : X} {k : ℤ} (hk : u x = k) :
    ∀ᶠ y in 𝓝 x, ∀ m : ℤ,
      (u y ∈ Icc (m : ℝ) (m + 1) ↔
        m = k ∧ 0 ≤ (G y : ℂ).im ∨ m + 1 = k ∧ (G y : ℂ).im ≤ 0) ∧
      (u y = m ↔ m = k ∧ (G y : ℂ).im = 0) := by
  filter_upwards [hu.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (show (k : ℝ) - 1 / 2 < u x by linarith) (show u x < k + 1 / 2 by linarith))]
    with y hy
  have him : (G y : ℂ).im = Real.sin (2 * π * (u y - k)) := by
    rw [← hG y, coe_exp, Complex.exp_ofReal_mul_I_im,
      show 2 * π * (u y - k) = 2 * π * u y - k * (2 * π) by ring, Real.sin_sub_int_mul_two_pi]
  have hπ := Real.pi_pos
  have hlo : -π < 2 * π * (u y - k) := by nlinarith [hy.1]
  have hhi : 2 * π * (u y - k) < π := by nlinarith [hy.2]
  have hzero : (G y : ℂ).im = 0 ↔ u y = k := by
    rw [him, Real.sin_eq_zero_iff_of_lt_of_lt hlo hhi, mul_eq_zero, sub_eq_zero]
    exact or_iff_right (by positivity)
  have hpos : 0 ≤ (G y : ℂ).im ↔ (k : ℝ) ≤ u y := by
    rcases lt_or_ge (u y) k with h | h
    · refine iff_of_false (fun h0 => ?_) h.not_ge
      rw [him] at h0
      exact h0.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) hlo)
    · exact iff_of_true (him ▸ Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) hhi.le) h
  have hneg : (G y : ℂ).im ≤ 0 ↔ u y ≤ k := by
    constructor
    · intro h
      by_contra h'
      have := hzero.1 (le_antisymm h (hpos.2 (not_le.1 h').le))
      exact h' this.le
    · intro h
      by_contra h'
      have := hzero.2 (le_antisymm h (hpos.1 (not_le.1 h').le))
      exact h' this.le
  intro m
  constructor
  · rw [hpos, hneg, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have hm1 : m ≤ k := Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hy.2] :
        (m : ℝ) < (k : ℝ) + 1))
      have hm2 : k ≤ m + 1 := Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hy.1] :
        (k : ℝ) < (m : ℝ) + 1 + 1))
      rcases (show m = k ∨ m + 1 = k by omega) with h | h
      · exact .inl ⟨h, h ▸ h1⟩
      · exact .inr ⟨h, by rw [← h]; push_cast; exact h2⟩
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact ⟨h, by linarith [hy.2]⟩
      · push_cast at h hy ⊢
        exact ⟨by linarith [hy.1], h⟩
  · rw [hzero]
    constructor
    · intro h
      have hm1 : m ≤ k := Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hy.2] :
        (m : ℝ) < (k : ℝ) + 1))
      have hm2 : k ≤ m := Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hy.1] :
        (k : ℝ) < (m : ℝ) + 1))
      obtain rfl : m = k := le_antisymm hm1 hm2
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact h

/-- Next to a point, a condition on the lift relative to the grid is a convex condition on the
imaginary part, or on any coordinate if the lift is not an integer at the point. -/
private theorem eventually_convex (hu : Continuous u)
    (hG : ∀ y, Circle.exp (2 * π * u y) = G y) (x : X) {c : X → ℝ}
    (hc : G x = 1 → ∀ᶠ y in 𝓝 x, c y = (G y : ℂ).im) :
    ∃ C D : ℤ → Set ℝ, (∀ m, Convex ℝ (C m) ∧ Convex ℝ (D m)) ∧
      (∀ z m : ℤ, u x = z → u x ∈ Icc (m : ℝ) (m + 1) →
        D z = {0} ∧ ∃ σ : ℝ, σ ≠ 0 ∧ C m = {t | 0 ≤ σ * t}) ∧
      ∀ᶠ y in 𝓝 x, ∀ m : ℤ,
        (u y ∈ Icc (m : ℝ) (m + 1) ↔ c y ∈ C m) ∧ (u y = m ↔ c y ∈ D m) := by
  by_cases hint : ∃ k : ℤ, u x = k
  · obtain ⟨k, hk⟩ := hint
    have hx1 : G x = 1 := by
      rw [← hG x, hk, show 2 * π * (k : ℝ) = k * (2 * π) by ring, Circle.exp_int_mul_two_pi]
    refine ⟨fun m => if m = k then Ici 0 else if m + 1 = k then Iic 0 else ∅,
      fun m => if m = k then {0} else ∅, fun m => ⟨?_, ?_⟩, fun z m hz hm => ?_, ?_⟩
    · dsimp only
      split_ifs
      exacts [convex_Ici 0, convex_Iic 0, convex_empty]
    · dsimp only
      split_ifs
      exacts [convex_singleton 0, convex_empty]
    · obtain rfl : z = k := by exact_mod_cast hz.symm.trans hk
      rw [hz] at hm
      have h1 : m ≤ z := by exact_mod_cast hm.1
      have h2 : z ≤ m + 1 := by exact_mod_cast hm.2
      refine ⟨if_pos rfl, ?_⟩
      rcases (show m = z ∨ m + 1 = z by omega) with h | h
      · exact ⟨1, one_ne_zero, by simp [h]; rfl⟩
      · exact ⟨-1, by norm_num, by simp [h, show m ≠ z by omega]; rfl⟩
    · filter_upwards [eventually_near_int hu hG hk, hc hx1] with y hy hcy m
      rw [(hy m).1, (hy m).2, hcy]
      rcases eq_or_ne m k with rfl | hmk
      · simp
      · rcases eq_or_ne (m + 1) k with h | h <;> simp [hmk, h]
  · push Not at hint
    refine ⟨fun m => if m = ⌊u x⌋ then univ else ∅, fun _ => ∅, fun m => ⟨?_, convex_empty⟩,
      fun z _ hz => absurd hz (hint z), ?_⟩
    · show Convex ℝ (if m = ⌊u x⌋ then univ else ∅)
      split_ifs
      exacts [convex_univ, convex_empty]
    · have hlt : (⌊u x⌋ : ℝ) < u x := lt_of_le_of_ne (Int.floor_le _) fun h => hint _ h.symm
      filter_upwards [hu.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds hlt (Int.lt_floor_add_one (u x)))] with y hy m
      have hne : u y ≠ m := fun h => by
        have h1 : ⌊u x⌋ < m := by exact_mod_cast h ▸ hy.1
        have h2 : m < ⌊u x⌋ + 1 := by exact_mod_cast h ▸ hy.2
        omega
      refine ⟨?_, iff_of_false hne (notMem_empty _)⟩
      show _ ↔ c y ∈ if m = ⌊u x⌋ then univ else ∅
      split_ifs with h
      · subst h
        exact iff_of_true ⟨hy.1.le, hy.2.le⟩ trivial
      · refine iff_of_false (fun hm => h ?_) (notMem_empty _)
        have h1 : m < ⌊u x⌋ + 1 := by
          exact_mod_cast (hm.1.trans_lt hy.2 : (m : ℝ) < _)
        have h2 : ⌊u x⌋ < m + 1 := by
          exact_mod_cast (hy.1.trans_le hm.2 : (_ : ℝ) < m + 1)
        omega

end Coordinate

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N]

/-- Two functions that vary independently along vectors tangent to the boundary are the last two
coordinates of a chart. -/
private theorem exists_pairChart {U : Set N} (hU : IsOpen U) {a b : N → ℝ}
    (ha : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a U) (hb : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ b U) {p : N}
    (hp : p ∈ U) {v w : E3} (hv : (𝓡∂ 3).IsBoundaryPoint p → v 0 = 0)
    (hw : (𝓡∂ 3).IsBoundaryPoint p → w 0 = 0)
    (hav : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p v ≠ (0 : ℝ))
    (hbv : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p v = (0 : ℝ))
    (haw : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) a p w = (0 : ℝ))
    (hbw : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) b p w ≠ (0 : ℝ)) :
    ∃ e : OpenPartialHomeomorph N (EuclideanHalfSpace 3), p ∈ e.source ∧ e.source ⊆ U ∧
      ∀ y ∈ e.source, (e y).val 1 = a y ∧ (e y).val 2 = b y := by
  set c := chartAt (EuclideanHalfSpace 3) p
  have hpc : p ∈ c.source := mem_chart_source _ p
  set W : Set E3 := (𝓡∂ 3).symm ⁻¹' (c.target ∩ c.symm ⁻¹' U) with hW_def
  have hW : IsOpen W := (c.isOpen_inter_preimage_symm hU).preimage (𝓡∂ 3).continuous_symm
  have hWsub : W ∩ Canon.upperHalf ⊆ (extChartAt (𝓡∂ 3) p).target := fun z hz => by
    rw [extChartAt_target, range_modelWithCornersEuclideanHalfSpace]
    exact ⟨hz.1.1, hz.2⟩
  have hqW : (c p).val ∈ W := by
    rw [hW_def, mem_preimage, show (𝓡∂ 3).symm (c p).val = c p from (𝓡∂ 3).left_inv (c p)]
    exact ⟨c.map_source hpc, by rwa [mem_preimage, c.left_inv hpc]⟩
  have hsm : ∀ {h : N → ℝ}, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U →
      ContDiffOn ℝ ∞ (h ∘ (extChartAt (𝓡∂ 3) p).symm) (W ∩ Canon.upperHalf) := fun hh =>
    (hh.comp ((contMDiffOn_extChartAt_symm p).mono hWsub) fun z hz => hz.1.2).contDiffOn
  have hder : ∀ {h : N → ℝ}, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U → ∃ L : E3 →L[ℝ] ℝ,
      HasFDerivWithinAt (h ∘ (extChartAt (𝓡∂ 3) p).symm) L (W ∩ Canon.upperHalf) (c p).val ∧
      ∀ z : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h p z = L z := fun {h} hh => by
    refine ⟨mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) h p, ?_, fun z => rfl⟩
    have hd := ((hh.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [range_modelWithCornersEuclideanHalfSpace] at hd
    refine (hd.mono inter_subset_right).congr (fun z _ => ?_) ?_ <;> rfl
  obtain ⟨La, hLa, hLa'⟩ := hder ha
  obtain ⟨Lb, hLb, hLb'⟩ := hder hb
  rw [hLa'] at hav haw
  rw [hLb'] at hbv hbw
  -- the first coordinate
  obtain ⟨ℓ, K, W', hW', hW'W, hqW', hℓv, hℓw, ⟨u₀, hu₀⟩, hmap⟩ :
      ∃ (ℓ : E3 →L[ℝ] ℝ) (K : ℝ) (W' : Set E3), IsOpen W' ∧ W' ⊆ W ∧ (c p).val ∈ W' ∧
        ℓ v = 0 ∧ ℓ w = 0 ∧ (∃ u₀, ℓ u₀ ≠ 0) ∧
        ∀ q ∈ W' ∩ Canon.upperHalf, 0 ≤ ℓ q + K ∧ (ℓ q + K = 0 ↔ q 0 = 0) := by
    by_cases hb0 : (𝓡∂ 3).IsBoundaryPoint p
    · exact ⟨EuclideanSpace.proj 0, 0, W, hW, subset_rfl, hqW, hv hb0, hw hb0,
        ⟨EuclideanSpace.single 0 1, by simp⟩,
        fun q hq => ⟨by simpa [Canon.upperHalf] using hq.2, by simp⟩⟩
    · have hspan : Submodule.span ℝ ({v, w} : Set E3) < ⊤ :=
        lt_top_iff_ne_top.2 fun htop => by
          have h : Module.finrank ℝ (Submodule.span ℝ ({v, w} : Set E3)) ≤ 2 := by
            refine (finrank_span_le_card ({v, w} : Set E3)).trans ?_
            rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
            exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
          rw [htop, finrank_top, finrank_euclideanSpace_fin] at h
          omega
      obtain ⟨m, hm, hmker⟩ := Submodule.exists_le_ker_of_lt_top _ hspan
      have hp0 : (0 : ℝ) < (c p).val 0 := lt_of_le_of_ne (c p).2 fun h => hb0
        ((Canon.mem_boundary_iff_chart_zero c hpc).2 h.symm)
      let ℓ : E3 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap m
      refine ⟨ℓ, 1 - ℓ (c p).val, W ∩ {q | 0 < q 0 ∧ 0 < ℓ q + (1 - ℓ (c p).val)},
        hW.inter ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
          (isOpen_lt continuous_const (ℓ.continuous.add continuous_const))),
        inter_subset_left, ⟨hqW, hp0, by simp⟩,
        LinearMap.mem_ker.1 (hmker (Submodule.subset_span (mem_insert _ _))),
        LinearMap.mem_ker.1 (hmker (Submodule.subset_span (mem_insert_of_mem _ rfl))),
        ?_, fun q hq => ⟨hq.1.2.2.le, iff_of_false hq.1.2.2.ne' hq.1.2.1.ne'⟩⟩
      by_contra! h
      exact hm (LinearMap.ext h)
  -- the differential of the new coordinates
  let T : E3 →ₗ[ℝ] E3 :=
    { toFun := fun q => !₂[ℓ q, La q, Lb q]
      map_add' := fun q r => by ext k; fin_cases k <;> simp
      map_smul' := fun t q => by ext k; fin_cases k <;> simp }
  have hTsurj : Function.Surjective T := fun q => by
    obtain ⟨s, hs⟩ : ∃ s, ℓ u₀ * s = q 0 := ⟨(ℓ u₀)⁻¹ * q 0, by field_simp⟩
    refine ⟨s • u₀ + ((q 1 - s * La u₀) / La v) • v + ((q 2 - s * Lb u₀) / Lb w) • w, ?_⟩
    ext k
    fin_cases k <;> simp [T, hℓv, hℓw, hbv, haw]
    · linarith
    · rw [div_mul_cancel₀ _ hav]
      ring
    · rw [div_mul_cancel₀ _ hbw]
      ring
  obtain ⟨A, hA⟩ : ∃ A : E3 ≃L[ℝ] E3, (A : E3 →L[ℝ] E3) = T.toContinuousLinearMap :=
    ⟨(LinearEquiv.ofBijective T
      ⟨LinearMap.injective_iff_surjective.2 hTsurj, hTsurj⟩).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun q => rfl⟩
  let F : E3 → E3 := fun q => !₂[ℓ q + K, a ((extChartAt (𝓡∂ 3) p).symm q),
    b ((extChartAt (𝓡∂ 3) p).symm q)]
  have hsub : W' ∩ Canon.upperHalf ⊆ W ∩ Canon.upperHalf := inter_subset_inter_left _ hW'W
  have hF : ContDiffOn ℝ ∞ F (W' ∩ Canon.upperHalf) := contDiffOn_euclidean.2 fun l => by
    fin_cases l
    · simpa [F] using (ℓ.contDiff.contDiffOn.add contDiffOn_const)
    · simpa [F, Function.comp_def] using (hsm ha).mono hsub
    · simpa [F, Function.comp_def] using (hsm hb).mono hsub
  have hFd : HasFDerivWithinAt F T.toContinuousLinearMap (W' ∩ Canon.upperHalf) (c p).val :=
    (hasFDerivWithinAt_euclidean (𝕜 := ℝ)).2 fun l => by
      fin_cases l
      · refine (((ℓ.hasFDerivWithinAt (s := W' ∩ Canon.upperHalf) (x := (c p).val)).add_const
          K).congr (fun z _ => ?_) ?_).congr_fderiv (ContinuousLinearMap.ext fun z => ?_) <;>
          simp [F, T]
      · refine ((hLa.mono hsub).congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun z => ?_) <;> simp [F, T]
      · refine ((hLb.mono hsub).congr (fun z _ => ?_) ?_).congr_fderiv
          (ContinuousLinearMap.ext fun z => ?_) <;> simp [F, T]
  obtain ⟨e, hpe, -, he⟩ := Canon.exists_openPartialHomeomorph_halfSpace hW' hF hqW' A (hA ▸ hFd)
    fun q hq => by simpa [F] using hmap q hq
  refine ⟨c.trans e, ⟨hpc, hpe⟩, fun y hy => ?_, fun y hy => ?_⟩
  · have h : ((𝓡∂ 3).symm (c y).val) ∈ c.target ∩ c.symm ⁻¹' U := hW'W (he (c y) hy.2).1
    rw [show (𝓡∂ 3).symm (c y).val = c y from (𝓡∂ 3).left_inv (c y)] at h
    simpa [c.left_inv hy.1] using h.2
  · have hinv : (extChartAt (𝓡∂ 3) p).symm (c y).val = y :=
      (extChartAt (𝓡∂ 3) p).left_inv (by rw [extChartAt_source]; exact hy.1)
    rw [show (c.trans e) y = e (c y) from rfl, (he (c y) hy.2).2]
    simp only [F]
    rw [hinv]
    simp

/-- **The chart of a transverse pair.**  At each point some chart has as coordinates the imaginary
parts of the maps that are one there, in distinct coordinates tangent to the boundary. -/
theorem IsTransversePair.exists_chart {f g : C(N, Circle)} (h : IsTransversePair f g) (p : N) :
    ∃ (e : OpenPartialHomeomorph N (EuclideanHalfSpace 3)) (i k : Fin 3), p ∈ e.source ∧
      i ≠ k ∧ i ≠ 0 ∧ k ≠ 0 ∧ ∀ y ∈ e.source,
        (f p = 1 → (e y).val i = (f y : ℂ).im) ∧ (g p = 1 → (e y).val k = (g y : ℂ).im) := by
  have hspeed : ∀ {G : C(N, Circle)}, G p = 1 → ∀ X : E3,
      angularSpeed (𝓡∂ 3) G p X = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => (G y : ℂ).im) p X :=
    fun {G} hG X => by
      simp [angularSpeed, realDifferential, hG]
      rfl
  by_cases hf : f p = 1
  · obtain ⟨v, hv0, hv, hv'⟩ := h.exists_pos_left p hf
    rw [hspeed hf] at hv
    by_cases hg : g p = 1
    · obtain ⟨w, hw0, hw, hw'⟩ := h.exists_pos_right p hg
      replace hv' := hv' hg
      replace hw' := hw' hf
      rw [hspeed hg] at hv' hw
      rw [hspeed hf] at hw'
      obtain ⟨e, hpe, -, he⟩ := exists_pairChart isOpen_univ
        (contMDiff_im h.contMDiff_left).contMDiffOn (contMDiff_im h.contMDiff_right).contMDiffOn
        (mem_univ p) hv0 hw0 hv.ne' hv' hw' hw.ne'
      exact ⟨e, 1, 2, hpe, by decide, by decide, by decide,
        fun y hy => ⟨fun _ => (he y hy).1, fun _ => (he y hy).2⟩⟩
    · obtain ⟨e, -, hpe, -, he⟩ := Canon.exists_levelChart isOpen_univ
        (contMDiff_im h.contMDiff_left).contMDiffOn (mem_univ p) ⟨v, hv0, hv.ne'⟩
      exact ⟨e, 2, 1, hpe, by decide, by decide, by decide,
        fun y hy => ⟨fun _ => he y hy, fun hg' => absurd hg' hg⟩⟩
  · by_cases hg : g p = 1
    · obtain ⟨w, hw0, hw, -⟩ := h.exists_pos_right p hg
      rw [hspeed hg] at hw
      obtain ⟨e, -, hpe, -, he⟩ := Canon.exists_levelChart isOpen_univ
        (contMDiff_im h.contMDiff_right).contMDiffOn (mem_univ p) ⟨w, hw0, hw.ne'⟩
      exact ⟨e, 1, 2, hpe, by decide, by decide, by decide,
        fun y hy => ⟨fun hf' => absurd hf' hf, fun _ => he y hy⟩⟩
    · exact ⟨chartAt _ p, 1, 2, mem_chart_source _ p, by decide, by decide, by decide,
        fun y _ => ⟨fun hf' => absurd hf' hf, fun hg' => absurd hg' hg⟩⟩

/-- At each point a chart of the covering space makes the squares and corners convex, and a
square without a corner too, also within the level of the first coordinate. -/
theorem IsTransversePair.exists_gridChart {f g : C(N, Circle)} (h : IsTransversePair f g)
    {X : Type*} [TopologicalSpace X] {π' : X → N} (hπ : IsLocalHomeomorph π') (τ : C(X, ℝ × ℝ))
    (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) (x : X) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 3), x ∈ e.source ∧
      (∀ i, ∃ C, Convex ℝ C ∧ ∀ y ∈ e.source,
        τ y ∈ Topology.Grid.square i ↔ (e y).val ∈ C) ∧
      (∀ z, ∃ C, Convex ℝ C ∧ ∀ y ∈ e.source, τ y = Topology.Grid.corner z ↔ (e y).val ∈ C) ∧
      ∀ i z, τ x = Topology.Grid.corner z → τ x ∈ Topology.Grid.square i → ∃ C, Convex ℝ C ∧
        (e x).val ∈ closure (C ∩ range (Subtype.val : EuclideanHalfSpace 3 → E3) ∩
          {q | q 0 = (e x).val 0}) ∧
        ∀ y ∈ e.source, τ y ∈ Topology.Grid.square i ∧ τ y ≠ τ x ↔ (e y).val ∈ C := by
  obtain ⟨e₁, hxe₁, rfl⟩ := hπ x
  obtain ⟨e, i, k, hpe, hik, hi, hk, he⟩ := h.exists_chart (e₁ x)
  have hxs : x ∈ (e₁.trans e).source := ⟨hxe₁, hpe⟩
  obtain ⟨C, D, hCD, hsgn, hu⟩ := eventually_convex (continuous_fst.comp τ.continuous) hf x
    (c := fun y => (e (e₁ y)).val i) fun h1 => by
      filter_upwards [(e₁.trans e).open_source.mem_nhds hxs] with y hy
      exact (he _ hy.2).1 h1
  obtain ⟨C', D', hCD', hsgn', hv⟩ := eventually_convex (continuous_snd.comp τ.continuous) hg x
    (c := fun y => (e (e₁ y)).val k) fun h1 => by
      filter_upwards [(e₁.trans e).open_source.mem_nhds hxs] with y hy
      exact (he _ hy.2).2 h1
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hu.and hv)
  let π₁ : E3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  let π₂ : E3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) k).toLinearMap
  have hsq : ∀ s : ℤ × ℤ, ∀ y ∈ O, τ y ∈ Topology.Grid.square s ↔
      (e (e₁ y)).val i ∈ C s.1 ∧ (e (e₁ y)).val k ∈ C' s.2 := fun s y hy =>
    and_congr (((hO y hy).1 s.1).1) (((hO y hy).2 s.2).1)
  have hco : ∀ z : ℤ × ℤ, ∀ y ∈ O, τ y = Topology.Grid.corner z ↔
      (e (e₁ y)).val i ∈ D z.1 ∧ (e (e₁ y)).val k ∈ D' z.2 := fun z y hy => by
    rw [Prod.ext_iff]
    exact and_congr (((hO y hy).1 z.1).2) (((hO y hy).2 z.2).2)
  refine ⟨(e₁.trans e).restrOpen O hOo, ⟨hxs, hxO⟩, fun s => ⟨π₁ ⁻¹' C s.1 ∩ π₂ ⁻¹' C' s.2,
    ((hCD _).1.linear_preimage π₁).inter ((hCD' _).1.linear_preimage π₂), fun y hy =>
      hsq s y hy.2⟩,
    fun z => ⟨π₁ ⁻¹' D z.1 ∩ π₂ ⁻¹' D' z.2,
      ((hCD _).2.linear_preimage π₁).inter ((hCD' _).2.linear_preimage π₂), fun y hy =>
      hco z y hy.2⟩, fun s z hxz hxsq => ?_⟩
  obtain ⟨hD, σ, hσ, hC⟩ := hsgn z.1 s.1 (congrArg Prod.fst hxz) hxsq.1
  obtain ⟨hD', ρ, hρ, hC'⟩ := hsgn' z.2 s.2 (congrArg Prod.snd hxz) hxsq.2
  obtain ⟨hxi, hxk⟩ : (e (e₁ x)).val i = 0 ∧ (e (e₁ x)).val k = 0 := by
    simpa [hD, hD'] using (hco z x hxO).1 hxz
  refine ⟨(π₁ ⁻¹' C s.1 ∩ π₂ ⁻¹' C' s.2) ∩ {q | 0 < (σ • π₁ + ρ • π₂) q},
    (((hCD _).1.linear_preimage π₁).inter ((hCD' _).1.linear_preimage π₂)).inter
      (convex_halfSpace_gt (σ • π₁ + ρ • π₂).isLinear 0), ?_, fun y hy => ?_⟩
  · -- points of the square next to the point, off the corner
    let d : E3 := σ • EuclideanSpace.single i 1 + ρ • EuclideanSpace.single k 1
    have hd0 : d 0 = 0 := by simp [d, hi.symm, hk.symm]
    have hdi : d i = σ := by simp [d, hik]
    have hdk : d k = ρ := by simp [d, hik.symm]
    refine mem_closure_of_tendsto (f := fun t : ℝ => (e (e₁ x)).val + t • d) (b := 𝓝[>] 0)
      (tendsto_nhdsWithin_of_tendsto_nhds ?_) ?_
    · simpa using (show Continuous fun t : ℝ => (e (e₁ x)).val + t • d by fun_prop).tendsto 0
    filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
    refine ⟨⟨?_, ⟨⟨(e (e₁ x)).val + t • d, by simpa [hd0] using (e (e₁ x)).2⟩, rfl⟩⟩,
      show ((e (e₁ x)).val + t • d) 0 = (e (e₁ x)).val 0 by simp [hd0]⟩
    have h1 : 0 < σ * (t * σ) := by nlinarith [mul_pos ht (mul_self_pos.2 hσ)]
    have h2 : 0 < ρ * (t * ρ) := by nlinarith [mul_pos ht (mul_self_pos.2 hρ)]
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hC, hC', π₁, π₂, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    simp [hxi, hxk, hdi, hdk, h1.le, h2.le, add_pos h1 h2]
  · rw [hsq s y hy.2, hxz, Ne, hco z y hy.2, hC, hC', hD, hD']
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_singleton_iff, π₁, π₂,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    show (0 ≤ σ * (e (e₁ y)).val i ∧ 0 ≤ ρ * (e (e₁ y)).val k) ∧ _ ↔
      (0 ≤ σ * (e (e₁ y)).val i ∧ 0 ≤ ρ * (e (e₁ y)).val k) ∧
        0 < σ * (e (e₁ y)).val i + ρ * (e (e₁ y)).val k
    refine and_congr_right fun ⟨ha, hb⟩ => ⟨fun hne => ?_, fun hpos ⟨h1, h2⟩ => by
      rw [h1, h2] at hpos; simp at hpos⟩
    rcases (add_nonneg ha hb).lt_or_eq with h | h
    · exact h
    · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg ha hb).1 h.symm
      exact absurd ⟨(mul_eq_zero.1 h1).resolve_left hσ, (mul_eq_zero.1 h2).resolve_left hρ⟩ hne

/-- **The lift of a transverse pair is regular.** -/
theorem IsTransversePair.isRegular_lift {f g : C(N, Circle)} (h : IsTransversePair f g)
    {X : Type*} [TopologicalSpace X] {π' : X → N} (hπ : IsLocalHomeomorph π') (τ : C(X, ℝ × ℝ))
    (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) :
    Topology.Grid.IsRegular τ := by
  refine Topology.Grid.isRegular_of_forall_exists_chart (j := fun q : EuclideanHalfSpace 3 => q.val)
    Topology.IsInducing.subtypeVal (by
      show Convex ℝ (range (Subtype.val : EuclideanHalfSpace 3 → E3))
      rw [Subtype.range_coe_subtype]
      exact convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap.isLinear 0)
    fun x => ?_
  obtain ⟨e, hxe, hsq, hco, hsd⟩ := h.exists_gridChart hπ τ hf hg x
  refine ⟨e, hxe, hsq, hco, fun i z hz hi => ?_⟩
  obtain ⟨C, hC, hcl, hCs⟩ := hsd i z hz hi
  exact ⟨C, hC, closure_mono inter_subset_left hcl, hCs⟩

/-- At a point over a corner a chart of the covering space has the crossing as a coordinate axis
that is tangent to no boundary. -/
theorem IsTransversePair.exists_cornerChart {f g : C(N, Circle)} (h : IsTransversePair f g)
    {X : Type*} [TopologicalSpace X] {π' : X → N} (hπ : IsLocalHomeomorph π') (τ : C(X, ℝ × ℝ))
    (hf : ∀ x, Circle.exp (2 * π * (τ x).1) = f (π' x))
    (hg : ∀ x, Circle.exp (2 * π * (τ x).2) = g (π' x)) {x : X} {z : ℤ × ℤ}
    (hx : τ x = Topology.Grid.corner z) :
    ∃ (e : OpenPartialHomeomorph X (EuclideanHalfSpace 3)) (i k : Fin 3), x ∈ e.source ∧
      i ≠ k ∧ i ≠ 0 ∧ k ≠ 0 ∧
      ∀ y ∈ e.source, τ y = Topology.Grid.corner z ↔ (e y).val i = 0 ∧ (e y).val k = 0 := by
  obtain ⟨e₁, hxe₁, rfl⟩ := hπ x
  obtain ⟨e, i, k, hpe, hik, hi, hk, he⟩ := h.exists_chart (e₁ x)
  have hxs : x ∈ (e₁.trans e).source := ⟨hxe₁, hpe⟩
  have hex : ∀ (u : C(X, ℝ)) (G : C(N, Circle)) (l : Fin 3),
      (∀ y, Circle.exp (2 * π * u y) = G (e₁ y)) → (∀ m : ℤ, u x = m →
        ∀ y ∈ e.source, (e y).val l = (G y : ℂ).im) → ∀ m : ℤ, u x = m →
        ∀ᶠ y in 𝓝 x, u y = m ↔ (e (e₁ y)).val l = 0 := fun u G l hG hl m hm => by
    filter_upwards [eventually_near_int u.continuous hG hm,
      (e₁.trans e).open_source.mem_nhds hxs] with y hy hys
    rw [(hy m).2, show (e (e₁ y)).val l = _ from hl m hm _ hys.2]
    exact and_iff_right rfl
  have hone : ∀ {G : C(N, Circle)} {t : ℝ} {m : ℤ}, Circle.exp (2 * π * t) = G (e₁ x) → t = m →
      G (e₁ x) = 1 := fun {G t m} hG hm => by
    rw [← hG, hm, show 2 * π * (m : ℝ) = m * (2 * π) by ring, Circle.exp_int_mul_two_pi]
  have h1 := hex ⟨fun y => (τ y).1, continuous_fst.comp τ.continuous⟩ f i hf
    (fun m hm y hy => (he y hy).1 (hone (hf x) hm)) z.1 (congrArg Prod.fst hx)
  have h2 := hex ⟨fun y => (τ y).2, continuous_snd.comp τ.continuous⟩ g k hg
    (fun m hm y hy => (he y hy).2 (hone (hg x) hm)) z.2 (congrArg Prod.snd hx)
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (h1.and h2)
  refine ⟨(e₁.trans e).restrOpen O hOo, i, k, ⟨hxs, hxO⟩, hik, hi, hk, fun y hy => ?_⟩
  rw [Prod.ext_iff]
  exact and_congr (hO y hy.2).1 (hO y hy.2).2

end Circle
