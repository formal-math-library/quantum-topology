/-
Points near surfaces that converge.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartLimit

/-!
# Points near converging surfaces

Let surfaces `Z n` in the product of the line with a three-manifold converge to a surface, and let
the points of the sets `D n` be near them in coordinates along the surfaces: up to `o(δ n)` they lie
in normal directions at distances `δ n g`. If `g` is zero at a point, then there the points of `D n`
are within `o(δ n)` of `Z n`. For a fixed surface `g` can be read in any coordinates.

## Main results

* `SeibergWitten.MovingPath.TendstoAxisChart.eventually_exists_norm_sub_le`: points near `Z n`.
* `SeibergWitten.MovingPath.TendstoAxisChart.eventually_norm_sub_le`: a fixed surface.
-/

open Complex EmbeddedContact Filter Manifold Metric Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℕ → ℝ → Y → Fin 3 → ℝ}
  {v' : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {Z : ℕ → Set (ℝ × Y)} {Z' : Set (ℝ × Y)}
  {Ψ : ℕ → ℂ × ℂ → ℝ × Y} {Ψ' : ℂ × ℂ → ℝ × Y} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- Points near `Ψ' p` are points of the coordinates `Ψ n` near `p`. -/
theorem eventually_exists_axisChart_eq (h' : MovingPath.IsAxisChart he v' K Z' Ψ' J')
    (h : ∀ᶠ n in atTop, MovingPath.IsAxisChart he (v n) K (Z n) (Ψ n) (J n))
    (hlim : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p)))
    {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 p) :
    ∀ᶠ x : ℕ × (ℝ × Y) in atTop ×ˢ 𝓝 (Ψ' p), ∃ y ∈ V, Ψ x.1 y = x.2 := by
  obtain ⟨h1, h2⟩ := tendsto_invFunOn_axisChart h' h hlim hp
  filter_upwards [h1, h2.eventually_mem hV] with x hx hx' using ⟨_, hx', Function.invFunOn_eq hx⟩

/-- Changes of coordinates are nearly isometries across the surfaces. -/
theorem exists_tendsto_change_sub (h' : MovingPath.IsAxisChart he v' K Z' Ψ' J')
    (h : ∀ᶠ n in atTop, MovingPath.IsAxisChart he (v n) K (Z n) (Ψ n) (J n))
    (hlim : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p))) :
    ∃ T : ℕ → ℂ × ℂ → ℂ × ℂ,
      Tendsto (fun x : ℕ × (ℂ × ℂ) => T x.1 x.2) (atTop ×ˢ 𝓝 0) (𝓝 0) ∧ ∀ ε > 0,
      ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 0, Ψ x.1 (x.2.1, 0) ∈ Z x.1 ∧
        T x.1 x.2 ∈ ball 0 2 ∧ Ψ' (T x.1 x.2) = Ψ x.1 x.2 ∧
        T x.1 (x.2.1, 0) ∈ ball 0 2 ∧ Ψ' (T x.1 (x.2.1, 0)) = Ψ x.1 (x.2.1, 0) ∧
        ‖T x.1 x.2 - T x.1 (x.2.1, 0) - (0, x.2.2)‖ ≤ ε * ‖x.2.2‖ := by
  obtain ⟨T, hT⟩ := exists_tendsto_change h' h hlim
  obtain ⟨h1, h2, h3⟩ := hT 0 (mem_ball_self two_pos)
  refine ⟨T, h2, fun ε hε => ?_⟩
  have h4 := (h1.and (h3.eventually (closedBall_mem_nhds _ hε))).and (tendsto_fst.eventually h)
  obtain ⟨A, hA, B, hB, h5⟩ := Filter.eventually_prod_iff.1 h4
  obtain ⟨ρ, hρ, h6⟩ := Metric.eventually_nhds_iff_ball.1 (hB.and (ball_mem_nhds 0 two_pos))
  filter_upwards [hA.prod_mk (ball_mem_nhds 0 hρ)] with x hx
  obtain ⟨hxA, hx⟩ := hx
  replace hx : x.2 ∈ ball (0 : ℂ × ℂ) ρ := hx
  have h7 (y : ℂ × ℂ) (hy : y ∈ ball 0 ρ) := h5 hxA (h6 y hy).1
  have hx0 : (x.2.1, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ρ := by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (max_le (norm_fst_le x.2) (by simp)).trans_lt hx
  obtain ⟨⟨⟨-, h8, h9⟩, -⟩, hΨ⟩ := h7 _ hx
  obtain ⟨⟨⟨-, h10, h11⟩, -⟩, -⟩ := h7 _ hx0
  refine ⟨(hΨ.mem_iff _ (h6 _ hx0).2).2 rfl, h8, h9, h10, h11, ?_⟩
  have h12 := (convex_ball (0 : ℂ × ℂ) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (C := ε)
    (f := fun y => T x.1 y - y) (fun y hy => ((h7 y hy).1.1.1.differentiableAt (by simp)).sub
      differentiableAt_id) (fun y hy => by
        have h13 := ((h7 y hy).1.1.1.differentiableAt (by simp)).hasFDerivAt.sub
          (hasFDerivAt_id (𝕜 := ℝ) y)
        exact (congrArg norm h13.fderiv).trans_le
          ((dist_eq_norm _ _).symm.trans_le (h7 y hy).1.2)) hx0 hx
  have h13 : x.2 - (x.2.1, (0 : ℂ)) = (0, x.2.2) := by ext <;> simp
  have h14 : T x.1 x.2 - T x.1 (x.2.1, 0) - (0, x.2.2) =
      T x.1 x.2 - x.2 - (T x.1 (x.2.1, 0) - (x.2.1, 0)) := by
    rw [← h13]
    abel
  rw [h14]
  refine h12.trans_eq ?_
  rw [h13, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]

variable {D : ℕ → Set (ℝ × Y)} {δ : ℕ → ℝ} {g : ℂ → ℂ}

/-- **Points near surfaces**: if the points of `D n` are within `o(δ n)` of the surface `Z n` in
coordinates, then so are the values of smooth functions. -/
theorem _root_.SeibergWitten.MovingPath.TendstoAxisChart.eventually_exists_norm_sub_le
    (h : MovingPath.TendstoAxisChart he v v' Z Z' Ψ Ψ')
    (hg : ContinuousAt g 0) (hg0 : g 0 = 0) (hD : ∀ η > 0, ∀ᶠ n in atTop,
      ∀ x ∈ ball (0 : ℂ × ℂ) (1 / 2), Ψ n x ∈ D n → ‖x.2 - δ n * g x.1‖ ≤ η * δ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × Y → E}
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, E) 1 F (Ψ' 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ × (ℝ × Y) in atTop ×ˢ 𝓝 (Ψ' 0),
      x.2 ∈ D x.1 → ∃ q ∈ Z x.1, ‖F x.2 - F q‖ ≤ ε * δ x.1 := by
  obtain ⟨K, J, J', h', hn, hlim⟩ := h
  obtain ⟨T, hT0, hT⟩ := exists_tendsto_change_sub h' hn hlim
  have hb : ball (0 : ℂ × ℂ) 2 ∈ 𝓝 0 := ball_mem_nhds 0 two_pos
  have hΨ := h'.isBox.contMDiffOn.contMDiffAt hb
  have h1 : ContDiffAt ℝ 1 (F ∘ Ψ') 0 :=
    contMDiffAt_iff_contDiffAt.1 (hF.comp (0 : ℂ × ℂ) (hΨ.of_le (by simp)))
  obtain ⟨C, V, hV, hC⟩ := h1.exists_lipschitzOnWith
  obtain ⟨η, hη, hηC⟩ : ∃ η > 0, C * (2 * (2 * η)) ≤ ε := by
    refine ⟨ε / (4 * (C + 1)), by positivity, ?_⟩
    rw [show (C : ℝ) * (2 * (2 * (ε / (4 * (C + 1))))) = ε * (C / (C + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  have h2 : Tendsto (fun x : ℕ × (ℂ × ℂ) => (x.1, (x.2.1, (0 : ℂ)))) (atTop ×ˢ 𝓝 0)
      (atTop ×ˢ 𝓝 0) := tendsto_fst.prodMk (((continuous_fst.prodMk continuous_const).tendsto'
        (0 : ℂ × ℂ) 0 rfl).comp tendsto_snd)
  have h3 := hT0.eventually hV
  have h4 := (hT0.comp h2).eventually hV
  have h5 : ∀ᶠ y : ℂ × ℂ in 𝓝 0, ‖g y.1‖ ≤ η := by
    have h6 : Tendsto (fun y : ℂ × ℂ => g y.1) (𝓝 0) (𝓝 0) := by
      have h7 := hg.tendsto.comp (continuous_fst.tendsto (0 : ℂ × ℂ))
      rwa [hg0] at h7
    filter_upwards [h6 (closedBall_mem_nhds 0 hη)] with y hy using mem_closedBall_zero_iff.1 hy
  have h6 := (((hT 1 one_pos).and (h3.and h4)).and ((tendsto_fst.eventually (hD η hη)).and
    (tendsto_snd.eventually (h5.and (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))))))
  obtain ⟨A, hA, B, hB, h7⟩ := Filter.eventually_prod_iff.1 h6
  filter_upwards [eventually_exists_axisChart_eq h' hn hlim (mem_ball_self two_pos) hB,
    tendsto_fst.eventually hA] with x hx hxA hxD
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨⟨⟨h8, h9, h10, h11, h12, h13⟩, (h14 : T x.1 y ∈ V), (h15 : T x.1 (y.1, 0) ∈ V)⟩,
    h17, h18, h19⟩ := h7 hxA hy
  dsimp only at h8 h9 h10 h11 h12 h13 h17 h18 h19
  refine ⟨_, h8, ?_⟩
  have h20 := h17 y h19 (hyx ▸ hxD)
  have h21 := hC.dist_le_mul _ h14 _ h15
  rw [dist_eq_norm, dist_eq_norm, Function.comp_apply, Function.comp_apply, h10, h12, hyx] at h21
  have hδ : 0 ≤ δ x.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h20) hη
  have h22 : ‖y.2‖ ≤ 2 * η * δ x.1 := by
    have h23 := norm_sub_norm_le y.2 (δ x.1 * g y.1)
    rw [norm_mul, norm_real, Real.norm_of_nonneg hδ] at h23
    nlinarith [mul_le_mul_of_nonneg_left h18 hδ]
  have h23 : ‖T x.1 y - T x.1 (y.1, 0)‖ ≤ 2 * (2 * η) * δ x.1 := by
    have h24 := norm_sub_norm_le (T x.1 y - T x.1 (y.1, 0)) (0, y.2)
    have h25 : ‖((0 : ℂ), y.2)‖ = ‖y.2‖ := by simp [Prod.norm_mk]
    linarith
  calc _ ≤ C * ‖T x.1 y - T x.1 (y.1, 0)‖ := h21
    _ ≤ C * (2 * (2 * η) * δ x.1) := by gcongr
    _ = C * (2 * (2 * η)) * δ x.1 := by ring
    _ ≤ ε * δ x.1 := by gcongr

/-- **Points near a fixed surface** in fixed coordinates along it. -/
theorem _root_.SeibergWitten.MovingPath.TendstoAxisChart.eventually_norm_sub_le
    (h : MovingPath.TendstoAxisChart he v v' (fun _ => Z') Z' Ψ Ψ')
    (hg : ContinuousAt g 0) (hD : ∀ η > 0, ∀ᶠ n in atTop,
      ∀ x ∈ ball (0 : ℂ × ℂ) (1 / 2), Ψ n x ∈ D n → ‖x.2 - δ n * g x.1‖ ≤ η * δ n)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℕ × (ℂ × ℂ) in atTop ×ˢ 𝓝 0, Ψ' x.2 ∈ D x.1 →
      ‖x.2.2 - δ x.1 * g 0‖ ≤ ε * δ x.1 := by
  obtain ⟨K, J, J', h', hn, hlim⟩ := h
  obtain ⟨T, hT0, hT⟩ := exists_tendsto_change_sub h' hn hlim
  have hb : ball (0 : ℂ × ℂ) 2 ∈ 𝓝 0 := ball_mem_nhds 0 two_pos
  have hΨ := h'.isBox.contMDiffOn.contMDiffAt hb
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η > 0, η ≤ 1 ∧ η * (‖g 0‖ + 4) ≤ ε := by
    have h1 : 0 < ‖g 0‖ + 4 := by positivity
    exact ⟨min 1 (ε / (‖g 0‖ + 4)), lt_min one_pos (div_pos hε h1), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) h1.le).trans_eq (div_mul_cancel₀ _ h1.ne')⟩
  have h5 : ∀ᶠ y : ℂ × ℂ in 𝓝 0, ‖g y.1 - g 0‖ ≤ η := by
    have h6 : Tendsto (fun y : ℂ × ℂ => g y.1) (𝓝 0) (𝓝 (g 0)) :=
      hg.tendsto.comp (continuous_fst.tendsto (0 : ℂ × ℂ))
    filter_upwards [h6 (closedBall_mem_nhds _ hη)] with y hy using mem_closedBall_iff_norm.1 hy
  have h6 := ((hT η hη).and ((tendsto_fst.eventually (hD η hη)).and
    (tendsto_snd.eventually (h5.and (ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))))))
  obtain ⟨A, hA, B, hB, h7⟩ := Filter.eventually_prod_iff.1 h6
  have h8 := (tendsto_fst.prodMk (hΨ.continuousAt.tendsto.comp tendsto_snd)).eventually
    (eventually_exists_axisChart_eq h' hn hlim (mem_ball_self two_pos) hB)
  filter_upwards [h8, tendsto_fst.eventually hA, tendsto_snd.eventually hb] with x hx hxA hxb hxD
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨⟨h8, h9, h10, h11, h12, h13⟩, h17, h18, h19⟩ := h7 hxA hy
  dsimp only [Function.comp_apply] at hyx h8 h9 h10 h11 h12 h13 h17 h18 h19
  have h14 : T x.1 y = x.2 := h'.isBox.injOn h9 hxb (h10.trans hyx)
  have h15 : (T x.1 (y.1, 0)).2 = 0 := (h'.mem_iff _ h11).1 (h12 ▸ h8)
  have h16 : ‖x.2.2 - y.2‖ ≤ η * ‖y.2‖ := by
    refine le_trans (le_of_eq ?_) ((norm_snd_le _).trans h13)
    rw [h14, Prod.snd_sub, Prod.snd_sub, h15, sub_zero]
  have h20 := h17 y h19 (hyx ▸ hxD)
  have hδ : 0 ≤ δ x.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h20) hη
  have h21 : ‖(δ x.1 : ℂ) * (g y.1 - g 0)‖ ≤ η * δ x.1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hδ, mul_comm]
    gcongr
  have h22 : ‖(δ x.1 : ℂ) * g 0‖ = δ x.1 * ‖g 0‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hδ]
  have h23 : ‖y.2 - δ x.1 * g 0‖ ≤ 2 * η * δ x.1 := by
    have h24 := norm_add_le (y.2 - δ x.1 * g y.1) (δ x.1 * (g y.1 - g 0))
    rw [show y.2 - δ x.1 * g y.1 + δ x.1 * (g y.1 - g 0) = y.2 - δ x.1 * g 0 by ring] at h24
    linarith
  have h24 : ‖y.2‖ ≤ (‖g 0‖ + 2) * δ x.1 := by
    have h25 := norm_sub_norm_le y.2 (δ x.1 * g 0)
    nlinarith
  have h25 := norm_add_le (x.2.2 - y.2) (y.2 - δ x.1 * g 0)
  rw [sub_add_sub_cancel] at h25
  calc _ ≤ η * ((‖g 0‖ + 2) * δ x.1) + 2 * η * δ x.1 :=
        h25.trans (add_le_add (h16.trans (mul_le_mul_of_nonneg_left h24 hη.le)) h23)
    _ = η * (‖g 0‖ + 4) * δ x.1 := by ring
    _ ≤ ε * δ x.1 := by gcongr

end SeibergWitten.VortexPosition
