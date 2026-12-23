import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Position
import Canon.Other.Proofs.Lemmas.Manifold.Morse

/-!
# Coordinates near the placed sphere

The two stereographic charts of the unit sphere, thickened radially and placed by an isotopy, are
coordinates of space near every point of the placed sphere, which is a coordinate plane in them.
Near a point at which a function has a negative first or second derivative in some direction, the
function descends along that direction or the opposite one.

## Main statements

* `Canon.BridgeSphere.map_thickChart_nhds`: the coordinates are open maps.
* `Canon.exists_descending_direction`: descent along a fixed pair of directions.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon

/-- Near a point where a twice differentiable function has a negative first derivative along `e`,
or a zero one and a negative second one, one of the segments along `e` and `-e` from any nearby
point descends, and ends below the value at the point by a fixed amount. -/
theorem exists_descending_direction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℝ} {U : Set V} (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) {x : V} (hx : x ∈ U)
    {e : V} (he : fderiv ℝ g x e < 0 ∨
      fderiv ℝ g x e = 0 ∧ fderiv ℝ (fderiv ℝ g) x e e < 0) :
    ∃ r > 0, ∀ r' ∈ Ioc 0 r, ∃ c > 0, ∀ᶠ v in 𝓝 x, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      StrictAntiOn (fun t : ℝ => g (v + (t * σ) • e)) (Icc 0 r') ∧
        g (v + (r' * σ) • e) < g x - c := by
  -- the derivative along `e`, and along a line in it
  have hd : ∀ y ∈ U, HasFDerivAt g (fderiv ℝ g y) y := fun y hy =>
    ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hd2 : ∀ y ∈ U, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y := fun y hy =>
    (((hg.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1) le_rfl).differentiableAt
      (by simp)).hasFDerivAt
  have hline : ∀ (v : V) (σ t : ℝ), HasDerivAt (fun t : ℝ => v + (t * σ) • e) (σ • e) t :=
    fun v σ t => by
      simpa using (((hasDerivAt_id t).mul_const σ).smul_const e).const_add v
  have hder : ∀ (v : V) (σ t : ℝ), v + (t * σ) • e ∈ U →
      HasDerivAt (fun t : ℝ => g (v + (t * σ) • e)) (σ * fderiv ℝ g (v + (t * σ) • e) e) t := by
    intro v σ t h
    exact ((hd _ h).comp_hasDerivAt t (hline v σ t)).congr_deriv (by simp)
  have hder2 : ∀ (v : V) (σ t : ℝ), v + (t * σ) • e ∈ U →
      HasDerivAt (fun t : ℝ => fderiv ℝ g (v + (t * σ) • e) e)
        (σ * fderiv ℝ (fderiv ℝ g) (v + (t * σ) • e) e e) t := by
    intro v σ t h
    exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt t
      ((hd2 _ h).comp_hasDerivAt t (hline v σ t))).congr_deriv (by simp)
  -- a ball on which the decisive derivative keeps its sign
  obtain ⟨η, hη, hηU, hsign⟩ : ∃ η > 0, Metric.ball x η ⊆ U ∧
      ((∀ y ∈ Metric.ball x η, fderiv ℝ g y e < 0) ∨
        fderiv ℝ g x e = 0 ∧ ∀ y ∈ Metric.ball x η, fderiv ℝ (fderiv ℝ g) y e e < 0) := by
    rcases he with he | ⟨he, he'⟩
    · have hc : ContinuousAt (fun y => fderiv ℝ g y e) x :=
        (((hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) le_rfl).continuousAt).clm_apply
          continuousAt_const
      obtain ⟨η, hη, hη'⟩ := Metric.mem_nhds_iff.1 ((hU.mem_nhds hx : U ∈ 𝓝 x) |> fun h =>
        inter_mem h (hc.preimage_mem_nhds (Iio_mem_nhds he)))
      exact ⟨η, hη, fun y hy => (hη' hy).1, .inl fun y hy => (hη' hy).2⟩
    · have hc : ContinuousAt (fun y => fderiv ℝ (fderiv ℝ g) y e e) x :=
        ((((hg.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
          le_rfl).continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
      obtain ⟨η, hη, hη'⟩ := Metric.mem_nhds_iff.1 ((hU.mem_nhds hx : U ∈ 𝓝 x) |> fun h =>
        inter_mem h (hc.preimage_mem_nhds (Iio_mem_nhds he')))
      exact ⟨η, hη, fun y hy => (hη' hy).1, .inr ⟨he, fun y hy => (hη' hy).2⟩⟩
  refine ⟨η / 4 / (‖e‖ + 1), by positivity, fun r' hr' => ?_⟩
  have hsmall : ∀ v ∈ Metric.ball x (η / 2), ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ t ∈ Icc 0 r',
      v + (t * σ) • e ∈ Metric.ball x η := by
    intro v hv σ hσ t ht
    rw [Metric.mem_ball, dist_eq_norm] at hv ⊢
    have hσ' : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    have h1 : ‖(t * σ) • e‖ ≤ η / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ', mul_one, abs_of_nonneg ht.1]
      calc t * ‖e‖ ≤ η / 4 / (‖e‖ + 1) * ‖e‖ :=
            mul_le_mul_of_nonneg_right (ht.2.trans hr'.2) (norm_nonneg e)
        _ ≤ η / 4 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg e]
    calc ‖v + (t * σ) • e - x‖ = ‖(v - x) + (t * σ) • e‖ := by rw [add_sub_right_comm]
      _ ≤ ‖v - x‖ + ‖(t * σ) • e‖ := norm_add_le _ _
      _ < η := by linarith
  -- the segments descend
  have hanti : ∀ v ∈ Metric.ball x (η / 2), ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ((σ = 1 ∧ ∀ y ∈ Metric.ball x η, fderiv ℝ g y e < 0) ∨
        (σ * fderiv ℝ g v e ≤ 0 ∧ ∀ y ∈ Metric.ball x η, fderiv ℝ (fderiv ℝ g) y e e < 0)) →
      StrictAntiOn (fun t : ℝ => g (v + (t * σ) • e)) (Icc 0 r') := by
    intro v hv σ hσ hcase
    have hm := fun t ht => hηU (hsmall v hv σ hσ t ht)
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hder v σ t (hm t ht)).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder v σ t (hm t (Ioo_subset_Icc_self ht))).deriv]
    rcases hcase with ⟨rfl, h⟩ | ⟨h0, h⟩
    · simpa using h _ (hsmall v hv 1 hσ t (Ioo_subset_Icc_self ht))
    · have hq : StrictAntiOn (fun t : ℝ => σ * fderiv ℝ g (v + (t * σ) • e) e) (Icc 0 r') := by
        refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs =>
          ((hder2 v σ s (hm s hs)).const_mul σ).continuousAt.continuousWithinAt) fun s hs => ?_
        rw [interior_Icc] at hs
        rw [((hder2 v σ s (hm s (Ioo_subset_Icc_self hs))).const_mul σ).deriv, ← mul_assoc]
        have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [hσ', one_mul]
        exact h _ (hsmall v hv σ hσ s (Ioo_subset_Icc_self hs))
      have := hq (left_mem_Icc.2 hr'.1.le) (Ioo_subset_Icc_self ht) ht.1
      simpa using this.trans_le (by simpa using h0)
  have hxb : x ∈ Metric.ball x (η / 2) := Metric.mem_ball_self (by positivity)
  -- the ends from the point itself are below it
  have hlow : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → StrictAntiOn (fun t : ℝ => g (x + (t * σ) • e)) (Icc 0 r') →
      g (x + (r' * σ) • e) < g x := fun σ _ h => by
    simpa using h (left_mem_Icc.2 hr'.1.le) (right_mem_Icc.2 hr'.1.le) hr'.1
  have hend : ∀ (c : ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) → g (x + (r' * σ) • e) < g x - c →
      ∀ᶠ v in 𝓝 x, g (v + (r' * σ) • e) < g x - c := by
    intro c σ hσ h
    have hc : ContinuousAt (fun v => g (v + (r' * σ) • e)) x :=
      ((hd _ (hηU (hsmall x hxb σ hσ r' (right_mem_Icc.2 hr'.1.le)))).continuousAt).comp
        (f := fun v => v + (r' * σ) • e) (continuousAt_id.add continuousAt_const)
    exact hc.preimage_mem_nhds (Iio_mem_nhds h)
  rcases hsign with hs | ⟨hz, hs⟩
  · have h1 := hlow 1 (.inl rfl) (hanti x hxb 1 (.inl rfl) (.inl ⟨rfl, hs⟩))
    set c := (g x - g (x + (r' * 1) • e)) / 2 with hc
    refine ⟨c, by linarith, ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < η / 2),
      hend c 1 (.inl rfl) (by linarith)] with v hv hv'
    exact ⟨1, .inl rfl, hanti v hv 1 (.inl rfl) (.inl ⟨rfl, hs⟩), hv'⟩
  · have h1 := hlow 1 (.inl rfl) (hanti x hxb 1 (.inl rfl) (.inr ⟨by simp [hz], hs⟩))
    have h2 := hlow (-1) (.inr rfl) (hanti x hxb (-1) (.inr rfl) (.inr ⟨by simp [hz], hs⟩))
    set a := g x - g (x + (r' * 1) • e) with ha
    set b := g x - g (x + (r' * -1) • e) with hb
    set c := min a b / 2 with hc
    have hca : c ≤ a / 2 := by linarith [min_le_left a b]
    have hcb : c ≤ b / 2 := by linarith [min_le_right a b]
    refine ⟨c, half_pos (lt_min (by linarith) (by linarith)), ?_⟩
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < η / 2),
      hend c 1 (.inl rfl) (by linarith), hend c (-1) (.inr rfl) (by linarith)]
      with v hv hv₁ hv₂
    rcases le_total (fderiv ℝ g v e) 0 with h | h
    · exact ⟨1, .inl rfl, hanti v hv 1 (.inl rfl) (.inr ⟨by simpa using h, hs⟩), hv₁⟩
    · exact ⟨-1, .inr rfl, hanti v hv (-1) (.inr rfl) (.inr ⟨by simpa using h, hs⟩), hv₂⟩

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace BridgeSphere

/-- The sign of the third coordinate of a stereographic chart. -/
def chartSign (s : Bool) : ℝ := if s then -1 else 1

/-- The chart of the sphere, thickened radially and placed by an isotopy. -/
def thickChart (φ : AmbientIsotopy) (s : Bool) (z : (ℝ × ℝ) × ℝ) : E :=
  φ.toFun 1 ((1 + z.2) • sphereChart s z.1)

/-- The coordinates of the radially thickened chart. -/
def thickCoord (s : Bool) (p : E) : (ℝ × ℝ) × ℝ :=
  ((p 0 / (‖p‖ + chartSign s * p 2), p 1 / (‖p‖ + chartSign s * p 2)), ‖p‖ - 1)

/-- The thickened chart is smooth. -/
lemma contDiff_thickChart (φ : AmbientIsotopy) (s : Bool) : ContDiff ℝ ∞ (thickChart φ s) :=
  (φ.smooth_at 1).comp ((contDiff_const.add contDiff_snd).smul
    ((contDiff_sphereChart s).comp contDiff_fst))

/-- The thickened chart at height zero is the placed chart. -/
lemma thickChart_zero (φ : AmbientIsotopy) (s : Bool) (y : ℝ × ℝ) :
    thickChart φ s (y, 0) = φ.toFun 1 (sphereChart s y) := by simp [thickChart]

/-- The placed sphere is the coordinate plane of the thickened chart. -/
lemma thickChart_mem_sphere_iff {φ : AmbientIsotopy} {s : Bool} {z : (ℝ × ℝ) × ℝ}
    (hz : -1 < z.2) : thickChart φ s z ∈ φ.toFun 1 '' Metric.sphere 0 1 ↔ z.2 = 0 := by
  rw [thickChart, (φ.injective_at 1).mem_set_image, mem_sphere_zero_iff_norm, norm_smul,
    norm_sphereChart, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < 1 + z.2)]
  constructor <;> intro h <;> linarith

/-- The thickened chart of the unit sphere is left inverse to its coordinates. -/
lemma smul_sphereChart_thickCoord {s : Bool} {p : E} (h : 0 < ‖p‖ + chartSign s * p 2) :
    (1 + (thickCoord s p).2) • sphereChart s (thickCoord s p).1 = p := by
  have hp : 0 < ‖p‖ := norm_pos_iff.2 fun h0 => by simp [h0] at h
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := Tie.norm_sq_coords p
  have hs : chartSign s * chartSign s = 1 := by cases s <;> simp [chartSign]
  set d := ‖p‖ + chartSign s * p 2 with hd
  have hden : 1 + (p 0 / d) ^ 2 + (p 1 / d) ^ 2 = 2 * ‖p‖ / d := by
    field_simp
    linear_combination (p 2 ^ 2) * hs - hsq + (d + ‖p‖ + chartSign s * p 2 - 2 * ‖p‖) * hd
  have hnum : 1 - (p 0 / d) ^ 2 - (p 1 / d) ^ 2 = 2 - 2 * ‖p‖ / d := by linarith [hden]
  have hσ : (if s then (-1 : ℝ) else 1) = chartSign s := rfl
  ext j
  fin_cases j <;> simp [thickCoord, sphereChart, hden, hnum, ← hd, hσ] <;> field_simp
  linear_combination chartSign s * hd + p 2 * hs

/-- The coordinates invert the thickened chart of the unit sphere. -/
lemma thickCoord_smul_sphereChart {s : Bool} {z : (ℝ × ℝ) × ℝ} (hz : -1 < z.2) :
    0 < ‖(1 + z.2) • sphereChart s z.1‖ +
        chartSign s * ((1 + z.2) • sphereChart s z.1) 2 ∧
      thickCoord s ((1 + z.2) • sphereChart s z.1) = z := by
  obtain ⟨⟨u, v⟩, w⟩ := z
  have hw : 0 < 1 + w := by linarith
  have hn : ‖(1 + w) • sphereChart s (u, v)‖ = 1 + w := by
    rw [norm_smul, norm_sphereChart, mul_one, Real.norm_eq_abs, abs_of_pos hw]
  have hden : 0 < 1 + u ^ 2 + v ^ 2 := by positivity
  have hd : (1 + w) + chartSign s * ((1 + w) • sphereChart s (u, v)) 2 =
      2 * (1 + w) / (1 + u ^ 2 + v ^ 2) := by
    cases s <;> simp [sphereChart, chartSign] <;> field_simp <;> ring
  refine ⟨by rw [hn, hd]; positivity, ?_⟩
  simp only [thickCoord, hn, hd]
  refine Prod.ext (Prod.ext ?_ ?_) (by simp)
  · simp [sphereChart]; field_simp
  · simp [sphereChart]; field_simp

/-- The coordinates are continuous where they are defined. -/
lemma continuousAt_thickCoord {s : Bool} {p : E} (h : 0 < ‖p‖ + chartSign s * p 2) :
    ContinuousAt (thickCoord s) p := by
  have hp : ∀ j : Fin 3, ContinuousAt (fun q : E => q j) p := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousAt
  have hd : ContinuousAt (fun q : E => ‖q‖ + chartSign s * q 2) p :=
    continuousAt_id.norm.add ((hp 2).const_mul _)
  exact (((hp 0).div hd h.ne').prodMk ((hp 1).div hd h.ne')).prodMk
    (continuousAt_id.norm.sub continuousAt_const)

/-- The thickened chart carries neighbourhoods onto neighbourhoods. -/
theorem map_thickChart_nhds (φ : AmbientIsotopy) {s : Bool} {z : (ℝ × ℝ) × ℝ} (hz : -1 < z.2) :
    Filter.map (thickChart φ s) (𝓝 z) = 𝓝 (thickChart φ s z) := by
  refine le_antisymm (contDiff_thickChart φ s).continuous.continuousAt ?_
  obtain ⟨hpos, heq⟩ := thickCoord_smul_sphereChart (s := s) hz
  set p := (1 + z.2) • sphereChart s z.1 with hp
  have hU : ∀ᶠ q in 𝓝 p, 0 < ‖q‖ + chartSign s * q 2 :=
    (continuous_norm.add (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).const_mul _)
      ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)
  have hcomp : ∀ᶠ q in 𝓝 (φ.toFun 1 p),
      thickChart φ s (thickCoord s (φ.invFun 1 q)) = q := by
    have hi : Tendsto (φ.invFun 1) (𝓝 (φ.toFun 1 p)) (𝓝 p) := by
      have := (φ.smooth_inv_at 1).continuous.tendsto (φ.toFun 1 p)
      rwa [φ.left_inv] at this
    filter_upwards [hi.eventually hU] with q hq
    rw [thickChart, smul_sphereChart_thickCoord hq, φ.right_inv]
  have ht : Tendsto (fun q => thickCoord s (φ.invFun 1 q)) (𝓝 (φ.toFun 1 p)) (𝓝 z) := by
    have h1 : ContinuousAt (fun q => thickCoord s (φ.invFun 1 q)) (φ.toFun 1 p) :=
      ContinuousAt.comp (g := thickCoord s) (by rw [φ.left_inv]; exact continuousAt_thickCoord hpos)
        (φ.smooth_inv_at 1).continuous.continuousAt
    have h2 := h1.tendsto
    rwa [φ.left_inv, heq] at h2
  intro T hT
  have h3 := ht hT
  filter_upwards [h3, hcomp] with q hq hq'
  exact hq' ▸ hq

end BridgeSphere

end Canon
