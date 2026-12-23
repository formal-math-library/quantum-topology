/-
Pushing the contents of a ball past a compact family of curves by a homeomorphism.
-/
import Canon.Lemmas.Schoenflies.Radial
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Pushing a ball past a family of curves

In a real inner product space of finite dimension at least `3`, a region that a homeomorphism
maps into a ball can be moved, by a homeomorphism that fixes a given compact family of smooth
curves outside that region, to the far side of a plane which has the curves on its near side.

The homeomorphism is a composite of two moves.  The ball is first shrunk radially about its
centre, keeping the curves fixed, so that the region comes to lie near a point `a`.  Then a shear
along a line through `a` that misses the curves translates a neighbourhood of `a` as far as one
wishes along the line, keeping fixed all points at some distance from the line.  Such a line exists
because the lines through `a` that meet a smooth curve sweep out a set of Hausdorff dimension at
most `2`.

## Main results

* `PushOut.exists_homeomorph_shrink`: a radial homeomorphism shrinking a ball, the identity far
  from its centre.
* `PushOut.exists_homeomorph_push`: a shear translating a neighbourhood of a point along a line,
  the identity far from the line.
* `PushOut.exists_line_disjoint`: a line through a point missing countably many smooth curves.
* `PushOut.exists_homeomorph_push_out`: the statement above.
-/

open Set Metric Topology Module
open Schoenflies

namespace PushOut

section Shrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The composite of a stretch beyond `r₁`, a homothety of ratio `κ` and a stretch beyond `r₂` is
the homothety of ratio `κ` up to `r₁`. -/
theorem stretch_stretch_stretch_of_le {r₁ r₂ M κ M' s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ r₁)
    (hκ0 : 0 ≤ κ) (hκ : κ * r₁ ≤ r₂) :
    stretch r₂ M' (stretch 0 (κ - 1) (stretch r₁ M s)) = κ * s := by
  rw [stretch_of_le hs, stretch_of_ge hs0]
  have h1 : s + (κ - 1) * (s - 0) = κ * s := by ring
  rw [h1]
  have h2 : κ * s ≤ r₂ := le_trans (mul_le_mul_of_nonneg_left hs hκ0) hκ
  rw [stretch_of_le h2]

/-- The composite of a stretch beyond `r₁` by `1 + M`, the homothety of ratio
`κ = r₂ / (r₂ + M (r₂ - r₁))` and a stretch beyond `r₂` by `1 + M'`,
`M' = -M r₁ / ((1 + M) r₂)`, is the identity from `r₂` on. -/
theorem stretch_stretch_stretch_of_ge {r₁ r₂ M s : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂)
    (hM : 0 < M) (hs : r₂ ≤ s) :
    stretch r₂ (-(M * r₁) / ((1 + M) * r₂))
      (stretch 0 (r₂ / (r₂ + M * (r₂ - r₁)) - 1) (stretch r₁ M s)) = s := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ h12
  have hD : 0 < r₂ + M * (r₂ - r₁) := by nlinarith
  have h1 : stretch r₁ M s = s + M * (s - r₁) := stretch_of_ge (by linarith)
  have h5 : r₂ + M * (r₂ - r₁) ≤ s + M * (s - r₁) := by
    nlinarith [mul_nonneg hM.le (sub_nonneg.2 hs)]
  have h2 : 0 ≤ s + M * (s - r₁) := hD.le.trans h5
  rw [h1, stretch_of_ge h2]
  have h3 : s + M * (s - r₁) + (r₂ / (r₂ + M * (r₂ - r₁)) - 1) * (s + M * (s - r₁) - 0) =
      r₂ * (s + M * (s - r₁)) / (r₂ + M * (r₂ - r₁)) := by
    field_simp
    ring
  rw [h3]
  have h4 : r₂ ≤ r₂ * (s + M * (s - r₁)) / (r₂ + M * (r₂ - r₁)) := by
    rw [le_div_iff₀ hD]
    exact mul_le_mul_of_nonneg_left h5 hr₂.le
  rw [stretch_of_ge h4]
  have hM1 : (1 + M) ≠ 0 := by linarith
  field_simp
  ring

/-- A radial homeomorphism which shrinks a ball and is the identity far away: for
`0 ≤ r₁ < r₂` and `δ > 0` there is a homeomorphism of `E` which fixes every point at distance at
least `r₂` from `p` and maps the closed ball of radius `r₁` about `p` into the open ball of radius
`δ` about `p`. -/
theorem exists_homeomorph_shrink (p : E) {r₁ r₂ δ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂)
    (hδ : 0 < δ) :
    ∃ Ψ : E ≃ₜ E, (∀ x, r₂ ≤ ‖x - p‖ → Ψ x = x) ∧ ∀ x, ‖x - p‖ ≤ r₁ → ‖Ψ x - p‖ < δ := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ h12
  have h21 : 0 < r₂ - r₁ := sub_pos.2 h12
  obtain ⟨M, hM, hMδ⟩ : ∃ M : ℝ, 0 < M ∧ r₁ * r₂ < δ * (r₂ + M * (r₂ - r₁)) := by
    refine ⟨r₁ * r₂ / (δ * (r₂ - r₁)) + 1, by positivity, ?_⟩
    have h1 : δ * (r₂ + (r₁ * r₂ / (δ * (r₂ - r₁)) + 1) * (r₂ - r₁)) =
        r₁ * r₂ + δ * (r₂ + (r₂ - r₁)) := by
      field_simp
      ring
    rw [h1]
    have : 0 < δ * (r₂ + (r₂ - r₁)) := by positivity
    linarith
  have hD : 0 < r₂ + M * (r₂ - r₁) := by positivity
  set κ : ℝ := r₂ / (r₂ + M * (r₂ - r₁)) with hκ
  set M' : ℝ := -(M * r₁) / ((1 + M) * r₂) with hM'
  have hκ0 : 0 < κ := div_pos hr₂ hD
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one hD]
    nlinarith
  have hM'1 : -1 < M' := by
    rw [hM', lt_div_iff₀ (by positivity)]
    nlinarith
  have hMa : (-1 : ℝ) < M := by linarith
  have hκa : (-1 : ℝ) < κ - 1 := by linarith
  refine ⟨(stretchHomeo p hr₁ hMa).trans ((stretchHomeo p le_rfl hκa).trans
    (stretchHomeo p hr₂.le hM'1)), ?_, ?_⟩
  · intro x hx
    have h0 : ∀ {r N : ℝ}, 0 ≤ r → stretch r N 0 = 0 := fun hr => stretch_zero hr _
    have e1 : (stretchHomeo p le_rfl hκa) ((stretchHomeo p hr₁ hMa) x) =
        radialFun p (fun s => stretch 0 (κ - 1) (stretch r₁ M s)) x :=
      radialFun_radialFun (h0 le_rfl) (h0 hr₁) (fun _ hs => stretch_nonneg hr₁ hMa hs) x
    have e2 : (stretchHomeo p hr₂.le hM'1)
        (radialFun p (fun s => stretch 0 (κ - 1) (stretch r₁ M s)) x) =
        radialFun p (fun s => stretch r₂ M' (stretch 0 (κ - 1) (stretch r₁ M s))) x :=
      radialFun_radialFun (h0 hr₂.le) (by simp only [h0 hr₁, h0 le_rfl])
        (fun _ hs => stretch_nonneg le_rfl hκa (stretch_nonneg hr₁ hMa hs)) x
    change (stretchHomeo p hr₂.le hM'1) ((stretchHomeo p le_rfl hκa)
      ((stretchHomeo p hr₁ hMa) x)) = x
    rw [e1, e2]
    exact radialFun_eq_self (stretch_stretch_stretch_of_ge hr₁ h12 hM hx)
  · intro x hx
    change ‖(stretchHomeo p hr₂.le hM'1) ((stretchHomeo p le_rfl hκa)
      ((stretchHomeo p hr₁ hMa) x)) - p‖ < δ
    rw [norm_stretchHomeo_sub, norm_stretchHomeo_sub, norm_stretchHomeo_sub,
      stretch_stretch_stretch_of_le (norm_nonneg _) hx hκ0.le (by nlinarith)]
    calc κ * ‖x - p‖ ≤ κ * r₁ := mul_le_mul_of_nonneg_left hx hκ0.le
      _ < δ := by
        rw [hκ, div_mul_eq_mul_div, div_lt_iff₀ hD]
        linarith

end Shrink

section Shear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shear `x ↦ x + f x • e` along a vector `e`, for a continuous real function `f` that is
invariant under the translations along `e`; its inverse is `x ↦ x - f x • e`. -/
noncomputable def shear (e : E) (f : E → ℝ) (hf : Continuous f)
    (hfe : ∀ (x : E) (s : ℝ), f (x + s • e) = f x) : E ≃ₜ E where
  toFun x := x + f x • e
  invFun x := x - f x • e
  left_inv x := by
    simp only [hfe]
    abel
  right_inv x := by
    have h : f (x - f x • e) = f x := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact hfe x _
    simp only [h]
    abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear moves `x` to `x + f x • e`. -/
@[simp] theorem shear_apply (e : E) (f : E → ℝ) (hf : Continuous f)
    (hfe : ∀ (x : E) (s : ℝ), f (x + s • e) = f x) (x : E) :
    shear e f hf hfe x = x + f x • e := rfl

/-- The distance from `x` to the line through `a` with unit direction `u`. -/
noncomputable def lineDist (a u x : E) : ℝ := ‖x - (a + inner ℝ u (x - a) • u)‖

/-- The distance to a line is a continuous function. -/
theorem continuous_lineDist (a u : E) : Continuous (lineDist a u) := by
  unfold lineDist
  fun_prop

/-- The distance to a line does not change under translations along the line. -/
theorem lineDist_add_smul {a u : E} (hu : ‖u‖ = 1) (x : E) (s : ℝ) :
    lineDist a u (x + s • u) = lineDist a u x := by
  unfold lineDist
  congr 1
  have h1 : inner ℝ u (x + s • u - a) = inner ℝ u (x - a) + s := by
    have : x + s • u - a = (x - a) + s • u := by abel
    rw [this, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    ring
  rw [h1, add_smul]
  abel

/-- The foot of the perpendicular is the nearest point of the line. -/
theorem lineDist_le {a u : E} (hu : ‖u‖ = 1) (x : E) (s : ℝ) :
    lineDist a u x ≤ ‖x - (a + s • u)‖ := by
  unfold lineDist
  set c : ℝ := inner ℝ u (x - a) with hc
  set w : E := x - (a + c • u) with hw
  have h1 : x - (a + s • u) = w + (c - s) • u := by
    rw [hw, sub_smul]
    abel
  have h2 : inner ℝ w ((c - s) • u) = 0 := by
    have h3 : inner ℝ w u = 0 := by
      have : w = (x - a) - c • u := by rw [hw]; abel
      rw [this, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, real_inner_comm,
        ← hc]
      simp
    rw [inner_smul_right, h3, mul_zero]
  have h4 : ‖w‖ ^ 2 ≤ ‖w + (c - s) • u‖ ^ 2 := by
    rw [norm_add_sq_real, h2]
    nlinarith [sq_nonneg ‖(c - s) • u‖]
  rw [h1]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4

/-- The distance to a line through `a` is at most the distance to `a`. -/
theorem lineDist_le_norm_sub {a u : E} (hu : ‖u‖ = 1) (x : E) : lineDist a u x ≤ ‖x - a‖ := by
  simpa using lineDist_le (a := a) hu x 0

/-- A homeomorphism which pushes a neighbourhood of a point along a line and keeps everything
far from the line fixed.  Let `u` be a unit vector, `η > 0` and `T` real.  There is a
homeomorphism of `E` which translates every point at distance at most `η / 2` from `a` by `T • u`
and fixes every point whose distance to the line through `a` with direction `u` is at least
`η`. -/
theorem exists_homeomorph_push (a : E) {u : E} (hu : ‖u‖ = 1) {η : ℝ} (hη : 0 < η) (T : ℝ) :
    ∃ F : E ≃ₜ E, (∀ x, ‖x - a‖ ≤ η / 2 → F x = x + T • u) ∧
      ∀ x, (∀ s : ℝ, η ≤ ‖x - (a + s • u)‖) → F x = x := by
  set ψ : ℝ → ℝ := fun d => max 0 (min 1 (2 - 2 * d / η)) with hψ
  have hψc : Continuous ψ := by
    rw [hψ]
    fun_prop
  refine ⟨shear u (fun x => T * ψ (lineDist a u x))
    (continuous_const.mul (hψc.comp (continuous_lineDist a u)))
    (fun x s => by rw [lineDist_add_smul hu]), fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : lineDist a u x ≤ η / 2 := (lineDist_le_norm_sub hu x).trans hx
    have h2 : ψ (lineDist a u x) = 1 := by
      have h3 : 1 ≤ 2 - 2 * lineDist a u x / η := by
        rw [le_sub_comm, mul_div_assoc]
        have : lineDist a u x / η ≤ 1 / 2 := by
          rw [div_le_iff₀ hη]
          linarith
        linarith
      simp only [hψ]
      rw [min_eq_left h3, max_eq_right zero_le_one]
    rw [shear_apply, h2, mul_one]
  · have h1 : η ≤ lineDist a u x := hx _
    have h2 : ψ (lineDist a u x) = 0 := by
      have h3 : 2 - 2 * lineDist a u x / η ≤ 0 := by
        rw [sub_nonpos, mul_div_assoc]
        have : 1 ≤ lineDist a u x / η := by
          rw [le_div_iff₀ hη]
          linarith
        linarith
      simp only [hψ]
      rw [min_eq_right (h3.trans zero_le_one), max_eq_left h3]
    rw [shear_apply, h2, mul_zero, zero_smul, add_zero]

end Shear

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A line through a point that misses countably many curves.  In a real vector space of finite
dimension at least `3`, let `γ i` be countably many continuously differentiable curves and `a` a
point on none of them.  Then some line through `a` meets none of the curves: there is a unit
vector `u` with `γ i t ≠ a + s • u` for all `i`, `t` and `s`. -/
theorem exists_line_disjoint (hE : 3 ≤ finrank ℝ E) {ι : Type*} [Countable ι] (γ : ι → ℝ → E)
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) (a : E) (ha : ∀ i t, γ i t ≠ a) :
    ∃ u : E, ‖u‖ = 1 ∧ ∀ (i : ι) (t s : ℝ), γ i t ≠ a + s • u := by
  set G : ι → ℝ × ℝ → E := fun i q => a + q.2 • (γ i q.1 - a) with hG
  have hGc : ∀ i, ContDiff ℝ 1 (G i) := fun i =>
    contDiff_const.add (contDiff_snd.smul (((hγ i).comp contDiff_fst).sub contDiff_const))
  have hdim : dimH (⋃ i, range (G i)) < finrank ℝ E := by
    rw [dimH_iUnion]
    have h2 : (⨆ i, dimH (range (G i))) ≤ ((2 : ℕ) : ENNReal) := by
      refine iSup_le fun i => ?_
      have := (hGc i).dimH_range_le
      rwa [finrank_prod, finrank_self] at this
    refine lt_of_le_of_lt h2 ?_
    exact_mod_cast (by omega : 2 < finrank ℝ E)
  have hdense : Dense (⋃ i, range (G i))ᶜ := dense_compl_of_dimH_lt_finrank hdim
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨b, hb⟩ := exists_ne a
  obtain ⟨c, hc, hca⟩ := hdense.exists_mem_open isOpen_compl_singleton ⟨b, hb⟩
  have hca' : c - a ≠ 0 := sub_ne_zero.2 hca
  have hn : ‖c - a‖ ≠ 0 := norm_ne_zero_iff.2 hca'
  refine ⟨(‖c - a‖⁻¹ : ℝ) • (c - a), norm_smul_inv_norm hca', fun i t s hst => hc ?_⟩
  have hs : s ≠ 0 := by
    rintro rfl
    exact ha i t (by simpa using hst)
  refine mem_iUnion.2 ⟨i, (t, ‖c - a‖ / s), ?_⟩
  simp only [hG]
  rw [hst, add_sub_cancel_left, smul_smul, smul_smul]
  have : ‖c - a‖ / s * s * ‖c - a‖⁻¹ = 1 := by
    field_simp
  rw [this, one_smul]
  abel

end Line

section Main

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pushing the inside of a ball past a family of curves.  In a real inner product space of finite
dimension at least `3`, let `h` be a homeomorphism, `γ i` countably many continuously
differentiable curves whose union is compact, and suppose that `h` maps the curves outside the
open ball of radius `r₂` about `p`.  Then for `0 ≤ r₁ < r₂` there are a homeomorphism `G`, a unit
vector `u` and a level `c` such that `G` fixes the curves pointwise, the curves lie in the
half-space `⟪u, x⟫ < c`, and `G` maps every point that `h` sends into the closed ball of radius
`r₁` about `p` into the half-space `c < ⟪u, x⟫`. -/
theorem exists_homeomorph_push_out (hE : 3 ≤ finrank ℝ E) (h : E ≃ₜ E) (p : E) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) {ι : Type*} [Countable ι] (γ : ι → ℝ → E)
    (hγ : ∀ i, ContDiff ℝ 1 (γ i)) (hK : IsCompact (⋃ i, range (γ i)))
    (hout : ∀ i t, r₂ ≤ ‖h (γ i t) - p‖) :
    ∃ (G : E ≃ₜ E) (u : E) (c : ℝ), ‖u‖ = 1 ∧
      (∀ i t, G (γ i t) = γ i t ∧ inner ℝ u (γ i t) < c) ∧
      ∀ x, ‖h x - p‖ ≤ r₁ → c < inner ℝ u (G x) := by
  have hr₂ : 0 < r₂ := lt_of_le_of_lt hr₁ h12
  set a : E := h.symm p with ha
  have haγ : ∀ i t, γ i t ≠ a := by
    intro i t hia
    have h1 := hout i t
    rw [hia, ha, Homeomorph.apply_symm_apply, sub_self, norm_zero] at h1
    exact absurd h1 (not_le.2 hr₂)
  obtain ⟨u, hu, hline⟩ := exists_line_disjoint hE γ hγ a haγ
  -- the curves stay at a positive distance from the line
  obtain ⟨η, hη, hηK⟩ : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ ⋃ i, range (γ i), η ≤ lineDist a u x := by
    rcases (⋃ i, range (γ i)).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun x hx => by simp [h0] at hx⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (continuous_lineDist a u).continuousOn
      refine ⟨lineDist a u x₀, lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_, fun x hx => hmin hx⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx₀
      have h1 : γ i t - (a + inner ℝ u (γ i t - a) • u) = 0 := norm_eq_zero.1 h0.symm
      exact hline i t _ (sub_eq_zero.1 h1)
  -- the curves are bounded in the direction `u`
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ ⋃ i, range (γ i), inner ℝ u x ≤ R := by
    have hc : Continuous fun x : E => inner ℝ u x := continuous_const.inner continuous_id
    obtain ⟨R, hR⟩ := (hK.image hc).bddAbove
    exact ⟨R, fun x hx => hR (mem_image_of_mem _ hx)⟩
  -- shrink the ball so that its preimage lies near `a`
  obtain ⟨δ, hδ, hδa⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y, ‖y - p‖ < δ → ‖h.symm y - a‖ < η / 2 := by
    obtain ⟨δ, hδ, hδa⟩ := Metric.continuousAt_iff.1 h.symm.continuous.continuousAt (η / 2)
      (half_pos hη)
    exact ⟨δ, hδ, fun y hy => by simpa [dist_eq_norm, ha] using hδa (by simpa [dist_eq_norm] using hy)⟩
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_homeomorph_shrink p hr₁ h12 hδ
  obtain ⟨F, hF1, hF2⟩ := exists_homeomorph_push a hu hη (R - inner ℝ u a + η / 2 + 2)
  refine ⟨(h.trans Ψ).trans (h.symm.trans F), u, R + 1, hu, fun i t => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · have hmem : γ i t ∈ ⋃ i, range (γ i) := mem_iUnion.2 ⟨i, t, rfl⟩
    change F (h.symm (Ψ (h (γ i t)))) = γ i t
    rw [hΨ1 _ (hout i t), Homeomorph.symm_apply_apply]
    exact hF2 _ fun s => (hηK _ hmem).trans (lineDist_le hu _ s)
  · have hmem : γ i t ∈ ⋃ i, range (γ i) := mem_iUnion.2 ⟨i, t, rfl⟩
    linarith [hR _ hmem]
  · change R + 1 < inner ℝ u (F (h.symm (Ψ (h x))))
    have h1 : ‖h.symm (Ψ (h x)) - a‖ < η / 2 := hδa _ (hΨ2 _ hx)
    rw [hF1 _ h1.le, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    have h2 : |inner ℝ u (h.symm (Ψ (h x)) - a)| ≤ ‖u‖ * ‖h.symm (Ψ (h x)) - a‖ :=
      abs_real_inner_le_norm _ _
    rw [hu, one_mul, inner_sub_right] at h2
    have h3 := (abs_le.1 h2).1
    linarith

end Main

end PushOut
