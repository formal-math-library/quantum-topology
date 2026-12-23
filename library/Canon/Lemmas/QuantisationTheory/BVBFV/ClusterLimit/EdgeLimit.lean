/-
An edge of a shrinking cluster at a seam tends to its flat form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Velocity

/-!
# Edges of shrinking clusters

Let a form in the difference of two images extend in polar coordinates `(ρ, b, V)` of the
difference to a continuous form, down to `ρ = 0`, where the projection of `V` does not vanish.
The images are those of two points `w + r a`, `w + r b` near a point `w` at height zero, with
regularised heights of width `r σ`, or, more generally, with any height `r τ` comparable with the
size of the pair.  On velocities which scale the pair up to a bounded multiple of its size, the
form is then bounded and differs from its flat limit at `w` by a modulus in `r` alone.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.IsPairModel`: the hypotheses on the form and the images.
* `QuantisationTheory.BVBFV.ClusterLimit.IsEdgeModel`: those with a bound below for the heights.
* `QuantisationTheory.BVBFV.ClusterLimit.scaledEdge`, `flatEdge`: the form at radius `r`, and flat.
* `QuantisationTheory.BVBFV.ClusterLimit.IsEdgeTame`: velocities which scale a pair.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.IsPairModel.exists_pair_limit`: any height.
* `QuantisationTheory.BVBFV.ClusterLimit.IsEdgeModel.exists_edge_limit`: the regularised heights.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Topology
open QuantisationTheory.BVBFV.SeamRegularisation

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- A continuous map on a compact set has a modulus. -/
theorem exists_modulus {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] {T : Set α}
    (hT : IsCompact T) {f : α → β} (hf : ContinuousOn f T) :
    ∃ μ : ℝ → ℝ, Tendsto μ (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, 0 ≤ μ δ) ∧
      ∀ δ, ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ δ → dist (f x) (f y) ≤ μ δ := by
  let A : ℝ → Set ℝ := fun δ =>
    (fun p : α × α => dist (f p.1) (f p.2)) '' {p ∈ T ×ˢ T | dist p.1 p.2 ≤ δ}
  have hb : ∀ δ, BddAbove (A δ) := fun δ => by
    obtain ⟨B, hB⟩ := Metric.isBounded_iff.1 (hT.image_of_continuousOn hf).isBounded
    exact ⟨B, by rintro - ⟨p, ⟨⟨h1, h2⟩, -⟩, rfl⟩; exact hB ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩⟩
  have h0 : ∀ δ, 0 ≤ sSup (A δ) := fun δ => Real.sSup_nonneg (by rintro - ⟨p, -, rfl⟩; positivity)
  refine ⟨fun δ => sSup (A δ), ?_, h0, fun δ x hx y hy hxy =>
    le_csSup (hb δ) ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hd⟩ := Metric.uniformContinuousOn_iff.1
    (hT.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 δ)]
  refine (Real.sSup_le ?_ (half_pos hε).le).trans_lt (half_lt_self hε)
  rintro - ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
  exact (hd _ h1 _ h2 (h3.trans_lt hδ.2)).le

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {k : ℕ} {G : E → F} {G' : E → E →L[ℝ] F} {G'' : E → E →L[ℝ] E →L[ℝ] F}
  {ℓ : E →L[ℝ] ℝ} {ν : F} {Pj : E → F →L[ℝ] F} {θ : E × F → (E × F) [⋀^Fin k]→L[ℝ] ℝ}
  {Θ : ℝ × (E × F) → (ℝ × (E × F)) [⋀^Fin k]→L[ℝ] ℝ} {s : Set E}

/-- The images near a point and the form in polar coordinates of their difference. -/
structure IsPairModel (G : E → F) (G' : E → E →L[ℝ] F) (G'' : E → E →L[ℝ] E →L[ℝ] F)
    (Pj : E → F →L[ℝ] F) (θ : E × F → (E × F) [⋀^Fin k]→L[ℝ] ℝ)
    (Θ : ℝ × (E × F) → (ℝ × (E × F)) [⋀^Fin k]→L[ℝ] ℝ) (s : Set E) : Prop where
  convex : Convex ℝ s
  isCompact : IsCompact s
  hasFDeriv : ∀ x ∈ s, HasFDerivWithinAt G (G' x) s x
  hasFDeriv' : ∀ x ∈ s, HasFDerivWithinAt G' (G'' x) s x
  continuousOn : ContinuousOn G'' s
  continuousOn_proj : ContinuousOn Pj s
  continuousOn_polar : ContinuousOn Θ {p | p.2.1 ∈ s ∧ Pj p.2.1 p.2.2 ≠ 0}
  polar_fst : ∀ p u, Θ p u = Θ p fun i => (0, (u i).2)
  polar_law : ∀ ρ : ℝ, 0 < ρ → ∀ b ∈ s, ∀ V, Pj b V ≠ 0 → ∀ u : Fin k → ℝ × (E × F),
    θ (b, ρ • V) (fun i => ((u i).2.1, (u i).1 • V + ρ • (u i).2.2)) = Θ (ρ, (b, V)) u

/-- The images near a point of the seam and the form in polar coordinates of their difference,
the horizontal images and a height bounding each other below. -/
structure IsEdgeModel (G : E → F) (G' : E → E →L[ℝ] F) (G'' : E → E →L[ℝ] E →L[ℝ] F)
    (ℓ : E →L[ℝ] ℝ) (ν : F) (Pj : E → F →L[ℝ] F) (θ : E × F → (E × F) [⋀^Fin k]→L[ℝ] ℝ)
    (Θ : ℝ × (E × F) → (ℝ × (E × F)) [⋀^Fin k]→L[ℝ] ℝ) (s : Set E) : Prop
    extends IsPairModel G G' G'' Pj θ Θ s where
  lower : ∃ c, 0 < c ∧ ∀ w ∈ s, ℓ w = 0 → ∀ (d : E) (τ : ℝ), |ℓ d| ≤ τ →
    c * max ‖d‖ τ ≤ ‖Pj w (G' w d + τ • ν)‖

/-- At radius zero the polar form does not see the radial velocities. -/
theorem IsPairModel.polar_zero_radial (h : IsPairModel G G' G'' Pj θ Θ s) {b : E} (hb : b ∈ s)
    {V : F} (hV : Pj b V ≠ 0) (u : Fin k → ℝ × (E × F)) (c : Fin k → ℝ) :
    Θ (0, (b, V)) (fun i => (0, ((u i).2.1, (u i).2.2 + c i • V))) = Θ (0, (b, V)) u := by
  have hev : ∀ v : Fin k → ℝ × (E × F),
      Tendsto (fun ρ : ℝ => Θ (ρ, (b, V)) v) (𝓝[>] 0) (𝓝 (Θ (0, (b, V)) v)) := fun v => by
    have h1 : Tendsto (fun ρ : ℝ => ((ρ, (b, V)) : ℝ × (E × F))) (𝓝[>] 0)
        (𝓝[{p | p.2.1 ∈ s ∧ Pj p.2.1 p.2.2 ≠ 0}] (0, (b, V))) :=
      tendsto_nhdsWithin_iff.2 ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
        tendsto_const_nhds, Eventually.of_forall fun _ => ⟨hb, hV⟩⟩
    exact ((continuous_eval_const v).tendsto _).comp
      (Tendsto.comp (h.continuousOn_polar (0, (b, V)) ⟨hb, hV⟩) h1)
  refine tendsto_nhds_unique (hev _) ((hev u).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  set A := fun i => ((0 : ℝ), ((u i).2.1, (u i).2.2 + c i • V))
  set B := fun i => (ρ * c i, ((u i).2.1, (u i).2.2))
  calc Θ (ρ, (b, V)) u = Θ (ρ, (b, V)) B := by
        rw [h.polar_fst _ u, h.polar_fst _ B]
    _ = Θ (ρ, (b, V)) A := by
        rw [← h.polar_law ρ hρ b hb V hV B, ← h.polar_law ρ hρ b hb V hV A]
        congr 1
        funext i
        simp [A, B, smul_add, smul_smul, add_comm]

/-- The size of a pair in relative coordinates. -/
def edgeScale (ℓ : E →L[ℝ] ℝ) (ya yb : E) (σ : ℝ) : ℝ :=
  max (max ‖ya - yb‖ σ) (max |ℓ ya| |ℓ yb|)

/-- The sum of the regularised heights. -/
def edgeHeight (ℓ : E →L[ℝ] ℝ) (ya yb : E) (σ : ℝ) : ℝ :=
  profile σ (ℓ ya) + profile σ (ℓ yb)

/-- The velocity of the sum of the regularised heights, for a velocity of the base, the two
relative positions and the width. -/
def heightVelocity (ℓ : E →L[ℝ] ℝ) (ya yb : E) (σ : ℝ) : E × E × E × ℝ →L[ℝ] ℝ :=
  (homogeneityDefect (ℓ ya / σ) + homogeneityDefect (ℓ yb / σ)) •
      ((ContinuousLinearMap.snd ℝ E ℝ).comp ((ContinuousLinearMap.snd ℝ E (E × ℝ)).comp
        (ContinuousLinearMap.snd ℝ E (E × E × ℝ)))) +
    deriv unitProfile (ℓ ya / σ) • ℓ.comp ((ContinuousLinearMap.fst ℝ E (E × ℝ)).comp
      (ContinuousLinearMap.snd ℝ E (E × E × ℝ))) +
    deriv unitProfile (ℓ yb / σ) • ℓ.comp ((ContinuousLinearMap.fst ℝ E ℝ).comp
      ((ContinuousLinearMap.snd ℝ E (E × ℝ)).comp (ContinuousLinearMap.snd ℝ E (E × E × ℝ))))

theorem heightVelocity_apply (ya yb : E) (σ : ℝ) (v : E × E × E × ℝ) :
    heightVelocity ℓ ya yb σ v = profileVelocity σ (ℓ ya) v.2.2.2 (ℓ v.2.1) +
      profileVelocity σ (ℓ yb) v.2.2.2 (ℓ v.2.2.1) := by
  simp [heightVelocity, profileVelocity]
  ring

/-- The form at radius `r` on a pair. -/
def scaledEdge (G : E → F) (G' : E → E →L[ℝ] F) (ℓ : E →L[ℝ] ℝ) (ν : F)
    (θ : E × F → (E × F) [⋀^Fin k]→L[ℝ] ℝ) (r : ℝ) (w ya yb : E) (σ : ℝ) :
    (E × E × E × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  let p₀ := ContinuousLinearMap.fst ℝ E (E × E × ℝ)
  let pa := (ContinuousLinearMap.fst ℝ E (E × ℝ)).comp (ContinuousLinearMap.snd ℝ E (E × E × ℝ))
  let pb := (ContinuousLinearMap.fst ℝ E ℝ).comp
    ((ContinuousLinearMap.snd ℝ E (E × ℝ)).comp (ContinuousLinearMap.snd ℝ E (E × E × ℝ)))
  (θ (w + r • yb, G (w + r • ya) - G (w + r • yb) + (r * edgeHeight ℓ ya yb σ) • ν))
    |>.compContinuousLinearMap ((p₀ + r • pb).prod ((G' (w + r • ya)).comp (p₀ + r • pa) -
      (G' (w + r • yb)).comp (p₀ + r • pb) + (r • heightVelocity ℓ ya yb σ).smulRight ν))

theorem scaledEdge_apply (r : ℝ) (w ya yb : E) (σ : ℝ) (v : Fin k → E × E × E × ℝ) :
    scaledEdge G G' ℓ ν θ r w ya yb σ v =
      θ (w + r • yb, G (w + r • ya) - G (w + r • yb) + (r * edgeHeight ℓ ya yb σ) • ν) fun i =>
        ((v i).1 + r • (v i).2.2.1, G' (w + r • ya) ((v i).1 + r • (v i).2.1) -
          G' (w + r • yb) ((v i).1 + r • (v i).2.2.1) +
            (r * heightVelocity ℓ ya yb σ (v i)) • ν) :=
  rfl

/-- The flat form on a pair. -/
def flatEdge (G' : E → E →L[ℝ] F) (G'' : E → E →L[ℝ] E →L[ℝ] F) (ℓ : E →L[ℝ] ℝ) (ν : F)
    (Θ : ℝ × (E × F) → (ℝ × (E × F)) [⋀^Fin k]→L[ℝ] ℝ) (w ya yb : E) (σ : ℝ) :
    (E × E × E × ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  let p₀ := ContinuousLinearMap.fst ℝ E (E × E × ℝ)
  let pa := (ContinuousLinearMap.fst ℝ E (E × ℝ)).comp (ContinuousLinearMap.snd ℝ E (E × E × ℝ))
  let pb := (ContinuousLinearMap.fst ℝ E ℝ).comp
    ((ContinuousLinearMap.snd ℝ E (E × ℝ)).comp (ContinuousLinearMap.snd ℝ E (E × E × ℝ)))
  let m := edgeScale ℓ ya yb σ
  (Θ (0, (w, m⁻¹ • (G' w (ya - yb) + edgeHeight ℓ ya yb σ • ν))))
    |>.compContinuousLinearMap ((0 : E × E × E × ℝ →L[ℝ] ℝ).prod (p₀.prod (m⁻¹ •
      ((G'' w (ya - yb)).comp p₀ + (G' w).comp (pa - pb) +
        (heightVelocity ℓ ya yb σ).smulRight ν))))

theorem flatEdge_apply (w ya yb : E) (σ : ℝ) (v : Fin k → E × E × E × ℝ) :
    flatEdge G' G'' ℓ ν Θ w ya yb σ v =
      Θ (0, (w, (edgeScale ℓ ya yb σ)⁻¹ • (G' w (ya - yb) + edgeHeight ℓ ya yb σ • ν)))
        fun i => (0, ((v i).1, (edgeScale ℓ ya yb σ)⁻¹ • (G'' w (ya - yb) (v i).1 +
          G' w ((v i).2.1 - (v i).2.2.1) + heightVelocity ℓ ya yb σ (v i) • ν))) :=
  rfl

/-- The sum of the heights is comparable with the size of the pair. -/
theorem exists_edgeHeight_bounds :
    ∃ c B, 0 < c ∧ 0 ≤ B ∧ ∀ (ℓ : E →L[ℝ] ℝ) (ya yb : E) (σ : ℝ), 0 < σ →
      |ℓ (ya - yb)| ≤ edgeHeight ℓ ya yb σ ∧ edgeHeight ℓ ya yb σ ≤ B * edgeScale ℓ ya yb σ ∧
      c * edgeScale ℓ ya yb σ ≤ max ‖ya - yb‖ (edgeHeight ℓ ya yb σ) := by
  obtain ⟨u₀, -, hu₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMinOn
    ⟨0, by norm_num⟩ contDiff_unitProfile.continuous.continuousOn
  have hu₀pos := unitProfile_pos u₀
  set c₀ := min (unitProfile u₀) 1
  have hmin : ∀ u, c₀ ≤ unitProfile u := fun u => by
    by_cases hu : u ∈ Icc (-1 : ℝ) 1
    · exact (min_le_left _ _).trans (hu₀ hu)
    · refine (min_le_right _ _).trans (le_trans ?_ (abs_le_unitProfile u))
      exact le_of_lt (not_le.1 fun h => hu (abs_le.1 h))
  have hc₀ : 0 < c₀ := lt_min hu₀pos one_pos
  have hc₀1 : c₀ ≤ 1 := min_le_right _ _
  refine ⟨c₀, 2 + 2 * unitProfile 0, hc₀, by linarith [(unitProfile_pos 0).le],
    fun ℓ ya yb σ hσ => ?_⟩
  have hP : ∀ t, c₀ * σ ≤ profile σ t := fun t => by
    rw [mul_comm, profile]; exact mul_le_mul_of_nonneg_left (hmin _) hσ.le
  have hPa := abs_le_profile hσ (ℓ ya)
  have hPb := abs_le_profile hσ (ℓ yb)
  have hUa := abs_profile_sub_abs_le hσ (ℓ ya)
  have hUb := abs_profile_sub_abs_le hσ (ℓ yb)
  have h0 := (unitProfile_pos 0).le
  set m := edgeScale ℓ ya yb σ with hm
  have hσm : σ ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have ham : |ℓ ya| ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hbm : |ℓ yb| ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hab := abs_nonneg (ℓ ya)
  have hbb := abs_nonneg (ℓ yb)
  refine ⟨?_, ?_, ?_⟩
  · rw [map_sub]; exact (abs_sub _ _).trans (add_le_add hPa hPb)
  · have := mul_le_mul_of_nonneg_right hσm h0
    simp only [edgeHeight]
    linarith [le_abs_self (profile σ (ℓ ya) - |ℓ ya|), le_abs_self (profile σ (ℓ yb) - |ℓ yb|)]
  · rw [hm, edgeScale]
    simp only [mul_max_of_nonneg _ _ hc₀.le]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact (mul_le_of_le_one_left (norm_nonneg _) hc₀1).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      simp only [edgeHeight]; linarith [hP (ℓ ya)]
    · refine ((mul_le_of_le_one_left hab hc₀1).trans ?_).trans (le_max_right _ _)
      simp only [edgeHeight]; linarith
    · refine ((mul_le_of_le_one_left hbb hc₀1).trans ?_).trans (le_max_right _ _)
      simp only [edgeHeight]; linarith

/-- A velocity of base, relative positions and width which scales the pair up to `C` times its
size. -/
def IsEdgeTame (ℓ : E →L[ℝ] ℝ) (C : ℝ) (ya yb : E) (σ : ℝ) (v : E × E × E × ℝ) : Prop :=
  ‖v.1‖ ≤ C ∧ ‖v.2.2.1‖ ≤ C ∧ ∃ lam : ℝ, 0 ≤ lam ∧ lam * edgeScale ℓ ya yb σ ≤ C ∧
    |v.2.2.2 - lam * σ| ≤ C * edgeScale ℓ ya yb σ ∧
    |ℓ v.2.1 - lam * ℓ ya| ≤ C * edgeScale ℓ ya yb σ ∧
    |ℓ v.2.2.1 - lam * ℓ yb| ≤ C * edgeScale ℓ ya yb σ ∧
    ‖v.2.1 - v.2.2.1 - lam • (ya - yb)‖ ≤ C * edgeScale ℓ ya yb σ

/-- The flat form is the polar form at radius zero, a multiple of the radial direction being
subtracted. -/
theorem IsPairModel.flat_eq_polar (h : IsPairModel G G' G'' Pj θ Θ s) {w d : E} (hw : w ∈ s)
    {τ m : ℝ} (hP : Pj w (m⁻¹ • (G' w d + τ • ν)) ≠ 0) (v : Fin k → E × E × E × ℝ)
    (lam : Fin k → ℝ) :
    Θ (0, (w, m⁻¹ • (G' w d + τ • ν))) (fun i => (0, ((v i).1, m⁻¹ •
        (G'' w d (v i).1 + G' w ((v i).2.1 - (v i).2.2.1) + (v i).2.2.2 • ν)))) =
      Θ (0, (w, m⁻¹ • (G' w d + τ • ν))) fun i =>
        (0, ((v i).1, m⁻¹ • (G'' w d (v i).1 + G' w ((v i).2.1 - (v i).2.2.1 - lam i • d) +
          ((v i).2.2.2 - lam i * τ) • ν))) := by
  set u₀ : Fin k → ℝ × (E × F) := fun i =>
    (0, ((v i).1, m⁻¹ • (G'' w d (v i).1 + G' w ((v i).2.1 - (v i).2.2.1 - lam i • d) +
      ((v i).2.2.2 - lam i * τ) • ν)))
  rw [← h.polar_zero_radial hw hP u₀ lam]
  refine congrArg _ (funext fun i => Prod.ext rfl (Prod.ext rfl ?_))
  simp only [u₀, map_sub, map_smul]
  module

/-- The form at a positive radius is the polar form on a lift. -/
theorem IsPairModel.scaled_eq_polar (h : IsPairModel G G' G'' Pj θ Θ s) {a b : E} {r τ m : ℝ}
    (hb : b ∈ s) (hr : 0 < r) (hm : 0 < m)
    (hP : Pj b (m⁻¹ • (r⁻¹ • (G a - G b) + τ • ν)) ≠ 0) (v : Fin k → E × E × E × ℝ)
    (lam : Fin k → ℝ) :
    θ (b, G a - G b + (r * τ) • ν) (fun i => ((v i).1 + r • (v i).2.2.1,
        G' a ((v i).1 + r • (v i).2.1) - G' b ((v i).1 + r • (v i).2.2.1) +
          (r * (v i).2.2.2) • ν)) =
      Θ (r * m, (b, m⁻¹ • (r⁻¹ • (G a - G b) + τ • ν))) fun i =>
        (lam i * (r * m), ((v i).1 + r • (v i).2.2.1,
          m⁻¹ • (r⁻¹ • (G' a ((v i).1 + r • (v i).2.1) - G' b ((v i).1 + r • (v i).2.2.1) -
              lam i • (G a - G b)) + ((v i).2.2.2 - lam i * τ) • ν))) := by
  rw [← h.polar_law _ (mul_pos hr hm) _ hb _ hP]
  congr 1
  · congr 2
    match_scalars <;> field_simp
  · funext i
    refine Prod.ext rfl ?_
    match_scalars <;> field_simp <;> ring

/-- The error of the velocity quotient. -/
theorem quotientError_le {μ L r R C m d lam a b x : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hd : d ≤ m) (hlam : 0 ≤ lam) (hlm : lam * m ≤ C) (ha : a ≤ C)
    (hb : b ≤ C) (hd0 : 0 ≤ d) (hx : x ≤ C * m) :
    μ * d * a + L * (r * R) * x + L * r * d * b + L * r * lam * d ^ 2 ≤
      (r * (L * R * C + 2 * L * C) + μ * C) * m := by
  have hm : 0 ≤ m := hd0.trans hd
  have h1 : μ * d * a ≤ μ * m * C :=
    (mul_le_mul_of_nonneg_left ha (mul_nonneg hμ hd0)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hμ) hC)
  have h2 : L * (r * R) * x ≤ L * (r * R) * (C * m) :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  have h3 : L * r * d * b ≤ L * r * m * C :=
    (mul_le_mul_of_nonneg_left hb (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) hC)
  have h4 : lam * d ^ 2 ≤ C * m := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left hd hlam).trans hlm) hd hd0 hC
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hL hr)
  linarith

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

-- one long estimate with many nested products
set_option maxHeartbeats 400000 in
/-- **A pair tends to its flat form**, uniformly in heights `τ` comparable with the size `m` of
the pair and in velocities which scale both. -/
theorem IsPairModel.exists_pair_limit (h : IsPairModel G G' G'' Pj θ Θ s) (ν : F) {C R B c : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ (M : ℝ) (κ : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ w ∈ s, ∀ ya yb, ‖ya‖ ≤ R → ‖yb‖ ≤ R → ∀ τ m : ℝ, 0 < m → ‖ya - yb‖ ≤ m → m ≤ B →
        |τ| ≤ B * m → c * m ≤ ‖Pj w (G' w (ya - yb) + τ • ν)‖ →
        ∀ v : Fin k → E × E × E × ℝ,
          (∀ i, ‖(v i).1‖ ≤ C ∧ ‖(v i).2.2.1‖ ≤ C ∧ ∃ lam : ℝ, 0 ≤ lam ∧ lam * m ≤ C ∧
            |(v i).2.2.2 - lam * τ| ≤ C * m ∧
            ‖(v i).2.1 - (v i).2.2.1 - lam • (ya - yb)‖ ≤ C * m) →
          |Θ (0, (w, m⁻¹ • (G' w (ya - yb) + τ • ν))) fun i => (0, ((v i).1, m⁻¹ •
              (G'' w (ya - yb) (v i).1 + G' w ((v i).2.1 - (v i).2.2.1) +
                (v i).2.2.2 • ν)))| ≤ M ∧
          ∀ r ∈ Ioc (0 : ℝ) r₀, w + r • ya ∈ s → w + r • yb ∈ s →
            |θ (w + r • yb, G (w + r • ya) - G (w + r • yb) + (r * τ) • ν)
                (fun i => ((v i).1 + r • (v i).2.2.1, G' (w + r • ya) ((v i).1 + r • (v i).2.1) -
                  G' (w + r • yb) ((v i).1 + r • (v i).2.2.1) + (r * (v i).2.2.2) • ν)) -
              Θ (0, (w, m⁻¹ • (G' w (ya - yb) + τ • ν))) fun i => (0, ((v i).1, m⁻¹ •
                (G'' w (ya - yb) (v i).1 + G' w ((v i).2.1 - (v i).2.2.1) +
                  (v i).2.2.2 • ν)))| ≤ κ r := by
  obtain ⟨L₂, hL₂⟩ := (IsCompact.isBounded (α := E →L[ℝ] E →L[ℝ] F)
    (h.isCompact.image_of_continuousOn h.continuousOn)).exists_norm_le
  have hG'c : ContinuousOn G' s := fun x hx => (h.hasFDeriv' x hx).continuousWithinAt
  obtain ⟨L₁, hL₁⟩ := (IsCompact.isBounded (α := E →L[ℝ] F)
    (h.isCompact.image_of_continuousOn hG'c)).exists_norm_le
  obtain ⟨Lp, hLp⟩ := (IsCompact.isBounded (α := F →L[ℝ] F)
    (h.isCompact.image_of_continuousOn h.continuousOn_proj)).exists_norm_le
  obtain ⟨μ₂, hμ₂, hμ₂0, hμ₂d⟩ := exists_modulus
    (β := E →L[ℝ] E →L[ℝ] F) h.isCompact h.continuousOn
  obtain ⟨μp, hμp, hμp0, hμpd⟩ := exists_modulus
    (β := F →L[ℝ] F) h.isCompact h.continuousOn_proj
  set L := |L₁| + |L₂| + |Lp|
  have hL0 : 0 ≤ L := by positivity
  have hL1 : ∀ x ∈ s, ‖G' x‖ ≤ L := fun x hx =>
    (hL₁ _ (mem_image_of_mem _ hx)).trans
      (by simp only [L]; linarith [le_abs_self L₁, abs_nonneg L₂, abs_nonneg Lp])
  have hL2 : ∀ x ∈ s, ‖G'' x‖ ≤ L := fun x hx =>
    (hL₂ _ (mem_image_of_mem _ hx)).trans
      (by simp only [L]; linarith [le_abs_self L₂, abs_nonneg L₁, abs_nonneg Lp])
  have hLpj : ∀ x ∈ s, ‖Pj x‖ ≤ L := fun x hx =>
    (hLp _ (mem_image_of_mem _ hx)).trans
      (by simp only [L]; linarith [le_abs_self Lp, abs_nonneg L₁, abs_nonneg L₂])
  set R1 := R + 1
  set BV := L + B * ‖ν‖ + 1
  set BW := L * C + L * C + C * ‖ν‖
  set Bu := C + BW + 1
  -- the compact sets on which the polar form is read
  set K : Set (ℝ × (E × F)) := (Icc (0 : ℝ) 1 ×ˢ (s ×ˢ closedBall (0 : F) BV)) ∩
    (fun p => ‖Pj p.2.1 p.2.2‖) ⁻¹' Ici (c / 2) with hK
  have hbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ (s ×ˢ closedBall (0 : F) BV)) :=
    isCompact_Icc.prod (h.isCompact.prod (isCompact_closedBall _ _))
  have hKc : IsCompact K := by
    refine hbox.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ hbox.isClosed
      isClosed_Ici) inter_subset_left
    exact ((h.continuousOn_proj.comp (continuous_fst.comp continuous_snd).continuousOn
      fun p hp => hp.2.1).clm_apply (continuous_snd.comp continuous_snd).continuousOn).norm
  have hKU : K ⊆ {p | p.2.1 ∈ s ∧ Pj p.2.1 p.2.2 ≠ 0} := fun p hp => ⟨hp.1.2.1, fun h0 => by
    have := hp.2
    simp only [mem_preimage, h0, norm_zero, mem_Ici] at this
    linarith⟩
  set T : Set ((ℝ × (E × F)) × (Fin k → ℝ × (E × F))) :=
    K ×ˢ closedBall 0 Bu with hT
  have hTc : ContinuousOn (fun q : (ℝ × (E × F)) × (Fin k → ℝ × (E × F)) => Θ q.1 q.2) T :=
    continuous_eval.comp_continuousOn
      (((h.continuousOn_polar.mono hKU).comp continuous_fst.continuousOn fun q hq => hq.1).prodMk
        continuous_snd.continuousOn)
  have hTK : IsCompact T := hKc.prod (isCompact_closedBall _ _)
  obtain ⟨μ, hμ, -, hμd⟩ := exists_modulus hTK hTc
  obtain ⟨M, hM⟩ := (hTK.image_of_continuousOn hTc).isBounded.exists_norm_le
  set δ : ℝ → ℝ := fun r =>
    r * (B + R1 + L * R1 + C + L * R1 * C + 2 * L * C) + μ₂ (r * R1) * C + r with hδ
  set err : ℝ → ℝ := fun r => μp (r * R1) * BV + L * (L * (r * R1)) with herr
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hscale : ∀ {μ : ℝ → ℝ}, Tendsto μ (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun r => μ (r * R1)) (𝓝[>] 0) (𝓝 0) := fun hμ => hμ.comp
    (tendsto_nhdsWithin_iff.2 ⟨by simpa using hid.mul_const R1,
      by filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
         exact mul_pos hr (by linarith)⟩)
  have hδ0 : Tendsto δ (𝓝[>] 0) (𝓝 0) := by
    simpa [hδ] using ((hid.mul_const (B + R1 + L * R1 + C + L * R1 * C + 2 * L * C)).add
      ((hscale hμ₂).mul_const C)).add hid
  have herr0 : Tendsto err (𝓝[>] 0) (𝓝 0) := by
    simpa [herr] using ((hscale hμp).mul_const BV).add
      (((hid.mul_const R1).const_mul L).const_mul L)
  have hδpos : ∀ᶠ r in 𝓝[>] 0, δ r ∈ Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h0 : 0 ≤ r * (B + R1 + L * R1 + C + L * R1 * C + 2 * L * C) := by positivity
    have h1 := mul_nonneg (hμ₂0 (r * R1)) hC
    show 0 < δ r
    simp only [hδ]; linarith
  obtain ⟨r₀, hr₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((hδ0.eventually (ge_mem_nhds one_pos)).and (herr0.eventually (ge_mem_nhds (half_pos hc))))
  refine ⟨M, fun r => μ (δ r), r₀, hr₀, hμ.comp (tendsto_nhdsWithin_iff.2 ⟨hδ0, hδpos⟩),
    fun w hw ya yb hya hyb τ m hm0 hdm hmB hτm hlow v hv => ?_⟩
  set d := ya - yb with hd
  have hinv : ∀ {x : F} {B : ℝ}, ‖x‖ ≤ B * m → ‖m⁻¹ • x‖ ≤ B := fun {x B} hx => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm0.le), inv_mul_le_iff₀ hm0, mul_comm m]
    exact hx
  set V₀ := m⁻¹ • (G' w d + τ • ν) with hV₀def
  have hV₀ : ‖V₀‖ ≤ L + B * ‖ν‖ := hinv <| (norm_add_le _ _).trans <| by
    rw [add_mul, norm_smul, Real.norm_eq_abs, mul_right_comm]
    exact add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hL1 w hw) hdm (norm_nonneg _) hL0))
      (mul_le_mul_of_nonneg_right hτm (norm_nonneg _))
  have hPV₀ : c ≤ ‖Pj w V₀‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hm0.le), le_inv_mul_iff₀ hm0,
      mul_comm m]
    exact hlow
  have hPne : Pj w V₀ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hPV₀; linarith
  choose hv1 hv2 lam hlam hlamm hvτ hvd using hv
  set δτ : Fin k → ℝ := fun i => (v i).2.2.2 - lam i * τ
  have hδτ : ∀ i, |δτ i| ≤ C * m := hvτ
  set u₀ : Fin k → ℝ × (E × F) := fun i => (0, ((v i).1, m⁻¹ • (G'' w d (v i).1 +
    G' w ((v i).2.1 - (v i).2.2.1 - lam i • d) + δτ i • ν))) with hu₀
  have hW₀ : ∀ i, ‖(u₀ i).2.2‖ ≤ BW := fun i => hinv <| norm_add₃_le.trans <| by
    rw [show BW * m = L * (C * m) + L * (C * m) + C * m * ‖ν‖ by
      simp only [BW]; ring, norm_smul, Real.norm_eq_abs]
    refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_right (hδτ i) (norm_nonneg _))
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      exact (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hL2 w hw) hdm (norm_nonneg _) hL0)) (hv1 i) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hL1 w hw) (hvd i) (norm_nonneg _) hL0)
  have hBW : 0 ≤ BW := by positivity
  have hT₀ : ((0, (w, V₀)), u₀) ∈ T := by
    refine ⟨⟨⟨⟨le_rfl, zero_le_one⟩, hw, mem_closedBall_zero_iff.2
      (hV₀.trans (by simp only [BV]; linarith))⟩, ?_⟩, mem_closedBall_zero_iff.2
      ((pi_norm_le_iff_of_nonneg (by simp only [Bu]; linarith)).2 fun i => ?_)⟩
    · show c / 2 ≤ ‖Pj w V₀‖
      linarith
    · refine max_le ?_ (max_le ((hv1 i).trans ?_) ((hW₀ i).trans ?_)) <;>
        simp only [hu₀, norm_zero, Bu] <;> linarith
  have hflat : Θ (0, (w, V₀)) (fun i => (0, ((v i).1, m⁻¹ •
      (G'' w d (v i).1 + G' w ((v i).2.1 - (v i).2.2.1) + (v i).2.2.2 • ν)))) =
      Θ (0, (w, V₀)) u₀ :=
    h.flat_eq_polar hw hPne v lam
  refine ⟨hflat ▸ hM _ ⟨_, hT₀, rfl⟩, fun r hr ha hb => ?_⟩
  obtain ⟨hδ1, herr1⟩ := hsmall hr
  have hr0 : 0 < r := hr.1
  set a := w + r • ya
  set b := w + r • yb
  have hdist : ∀ {y : E}, ‖y‖ ≤ R → dist (w + r • y) w ≤ r * R1 := fun {y} hy => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le]
    exact mul_le_mul_of_nonneg_left (hy.trans (le_add_of_nonneg_right zero_le_one)) hr0.le
  set s' := s ∩ closedBall w (r * R1)
  have hs' : Convex ℝ s' := h.convex.inter (convex_closedBall _ _)
  have hwS : w ∈ s' := ⟨hw, mem_closedBall_self (by positivity)⟩
  have haS : a ∈ s' := ⟨ha, mem_closedBall.2 (hdist hya)⟩
  have hbS : b ∈ s' := ⟨hb, mem_closedBall.2 (hdist hyb)⟩
  have hG : ∀ x ∈ s', HasFDerivWithinAt G (G' x) s' x := fun x hx =>
    (h.hasFDeriv x hx.1).mono inter_subset_left
  have hG' : ∀ x ∈ s', HasFDerivWithinAt G' (G'' x) s' x := fun x hx =>
    (h.hasFDeriv' x hx.1).mono inter_subset_left
  have hab : a - b = r • d := by simp only [a, b, hd, smul_sub]; abel
  have hη₁ : ∀ x ∈ s', ‖G' x - G' w‖ ≤ L * (r * R1) := fun x hx =>
    (h.convex.norm_image_sub_le_of_norm_hasFDerivWithin_le h.hasFDeriv' hL2 hw hx.1).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hx.2) hL0)
  have hη₂ : ∀ x ∈ s', ‖G'' x - G'' w‖ ≤ μ₂ (r * R1) := fun x hx =>
    (dist_eq_norm (G'' x) (G'' w)).symm.le.trans (hμ₂d (r * R1) x hx.1 w hw hx.2)
  set V := m⁻¹ • (r⁻¹ • (G a - G b) + τ • ν) with hVdef
  have hVV : ‖V - V₀‖ ≤ L * (r * R1) := by
    rw [hVdef, hV₀def, ← smul_sub, add_sub_add_right_eq_sub]
    exact hinv ((norm_differenceQuotient_sub_le hs' hG hη₁ haS hbS hr0 hab).trans
      (mul_le_mul_of_nonneg_left hdm (by positivity)))
  have hδle : ∀ {x : ℝ}, x ≤ r * (B + R1 + L * R1 + C + L * R1 * C + 2 * L * C) +
      μ₂ (r * R1) * C → x ≤ δ r := fun hx => hx.trans (le_add_of_nonneg_right hr0.le)
  have hμC : 0 ≤ μ₂ (r * R1) * C := mul_nonneg (hμ₂0 _) hC
  have hparts : 0 ≤ r * B ∧ 0 ≤ r * R1 ∧ 0 ≤ r * (L * R1) ∧ 0 ≤ r * C ∧
      0 ≤ r * (L * R1 * C) ∧ 0 ≤ r * (2 * L * C) :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hparts
  have hLr : L * (r * R1) ≤ δ r := hδle (by linarith)
  have hVn : ‖V‖ ≤ BV := by
    have := norm_le_norm_add_norm_sub' V V₀
    simp only [BV]; linarith [hVV.trans (hLr.trans hδ1)]
  have hPV : c / 2 ≤ ‖Pj b V‖ := by
    have h1 : ‖Pj b V - Pj w V₀‖ ≤ err r := by
      rw [show Pj b V - Pj w V₀ = (Pj b - Pj w) V + Pj w (V - V₀) by
        rw [sub_apply, map_sub]; abel]
      refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ?_ hVn (norm_nonneg _) (hμp0 _))) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hLpj w hw) hVV (norm_nonneg _) hL0)))
      simpa [dist_eq_norm] using hμpd (r * R1) b hb w hw (hdist hyb)
    linarith [norm_sub_norm_le (Pj w V₀) (Pj b V), norm_sub_rev (Pj b V) (Pj w V₀)]
  have hPb : Pj b V ≠ 0 := fun h0 => by rw [h0, norm_zero] at hPV; linarith
  set u : Fin k → ℝ × (E × F) := fun i => (lam i * (r * m), ((v i).1 + r • (v i).2.2.1,
    m⁻¹ • (r⁻¹ • (G' a ((v i).1 + r • (v i).2.1) - G' b ((v i).1 + r • (v i).2.2.1) -
      lam i • (G a - G b)) + δτ i • ν))) with hu
  have hval : θ (b, G a - G b + (r * τ) • ν) (fun i => ((v i).1 + r • (v i).2.2.1,
      G' a ((v i).1 + r • (v i).2.1) - G' b ((v i).1 + r • (v i).2.2.1) +
        (r * (v i).2.2.2) • ν)) = Θ (r * m, (b, V)) u :=
    h.scaled_eq_polar hb hr0 hm0 hPb v lam
  have hur : ∀ i, dist (u i) (u₀ i) ≤ δ r := fun i => by
    rw [dist_eq_norm]
    refine max_le ?_ (max_le ?_ ?_)
    · simp only [hu, hu₀, Prod.fst_sub, sub_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg (by have := hlam i; positivity), mul_left_comm]
      exact hδle ((mul_le_mul_of_nonneg_left (hlamm i) hr0.le).trans (by linarith))
    · simp only [hu, hu₀, Prod.snd_sub, Prod.fst_sub, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr0.le]
      exact hδle ((mul_le_mul_of_nonneg_left (hv2 i) hr0.le).trans (by linarith))
    · simp only [hu, hu₀, Prod.snd_sub, ← smul_sub, add_sub_add_right_eq_sub]
      refine hinv ((norm_velocityQuotient_sub_le hs' hG hG' (fun x hx => hL2 x hx.1) hη₂ hwS haS hbS
        (δ := r * R1) ((dist_eq_norm a w).symm.le.trans (hdist hya)) hr0 hab _ _ _
          (hlam i)).trans ?_)
      refine (quotientError_le (hμ₂0 _) hL0 hr0.le (by positivity) hC hdm (hlam i) (hlamm i)
        (hv1 i) (hv2 i) (norm_nonneg _) (hvd i)).trans (mul_le_mul_of_nonneg_right
          (hδle (le_of_eq_of_le (by ring : _ = r * (L * R1 * C + 2 * L * C) + μ₂ (r * R1) * C)
            (by linarith))) hm0.le)
  have hT₁ : ((r * m, (b, V)), u) ∈ T := by
    have hrm1 : r * m ≤ 1 :=
      ((mul_le_mul_of_nonneg_left hmB hr0.le).trans (hδle (by linarith))).trans hδ1
    refine ⟨⟨⟨⟨by positivity, hrm1⟩, hb, mem_closedBall_zero_iff.2 hVn⟩, hPV⟩,
      mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by simp only [Bu]; linarith)).2
        fun i => ?_)⟩
    have h0 : ‖u₀ i‖ ≤ C + BW := max_le (by simp only [hu₀, norm_zero]; linarith)
      (max_le ((hv1 i).trans (by linarith)) ((hW₀ i).trans (by linarith)))
    have := (dist_eq_norm (u i) (u₀ i)).symm.le.trans ((hur i).trans hδ1)
    have := norm_le_norm_add_norm_sub' (u i) (u₀ i)
    simp only [Bu]; linarith
  rw [hval, hflat, ← Real.dist_eq]
  refine hμd (δ r) _ hT₁ _ hT₀ (max_le (max_le ?_ (max_le ?_ ?_)) ?_)
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hδle ((mul_le_mul_of_nonneg_left hmB hr0.le).trans (by linarith))
  · exact hδle ((hdist hyb).trans (by linarith))
  · rw [dist_eq_norm]; exact hVV.trans hLr
  · exact (dist_pi_le_iff (hδle (x := 0) (by linarith))).2 hur

/-- **An edge tends to its flat form**, uniformly on velocities which scale the pair. -/
theorem IsEdgeModel.exists_edge_limit (h : IsEdgeModel G G' G'' ℓ ν Pj θ Θ s) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ (M : ℝ) (κ : ℝ → ℝ) (r₀ : ℝ), 0 < r₀ ∧ Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ w ∈ s, ℓ w = 0 → ∀ ya yb, ‖ya‖ ≤ R → ‖yb‖ ≤ R → ∀ σ ∈ Ioc (0 : ℝ) 1,
        ∀ v : Fin k → E × E × E × ℝ, (∀ i, IsEdgeTame ℓ C ya yb σ (v i)) →
          |flatEdge G' G'' ℓ ν Θ w ya yb σ v| ≤ M ∧
          ∀ r ∈ Ioc (0 : ℝ) r₀, w + r • ya ∈ s → w + r • yb ∈ s →
            |scaledEdge G G' ℓ ν θ r w ya yb σ v - flatEdge G' G'' ℓ ν Θ w ya yb σ v| ≤ κ r := by
  obtain ⟨c, hc, hlower⟩ := h.lower
  obtain ⟨c₀, Bh, hc₀, hBh, hheight⟩ := exists_edgeHeight_bounds (E := E)
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_homogeneityDefect_le
  have hℓ0 : 0 ≤ ‖ℓ‖ * R := by positivity
  obtain ⟨M, κ, r₀, hr₀, hκ, hpair⟩ := h.exists_pair_limit ν (C := 2 * (Cg + 1) * C) (R := R)
    (B := max (1 + 2 * R + ‖ℓ‖ * R) Bh) (by positivity) hR (le_max_of_le_right hBh)
    (mul_pos hc hc₀)
  refine ⟨M, κ, r₀, hr₀, hκ, fun w hw hw0 ya yb hya hyb σ hσ v hv => ?_⟩
  set m := edgeScale ℓ ya yb σ
  obtain ⟨hτd, hτm, hτlow⟩ := hheight ℓ ya yb σ hσ.1
  have hm0 : 0 < m := hσ.1.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hℓy : ∀ {y : E}, ‖y‖ ≤ R → |ℓ y| ≤ ‖ℓ‖ * R := fun {y} hy =>
    (Real.norm_eq_abs _).symm.le.trans
      ((ℓ.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
  have hmB : m ≤ 1 + 2 * R + ‖ℓ‖ * R :=
    max_le (max_le ((norm_sub_le _ _).trans (by linarith)) (hσ.2.trans (by linarith)))
      (max_le ((hℓy hya).trans (by linarith)) ((hℓy hyb).trans (by linarith)))
  have hle : C ≤ 2 * (Cg + 1) * C := le_mul_of_one_le_left hC (by linarith)
  exact hpair w hw ya yb hya hyb _ m hm0 ((le_max_left _ _).trans (le_max_left _ _))
    (hmB.trans (le_max_left _ _))
    (by
      rw [abs_of_nonneg ((abs_nonneg _).trans hτd)]
      exact hτm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm0.le))
    (by
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hτlow hc.le).trans (hlower w hw hw0 _ _ hτd))
    (fun i => ((v i).1, (v i).2.1, (v i).2.2.1, heightVelocity ℓ ya yb σ (v i))) fun i => by
      obtain ⟨h1, h2, lam, hlam, hlm, hvσ, hva, hvb, hvd⟩ := hv i
      refine ⟨h1.trans hle, h2.trans hle, lam, hlam, hlm.trans hle, ?_,
        hvd.trans (mul_le_mul_of_nonneg_right hle hm0.le)⟩
      simp only [heightVelocity_apply, edgeHeight, mul_add]
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add (abs_profileVelocity_le hCg hσ.1 _ _ _ _)
        (abs_profileVelocity_le hCg hσ.1 _ _ _ _)).trans ?_)
      have := mul_le_mul_of_nonneg_left hvσ hCg0
      linarith

end QuantisationTheory.BVBFV.ClusterLimit

end
