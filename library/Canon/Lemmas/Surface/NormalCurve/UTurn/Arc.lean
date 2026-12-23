/-
The U-turn move: the new arc between the two strands, written down in the triangle.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Defs
import Canon.Lemmas.Surface.NormalCurve.UTurn.ArcInterp
import Canon.Lemmas.Surface.NormalCurve.UTurn.ArcCentre
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The new arc of a U-turn

The two strands of a U-turn (`Surface.IsUTurnData`) end on one side of a triangle.  This file
joins them by a new arc which stays in the open triangle: a smooth regular path which follows
the first strand, leaves it before its end, crosses over close to the side and follows the
second strand from a point after its start.

The arc is written in *fan coordinates*: a centre `O` of the open triangle is chosen close to
the side, and a point below `O` is given by the position `θ` of the foot, on the side, of the
segment through it which ends at `O`, and by its place `μ` on this segment.  Along the strands
`θ` increases near their ends, and the new arc is the curve with coordinates `(θ, μ)` of
`Surface.UTurnArc.exists_uturn_coords`; as `θ` increases along it, it is regular and injective.

## Main definitions

* `Surface.UTurnArc.planePt b c U H`: the point of the plane of barycentric coordinates with
  the coordinates `U` at `b` and `H` at `c`.
* `Surface.UTurnArc.fanPt b c u₀ R θ μ`: the point with the fan coordinates `(θ, μ)`.
* `Surface.UTurnArc.IsFan`: fan coordinates in which the two strands have increasing position.

## Main statements

* `Surface.IsUTurnData.exists_arc`: the new arc between the two strands of a U-turn.
-/

open Set
open scoped ContDiff Topology

namespace Surface

namespace UTurnArc

variable {b c : Fin 3}

/-! ### Points of the plane of barycentric coordinates -/

/-- The point of the plane of barycentric coordinates (the coordinates add up to `1`) with the
coordinate `U` at the index `b` and `H` at the index `c`. -/
def planePt (b c : Fin 3) (U H : ℝ) : Fin 3 → ℝ :=
  fun i => if i = b then U else if i = c then H else 1 - U - H

theorem planePt_apply_left (b c : Fin 3) (U H : ℝ) : planePt b c U H b = U := by
  simp [planePt]

theorem planePt_apply_right (hbc : b ≠ c) (U H : ℝ) : planePt b c U H c = H := by
  simp [planePt, hbc.symm]

theorem sum_planePt (hbc : b ≠ c) (U H : ℝ) : ∑ i, planePt b c U H i = 1 := by
  rw [Fin.sum_univ_three]
  fin_cases b <;> fin_cases c <;> first | exact absurd rfl hbc | (simp [planePt] <;> ring)

theorem eq_planePt (hbc : b ≠ c) {x : Fin 3 → ℝ} (hx : ∑ i, x i = 1) :
    x = planePt b c (x b) (x c) := by
  rw [Fin.sum_univ_three] at hx
  funext i
  fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hbc | (fin_cases i <;> simp [planePt]; all_goals linarith)

theorem planePt_pos {U H : ℝ} (hU : 0 < U) (hH : 0 < H) (hUH : U + H < 1) (i : Fin 3) :
    0 < planePt b c U H i := by
  unfold planePt
  split_ifs
  · exact hU
  · exact hH
  · linarith

/-- A point with positive barycentric coordinates is a point of the ideal triangle. -/
theorem mem_idealTriangle_of_pos {x : Fin 3 → ℝ} (hpos : ∀ i, 0 < x i) (hsum : ∑ i, x i = 1) :
    x ∈ idealTriangle := by
  refine ⟨⟨fun i => (hpos i).le, hsum⟩, fun i => ?_⟩
  rw [Fin.sum_univ_three] at hsum
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have hlt : x i < 1 := by fin_cases i <;> simp <;> linarith
  exact hlt.ne

/-! ### Fan coordinates -/

/-- The point with the *fan coordinates* `(θ, μ)` for the centre with the coordinates `u₀` at
`b` and `R` at `c`: the point at the place `μ` of the segment from the point of the side
`{x c = 0}` at the position `θ` to the centre. -/
def fanPt (b c : Fin 3) (u₀ R θ μ : ℝ) : Fin 3 → ℝ :=
  planePt b c ((1 - μ) * θ + μ * u₀) (μ * R)

theorem fanPt_inj (hbc : b ≠ c) {u₀ R θ μ θ' μ' : ℝ} (hR : R ≠ 0) (hμ : μ ≠ 1)
    (h : fanPt b c u₀ R θ μ = fanPt b c u₀ R θ' μ') : θ = θ' ∧ μ = μ' := by
  have hc := congrFun h c
  have hb := congrFun h b
  simp only [fanPt, planePt_apply_right hbc, planePt_apply_left] at hc hb
  have hμ' : μ = μ' := mul_right_cancel₀ hR hc
  subst hμ'
  refine ⟨?_, rfl⟩
  have h0 : (1 - μ) * (θ - θ') = 0 := by linarith
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd (by linarith) hμ
  · linarith

theorem eq_fanPt (hbc : b ≠ c) {u₀ R : ℝ} (hR : 0 < R) {x : Fin 3 → ℝ} (hx : ∑ i, x i = 1)
    (hxR : x c < R) :
    x = fanPt b c u₀ R ((R * x b - x c * u₀) / (R - x c)) (x c / R) := by
  have h1 : (1 - x c / R) * ((R * x b - x c * u₀) / (R - x c)) + x c / R * u₀ = x b := by
    have hne : R - x c ≠ 0 := (sub_pos.2 hxR).ne'
    field_simp
    ring
  have h2 : x c / R * R = x c := div_mul_cancel₀ _ hR.ne'
  rw [fanPt, h1, h2]
  exact eq_planePt hbc hx

theorem fanPt_pos {u₀ R θ μ : ℝ} (hu₀ : 0 < u₀) (hR : 0 < R) (huR : u₀ + R < 1) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (i : Fin 3) : 0 < fanPt b c u₀ R θ μ i := by
  refine planePt_pos ?_ (mul_pos hμ0 hR) ?_ i
  · have h1 := mul_nonneg (sub_nonneg.2 hμ1) hθ0.le
    have h2 := mul_pos hμ0 hu₀
    linarith
  · have h1 : (1 - μ) * θ ≤ 1 - μ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hμ1) (sub_nonneg.2 hθ1.le)]
    have h2 : μ * (u₀ + R) < μ := by nlinarith [mul_pos hμ0 (sub_pos.2 huR)]
    nlinarith

theorem contDiffAt_fanPt (b c : Fin 3) (u₀ R : ℝ) {θ μ : ℝ → ℝ} {s : ℝ}
    (hθ : ContDiffAt ℝ ∞ θ s) (hμ : ContDiffAt ℝ ∞ μ s) :
    ContDiffAt ℝ ∞ (fun t => fanPt b c u₀ R (θ t) (μ t)) s := by
  have hU : ContDiffAt ℝ ∞ (fun t => (1 - μ t) * θ t + μ t * u₀) s :=
    ((contDiffAt_const.sub hμ).mul hθ).add (hμ.mul contDiffAt_const)
  have hH : ContDiffAt ℝ ∞ (fun t => μ t * R) s := hμ.mul contDiffAt_const
  rw [contDiffAt_pi]
  intro i
  simp only [fanPt, planePt]
  split_ifs
  · exact hU
  · exact hH
  · exact (contDiffAt_const.sub hU).sub hH

/-- A curve whose first fan coordinate has positive derivative is regular. -/
theorem deriv_fanPt_ne_zero (hbc : b ≠ c) {u₀ R : ℝ} (hR : R ≠ 0) {θ μ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hμ : DifferentiableAt ℝ μ s) (hθ' : 0 < deriv θ s)
    (hμ1 : μ s < 1) (hN : DifferentiableAt ℝ (fun t => fanPt b c u₀ R (θ t) (μ t)) s) :
    deriv (fun t => fanPt b c u₀ R (θ t) (μ t)) s ≠ 0 := by
  intro h0
  have hd := hasDerivAt_pi.1 hN.hasDerivAt
  rw [h0] at hd
  have hc : HasDerivAt (fun t => μ t * R) 0 s := by
    have := hd c
    simpa only [fanPt, planePt_apply_right hbc, Pi.zero_apply] using this
  have hb : HasDerivAt (fun t => (1 - μ t) * θ t + μ t * u₀) 0 s := by
    have := hd b
    simpa only [fanPt, planePt_apply_left, Pi.zero_apply] using this
  have hμ' : deriv μ s * R = 0 := (hμ.hasDerivAt.mul_const R).unique hc
  have hμ0 : deriv μ s = 0 := (mul_eq_zero.1 hμ').resolve_right hR
  have hb' : HasDerivAt (fun t => (1 - μ t) * θ t + μ t * u₀)
      (-deriv μ s * θ s + (1 - μ s) * deriv θ s + deriv μ s * u₀) s :=
    ((hμ.hasDerivAt.const_sub 1).mul hθ.hasDerivAt).add (hμ.hasDerivAt.mul_const u₀)
  have h1 := hb'.unique hb
  rw [hμ0] at h1
  have h2 : (1 - μ s) * deriv θ s = 0 := by linarith
  exact absurd h2 (mul_pos (sub_pos.2 hμ1) hθ').ne'

/-! ### Fan coordinates for the two strands -/

/-- *Fan coordinates for two strands* `P` on `[c₁, t₁]` and `Q` on `[t₂, c₂]` which end on the
side `{x c = 0}` at the times `t₁` and `t₂`: a centre (`u₀`, `R`) of the open triangle and a
size `δ₀` such that on `[t₁ - δ₀, t₁]` the strand `P` has the fan coordinates `(Θ₁, μ₁)` and on
`[t₂, t₂ + δ₀]` the strand `Q` has the fan coordinates `(Θ₂, μ₂)`, the positions `Θ₁`, `Θ₂`
having positive derivative and the heights `μ₁`, `μ₂` being decreasing and increasing. -/
structure IsFan (b c : Fin 3) (c₁ t₁ t₂ c₂ : ℝ) (P Q : ℝ → Fin 3 → ℝ) (u₀ R δ₀ : ℝ)
    (Θ₁ μ₁ Θ₂ μ₂ : ℝ → ℝ) : Prop where
  pos_u : 0 < u₀
  pos_R : 0 < R
  lt_one : u₀ + R < 1
  pos_δ : 0 < δ₀
  lt_left : c₁ < t₁ - δ₀
  lt_right : t₂ + δ₀ < c₂
  contDiffOn_Θ₁ : ContDiffOn ℝ ∞ Θ₁ (Icc (t₁ - δ₀) t₁)
  contDiffOn_μ₁ : ContDiffOn ℝ ∞ μ₁ (Icc (t₁ - δ₀) t₁)
  contDiffOn_Θ₂ : ContDiffOn ℝ ∞ Θ₂ (Icc t₂ (t₂ + δ₀))
  contDiffOn_μ₂ : ContDiffOn ℝ ∞ μ₂ (Icc t₂ (t₂ + δ₀))
  deriv_Θ₁ : ∀ t ∈ Ioo (t₁ - δ₀) t₁, 0 < deriv Θ₁ t
  deriv_Θ₂ : ∀ t ∈ Ioo t₂ (t₂ + δ₀), 0 < deriv Θ₂ t
  Θ₁_end : Θ₁ t₁ = P t₁ b
  Θ₂_end : Θ₂ t₂ = Q t₂ b
  μ₁_end : μ₁ t₁ = 0
  μ₂_end : μ₂ t₂ = 0
  anti : StrictAntiOn μ₁ (Icc (t₁ - δ₀) t₁)
  mono : StrictMonoOn μ₂ (Icc t₂ (t₂ + δ₀))
  eq_left : ∀ s ∈ Icc (t₁ - δ₀) t₁, P s = fanPt b c u₀ R (Θ₁ s) (μ₁ s) ∧ μ₁ s < 1
  eq_right : ∀ s ∈ Icc t₂ (t₂ + δ₀), Q s = fanPt b c u₀ R (Θ₂ s) (μ₂ s) ∧ μ₂ s < 1
  between : P t₁ b < u₀ ∧ u₀ < Q t₂ b

/-- Two strands which end transversally on the side `{x c = 0}`, the first one before the
second one for the coordinate at `b`, have fan coordinates. -/
theorem exists_isFan (hbc : b ≠ c) {c₁ t₁ t₂ c₂ : ℝ} {P Q : ℝ → Fin 3 → ℝ} (h1 : c₁ < t₁)
    (h2 : t₂ < c₂) (hP : ContDiffOn ℝ ∞ P (Icc c₁ t₁)) (hQ : ContDiffOn ℝ ∞ Q (Icc t₂ c₂))
    (hPm : ∀ s ∈ Icc c₁ t₁, P s ∈ idealTriangle) (hQm : ∀ s ∈ Icc t₂ c₂, Q s ∈ idealTriangle)
    (hP0 : P t₁ c = 0) (hQ0 : Q t₂ c = 0)
    (hPd : derivWithin (fun s => P s c) (Icc c₁ t₁) t₁ ≠ 0)
    (hQd : derivWithin (fun s => Q s c) (Icc t₂ c₂) t₂ ≠ 0)
    (hPb : 0 < P t₁ b) (hQb : Q t₂ b < 1) (hlt : P t₁ b < Q t₂ b) :
    ∃ (u₀ R δ₀ : ℝ) (Θ₁ μ₁ Θ₂ μ₂ : ℝ → ℝ), IsFan b c c₁ t₁ t₂ c₂ P Q u₀ R δ₀ Θ₁ μ₁ Θ₂ μ₂ := by
  have ht₁ : t₁ ∈ Icc c₁ t₁ := ⟨h1.le, le_rfl⟩
  have ht₂ : t₂ ∈ Icc t₂ c₂ := ⟨le_rfl, h2.le⟩
  have huP : ContDiffOn ℝ ∞ (fun s => P s b) (Icc c₁ t₁) := contDiffOn_pi.1 hP b
  have hhP : ContDiffOn ℝ ∞ (fun s => P s c) (Icc c₁ t₁) := contDiffOn_pi.1 hP c
  have huQ : ContDiffOn ℝ ∞ (fun s => Q s b) (Icc t₂ c₂) := contDiffOn_pi.1 hQ b
  have hhQ : ContDiffOn ℝ ∞ (fun s => Q s c) (Icc t₂ c₂) := contDiffOn_pi.1 hQ c
  set u₀ : ℝ := (P t₁ b + Q t₂ b) / 2 with hu₀
  have hPu : P t₁ b - u₀ < 0 := by rw [hu₀]; linarith
  have hQu : 0 < Q t₂ b - u₀ := by rw [hu₀]; linarith
  -- the signs of the derivatives of the heights at the ends
  have hPd' : derivWithin (fun s => P s c) (Icc c₁ t₁) t₁ < 0 := by
    have h3 := sub_mul_derivWithin_nonneg (h := fun s => P s c) ht₁
      (show c₁ ∈ Icc c₁ t₁ from ⟨le_rfl, h1.le⟩) hP0 fun t ht => (hPm t ht).1.1 c
    rcases lt_or_gt_of_ne hPd with h | h
    · exact h
    · nlinarith
  have hQd' : 0 < derivWithin (fun s => Q s c) (Icc t₂ c₂) t₂ := by
    have h3 := sub_mul_derivWithin_nonneg (h := fun s => Q s c) ht₂
      (show c₂ ∈ Icc t₂ c₂ from ⟨h2.le, le_rfl⟩) hQ0 fun t ht => (hQm t ht).1.1 c
    rcases lt_or_gt_of_ne hQd with h | h
    · nlinarith
    · exact h
  obtain ⟨R₁, hR₁, HP⟩ := exists_fan_strand h1 ht₁ huP hhP hP0 (u₀ := u₀)
    (mul_pos_of_neg_of_neg hPd' hPu)
  obtain ⟨R₂, hR₂, HQ⟩ := exists_fan_strand h2 ht₂ huQ hhQ hQ0 (u₀ := u₀) (mul_pos hQd' hQu)
  set R : ℝ := min (min R₁ R₂) ((1 - Q t₂ b) / 2) with hR
  have hR0 : 0 < R := lt_min (lt_min hR₁ hR₂) (by linarith)
  have hRq : R ≤ (1 - Q t₂ b) / 2 := min_le_right _ _
  obtain ⟨rP, hrP, HP⟩ := HP R hR0 ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨rQ, hrQ, HQ⟩ := HQ R hR0 ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨δ₀, hδ0, hδP, hδQ, hδ1, hδ2⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ 2 * δ₀ ≤ rP ∧ 2 * δ₀ ≤ rQ ∧
      2 * δ₀ ≤ t₁ - c₁ ∧ 2 * δ₀ ≤ c₂ - t₂ := by
    refine ⟨min (min rP rQ) (min (t₁ - c₁) (c₂ - t₂)) / 2,
      half_pos (lt_min (lt_min hrP hrQ) (lt_min (sub_pos.2 h1) (sub_pos.2 h2))), ?_, ?_, ?_, ?_⟩ <;>
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hΘ₁, hPR, hd₁, hs₁⟩ := HP (t₁ - δ₀) t₁ (by linarith) le_rfl (by linarith) (by linarith)
  obtain ⟨hΘ₂, hQR, hd₂, hs₂⟩ := HQ t₂ (t₂ + δ₀) le_rfl (by linarith) (by linarith) (by linarith)
  have hsubP : Icc (t₁ - δ₀) t₁ ⊆ Icc c₁ t₁ := Icc_subset_Icc (by linarith) le_rfl
  have hsubQ : Icc t₂ (t₂ + δ₀) ⊆ Icc t₂ c₂ := Icc_subset_Icc le_rfl (by linarith)
  -- the heights are monotone
  have hantiP : StrictAntiOn (fun s => P s c) (Icc (t₁ - δ₀) t₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hhP.continuousOn.mono hsubP) fun t ht => by
      rw [interior_Icc] at ht
      rcases mul_pos_iff.1 (hs₁ t ht) with h | h
      · exact absurd h.2 (not_lt.2 hPu.le)
      · exact h.1
  have hmonoQ : StrictMonoOn (fun s => Q s c) (Icc t₂ (t₂ + δ₀)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hhQ.continuousOn.mono hsubQ) fun t ht => by
      rw [interior_Icc] at ht
      rcases mul_pos_iff.1 (hs₂ t ht) with h | h
      · exact h.1
      · exact absurd h.2 (not_lt.2 hQu.le)
  refine ⟨u₀, R, δ₀, fun s => (R * P s b - P s c * u₀) / (R - P s c), fun s => P s c / R,
    fun s => (R * Q s b - Q s c * u₀) / (R - Q s c), fun s => Q s c / R, ?_⟩
  exact
    { pos_u := by rw [hu₀]; linarith
      pos_R := hR0
      lt_one := by rw [hu₀]; linarith
      pos_δ := hδ0
      lt_left := by linarith
      lt_right := by linarith
      contDiffOn_Θ₁ := hΘ₁
      contDiffOn_μ₁ := (hhP.mono hsubP).div_const R
      contDiffOn_Θ₂ := hΘ₂
      contDiffOn_μ₂ := (hhQ.mono hsubQ).div_const R
      deriv_Θ₁ := hd₁
      deriv_Θ₂ := hd₂
      Θ₁_end := by
        simp only [hP0, zero_mul, sub_zero]
        exact mul_div_cancel_left₀ _ hR0.ne'
      Θ₂_end := by
        simp only [hQ0, zero_mul, sub_zero]
        exact mul_div_cancel_left₀ _ hR0.ne'
      μ₁_end := by simp only [hP0, zero_div]
      μ₂_end := by simp only [hQ0, zero_div]
      anti := fun x hx y hy hxy => div_lt_div_of_pos_right (hantiP hx hy hxy) hR0
      mono := fun x hx y hy hxy => div_lt_div_of_pos_right (hmonoQ hx hy hxy) hR0
      eq_left := fun s hs => ⟨eq_fanPt hbc hR0 (hPm s (hsubP hs)).1.2 (hPR s hs),
        (div_lt_one hR0).2 (hPR s hs)⟩
      eq_right := fun s hs => ⟨eq_fanPt hbc hR0 (hQm s (hsubQ hs)).1.2 (hQR s hs),
        (div_lt_one hR0).2 (hQR s hs)⟩
      between := ⟨by linarith, by linarith⟩ }

/-- **The new arc in fan coordinates.**  Two strands with fan coordinates are joined by an arc
of the open triangle which stays in a given neighbourhood of the segment of the side between
their ends and, between the times at which it leaves the first and joins the second, meets
neither of them. -/
theorem IsFan.exists_arc (hbc : b ≠ c) {c₁ t₁ t₂ c₂ : ℝ} {P Q : ℝ → Fin 3 → ℝ} {u₀ R δ₀ : ℝ}
    {Θ₁ μ₁ Θ₂ μ₂ : ℝ → ℝ} (hF : IsFan b c c₁ t₁ t₂ c₂ P Q u₀ R δ₀ Θ₁ μ₁ Θ₂ μ₂) (h12 : t₁ < t₂)
    (hP : ContinuousOn P (Icc c₁ t₁)) (hQ : ContinuousOn Q (Icc t₂ c₂))
    (hPpos : ∀ s ∈ Ico c₁ t₁, 0 < P s c) (hQpos : ∀ s ∈ Ioc t₂ c₂, 0 < Q s c)
    (hPb : 0 < P t₁ b) (hQb : Q t₂ b < 1) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (s₁ s₂ s₃ s₄ : ℝ) (N : ℝ → Fin 3 → ℝ), c₁ < s₁ ∧ s₁ < s₂ ∧ s₂ < t₁ ∧ t₂ < s₃ ∧ s₃ < s₄ ∧
      s₄ < c₂ ∧
      (∀ s ∈ Ioo s₁ s₄, ContDiffAt ℝ ∞ N s ∧ N s ∈ idealTriangle ∧ (∀ i, 0 < N s i) ∧
        deriv N s ≠ 0) ∧
      (∀ s ∈ Ioc s₁ s₂, N s = P s) ∧ (∀ s ∈ Ico s₃ s₄, N s = Q s) ∧ InjOn N (Icc s₂ s₃) ∧
      ∀ s ∈ Ioo s₂ s₃, N s c < η₀ ∧ P t₁ b - η₀ < N s b ∧ N s b < Q t₂ b + η₀ ∧
        N s ∉ P '' Icc c₁ t₁ ∧ N s ∉ Q '' Icc t₂ c₂ := by
  have hδ := hF.pos_δ
  have hPu := hF.between.1
  have hQu := hF.between.2
  have hlt : P t₁ b < Q t₂ b := hPu.trans hQu
  -- the parts of the strands away from their ends stay above a positive height
  obtain ⟨mP, hmP, hmP'⟩ := exists_pos_forall_le (f := fun s => P s c) hF.lt_left.le
    ((continuous_apply c).comp_continuousOn (hP.mono (Icc_subset_Icc le_rfl (by linarith))))
    fun s hs => hPpos s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨mQ, hmQ, hmQ'⟩ := exists_pos_forall_le (f := fun s => Q s c) hF.lt_right.le
    ((continuous_apply c).comp_continuousOn (hQ.mono (Icc_subset_Icc (by linarith) le_rfl)))
    fun s hs => hQpos s ⟨by linarith [hs.1], hs.2⟩
  obtain ⟨η, hη, hη1, hη2, hη3, hη4, hη5, hη6⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ / 2 ∧ η ≤ P t₁ b / 2 ∧
      η ≤ (1 - Q t₂ b) / 2 ∧ η ≤ 1 / 2 ∧ η ≤ mP ∧ η ≤ mQ :=
    ⟨min (min (η₀ / 2) (P t₁ b / 2)) (min (min ((1 - Q t₂ b) / 2) (1 / 2)) (min mP mQ)),
      lt_min (lt_min (by linarith) (by linarith))
        (lt_min (lt_min (by linarith) (by norm_num)) (lt_min hmP hmQ)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨δ, δ', hδ', hδδ', hδδ₀, θ, μ, hsm, hleft, hright, hder, hmono, hμ, hθ, hoff⟩ :=
    exists_uturn_coords h12 hF.pos_δ hF.contDiffOn_Θ₁ hF.contDiffOn_μ₁ hF.contDiffOn_Θ₂
      hF.contDiffOn_μ₂ hF.deriv_Θ₁ hF.deriv_Θ₂ (by rw [hF.Θ₁_end, hF.Θ₂_end]; exact hlt)
      hF.μ₁_end hF.μ₂_end hF.anti hF.mono hη
  rw [hF.Θ₁_end, hF.Θ₂_end] at hθ
  have hR1 : R < 1 := by linarith [hF.lt_one, hF.pos_u]
  have hμ1 : ∀ t ∈ Icc (t₁ - δ) (t₂ + δ), μ t < 1 := fun t ht => by linarith [(hμ t ht).2]
  have hpos : ∀ t ∈ Icc (t₁ - δ) (t₂ + δ), ∀ i, 0 < fanPt b c u₀ R (θ t) (μ t) i := fun t ht i =>
    fanPt_pos hF.pos_u hF.pos_R hF.lt_one (by linarith [(hθ t ht).1]) (by linarith [(hθ t ht).2])
      (hμ t ht).1 (by linarith [(hμ t ht).2]) i
  have hsubJ : Icc (t₁ - δ') (t₂ + δ') ⊆ Icc (t₁ - δ) (t₂ + δ) :=
    Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨t₁ - δ, t₁ - δ', t₂ + δ', t₂ + δ, fun t => fanPt b c u₀ R (θ t) (μ t),
    by linarith [hF.lt_left], by linarith, by linarith, by linarith, by linarith,
    by linarith [hF.lt_right], fun s hs => ?_, fun s hs => ?_, fun s hs => ?_,
    fun x hx y hy hxy => ?_, fun s hs => ?_⟩
  · have hs' := Ioo_subset_Icc_self hs
    have hcd := contDiffAt_fanPt b c u₀ R (hsm s hs').1 (hsm s hs').2
    exact ⟨hcd, mem_idealTriangle_of_pos (hpos s hs') (sum_planePt hbc _ _), hpos s hs',
      deriv_fanPt_ne_zero hbc hF.pos_R.ne' ((hsm s hs').1.differentiableAt (by simp))
        ((hsm s hs').2.differentiableAt (by simp)) (hder s hs) (hμ1 s hs')
        (hcd.differentiableAt (by simp))⟩
  · have hs' : s ∈ Icc (t₁ - δ) (t₁ - δ') := ⟨hs.1.le, hs.2⟩
    show fanPt b c u₀ R (θ s) (μ s) = P s
    rw [(hleft s hs').1, (hleft s hs').2]
    exact (hF.eq_left s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.symm
  · have hs' : s ∈ Icc (t₂ + δ') (t₂ + δ) := ⟨hs.1, hs.2.le⟩
    show fanPt b c u₀ R (θ s) (μ s) = Q s
    rw [(hright s hs').1, (hright s hs').2]
    exact (hF.eq_right s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1.symm
  · exact hmono.injOn (hsubJ hx) (hsubJ hy)
      (fanPt_inj hbc hF.pos_R.ne' (hμ1 x (hsubJ hx)).ne hxy).1
  · have hs' : s ∈ Icc (t₁ - δ) (t₂ + δ) := hsubJ (Ioo_subset_Icc_self hs)
    have hμs := hμ s hs'
    have hθs := hθ s hs'
    have hc : fanPt b c u₀ R (θ s) (μ s) c = μ s * R := planePt_apply_right hbc _ _
    have hb : fanPt b c u₀ R (θ s) (μ s) b = (1 - μ s) * θ s + μ s * u₀ :=
      planePt_apply_left _ _ _ _
    have hcη : μ s * R < η := by nlinarith [mul_pos hμs.1 (sub_pos.2 hR1)]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show fanPt b c u₀ R (θ s) (μ s) c < η₀
      rw [hc]
      linarith
    · show P t₁ b - η₀ < fanPt b c u₀ R (θ s) (μ s) b
      rw [hb]
      have := le_lerp_of_le hμs.1.le (by linarith) hθs.1 (show P t₁ b - η ≤ u₀ by linarith)
      linarith
    · show fanPt b c u₀ R (θ s) (μ s) b < Q t₂ b + η₀
      rw [hb]
      have := lerp_le hμs.1.le (by linarith) (fun _ => hθs.2)
        (fun _ => show u₀ ≤ Q t₂ b + η by linarith)
      linarith
    · rintro ⟨s', hs'', he⟩
      have he' : P s' = fanPt b c u₀ R (θ s) (μ s) := he
      rcases le_or_gt s' (t₁ - δ₀) with h | h
      · have h3 := hmP' s' ⟨hs''.1, h⟩
        have h4 := congrFun he' c
        rw [hc] at h4
        linarith
      · have hI : s' ∈ Icc (t₁ - δ₀) t₁ := ⟨h.le, hs''.2⟩
        have h5 := fanPt_inj hbc hF.pos_R.ne' (hμ1 s hs').ne
          (he'.symm.trans (hF.eq_left s' hI).1)
        exact (hoff s hs).1 s' hI h5.1 h5.2
    · rintro ⟨s', hs'', he⟩
      have he' : Q s' = fanPt b c u₀ R (θ s) (μ s) := he
      rcases le_or_gt (t₂ + δ₀) s' with h | h
      · have h3 := hmQ' s' ⟨h, hs''.2⟩
        have h4 := congrFun he' c
        rw [hc] at h4
        linarith
      · have hI : s' ∈ Icc t₂ (t₂ + δ₀) := ⟨hs''.1, h.le⟩
        have h5 := fanPt_inj hbc hF.pos_R.ne' (hμ1 s hs').ne
          (he'.symm.trans (hF.eq_right s' hI).1)
        exact (hoff s hs).2 s' hI h5.1 h5.2

end UTurnArc

open UTurnArc

/-- **The new arc of a U-turn.**  Between the two strands `P`, `Q` of a U-turn there is a new
arc: a path `N` which on `(s₁, s₄)` is smooth and regular and runs in the open triangle, follows
`P` up to a time `s₂` before the end of `P` and `Q` from a time `s₃` after the start of `Q` on,
is injective on `[s₂, s₃]` and between `s₂` and `s₃` avoids the set `K`. -/
theorem IsUTurnData.exists_arc {l : Fin 3} {c₁ t₁ t₂ c₂ : ℝ} {P Q : ℝ → Fin 3 → ℝ}
    {K : Set (Fin 3 → ℝ)} (hD : IsUTurnData l c₁ t₁ t₂ c₂ P Q K) :
    ∃ (s₁ s₂ s₃ s₄ : ℝ) (N : ℝ → Fin 3 → ℝ), c₁ < s₁ ∧ s₁ < s₂ ∧ s₂ < t₁ ∧ t₂ < s₃ ∧ s₃ < s₄ ∧
      s₄ < c₂ ∧
      (∀ s ∈ Ioo s₁ s₄, ContDiffAt ℝ ∞ N s ∧ N s ∈ idealTriangle ∧ (∀ i, 0 < N s i) ∧
        deriv N s ≠ 0) ∧
      (∀ s ∈ Ioc s₁ s₂, N s = P s) ∧ (∀ s ∈ Ico s₃ s₄, N s = Q s) ∧
      InjOn N (Icc s₂ s₃) ∧ ∀ s ∈ Ioo s₂ s₃, N s ∉ K := by
  obtain ⟨η₀, hη₀, hfree⟩ := hD.free
  have ht₁ : t₁ ∈ Icc c₁ t₁ := ⟨hD.lt_left.le, le_rfl⟩
  have ht₂ : t₂ ∈ Icc t₂ c₂ := ⟨le_rfl, hD.lt_right.le⟩
  have hPt := hD.mem_left t₁ ht₁
  have hQt := hD.mem_right t₂ ht₂
  have hl12 : l + 1 ≠ l + 2 := by fin_cases l <;> decide
  have hl02 : l ≠ l + 2 := by fin_cases l <;> decide
  have hPsum := idealTriangle_sum hPt l
  have hQsum := idealTriangle_sum hQt l
  rw [hD.left_zero] at hPsum
  rw [hD.right_zero] at hQsum
  have hPside := idealTriangle_pos_of_side hPt hD.left_zero
  have hne : P t₁ (l + 1) ≠ Q t₂ (l + 1) := by
    intro h
    refine hD.ne t₁ ht₁ t₂ ht₂ ?_
    rw [eq_planePt hl12 hPt.1.2, eq_planePt hl12 hQt.1.2, h, hD.left_zero, hD.right_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- the position along the side increases from the end of `P` to the start of `Q`
    obtain ⟨u₀, R, δ₀, Θ₁, μ₁, Θ₂, μ₂, hF⟩ := exists_isFan hl12 hD.lt_left hD.lt_right
      hD.contDiffOn_left hD.contDiffOn_right hD.mem_left hD.mem_right hD.left_zero hD.right_zero
      hD.deriv_left hD.deriv_right hPside.2 (idealTriangle_lt_one hQt _) hlt
    obtain ⟨s₁, s₂, s₃, s₄, N, h1, h2, h3, h4, h5, h6, hreg, hNP, hNQ, hinj, hbox⟩ :=
      hF.exists_arc hl12 hD.lt hD.contDiffOn_left.continuousOn hD.contDiffOn_right.continuousOn
        (fun s hs => hD.pos_left s hs _) (fun s hs => hD.pos_right s hs _) hPside.2
        (idealTriangle_lt_one hQt _) hη₀
    refine ⟨s₁, s₂, s₃, s₄, N, h1, h2, h3, h4, h5, h6, hreg, hNP, hNQ, hinj, fun s hs hK => ?_⟩
    obtain ⟨hc, hbl, hbu, hnP, hnQ⟩ := hbox s hs
    have hs' : s ∈ Ioo s₁ s₄ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rcases hfree (N s) hK (hreg s hs').2.2.1 hc (by rw [min_eq_left hlt.le]; exact hbl)
      (by rw [max_eq_right hlt.le]; exact hbu) with h | h
    · exact hnP h
    · exact hnQ h
  · -- the mirrored case: the other coordinate along the side increases
    have hlt' : P t₁ l < Q t₂ l := by linarith
    obtain ⟨u₀, R, δ₀, Θ₁, μ₁, Θ₂, μ₂, hF⟩ := exists_isFan hl02 hD.lt_left hD.lt_right
      hD.contDiffOn_left hD.contDiffOn_right hD.mem_left hD.mem_right hD.left_zero hD.right_zero
      hD.deriv_left hD.deriv_right hPside.1 (idealTriangle_lt_one hQt _) hlt'
    obtain ⟨s₁, s₂, s₃, s₄, N, h1, h2, h3, h4, h5, h6, hreg, hNP, hNQ, hinj, hbox⟩ :=
      hF.exists_arc hl02 hD.lt hD.contDiffOn_left.continuousOn hD.contDiffOn_right.continuousOn
        (fun s hs => hD.pos_left s hs _) (fun s hs => hD.pos_right s hs _) hPside.1
        (idealTriangle_lt_one hQt _) (half_pos hη₀)
    refine ⟨s₁, s₂, s₃, s₄, N, h1, h2, h3, h4, h5, h6, hreg, hNP, hNQ, hinj, fun s hs hK => ?_⟩
    obtain ⟨hc, hbl, hbu, hnP, hnQ⟩ := hbox s hs
    have hs' : s ∈ Ioo s₁ s₄ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hNsum := idealTriangle_sum (hreg s hs').2.1 l
    have hNpos := (hreg s hs').2.2.1 (l + 2)
    rcases hfree (N s) hK (hreg s hs').2.2.1 (by linarith)
      (by rw [min_eq_right hgt.le]; linarith) (by rw [max_eq_left hgt.le]; linarith) with h | h
    · exact hnP h
    · exact hnQ h

end Surface
