/-
The figure of a straightened diagram inside small tubes along tails.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.StraightFamily

/-!
# Straight legs in small tubes

After the straightening, a small tube along the tail of a coupon meets the ribbons of the diagram
in straight segments only, one for each leg of the coupon, outside the square on the side of the
base of the leg.

## Main results

* `RibbonGraphB.Diagram.TailSystem.LegWindows.exists_straightTube`: the figure in such a tube.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

open Pushdown

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

/-- The heights, in the coordinates of a tube of radius `η`, of a straight leg outside the square
on the side of a base. -/
def legHeights (η : ℝ) (top : Bool) : Set ℝ :=
  {h | 0 ≤ outward top * (h - level top) ∧ outward top * (h - level top) < η}

/-- The figure of a straight leg in the tube `Φ`: the segment over its position, directed along
the direction of the ribbon and framed by the first coordinate direction. -/
def straightLegFigure (D : Diagram A B) (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (η : ℝ) (ℓ : D.graph.Leg) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {z | ∃ h ∈ legHeights η ℓ.top, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (Φ (0, D.legX ℓ, h),
      (a * outward (D.graph.upward (D.graph.legEnd ℓ) (!ℓ.top))) •
        fderiv ℝ Φ (0, D.legX ℓ, h) (0, 0, 1),
      b • fderiv ℝ Φ (0, D.legX ℓ, h) (1, 0, 0) + e • fderiv ℝ Φ (0, D.legX ℓ, h) (0, 0, 1),
      D.colouring.ribbon (D.graph.legEnd ℓ).1)}

/-- The direction of a leg, read along the height of the coupon. -/
theorem outward_upward (b : Fin D.graph.ribbons × Bool) (top : Bool) :
    outward (D.graph.upward b (!top)) =
      outward (D.graph.dir b.1) * (-outward b.2 * outward top) := by
  unfold RibbonGraphB.upward
  cases b.2 <;> cases top <;> cases D.graph.dir b.1 <;> simp [outward]

namespace TailSystem

variable {τ : D.TailSystem}

namespace LegWindows

variable (W : τ.LegWindows)

/-- A point of a straight leg lies in the tube, at a point over the square. -/
theorem legPoint_mem (ℓ : D.graph.Leg) {η h : ℝ} (hη : 0 < η) (hh : h ∈ legHeights η ℓ.top) :
    ((0 : ℝ), D.legX ℓ, h) ∈ τ.pushTube η ℓ.coupon := by
  refine Metric.mem_thickening_iff.2
    ⟨(0, D.legX ℓ, level ℓ.top), ⟨rfl, Or.inl (D.legBase_mem_unitSquare ℓ)⟩, ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_lt (by simpa using hη) (max_lt (by simpa using hη) ?_)
  rw [Real.dist_eq]
  obtain ⟨h1, h2⟩ := hh
  cases htop : ℓ.top <;>
    simp only [htop, outward, level, Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢ <;>
    rw [abs_lt] <;> constructor <;> linarith

/-- A point of a small tube with second coordinate near a leg and outside the square on the
side of its base is close to the height of that base. -/
theorem outward_sub_lt {ℓ : D.graph.Leg} {η : ℝ} (hη : η ≤ W.gap)
    {v : ℝ × ℝ × ℝ} (hv : v ∈ τ.pushTube η ℓ.coupon) (hy : |v.2.1 - D.legX ℓ| < W.gap) :
    outward ℓ.top * (v.2.2 - level ℓ.top) < η := by
  obtain ⟨u, ⟨-, hu⟩, hd⟩ := Metric.mem_thickening_iff.1 hv
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq,
    Real.dist_eq, abs_lt, abs_lt, abs_lt] at hd
  obtain ⟨-, hdy, hdz⟩ := hd
  rw [abs_lt] at hy
  rcases hu with hu | hu
  · cases h : ℓ.top <;> simp only [outward, level, Bool.false_eq_true, if_false, if_true] <;>
      linarith [hu.2.1, hu.2.2]
  · cases h : ℓ.top
    · have := W.gap_lt_column ℓ h
      linarith [hu.1.1]
    · simp only [outward, level, if_true]
      linarith [hu.2.2]

/-- **The straightened diagram in a small tube** along the tail of a coupon consists of the
straight segments of the legs of that coupon. -/
theorem exists_straightTube (c : Fin D.graph.coupons) :
    ∃ η₀ > (0 : ℝ), η₀ ≤ W.η ∧ ∀ η ∈ Ioc (0 : ℝ) η₀,
      ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
        (z ∈ (W.straightened (right_mem_Icc.2 zero_le_one)).figure.1 ∧
            z.1 ∈ frontTube (τ c).chart '' τ.pushTube η c) ↔
          ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧
            z ∈ D.straightLegFigure (frontTube (τ c).chart) η ℓ := by
  have hρ := W.ρ_pos
  have hρa := W.ρa_lt
  have hle := W.ρ_le
  -- the inner ends of the straight windows
  set sIn : D.graph.Leg → ℝ := fun ℓ =>
    τ.legParam ℓ - outward (D.graph.legEnd ℓ).2 * (W.ρ / 2) with hsIn
  have hsIn_abs : ∀ ℓ, |sIn ℓ - τ.legParam ℓ| = W.ρ / 2 := fun ℓ => by
    simp only [hsIn, sub_sub_cancel_left, abs_neg]
    rw [abs_mul, abs_of_pos (half_pos hρ)]
    cases (D.graph.legEnd ℓ).2 <;> simp [outward]
  have hsIn_mem : ∀ ℓ, sIn ℓ ∈ Icc (0 : ℝ) 1 := fun ℓ => by
    simp only [hsIn, legParam]
    cases (D.graph.legEnd ℓ).2 <;> simp [outward, level] <;> constructor <;> linarith
  set height : D.graph.Leg → ℝ → ℝ := fun ℓ s =>
    outward ℓ.top * ((W.point ℓ s).2.2 - level ℓ.top) with hheight
  have hparam : ∀ ℓ, height ℓ (τ.legParam ℓ) = 0 := fun ℓ => by
    simp [hheight, W.point_param]
  have hcb : ∀ {ℓ : D.graph.Leg} {s : ℝ}, |s - τ.legParam ℓ| ≤ W.ρa →
      s ∈ Metric.closedBall (τ.legParam ℓ) W.ρa :=
    fun hs => by rwa [Metric.mem_closedBall, Real.dist_eq]
  have hmonoh : ∀ ℓ, StrictMonoOn (fun s => -outward (D.graph.legEnd ℓ).2 * height ℓ s)
      (Metric.closedBall (τ.legParam ℓ) W.ρa) := fun ℓ => by
    refine strictMonoOn_of_deriv_pos (convex_closedBall _ _) (continuousOn_const.mul
      (continuousOn_const.mul ((W.point_contDiff ℓ).continuousOn.snd.snd.sub continuousOn_const)))
      fun u hu => ?_
    simp only [hheight, deriv_const_mul_field', deriv_sub_const, ← mul_assoc]
    exact W.mono ℓ u (interior_subset hu)
  have hδ : ∀ ℓ, 0 < height ℓ (sIn ℓ) := fun ℓ => by
    have h1 := hmonoh ℓ
    have hm := hcb ((hsIn_abs ℓ).le.trans (by linarith))
    have h0 := hcb (ℓ := ℓ) (s := τ.legParam ℓ) (by rw [sub_self, abs_zero]; linarith)
    cases he : (D.graph.legEnd ℓ).2
    · have := h1 h0 hm (show τ.legParam ℓ < sIn ℓ by simp [hsIn, he, outward]; linarith)
      simpa [he, outward, hparam] using this
    · have := h1 hm h0 (show sIn ℓ < τ.legParam ℓ by simp [hsIn, he, outward]; linarith)
      simpa [he, outward, hparam] using this
  obtain ⟨δ, hδ0, hδle⟩ := TailExists.exists_pos_forall_finite (ι := D.graph.Leg)
    (P := fun ℓ δ => δ ≤ height ℓ (sIn ℓ)) fun ℓ => ⟨_, hδ ℓ, fun _ _ h => h⟩
  refine ⟨min (min δ W.η) W.gap,
    lt_min (lt_min hδ0 W.radius.pos) W.gap_pos,
    (min_le_left _ _).trans (min_le_right _ _), fun η hη z => ?_⟩
  have hηδ : ∀ ℓ, η ≤ height ℓ (sIn ℓ) := fun ℓ =>
    hδle ℓ η hη.1 (hη.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hηW : η ≤ W.η := hη.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηg : η ≤ W.gap := hη.2.trans (min_le_right _ _)
  -- a leg near its end in the straight part of its window
  have hstraight : ∀ ℓ : D.graph.Leg, ℓ.coupon = c → ∀ s, |s - τ.legParam ℓ| ≤ W.ρ / 2 →
      W.moved (D.graph.legEnd ℓ).1 (1, s) =
          frontTube (τ c).chart (0, D.legX ℓ, (W.point ℓ s).2.2) ∧
        W.movedFraming (D.graph.legEnd ℓ).1 (1, s) =
          fderiv ℝ (frontTube (τ c).chart) (0, D.legX ℓ, (W.point ℓ s).2.2) (1, 0, 0) ∧
        (|s - τ.legParam ℓ| < W.ρ / 2 → deriv (fun s' => W.moved (D.graph.legEnd ℓ).1 (1, s')) s =
          deriv (fun u => (W.point ℓ u).2.2) s •
            fderiv ℝ (frontTube (τ c).chart) (0, D.legX ℓ, (W.point ℓ s).2.2) (0, 0, 1)) := by
    rintro ℓ rfl s hs
    have hsρ : |s - τ.legParam ℓ| < W.ρ := hs.trans_lt (half_lt_self hρ)
    have hw : ∀ u, |u - τ.legParam ℓ| ≤ W.ρ / 2 →
        straightPoint (D.legX ℓ) (1 * straightWeight (τ.legParam ℓ) W.ρ u) (W.point ℓ u) =
          (0, D.legX ℓ, (W.point ℓ u).2.2) := fun u hu => by
      simp [straightPoint, straightWeight_eq_one hρ hu]
    refine ⟨by rw [W.moved_eq rfl (z := (1, s)) hsρ, hw s hs], ?_, fun hlt => ?_⟩
    · rw [W.movedFraming_eq rfl (z := (1, s)) hsρ, hw s hs]
      simp [straightFrame, straightWeight_eq_one hρ hs]
    · rw [W.deriv_moved rfl hsρ, hw s hs]
      have hev : (fun s' => straightPoint (D.legX ℓ)
          (1 * straightWeight (τ.legParam ℓ) W.ρ s') (W.point ℓ s')) =ᶠ[𝓝 s]
          fun s' => (0, D.legX ℓ, (W.point ℓ s').2.2) := by
        filter_upwards [((continuous_id.sub continuous_const).abs.tendsto s).eventually
          (eventually_lt_nhds hlt)] with u hu using hw u hu.le
      have hd : HasDerivAt (fun u => (W.point ℓ u).2.2) (deriv (fun u => (W.point ℓ u).2.2) s) s :=
        (((W.point_contDiff ℓ).contDiffAt (Metric.closedBall_mem_nhds_of_mem (by
          rw [Metric.mem_ball, Real.dist_eq]; linarith))).snd.snd.differentiableAt
            (by simp)).hasDerivAt
      rw [hev.deriv_eq,
        ((hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (D.legX ℓ)).prodMk hd)).deriv,
        ← map_smul]
      simp
  -- the sign of the velocity of a leg in the chart
  have hsign : ∀ ℓ : D.graph.Leg, ∀ s, |s - τ.legParam ℓ| ≤ W.ρa →
      0 < outward (D.graph.upward (D.graph.legEnd ℓ) (!ℓ.top)) *
        (outward (D.graph.dir (D.graph.legEnd ℓ).1) * deriv (fun u => (W.point ℓ u).2.2) s) := by
    intro ℓ s hs
    rw [outward_upward, mul_mul_mul_comm, outward_mul_self, one_mul]
    exact W.mono ℓ s (hcb hs)
  constructor
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, e, rfl⟩, hm⟩
    obtain ⟨v, hv, hve⟩ := hm
    obtain ⟨ℓ, v', hℓ, hr, hsa, hv', hev, hz, hy⟩ := W.exists_coordinates_of_mem
      (right_mem_Icc.2 zero_le_one) hs c ⟨v, Metric.thickening_mono hηW _ hv, hve⟩
    have hvv : v' = v := W.radius.injOn c hv' (Metric.thickening_mono hηW _ hv)
      (hev.symm.trans hve.symm)
    subst hvv
    subst hℓ
    have hlt := W.outward_sub_lt hηg hv hy
    rw [hz] at hlt
    -- the parameter is strictly inside the straight part
    have hin : |s - τ.legParam ℓ| < W.ρ / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := hmonoh ℓ
      have hsm := hcb hsa.le
      have hIn := hcb ((hsIn_abs ℓ).le.trans (by linarith))
      have hkey : height ℓ (sIn ℓ) ≤ height ℓ s := by
        cases he : (D.graph.legEnd ℓ).2
        · have hle' : sIn ℓ ≤ s := by
            simp only [hsIn, legParam, he, outward, level] at hge ⊢
            simp at hge ⊢
            rcases le_abs.1 hge with h | h <;> linarith [hs.1]
          simpa [he, outward] using h1.monotoneOn hIn hsm hle'
        · have hle' : s ≤ sIn ℓ := by
            simp only [hsIn, legParam, he, outward, level] at hge ⊢
            simp at hge ⊢
            rcases le_abs.1 hge with h | h <;> linarith [hs.2]
          simpa [he, outward] using h1.monotoneOn hsm hIn hle'
      linarith [hηδ ℓ]
    obtain ⟨e1, e2, e3⟩ := hstraight ℓ rfl s hin.le
    refine ⟨ℓ, rfl, (W.point ℓ s).2.2, ⟨W.point_height_side ℓ hs hsa.le, hlt⟩, ?_⟩
    have hsg := hsign ℓ s hsa.le
    set σ := outward (D.graph.upward (D.graph.legEnd ℓ) (!ℓ.top)) with hσ
    set g' := deriv (fun u => (W.point ℓ u).2.2) s with hg'
    refine ⟨a * (σ * (outward (D.graph.dir (D.graph.legEnd ℓ).1) * g')), mul_pos ha hsg, b, hb,
      e * g', ?_⟩
    simp only [straightened, ← hr, e1, e2, e3 hin, smul_smul]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    congr 1
    rw [show a * (σ * (outward (D.graph.dir (D.graph.legEnd ℓ).1) * g')) * σ =
      a * outward (D.graph.dir (D.graph.legEnd ℓ).1) * g' * (σ * σ) by ring, hσ, outward_mul_self,
      mul_one]
  · rintro ⟨ℓ, rfl, h, hh, a, ha, b, hb, e, rfl⟩
    refine ⟨?_, _, legPoint_mem ℓ hη.1 hh, rfl⟩
    -- a parameter with this height
    have hsub : uIcc (τ.legParam ℓ) (sIn ℓ) ⊆ Metric.closedBall (τ.legParam ℓ) (W.ρ / 2) := by
      intro u hu
      rw [Metric.mem_closedBall, Real.dist_eq, ← hsIn_abs ℓ]
      exact abs_sub_left_of_mem_uIcc hu
    have hcont : ContinuousOn (height ℓ) (uIcc (τ.legParam ℓ) (sIn ℓ)) :=
      (continuousOn_const.mul ((W.point_contDiff ℓ).continuousOn.snd.snd.sub
        continuousOn_const)).mono (hsub.trans (Metric.closedBall_subset_closedBall (by linarith)))
    obtain ⟨s, hs, hse⟩ := intermediate_value_uIcc hcont
      (show outward ℓ.top * (h - level ℓ.top) ∈
        uIcc (height ℓ (τ.legParam ℓ)) (height ℓ (sIn ℓ)) by
        rw [hparam, uIcc_of_le (hδ ℓ).le]
        exact ⟨hh.1, hh.2.le.trans (hηδ ℓ)⟩)
    have hse' : (W.point ℓ s).2.2 = h := by
      simp only [hheight] at hse
      linarith [mul_left_cancel₀ (outward_ne_zero ℓ.top) hse]
    have hsI : s ∈ Icc (0 : ℝ) 1 :=
      (uIcc_subset_Icc (level_mem_Icc _) (hsIn_mem ℓ)) hs
    have hsa : |s - τ.legParam ℓ| ≤ W.ρ / 2 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hsub hs
    have hin : |s - τ.legParam ℓ| < W.ρ / 2 := by
      refine hsa.lt_of_ne fun he => ?_
      have hs' : s = sIn ℓ := by
        rcases le_total (τ.legParam ℓ) (sIn ℓ) with h' | h'
        · rw [uIcc_of_le h'] at hs
          rw [abs_of_nonneg (by linarith [hs.1])] at he
          have := hsIn_abs ℓ
          rw [abs_of_nonneg (by linarith)] at this
          linarith
        · rw [uIcc_of_ge h'] at hs
          rw [abs_of_nonpos (by linarith [hs.2])] at he
          have := hsIn_abs ℓ
          rw [abs_of_nonpos (by linarith)] at this
          linarith
      rw [hs'] at hse
      linarith [hh.2, hηδ ℓ]
    obtain ⟨e1, e2, e3⟩ := hstraight ℓ rfl s hsa
    have hsg := hsign ℓ s (hsa.trans (by linarith))
    rw [hse'] at e1 e2
    rw [hse'] at e3
    set σ := outward (D.graph.upward (D.graph.legEnd ℓ) (!ℓ.top)) with hσ
    set g' := deriv (fun u => (W.point ℓ u).2.2) s with hg'
    have hg0 : g' ≠ 0 := fun h0 => by
      rw [h0, mul_zero, mul_zero] at hsg
      exact lt_irrefl _ hsg
    set d := outward (D.graph.dir (D.graph.legEnd ℓ).1) with hd
    refine ⟨(D.graph.legEnd ℓ).1, s, hsI, a / (σ * (d * g')), div_pos ha hsg, b, hb, e / g', ?_⟩
    simp only [straightened, e1, e2, e3 hin, smul_smul, ← hd, Prod.mk.injEq, true_and, and_true]
    refine ⟨?_, ?_⟩
    · congr 1
      have hd2 : d ≠ 0 := outward_ne_zero _
      have hσ2 : σ ≠ 0 := outward_ne_zero _
      field_simp
      rw [hσ, sq, outward_mul_self]
    · simp [hg0]

end LegWindows

end TailSystem

end Diagram

end RibbonGraphB

end
