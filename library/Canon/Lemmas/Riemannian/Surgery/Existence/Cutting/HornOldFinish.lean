/-
Points of horns are old at the time of the surgery.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornLimit
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.YoungTip
import Canon.Lemmas.Riemannian.Surgery.Existence.NewPoints
import Canon.Lemmas.Riemannian.Surgery.Existence.SpatialControl
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow
import Canon.Lemmas.Riemannian.Surgery.Necks.NeckRicci

/-!
# Points of horns are old at the time of the surgery

A point that a surgery made a short time ago lies, with the curved tip of its cap, in a connected
set at the distance `h` on which `R` is comparable with `h⁻²`.  In a horn all such points near the
point with `R = h⁻²` are centres of necks, which are nearly flat in one direction.  So no point at
bounded distance, joined at bounded curvature, was made recently; nor was any point of very large
curvature.

* `Riemannian.Surgery.exists_not_isNewAt_of_horn`: both statements.

Route: the gradient estimate of canonical neighbourhoods bounds `R` from below at bounded distance,
and `exists_isNeckCentre_of_between` makes the points neck centres.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)

universe u

/-- **Points of horns are old.** There are universal `ε₀`, `B` and `η` and, for `C` and `r`, a
`δ₀` such that along a sequence of horn points with `δ ≤ δ₀`, at the
scale `Q = h⁻²`: eventually no point of a connected set through the horn point, of bounded
diameter and curvature, and no point with `R > B Q`, was made within the time `η / Q`. -/
theorem exists_not_isNewAt_of_horn :
    ∃ ε₀ > (0 : ℝ), ∃ B > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ C ≥ (1 : ℝ), ∀ r > (0 : ℝ),
      ∃ δ₀ > (0 : ℝ), ∀ (P : ℕ → SurgeryParams) (S : ℕ → Stage.{u}) (H : ∀ k, History (S k))
        (x : ∀ k, (S k).space.carrier),
        (∀ k, (H k).IsBubblingOff (P k)) →
        (∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r ∧ 0 < (P k).δ ∧ (P k).δ ≤ δ₀ ∧
          0 < (P k).h) →
        (∀ k b, (H k).CanonicalBefore (P k) b) →
        Tendsto (fun k => (P k).h) atTop (𝓝 0) →
        Tendsto (fun k => (P k).Θ * (P k).h ^ 2) atTop atTop →
        (∀ k, scal ((S k).metric (S k).finish) (x k) = ((P k).h ^ 2)⁻¹) →
        (∀ k, IsBetween ((S k).metric (S k).finish) (2 * (r ^ 2)⁻¹) ((P k).Θ / 2)
          ((P k).h ^ 2)⁻¹ (x k)) →
        (∀ A K : ℝ, ∀ᶠ k in atTop, ∀ U : Set (S k).space.carrier, IsPreconnected U → x k ∈ U →
          U ⊆ ball ((S k).metric (S k).finish) (x k) (A * (P k).h) →
          (∀ y ∈ U, scal ((S k).metric (S k).finish) y ≤ K * ((P k).h ^ 2)⁻¹) →
          ∀ w ∈ U, ∀ u ∈ Ioc ((S k).finish - η * (P k).h ^ 2) (S k).finish,
            ¬ (H k).IsNewAt u w) ∧
        ∀ᶠ k in atTop, ∀ w, B * ((P k).h ^ 2)⁻¹ < scal ((S k).metric (S k).finish) w →
          ∀ u ∈ Ioc ((S k).finish - η * (P k).h ^ 2) (S k).finish, ¬ (H k).IsNewAt u w := by
  obtain ⟨θ, hθ, c, hc, D, B₀, hyoung⟩ := exists_young_tip.{u}
  obtain ⟨ε₁, hε₁, hcentre⟩ := exists_isNeckCentre_of_between.{u}
  obtain ⟨ε₂, hε₂, hflat⟩ :=
    exists_ricciTensor_lt_of_isNeckCentre.{u} (show 0 < c / max B₀ 1 by positivity)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, max B₀ 1, by positivity, θ, hθ, fun ε hε C hC r hr => ?_⟩
  obtain ⟨δ₀, hδ₀, h₀, hh₀, hyoung⟩ := hyoung C r hr
  refine ⟨δ₀, hδ₀, fun P S H x hH hP hcn hh0 hΘ hx hbet => ?_⟩
  have htip : ∀ᶠ k in atTop, ∀ w u, u ∈ Ioc ((S k).finish - θ * (P k).h ^ 2) (S k).finish →
      (H k).IsNewAt u w → ∃ p U, IsPreconnected U ∧ w ∈ U ∧ p ∈ U ∧
        U ⊆ ball ((S k).metric (S k).finish) w (D * (P k).h) ∧
        (∀ y ∈ U, c * ((P k).h ^ 2)⁻¹ ≤ scal ((S k).metric (S k).finish) y ∧
          scal ((S k).metric (S k).finish) y ≤ B₀ * ((P k).h ^ 2)⁻¹) ∧
        ∀ v, c * ((P k).h ^ 2)⁻¹ * ((S k).metric (S k).finish).inner p v v ≤
          ricciTensor ((S k).metric (S k).finish) p v v := by
    filter_upwards [hh0.eventually (ge_mem_nhds hh₀)] with k hk w u hu hnew
    obtain ⟨-, hPC, hPr, hδ, hδle, hh⟩ := hP k
    exact hyoung (P k) hδ hδle hh hk (hPC.symm ▸ zero_le_one.trans hC) hPC.le hPr.ge (hH k)
      (hcn k _) u w hnew (by linarith [hu.1])
  have hQ : Tendsto (fun k => ((P k).h ^ 2)⁻¹) atTop atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨?_, Eventually.of_forall fun k => pow_pos (hP k).2.2.2.2.2 2⟩)
    simpa using hh0.pow 2
  refine ⟨fun A K => ?_, htip.mono fun k hk w hw u hu hnew => ?_⟩
  swap
  · obtain ⟨-, U, -, hwU, -, -, hUb, -⟩ := hk w u hu hnew
    have := mul_le_mul_of_nonneg_right (le_max_left B₀ 1) (inv_nonneg.2 (sq_nonneg (P k).h))
    linarith [(hUb w hwU).2]
  -- the bounds on the enlarged set
  set A' := max (A + max D 0) 1
  set K' := max (max K B₀) 1
  set c₀ := min 1 (4 / (C * A' ^ 2))
  have hA' : 0 < A' := lt_max_of_lt_right one_pos
  have hK' : 0 < K' := lt_max_of_lt_right one_pos
  have hc₀ : 0 < c₀ := lt_min one_pos (by positivity)
  have hC0 : 0 < C := one_pos.trans_le hC
  filter_upwards [htip, hQ.eventually_gt_atTop ((r ^ 2)⁻¹ * (8 * C ^ 2 * (4 / c₀) + 32 * C ^ 2)),
    hΘ.eventually_gt_atTop (8 * C ^ 2 * (1 + K'))] with k hk hbig hΘk U hU hxU hUA hUK w hw u hu
      hnew
  obtain ⟨hPε, hPC, hPr, -, -, hh⟩ := hP k
  obtain ⟨p, T, hT, hwT, hpT, hTD, hTb, hp⟩ := hk w u hu hnew
  set g := (S k).metric (S k).finish
  set Q := ((P k).h ^ 2)⁻¹ with hQdef
  have hQ0 : 0 < Q := by positivity
  have hcnow : HasCanonicalNeighbourhoods g ε C r := fun y hy => hPε ▸ hPC ▸
    (hcn k ((S k).finish + 1)).last (right_mem_Icc.2 (S k).start_lt_finish.le) (lt_add_one _) y
      (hPr.symm ▸ hy)
  -- the union is near `x`
  have hnear : U ∪ T ⊆ ball g (x k) (A' * (P k).h) := by
    let _ : RiemannianBundle (fun x : (S k).space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨g.toRiemannianMetric⟩
    have hA : 0 ≤ A * (P k).h := le_of_lt (ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le (hUA hw)))
    rintro y (hy | hy)
    · refine lt_of_lt_of_le (hUA hy) (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right
        (le_trans (le_add_of_nonneg_right (le_max_right D 0)) (le_max_left _ _)) hh.le
    · refine Manifold.riemannianEDist_triangle.trans_lt
        ((ENNReal.add_lt_add (hUA hw) (hTD hy)).trans_le ?_)
      refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left D 0) hh.le))).trans ?_
      rw [← ENNReal.ofReal_add hA (by positivity), ← add_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
  -- its curvature is comparable with `Q`
  have hlow : ∀ y ∈ U ∪ T, c₀ / 4 * Q ≤ scal g y := fun y hy => by
    have hs : √C * (A' * (P k).h) * √(c₀ * Q) ≤ 2 := by
      rw [Real.sqrt_mul hc₀.le, hQdef, Real.sqrt_inv, Real.sqrt_sq hh.le]
      calc √C * (A' * (P k).h) * (√c₀ * ((P k).h)⁻¹) = A' * (√C * √c₀) := by field_simp
        _ ≤ A' * √(4 / A' ^ 2) := by
          rw [← Real.sqrt_mul hC0.le]
          gcongr
          calc C * c₀ ≤ C * (4 / (C * A' ^ 2)) := by gcongr; exact min_le_right _ _
            _ = 4 / A' ^ 2 := by field_simp
        _ = 2 := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hA'.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
          field_simp
    have h4 : 4 * (r ^ 2)⁻¹ < c₀ * Q := by
      have h1 : (r ^ 2)⁻¹ * (4 / c₀) < Q := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (le_trans (le_mul_of_one_le_left (by positivity) (by nlinarith))
          (le_add_of_nonneg_right (by positivity))) (by positivity)) hbig
      rw [← mul_lt_mul_iff_right₀ hc₀] at h1
      calc 4 * (r ^ 2)⁻¹ = c₀ * ((r ^ 2)⁻¹ * (4 / c₀)) := by field_simp
        _ < c₀ * Q := h1
    refine le_of_eq_of_le (by ring) (div_four_le_scal_of_hasCanonicalNeighbourhoods hcnow hC0.le
      hr.ne' h4 ?_ (hnear hy) hs)
    rw [hx k]
    exact mul_le_of_le_one_left hQ0.le (min_le_left _ _)
  have hhigh : ∀ y ∈ U ∪ T, scal g y ≤ K' * Q := by
    rintro y (hy | hy)
    · exact (hUK y hy).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) hQ0.le)
    · exact (hTb y hy).2.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) hQ0.le)
  -- so the tip is the centre of a neck
  obtain ⟨z, A₀, B, hA₀, hAc, hmax, hxA, hzA, hza, hB, hAB, hxB, hBb⟩ := hbet k
  have hΘ' : 8 * C ^ 2 * (1 + K') * Q < (P k).Θ := by
    rw [hQdef, ← div_eq_mul_inv, div_lt_iff₀ (pow_pos hh 2)]
    exact hΘk
  have hC2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC
  have hpneck : IsNeckCentre g ε p := by
    refine hcentre (hε.2.trans (min_le_left _ _)) hC (a := 2 * (r ^ 2)⁻¹) (b := (P k).Θ / 2)
      (c := Q) (l := c₀ / 4 * Q) (m := K' * Q) (by positivity) ?_ ?_ ?_ ?_ (fun y hy => ?_) hA₀
      hAc hmax hxA hzA hza hB hAB hxB hBb (hU.union w hw hwT hT) (Or.inl hxU)
      (fun y hy => ⟨hlow y hy, hhigh y hy⟩) p (Or.inr hpT)
    · have h0 : 0 ≤ (r ^ 2)⁻¹ * (8 * C ^ 2 * (4 / c₀)) := by positivity
      linarith
    · nlinarith [mul_pos (mul_pos (show (0 : ℝ) < C ^ 2 by positivity) hK') hQ0]
    · have h1 : (r ^ 2)⁻¹ * (8 * C ^ 2 * (4 / c₀)) < Q := lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)) hbig
      calc 4 * C ^ 2 * (2 * (r ^ 2)⁻¹) = c₀ / 4 * ((r ^ 2)⁻¹ * (8 * C ^ 2 * (4 / c₀))) := by
            field_simp; ring
        _ < c₀ / 4 * Q := mul_lt_mul_of_pos_left h1 (by positivity)
    · nlinarith [mul_pos (show (0 : ℝ) < C ^ 2 by positivity) hQ0]
    · exact (hcnow y (le_of_lt (lt_of_le_of_lt (le_mul_of_one_le_left (by positivity)
        one_le_two) hy))).1
  obtain ⟨v, hv⟩ := hflat hpneck (hε.2.trans (min_le_right _ _))
  have h2 : 0 ≤ g.inner p v v := Global.inner_apply_self_nonneg (h := g) p v
  have h3 : c / max B₀ 1 * scal g p ≤ c * Q :=
    (mul_le_mul_of_nonneg_left ((hTb p hpT).2.trans (mul_le_mul_of_nonneg_right (le_max_left B₀ 1)
      hQ0.le)) (by positivity)).trans_eq (by field_simp)
  linarith [hp v, mul_le_mul_of_nonneg_right h3 h2]

end Riemannian.Surgery

end
