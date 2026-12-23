/-
Point picking around the trajectory of a centre.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.CapAvoidance
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Truncation
import Canon.Lemmas.Riemannian.Surgery.Existence.PointPicking
import Canon.Lemmas.Riemannian.Surgery.Existence.Restriction
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Point picking around a centre

A centre is followed backwards to a time `s₀`: it avoids the caps, the scalar curvature near it is
at most `r₀⁻²` and the balls about it are not collapsed.  Among the points without canonical
neighbourhoods near its trajectory one is picked such that, for a time `L / Q` before it and on
balls about the centre larger by `√(L / Q) + E` than its distance, the points with `R > 3 Q` have
canonical neighbourhoods; here `Q` is its scalar curvature.  The slack `E`, which is to absorb the
collars of surgeries, is paid once for each factor `3` that the picking gains.

* `Riemannian.Surgery.IsControlledCentreAt`: what is asked of the centre at one time.
* `Riemannian.Surgery.History.forallBack_of_truncations`: conditions at the last times of all
  truncations give one along a trajectory.
* `Riemannian.Surgery.History.exists_pickedPoint`: the picked point.

Route: almost maximality of `R` under the costs of backward time and of the distance from the
centre less `E log₃ R`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

universe u

/-- At the time `t` the point `o` avoids the caps, `R ≤ r₀⁻²` within `r₀` of it, and within `ρ` of
it the balls of radius up to `r₀` are not collapsed with constant `κ`. -/
structure IsControlledCentreAt (P : SurgeryParams) (κ r₀ ρ : ℝ) (S : Stage.{u}) (t : ℝ)
    (o : S.space.carrier) : Prop where
  /-- It avoids the caps. -/
  avoids : AvoidsCaps P S t o
  /-- The curvature near it is bounded. -/
  scal_le : ∀ z ∈ Riemannian.ball (S.metric t) o r₀, Global.scal (S.metric t) z ≤ (r₀ ^ 2)⁻¹
  /-- The balls about it are not collapsed. -/
  noncollapsed : ∀ z ∈ Riemannian.ball (S.metric t) o ρ, ∀ s, 0 < s → s ≤ r₀ →
    S.IsNoncollapsedAt κ t z s

namespace History

variable {P : SurgeryParams}

/-- The control of a centre does not see the end of the stage. -/
theorem IsControlledCentreAt.truncate {κ r₀ ρ : ℝ} {S : Stage.{u}} {t r : ℝ}
    (ht : t ∈ Ioc S.start S.finish) {o : S.space.carrier}
    (h : IsControlledCentreAt P κ r₀ ρ S r o) :
    IsControlledCentreAt P κ r₀ ρ (S.truncate t ht.1 ht.2) r o :=
  ⟨h.avoids, h.scal_le, h.noncollapsed⟩

/-- **From the truncations to the trajectory.** A condition at the last time of every truncation
whose centre is controlled holds along the centre at all times inside the stages. -/
theorem forallBack_of_truncations {κ r₀ ρ s₀ s₁ : ℝ}
    {p : ∀ S : Stage.{u}, History S → Prop} (hp : IsTruncationStable p)
    {q : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hq : ∀ (S : Stage.{u}) t, ∀ ht : t ∈ Ioc S.start S.finish, ∀ y,
      q (S.truncate t ht.1 ht.2) t y → q S t y)
    (h01 : s₀ ≤ s₁)
    (h : ∀ (S : Stage.{u}) (H : History S) (o : S.space.carrier), H.IsBubblingOff P → p S H →
      H.ForallBack (IsControlledCentreAt P κ r₀ ρ) s₀ o → s₁ ≤ S.finish → q S S.finish o) :
    ∀ {S : Stage.{u}} {H : History S} (o : S.space.carrier), H.IsBubblingOff P → p S H →
      H.ForallBack (IsControlledCentreAt P κ r₀ ρ) s₀ o →
        H.ForallBack (fun A t y => A.start < t → q A t y) s₁ o := by
  intro S H
  induction H with
  | start S =>
    intro o hH hpH hc t ht hlt
    have hti : t ∈ Ioc S.start S.finish := ⟨hlt, ht.2⟩
    exact hq S t hti o (h _ ((History.start S).truncate hti) o (hH.truncate hti)
      (hp.shorten_start S t hti.1 hti.2 hpH)
      (hc.truncate (fun _ _ ht' _ hy => IsControlledCentreAt.truncate ht' hy) hti)
      ((le_max_left _ _).trans ht.1))
  | @surgery A H B old ih =>
    intro o hH hpH hc
    refine ⟨fun t ht hlt => ?_, fun hs ho => ?_⟩
    · have hti : t ∈ Ioc B.start B.finish := ⟨hlt, ht.2⟩
      exact hq B t hti o (h _ ((History.surgery H B old).truncate hti) o (hH.truncate hti)
        (hp.shorten_surgery H B old t hti.1 hti.2 hpH)
        (hc.truncate (fun _ _ ht' _ hy => IsControlledCentreAt.truncate ht' hy) hti)
        ((le_max_left _ _).trans ht.1))
    · exact ih (old o) hH.1 (hp.drop_last H B old hpH) (hc.2 (h01.trans_lt hs) ho)

/-- **The picked point.** -/
theorem exists_pickedPoint {ε C₁ κ r₀ ρ L E q₀ d₀ s₀ : ℝ} (hL : 0 ≤ L) (hE : 0 < E)
    (hq₀ : 0 < q₀) {p : ∀ S : Stage.{u}, History S → Prop} (hp : IsTruncationStable p)
    {S : Stage.{u}} {H : History S} (hH : H.IsBubblingOff P) (hpH : p S H)
    {o x : S.space.carrier} (hc : H.ForallBack (IsControlledCentreAt P κ r₀ ρ) s₀ o)
    (hs₀ : s₀ + 5 / 2 * (L / q₀) ≤ S.finish)
    (hx : x ∈ Riemannian.ball (S.metric S.finish) o d₀)
    (hxq : q₀ ≤ Global.scal (S.metric S.finish) x)
    (hbad : ¬ IsCanonicalAt (S.metric S.finish) ε C₁ x) :
    ∃ (S' : Stage.{u}) (H' : History S') (o' x' : S'.space.carrier),
      H'.IsBubblingOff P ∧ p S' H' ∧
      H'.ForallBack (IsControlledCentreAt P κ r₀ ρ) s₀ o' ∧
      S.finish - 3 / 2 * (L / q₀) ≤ S'.finish ∧
      q₀ ≤ Global.scal (S'.metric S'.finish) x' ∧
      ¬ IsCanonicalAt (S'.metric S'.finish) ε C₁ x' ∧
      ∃ d, 0 < d ∧ x' ∈ Riemannian.ball (S'.metric S'.finish) o' d ∧
        d ≤ d₀ + 5 / 2 * √(L / q₀) + E * (Real.logb 3 (P.Θ / q₀) + 1) ∧
        H'.ForallBack (fun A t y => A.start < t → ∀ z ∈ Riemannian.ball (A.metric t) y
            (d + √(L / Global.scal (S'.metric S'.finish) x') + E / 2),
          3 * Global.scal (S'.metric S'.finish) x' < Global.scal (A.metric t) z →
            IsCanonicalAt (A.metric t) ε C₁ z)
          (S'.finish - L / Global.scal (S'.metric S'.finish) x') o' := by
  -- the candidates
  let X := {c : Σ S' : Stage.{u}, History S' × S'.space.carrier × S'.space.carrier //
    c.2.1.IsBubblingOff P ∧ p c.1 c.2.1 ∧
      c.2.1.ForallBack (IsControlledCentreAt P κ r₀ ρ) s₀ c.2.2.1 ∧ s₀ ≤ c.1.finish ∧
      ¬ IsCanonicalAt (c.1.metric c.1.finish) ε C₁ c.2.2.2 ∧
      ∃ a, c.2.2.2 ∈ Riemannian.ball (c.1.metric c.1.finish) c.2.2.1 a}
  let R : X → ℝ := fun c => Global.scal (c.1.1.metric c.1.1.finish) c.1.2.2.2
  let dist₀ : X → ℝ := fun c =>
    letI : RiemannianBundle (fun x : c.1.1.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(c.1.1.metric c.1.1.finish).toRiemannianMetric⟩
    (Manifold.riemannianEDist (𝓡 3) c.1.2.2.1 c.1.2.2.2).toReal
  have hdist : ∀ (c : X) {a : ℝ},
      c.1.2.2.2 ∈ Riemannian.ball (c.1.1.metric c.1.1.finish) c.1.2.2.1 a → dist₀ c < a := by
    intro c a ha
    let _ : RiemannianBundle (fun x : c.1.1.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(c.1.1.metric c.1.1.finish).toRiemannianMetric⟩
    exact ((ENNReal.toReal_lt_toReal (ne_top_of_lt ha) ENNReal.ofReal_ne_top).2 ha).trans_eq
      (ENNReal.toReal_ofReal (ENNReal.ofReal_pos.1 (pos_of_gt ha)).le)
  have hmem : ∀ (c : X) {a : ℝ}, dist₀ c < a →
      c.1.2.2.2 ∈ Riemannian.ball (c.1.1.metric c.1.1.finish) c.1.2.2.1 a := by
    intro c a ha
    let _ : RiemannianBundle (fun x : c.1.1.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨(c.1.1.metric c.1.1.finish).toRiemannianMetric⟩
    obtain ⟨b, hb⟩ := c.2.2.2.2.2.2
    show Manifold.riemannianEDist (𝓡 3) c.1.2.2.1 c.1.2.2.2 < ENNReal.ofReal a
    exact (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hb)).2 ha
  have hd0 : ∀ c : X, 0 ≤ dist₀ c := fun c => ENNReal.toReal_nonneg
  let D : Bool → X → X → ℝ := fun i a b =>
    cond i (a.1.1.finish - b.1.1.finish)
      (dist₀ b - E * Real.logb 3 (R b) - (dist₀ a - E * Real.logb 3 (R a)))
  let r : Bool → ℝ → ℝ := fun i q => cond i (L / q) √(L / q)
  let θ : Bool → ℝ := fun i => cond i (1 / 3) (3 / 5)
  let x₀ : X := ⟨⟨S, H, o, x⟩, hH, hpH, hc, by
    linarith [div_nonneg hL hq₀.le], hbad, d₀, hx⟩
  have hRx : R x₀ = Global.scal (S.metric S.finish) x := rfl
  obtain ⟨c, hcR, hcost, hmax⟩ := exists_almost_max (c := 3) (B := P.Θ) R D r θ (x₀ := x₀)
    (by norm_num) (fun i a b e => by cases i <;> simp only [D, cond] <;> linarith)
    (fun i a => by cases i <;> simp only [D, cond] <;> linarith)
    (fun i => by cases i <;> simp only [θ, cond] <;> norm_num)
    (fun i q hq => by cases i <;> simp only [r, cond] <;> positivity)
    (fun i q q' hq hqq => by
      have h3 : L / q' ≤ L / (3 * q) := div_le_div_of_nonneg_left hL (by positivity) hqq
      cases i
      · refine (Real.sqrt_le_sqrt h3).trans ?_
        rw [mul_comm 3 q, ← div_div, Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 3)]
        simp only [r, θ, cond]
        have h2 : (5 / 3 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (L / q)]
      · simp only [r, θ, cond]
        exact h3.trans_eq (by field_simp))
    (hq₀.trans_le hxq) (fun c _ => c.2.1.isValid.scal_le _
      (right_mem_Icc.2 c.1.1.start_lt_finish.le) _)
  obtain ⟨⟨S', H', o', x'⟩, hH', hp', hc', hs', hbad', hfin'⟩ := c
  set c : X := ⟨⟨S', H', o', x'⟩, hH', hp', hc', hs', hbad', hfin'⟩
  have hQq : q₀ ≤ R c := hxq.trans hcR
  have hQ : 0 < R c := hq₀.trans_le hQq
  have hLq : L / R x₀ ≤ L / q₀ := div_le_div_of_nonneg_left hL hq₀ hxq
  have hLQ : L / R c ≤ L / q₀ := div_le_div_of_nonneg_left hL hq₀ hQq
  have ht := hcost true
  have hdd := hcost false
  simp only [D, r, θ, cond] at ht hdd
  have htime : S.finish - 3 / 2 * (L / q₀) ≤ S'.finish := by
    have : L / R x₀ / (1 - 1 / 3) = 3 / 2 * (L / R x₀) := by ring
    rw [this] at ht
    show x₀.1.1.finish - 3 / 2 * (L / q₀) ≤ c.1.1.finish
    linarith
  refine ⟨S', H', o', x', hH', hp', hc', htime, hQq, hbad', dist₀ c + E / 2,
    ?_, ?_, ?_, ?_⟩
  · linarith [hd0 c]
  · exact hmem c (by linarith)
  · have hlog : Real.logb 3 (R c) - Real.logb 3 (R x₀) ≤ Real.logb 3 (P.Θ / q₀) := by
      rw [Real.logb_div (by
        have := hH'.isValid.scal_le _ (right_mem_Icc.2 S'.start_lt_finish.le) x'
        exact ne_of_gt (hQ.trans_le this)) hq₀.ne']
      have h1 : Real.logb 3 (R c) ≤ Real.logb 3 P.Θ := Real.logb_le_logb_of_le (by norm_num) hQ
        (hH'.isValid.scal_le _ (right_mem_Icc.2 S'.start_lt_finish.le) x')
      have h2 : Real.logb 3 q₀ ≤ Real.logb 3 (R x₀) :=
        Real.logb_le_logb_of_le (by norm_num) hq₀ hxq
      linarith
    have h5 : √(L / R x₀) / (1 - 3 / 5) = 5 / 2 * √(L / R x₀) := by ring
    rw [h5] at hdd
    nlinarith [mul_le_mul_of_nonneg_left hlog hE.le, Real.sqrt_le_sqrt hLq, hdist x₀ hx]
  · refine forallBack_of_truncations hp (κ := κ) (r₀ := r₀) (ρ := ρ) (s₀ := s₀)
      (q := fun A t y => ∀ z ∈ Riemannian.ball (A.metric t) y
        (dist₀ c + E / 2 + √(L / R c) + E / 2),
        3 * R c < Global.scal (A.metric t) z → IsCanonicalAt (A.metric t) ε C₁ z)
      (fun _ _ _ _ h => h) ?_ ?_ o' hH' hp' hc'
    · linarith
    intro A G y hG hpG hcG hfin z hz hzQ
    by_contra hzbad
    let cz : X := ⟨⟨A, G, y, z⟩, hG, hpG, hcG, by linarith, hzbad, _, hz⟩
    have hRz : R cz = Global.scal (A.metric A.finish) z := rfl
    refine (hmax cz fun i => ?_).not_gt hzQ
    cases i <;> simp only [D, r, cond]
    · have hlog : Real.logb 3 (R c) + 1 ≤ Real.logb 3 (R cz) := by
        have := Real.logb_le_logb_of_le (b := 3) (by norm_num) (by positivity) hzQ.le
        rw [Real.logb_mul (by norm_num) hQ.ne', Real.logb_self_eq_one (by norm_num)] at this
        linarith [hRz]
      have hdz : dist₀ cz < _ := hdist cz hz
      nlinarith [mul_le_mul_of_nonneg_left hlog hE.le, hdist x₀ hx, hd0 x₀]
    · show S'.finish - A.finish ≤ L / R c
      linarith

end History

end Riemannian.Surgery
