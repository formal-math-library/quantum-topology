/-
Parabolic control of one ball from bounds at single times and bounds along a history.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Along
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.CapVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Spatial
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound

/-!
# Parabolic control of one ball

Suppose that along histories a lower bound `-r⁻²` of the sectional curvature on the balls of
radius `r` about a trajectory keeps their volume ratio above `w'` and bounds the scalar curvature
at the centre by `L / r² + L / (u - a)`, and that at a single time these two bounds give `R ≤ K
r⁻²` on a ball of a fixed multiple of the radius.  Then pinching closes the argument: the
trajectory exists, with these bounds, back to the time `t - τ₀ r²`, or to a surgery whose caps
come within `3 r` of it, and the second does not occur when `r` is large against the scale `h` of
the surgeries, as the large balls about caps have small volume.  No constant of `R ≤ K r⁻²` enters
the bound at the centre.

* `Riemannian.Surgery.CapMeets`: a cap core near a point at the start of a stage.
* `Riemannian.Surgery.exists_scalBack_le_of_volume_ge`: the control of one ball.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory
open Geometrisation (CurvatureMemOn)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

/-- At the start of the stage the core of a surgery cap comes within distance `ρ` of `z`. -/
def CapMeets (P : SurgeryParams) (ρ : ℝ) (B : Stage.{u}) (z : B.space.carrier) : Prop :=
  ∃ (Q : ℝ) (ψ : Space 3 → B.space.carrier), (P.h ^ 2)⁻¹ / 2 ≤ Q ∧ Q ≤ 2 * (P.h ^ 2)⁻¹ ∧
    IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧
    ∃ y ∈ Metric.closedBall (0 : Space 3) 1, ψ y ∈ Riemannian.ball (B.metric B.start) z ρ

variable {P : SurgeryParams}

/-- Caps that meet a smaller ball meet a larger one. -/
theorem CapMeets.mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') {B : Stage.{u}} {z : B.space.carrier}
    (hz : CapMeets P ρ B z) : CapMeets P ρ' B z :=
  let ⟨Q, ψ, h1, h2, h3, y, hy, hyz⟩ := hz
  ⟨Q, ψ, h1, h2, h3, y, hy, ball_subset_ball h hyz⟩

/-- A ball that no cap core meets consists of old points. -/
theorem IsSurgery.ball_subset_source {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (h : IsSurgery P A B old)
    {ρ : ℝ} {z : B.space.carrier} (hz : ¬ CapMeets P ρ B z) :
    Riemannian.ball (B.metric B.start) z ρ ⊆ old.source := fun y hy => by
  by_contra hys
  obtain ⟨Q, ψ, φ, h1, h2, h3, ⟨w, hw, rfl⟩, -⟩ := h.exists_cap y hys
  exact hz ⟨Q, ψ, h1, h2, h3, w, hw, hy⟩

/-- **Large balls are not scathed.** For `r` large against `h`, a cap core within `3 r` of a point
excludes curvature at least `-1 / (4 r²)` on the ball of radius `8 r` and volume at least `w r³`
of the ball of radius `2 r`. -/
theorem exists_not_capMeets {w : ℝ} (hw : 0 < w) :
    ∃ D > 0, ∃ δ₀ > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
      ∀ {B : Stage.{u}} [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier]
        {z : B.space.carrier} {r : ℝ}, D * P.h ≤ r →
        CurvatureMemOn (B.metric B.start) (Riemannian.ball (B.metric B.start) z (8 * r))
          (Ici (-((2 * r) ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (B.metric B.start)
          (Riemannian.ball (B.metric B.start) z (2 * r)) →
        ¬ CapMeets P (3 * r) B z := by
  set w' := w / 8 / (6 * Real.exp (2 * (5 / 2 : ℝ) ^ 2) * (5 / 2)) ^ 3
  have hw' : 0 < w' := by positivity
  obtain ⟨D, hD, δ₀, hδ₀, hcap⟩ := exists_volume_ball_surgeryCap_lt hw'
  refine ⟨√2 * D / 5, by positivity, δ₀, hδ₀, ?_⟩
  intro P hδ hδle hh B _ _ z r hr hK hvol
  rintro ⟨Q, ψ, hQ, -, hψ, y, hy, hyz⟩
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hc : D / √Q ≤ 5 * r := by
    refine le_trans ?_ (show √2 * D * P.h ≤ 5 * r by linarith)
    rw [div_le_iff₀ (Real.sqrt_pos.2 hQ0)]
    have h1 : 1 ≤ √2 * P.h * √Q := by
      rw [← Real.sqrt_sq hh.le, ← Real.sqrt_mul zero_le_two, ← Real.sqrt_mul (by positivity),
        Real.one_le_sqrt]
      have := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2 * P.h ^ 2 by positivity)
      rwa [show 2 * P.h ^ 2 * ((P.h ^ 2)⁻¹ / 2) = 1 by field_simp] at this
    nlinarith
  have hzy : z ∈ Riemannian.ball (B.metric B.start) (ψ y) (3 * r) := (mem_ball_comm _).1 hyz
  have hsub : Riemannian.ball (B.metric B.start) z (2 * r) ⊆
      Riemannian.ball (B.metric B.start) (ψ y) (5 * r) :=
    (ball_subset_ball_add _ hzy (by positivity) (by positivity)).trans
      (ball_subset_ball (by linarith))
  have h := ofReal_mul_pow_le_volume_ball (a := 5 / 2) (r := 2 * r) (R := 5 * r) (w := w / 8)
    (by positivity) (c := D / √Q) (by positivity) hc (le_of_eq (by ring))
    (fun x hx => hK x (ball_subset_ball (by linarith)
      (ball_subset_ball_add _ hyz (by positivity) (by positivity) hx))) hsub
    (le_of_eq_of_le (by congr 1; ring) hvol)
  exact (hcap (B.metric B.start) hψ hδ hδle hQ0 y hy).not_ge h

/-- **Parabolic control of one ball.** Let `hvol` keep the volume ratio above `w'` and bound the
curvature at the centre along histories, and let `hspatial` give `R ≤ K r⁻²` on the ball of radius
`8 r` at a single time.  A ball of radius `r ≤ r̄ √t` with curvature at least `-r⁻²` and volume at
least `w r³` then has a time `s` back to which its centre exists with the bound `L / r² +
L / (u - s)`, and either `s = t - τ₀ r²` or `r < D h` and a cap core is within `3 r` at `s`;
here `D` depends on `w'` alone. -/
theorem exists_scalBack_le_of_volume_ge {w' : ℝ} (hw' : 0 < w') :
    ∃ D > 0, ∃ δ₀ > 0, ∀ K > (0 : ℝ), ∃ rbar > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ →
      0 < P.h → ∀ {Good : ∀ S : Stage.{u}, History S → Prop}, History.IsTruncationStable Good →
      ∀ {w τ₀ L : ℝ}, w' ≤ w → 0 < τ₀ →
      (∀ {S : Stage.{u}} {H : History S} [MeasurableSpace S.space.carrier]
          [BorelSpace S.space.carrier], H.IsBubblingOff P → Good S H →
        ∀ {a r : ℝ} {x : S.space.carrier}, 0 < r → 0 ≤ a → a < S.finish →
          S.finish - a ≤ τ₀ * r ^ 2 → H.IsUnscathed a x →
          H.ForallBack (fun B u z => CurvatureMemOn (B.metric u)
            (Riemannian.ball (B.metric u) z r) (Ici (-(r ^ 2)⁻¹))) a x →
          H.ForallBack (fun B u z => a < u → u = B.start → ¬ CapMeets P r B z) a x →
          ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
            (Riemannian.ball (S.metric S.finish) x r) →
          ∀ u ∈ Ioc a S.finish,
            H.valueBack (fun B u z => ∀ [MeasurableSpace B.space.carrier]
              [BorelSpace B.space.carrier], ENNReal.ofReal (w' * r ^ 3) ≤
                Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z r)) u x ∧
            H.scalBack u x ≤ L / r ^ 2 + L / (u - a)) →
      ∀ {S : Stage.{u}} {H : History S} [MeasurableSpace S.space.carrier]
        [BorelSpace S.space.carrier], H.IsBubblingOff P → Good S H →
      ∀ {x : S.space.carrier} {r : ℝ}, 0 < r → r ≤ rbar * √S.finish →
        τ₀ * r ^ 2 ≤ S.finish / 2 →
        (∀ {B : Stage.{u}} {H' : History B} [MeasurableSpace B.space.carrier]
            [BorelSpace B.space.carrier], H'.IsBubblingOff P → Good B H' →
          B.finish ∈ Icc (S.finish - τ₀ * r ^ 2) S.finish → ∀ z : B.space.carrier,
          CurvatureMemOn (B.metric B.finish) (Riemannian.ball (B.metric B.finish) z r)
            (Ici (-(r ^ 2)⁻¹)) →
          ENNReal.ofReal (w' * r ^ 3) ≤ Riemannian.volumeMeasure (B.metric B.finish)
            (Riemannian.ball (B.metric B.finish) z r) →
          ScalLEOnBall (8 * r) (K / r ^ 2) B B.finish z) →
        CurvatureMemOn (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)
          (Ici (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ Riemannian.volumeMeasure (S.metric S.finish)
          (Riemannian.ball (S.metric S.finish) x r) →
        ∃ s ∈ Ico (S.finish - τ₀ * r ^ 2) S.finish, H.IsUnscathed s x ∧
          H.ForallBack (ScalLEOnBall (2 * r) (2 * (K / r ^ 2))) s x ∧
          (∀ u ∈ Ioc s S.finish, H.scalBack u x ≤ L / r ^ 2 + L / (u - s)) ∧
          (s = S.finish - τ₀ * r ^ 2 ∨
            r < D * P.h ∧ H.valueBack (fun B u z => u = B.start ∧ CapMeets P (3 * r) B z) s x) := by
  obtain ⟨D, hD, δ₀, hδ₀, hcap⟩ := exists_not_capMeets.{u} (half_pos hw')
  refine ⟨D, hD, δ₀, hδ₀, fun K hK => ?_⟩
  obtain ⟨b₁, hb₁, hpinch₁⟩ := exists_curvatureMemOn_of_scalLEOnBall.{u} (2 * K) one_pos
  obtain ⟨b₂, hb₂, hpinch₂⟩ := exists_curvatureMemOn_of_scalLEOnBall.{u} K
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨min b₁ b₂ / 2, by positivity, ?_⟩
  intro P hδ hδle hh Good hGood w τ₀ L hw hτ₀ hvolume S H _ _ hH hgood x r hr hrb hτr hspatial
    hcurv hvolS
  set a := S.finish - τ₀ * r ^ 2
  have hτ : 0 < τ₀ * r ^ 2 := by positivity
  have ha0 : 0 ≤ a := by simp only [a]; linarith
  have haS : a < S.finish := by simp only [a]; linarith
  -- `r` is small against the square root of every time in question
  have hrad : ∀ {u : ℝ}, a ≤ u → r ≤ b₁ * √u ∧ r ≤ b₂ * √u := fun {u} hu => by
    have hle : r ≤ min b₁ b₂ * √u := by
      refine hrb.trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (le_min hb₁.le hb₂.le)
      rw [div_le_iff₀ two_pos, show (2 : ℝ) = √(2 ^ 2) from (Real.sqrt_sq zero_le_two).symm,
        ← Real.sqrt_mul' _ (by positivity)]
      exact Real.sqrt_le_sqrt (by simp only [a] at hu; linarith)
    exact ⟨hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)),
      hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))⟩
  have hQ : 0 < K / r ^ 2 := by positivity
  set N : ∀ B : Stage.{u}, B.space.carrier → Prop := CapMeets P (3 * r)
  -- the curvature on the balls of radius `r` and the volume, wherever the bound has been carried
  have halong : ∀ s ∈ Ico a S.finish, H.IsUnscathed s x →
      H.ForallBack (ScalLEOnBall (2 * r) (2 * (K / r ^ 2))) s x →
      H.ForallBack (fun B u z => s < u → u = B.start → ¬ N B z) s x →
      H.ForallBack (fun B u z => CurvatureMemOn (B.metric u)
          (Riemannian.ball (B.metric u) z r) (Ici (-(r ^ 2)⁻¹))) s x ∧
        ∀ u ∈ Ioc s S.finish,
          H.valueBack (fun B u z => ∀ [MeasurableSpace B.space.carrier]
            [BorelSpace B.space.carrier], ENNReal.ofReal (w' * r ^ 3) ≤
              Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z r)) u x ∧
          H.scalBack u x ≤ L / r ^ 2 + L / (u - s) := by
    intro s hs hu hR hN
    have hsec : H.ForallBack (fun B u z => CurvatureMemOn (B.metric u)
        (Riemannian.ball (B.metric u) z r) (Ici (-(r ^ 2)⁻¹))) s x := by
      refine hR.imp_valid hH fun B t z hB hts htB h y hy => ?_
      have h1 := hpinch₁ hB htB hr (hrad (hs.1.trans hts.1)).1 (ρ := 2 * r) (z := z)
        (by rwa [mul_div_assoc])
      rw [one_div] at h1
      exact h1 y (ball_subset_ball (by linarith) hy)
    refine ⟨hsec, hvolume hH hgood hr (ha0.trans hs.1) hs.2 ?_ hu hsec ?_ hvolS⟩
    · have := hs.1
      simp only [a] at this
      linarith
    · exact hN.imp_valid hH fun B t z _ _ _ h h1 h2 hc => h h1 h2 (hc.mono (by linarith))
  -- the improvement inside the stages
  have himprove : ∀ s ∈ Ico a S.finish, H.IsUnscathed s x →
      H.ForallBack (ScalLEOnBall (2 * r) (2 * (K / r ^ 2))) s x →
      H.ForallBack (fun B u z => s < u → u = B.start → ¬ N B z) s x →
      H.ForallBack (fun B u z => s < u → u ∈ Ioo B.start B.finish →
        (∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier],
          ENNReal.ofReal (w' * r ^ 3) ≤
            Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z r)) ∧
        ScalLEOnBall (8 * r) (K / r ^ 2) B u z) s x := by
    intro s hs hu hR hN
    obtain ⟨hsec, hv⟩ := halong s hs hu hR hN
    refine History.forallBack_of_forall_truncate hGood
      (q := fun B u z => CurvatureMemOn (B.metric u)
        (Riemannian.ball (B.metric u) z r) (Ici (-(r ^ 2)⁻¹)))
      (v := fun B u z => ∀ [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier],
        ENNReal.ofReal (w' * r ^ 3) ≤
          Riemannian.volumeMeasure (B.metric u) (Riemannian.ball (B.metric u) z r))
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ h => @h) (fun _ _ _ _ h => h) hH hgood hu hsec
      (History.forallBack_of_forall_valueBack hH fun t ht => (hv t ⟨ht.1, ht.2.le⟩).1) ?_
    intro B H' z hH' hgood' ht hu' hq hvB
    refine ⟨hvB, ?_⟩
    borelize B.space.carrier
    exact hspatial hH' hgood' ⟨hs.1.trans ht.1.le, ht.2.le⟩ z
      (hq.last ht.1.le (right_mem_Icc.2 B.start_lt_finish.le)) hvB
  have hfin : ScalLEOnBall (8 * r) (K / r ^ 2) S S.finish x :=
    hspatial hH hgood ⟨haS.le, le_rfl⟩ x hcurv
      ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw (by positivity))).trans hvolS)
  obtain ⟨s, hs, hcase, hu, hR, hN⟩ := History.exists_forallBack_scalLEOnBall hH hQ
    (show 0 < 2 * r by positivity) (show 2 * r < 3 * r by linarith)
    (show 3 * r ≤ 8 * r by linarith) ha0 haS.le (N := N)
    (fun hsurg z hz => hsurg.ball_subset_source hz) hfin fun s hs hu hR hN =>
      (himprove s hs hu hR hN).imp_valid hH fun B t z _ _ _ h h1 h2 => (h h1 h2).2
  have hsS : s < S.finish := hs.2.lt_of_ne fun he => by
    rcases hcase with h | h
    · exact haS.ne (h.symm.trans he)
    · have h2 := h.2
      rw [he, History.valueBack_of_start_le _ S.start_lt_finish.le] at h2
      exact S.start_lt_finish.ne' h2.1
  refine ⟨s, ⟨hs.1, hsS⟩, hu, hR, fun u hu' => ((halong s ⟨hs.1, hsS⟩ hu hR hN).2 u hu').2, ?_⟩
  rcases hcase with h | ⟨-, hcaps⟩
  · exact Or.inl h
  refine Or.inr ⟨?_, hcaps⟩
  by_contra hrh
  -- a large ball near a cap has too much volume
  obtain ⟨B, z, hB, hsB, -, ⟨hstart, hmeet⟩, hall⟩ :=
    History.exists_stage_of_valueBack hH hsS hu hcaps (himprove s ⟨hs.1, hsS⟩ hu hR hN)
  subst hstart
  borelize B.space.carrier
  have hI : B.start ∈ Icc B.start B.finish := left_mem_Icc.2 hsB.2.le
  have hin : ∀ t ∈ Ioo B.start B.finish, ENNReal.ofReal (w' * r ^ 3) ≤
      Riemannian.volumeMeasure (B.metric t) (Riemannian.ball (B.metric t) z r) ∧
      ScalLEOnBall (8 * r) (K / r ^ 2) B t z := fun t ht => by
    obtain ⟨h1, h2⟩ := hall t ⟨ht.1.le, ht.2.le⟩ ht.1 ht
    exact ⟨h1, h2⟩
  have hsec : CurvatureMemOn (B.metric B.start) (Riemannian.ball (B.metric B.start) z (8 * r))
      (Ici (-((2 * r) ^ 2)⁻¹)) := by
    have h := hpinch₂ hB hI hr (hrad hs.1).2
      (hB.scalLEOnBall_of_forall_gt hI hsB.2 le_rfl fun t ht => (hin t ht).2)
    rwa [show 1 / 4 / r ^ 2 = ((2 * r) ^ 2)⁻¹ by ring] at h
  have hne : (𝓝[Ioo B.start B.finish] B.start).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT hsB.2]
    infer_instance
  obtain ⟨t, hvt, ht⟩ := (((hB.exists_volume_ball_le hI (show r < 2 * r by linarith)
    one_lt_two).filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and
      (self_mem_nhdsWithin (s := Ioo B.start B.finish))).exists
  refine hcap hδ hδle hh (le_of_not_gt hrh) hsec ?_ hmeet
  have h := (hin t ht).1.trans (hvt z)
  rw [ENNReal.ofReal_ofNat] at h
  calc ENNReal.ofReal (w' / 2 * r ^ 3) = ENNReal.ofReal (w' * r ^ 3) / 2 := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos two_pos]
        ring_nf
    _ ≤ _ := ENNReal.div_le_of_le_mul' h

end Riemannian.Surgery
