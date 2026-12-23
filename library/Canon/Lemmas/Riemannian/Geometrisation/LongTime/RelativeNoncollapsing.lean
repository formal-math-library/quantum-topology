/-
No local collapsing near a controlled parabolic neighbourhood, across surgeries.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.RelativeVolume
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ThickBallBound
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.HistoryControl
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Slice
import Canon.Lemmas.Riemannian.HamiltonIvey.Relative
import Canon.Lemmas.Riemannian.Surgery.Existence.Restriction
import Canon.Lemmas.Riemannian.VolumeComparison.Component

/-!
# No local collapsing near a controlled parabolic neighbourhood

Let the scalar curvature be at most `r⁻²` along the trajectories of the ball of radius `r` about
`x` for the time `r²` and the volume of that ball be at least `w r³`.  Then for the time `r² / 2`
back the balls of radius `s ≤ r` within `A r` of the trajectory of `x` are not collapsed, with a
constant from `w`, `A` and the horns alone.  The points are seen in the stage of each time, where
the neighbourhood still has definite volume and bounded derivatives of the curvature.

* `Riemannian.Surgery.History.forallBack_of_forall_isSlice`: from slices to trajectories.
* `Riemannian.Surgery.History.IsSlice.comapForm_bounds`: a slice against the last stage.
* `Riemannian.Surgery.exists_preimage_and_mem_ball`: balls under a comparable map.
* `Riemannian.Surgery.History.exists_derivSq_family_le_of_time`: Shi's bounds near a slice.
* `Riemannian.Surgery.History.exists_noncollapsed_near`: no local collapsing.

Route: the local entropy across surgeries in place of the reduced volume.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Set Filter MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space)

universe u

namespace History

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S}

/-- **From slices to trajectories.** A property of every slice at a time from `s` on, of the stages
not after the last, holds along the trajectory of a point. -/
theorem forallBack_of_forall_isSlice (h : H.IsBubblingOff P) {U : Set S.space.carrier} {s : ℝ}
    (hU : ∀ z ∈ U, H.IsUnscathed s z) {x : S.space.carrier} (hx : x ∈ U)
    {p : ∀ S : Stage.{u}, ℝ → S.space.carrier → Prop}
    (hp : ∀ (A : Stage.{u}) (Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier) (t : ℝ),
      H.IsSlice U t t A Φ → t ∈ Icc s S.finish → A.start ≤ S.start → A.finish ≤ S.finish →
        p A t (Φ x)) :
    H.ForallBack p s x := by
  induction H with
  | start S =>
    exact fun t ht => hp S (OpenPartialHomeomorph.refl _) t
      (isSlice_refl U ⟨(le_max_right _ _).trans ht.1, ht.2⟩ fun h => absurd h (lt_irrefl _))
      ⟨(le_max_left _ _).trans ht.1, ht.2⟩ le_rfl le_rfl
  | @surgery A₀ H B old ih =>
    refine ⟨fun t ht => hp B (OpenPartialHomeomorph.refl _) t
      (isSlice_refl U ⟨(le_max_right _ _).trans ht.1, ht.2⟩ fun h => absurd h (lt_irrefl _))
      ⟨(le_max_left _ _).trans ht.1, ht.2⟩ le_rfl le_rfl, fun hlt hxo => ?_⟩
    obtain ⟨hH, hsurg, -⟩ := h
    have hUs : U ⊆ old.source := fun z hz => ((hU z hz).resolve_left hlt.not_ge).1
    have hAB : A₀.finish = B.start := hsurg.time_eq.symm
    refine ih hH (U := old '' U) (fun w hw => ?_) ⟨x, hx, rfl⟩ fun A Φ t hA ht h1 h2 => ?_
    · obtain ⟨z, hz, rfl⟩ := hw
      exact ((hU z hz).resolve_left hlt.not_ge).2
    · have hlA := A₀.start_lt_finish
      have hlB := B.start_lt_finish
      exact hp A (old.trans Φ) t (hA.comp_surgery hsurg hUs (ht.2.trans hAB.le))
        ⟨ht.1, by linarith [ht.2]⟩ (by linarith) (by linarith)

/-- The factor by which the metrics of a neighbourhood controlled for the time `r²` change. -/
private def nearFactor : ℝ := Real.exp (-(12 * (36 + 6 * Real.exp 4)))

private theorem nearFactor_pos : 0 < nearFactor := Real.exp_pos _

private theorem nearFactor_le_one : nearFactor ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith [Real.exp_pos 4])

/-- **A slice against the last stage.** Where `R ≤ 8 / r²` along trajectories for a time at most
`r²`, the metric of a slice and that of the last stage differ by at most the square of the factor
`nearFactor⁻¹`. -/
theorem IsSlice.comapForm_bounds {A : Stage.{u}}
    {Φ : OpenPartialHomeomorph S.space.carrier A.space.carrier} {U : Set S.space.carrier} {t r : ℝ}
    (hA : H.IsSlice U t t A Φ) (h : H.IsBubblingOff P) (hU : IsOpen U) (hr : 0 < r)
    (ht : r ^ 2 / 4 ≤ t) (htS : t ≤ S.finish) (hrt : S.finish - t ≤ r ^ 2)
    (hB : ∀ z ∈ U, H.ScalLEBack t (fun _ => 2 * (4 / r ^ 2)) z) :
    ∀ z ∈ U, ∀ v,
      nearFactor ^ 2 * (S.metric S.finish).inner z v v ≤ Global.comapForm (A.metric t) Φ z v v ∧
        Global.comapForm (A.metric t) Φ z v v ≤
          (nearFactor⁻¹) ^ 2 * (S.metric S.finish).inner z v v := by
  have hc := nearFactor_pos
  set L := 36 + 6 * Real.exp 4 with hL
  have hL0 : 0 < L := by positivity
  have hQ : 1 ≤ 4 / r ^ 2 * (1 + t) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr 2)]
    linarith
  have hexp : Real.exp (6 * (L * (4 / r ^ 2)) * (S.finish - t)) ≤ (nearFactor⁻¹) ^ 2 := by
    rw [nearFactor, ← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left hrt (by positivity)).trans_eq ?_)
    rw [← hL]
    push_cast
    field_simp
    ring
  intro z hz v
  obtain ⟨h1, h2⟩ := hA.comapForm_le h hU ((by positivity : (0 : ℝ) ≤ r ^ 2 / 4).trans ht) htS hQ
    hB hz v
  have hpos : 0 ≤ (S.metric S.finish).inner z v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact ((S.metric S.finish).pos z v hv).le
  have hpos' : 0 ≤ Global.comapForm (A.metric t) Φ z v v :=
    nonneg_of_mul_nonneg_right (hpos.trans h2) (Real.exp_pos _)
  refine ⟨?_, h1.trans (mul_le_mul_of_nonneg_right hexp hpos)⟩
  have h3 := h2.trans (mul_le_mul_of_nonneg_right hexp hpos')
  rwa [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hc 2), mul_comm] at h3

end History

/-- **Balls under a comparable map.** A map that changes lengths by at most the factor `c⁻¹` on an
open set carries balls into balls and onto balls at that factor, well inside the set. -/
theorem exists_preimage_and_mem_ball {N M : Type*} [TopologicalSpace N] [ChartedSpace (Space 3) N]
    [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : N => TangentSpace (𝓡 3) x)}
    {g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {Φ : OpenPartialHomeomorph N M} (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source) {U : Set N}
    (hU : IsOpen U) (hUΦ : U ⊆ Φ.source) {c : ℝ} (hc : 0 < c)
    (hcmp : ∀ z ∈ U, ∀ v, c ^ 2 * g.inner z v v ≤ Global.comapForm g' Φ z v v ∧
      Global.comapForm g' Φ z v v ≤ c⁻¹ ^ 2 * g.inner z v v)
    {p : N} {R : ℝ} (hR : 0 < R) (hsub : Riemannian.ball g p (2 * R) ⊆ U) :
    (∀ w ∈ Riemannian.ball g' (Φ p) (c * R), ∃ z ∈ Riemannian.ball g p R, Φ z = w) ∧
      ∀ z ∈ Riemannian.ball g p R, Φ z ∈ Riemannian.ball g' (Φ p) (c⁻¹ * R) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Space 3) (fun x : N => TangentSpace (𝓡 3) x) :=
    isContinuousRiemannianBundle g
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g'.toRiemannianMetric⟩
  let Φ' := Φ.restrOpen U hU
  have hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ' Φ'.source := hΦ.mono inter_subset_left
  have hsrc : ∀ y, Manifold.riemannianEDist (𝓡 3) p y < ENNReal.ofReal (2 * R) → y ∈ Φ'.source :=
    fun y hy => ⟨hUΦ (hsub hy), hsub hy⟩
  have hR2 : ENNReal.ofReal R ≤ ENNReal.ofReal (2 * R) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨fun w hw => ?_, fun z hz => ?_⟩
  · rw [Riemannian.ball, Set.mem_ofPred_eq, ENNReal.ofReal_mul hc.le] at hw
    exact exists_preimage_of_riemannianEDist_lt (g := g) (h := g') (Φ := Φ') (p := p)
      (R := ENNReal.ofReal R) hΦ' hc (fun z hz v => (hcmp z hz.2 v).1)
      (isCompact_setOf_riemannianEDist_le g (IsComplete.of_compactSpace _) p _)
      (fun z hz => hsrc z (lt_of_le_of_lt hz
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith : R < 2 * R))))
      (fun z hz => le_of_lt hz) hw
  · have h2 := riemannianEDist_map_le (g := g) (h := g') (Φ := Φ') (p := p)
      (q := z) (R := ENNReal.ofReal (2 * R)) hΦ' (inv_nonneg.2 hc.le)
      (fun z hz v => (hcmp z hz.2 v).2) hsrc (lt_of_lt_of_le hz hR2)
    show Manifold.riemannianEDist (𝓡 3) (Φ p) (Φ z) < ENNReal.ofReal (c⁻¹ * R)
    refine h2.trans_lt ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
    exact (ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne'
      ENNReal.ofReal_ne_top).2 hz

namespace History

variable {P : SurgeryParams} {S : Stage.{u}} {H : History S}

/-- **Shi's bounds along a controlled neighbourhood.** Where `R ≤ 8 / r²` along the trajectories of
the points of a ball of radius `k r` at a time `u ∈ [s + r²/4, s + r²]`, `s ≥ r²/4`, of the last
stage, the derivatives of the curvature of the family through parametrisations into the ball of
half the radius are bounded on `[u - r²/8, u]` at the scale `r`. -/
theorem exists_derivSq_family_le_of_time {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ B : ℕ → ℝ, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      ∀ (y : S.space.carrier) (r s u : ℝ), 0 < r → r ^ 2 / 4 ≤ s → u ∈ Icc S.start S.finish →
        s + r ^ 2 / 4 ≤ u → S.finish - s ≤ r ^ 2 →
        (∀ z ∈ Riemannian.ball (S.metric u) y (k * r),
          H.ScalLEBack s (fun _ => 2 * (4 / r ^ 2)) z) →
        ∀ (φ : Space 3 → S.space.carrier) (W : Set (Space 3)), IsOpen W →
          ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ W →
          (∀ z ∈ W, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) →
          MapsTo φ W (Riemannian.ball (S.metric u) y (k / 2 * r)) →
          ∀ m, ∀ t ∈ Icc (u - r ^ 2 / 8) u, ∀ z ∈ W,
            (r ^ 2) ^ (2 + m) * Coord.derivSq (H.family φ t) m z ≤ B m := by
  have hc := nearFactor_pos
  have hc1 := nearFactor_le_one
  set ν := nearFactor ^ 2 * k / 4 with hν
  have hν0 : 0 < ν := by positivity
  have hν1 : ν ≤ 1 := by
    have h := mul_le_mul (pow_le_one₀ (n := 2) hc.le hc1) hk1 hk.le zero_le_one
    rw [hν]
    linarith
  choose C hC using fun m => exists_derivSq_le_of_scalLEBack.{u} 2 (8 * ν ^ 2) (τ := 1 / 8)
    (by norm_num) m
  refine ⟨fun m => C m / (ν ^ 2) ^ (2 + m),
    fun {P S H} h y r s u hr hs hu hsu hfin hscal φ W hW hφ hinj hmaps m t ht z hz => ?_⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hs0 : 0 ≤ s := by linarith
  have hst : s < t := by linarith [ht.1]
  have htS : t ≤ S.finish := ht.2.trans hu.2
  have hsS : s ≤ S.finish := hst.le.trans htS
  set U : Set S.space.carrier := Riemannian.ball (S.metric u) y (k * r) with hUdef
  have hUo : IsOpen U := isOpen_ball _ _ _
  have hmapsU : MapsTo φ W U := fun a ha =>
    ball_subset_ball (by nlinarith [mul_pos hk hr]) (hmaps ha)
  obtain ⟨σ, hσ, -, -⟩ := h.exists_isSlice hs0 hsS fun w hw => (hscal w hw).isUnscathed
  have hAt := hσ t ⟨hst.le, htS⟩
  set A := (σ t).1
  set Φ := (σ t).2
  have hA' : H.IsSlice U t t A Φ :=
    ⟨hAt.subset_source, hAt.contMDiffOn, hAt.contMDiffOn_symm, hAt.mem,
      fun h => absurd h (lt_irrefl _), hAt.family_eq, hAt.exists_history⟩
  have hu' : H.IsSlice U u u S (OpenPartialHomeomorph.refl _) :=
    isSlice_refl U hu fun h => absurd h (lt_irrefl _)
  have hid : ∀ (w : S.space.carrier) (v : TangentSpace (𝓡 3) w),
      Global.comapForm (S.metric S.finish) (OpenPartialHomeomorph.refl S.space.carrier) w v v =
        (S.metric S.finish).inner w v v ∧
      Global.comapForm (S.metric u) (OpenPartialHomeomorph.refl S.space.carrier) w v v =
        (S.metric u).inner w v v := fun w v => by
    constructor <;> simp [Global.comapForm_apply, mfderiv_id]
  have hcu := hu'.comapForm_bounds h hUo hr (by linarith) hu.2 (by linarith)
    fun w hw => (hscal w hw).mono_time (by linarith)
  set p := φ z
  set R := k / 4 * r with hRdef
  have hR : 0 < R := by positivity
  have hpU : Riemannian.ball (S.metric u) p (2 * R) ⊆ U := fun w hw => by
    refine ball_subset_ball (le_of_eq ?_)
      (ball_subset_ball_add _ (hmaps hz) (by positivity) (by positivity) hw)
    rw [hRdef]
    ring
  obtain ⟨hin, -⟩ := exists_preimage_and_mem_ball (g := S.metric u) (g' := S.metric S.finish)
    (Φ := OpenPartialHomeomorph.refl S.space.carrier) contMDiffOn_id hUo (subset_univ _) hc
    (fun w hw v => by
      obtain ⟨h1, h2⟩ := hcu w hw v
      rw [(hid w v).2] at h1 h2
      rw [(hid w v).1]
      constructor
      · rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hc 2)] at h2
        linarith
      · rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hc 2)]
        linarith) hR hpU
  have hfinU : Riemannian.ball (S.metric S.finish) p (2 * (nearFactor * R / 2)) ⊆ U := by
    intro w hw
    obtain ⟨q, hq, rfl⟩ := hin w (ball_subset_ball (le_of_eq (by ring)) hw)
    exact hpU (ball_subset_ball (by linarith) hq)
  obtain ⟨hback, -⟩ := exists_preimage_and_mem_ball hAt.contMDiffOn hUo hAt.subset_source hc
    (hA'.comapForm_bounds h hUo hr (by linarith) htS (by linarith)
      fun w hw => (hscal w hw).mono_time hst.le) (by positivity : 0 < nearFactor * R / 2) hfinU
  -- the history that ends at the time `t`
  obtain ⟨H', hH', -, -, hH's, -⟩ := hAt.exists_history
  have htA : t ∈ Ioc A.start A.finish := ⟨hAt.start_lt hst, hAt.mem.2⟩
  have hG : IsMetricOn (H.family φ t) W := by
    simpa [max_eq_right hst.le] using (h.isFlowOn_family hW hφ hinj
      fun a ha => (hscal _ (hmapsU ha)).isUnscathed).isMetricOn t
  rw [(hAt.scal_family hW hφ hinj hmapsU hG hz).2 m]
  have hd := hC m ((hH' P h).truncate htA) (Φ p) (ν * r) (by positivity)
    (by
      show ν * r ≤ 2 * √t
      rw [← div_le_iff₀' two_pos]
      exact Real.le_sqrt_of_sq_le (by
        rw [div_pow, mul_pow]
        nlinarith [pow_le_one₀ (n := 2) hν0.le hν1]))
    fun w hw => by
      obtain ⟨q, hq, hqw⟩ := hback w (ball_subset_ball (le_of_le_of_eq
        (show ν * r / 12 ≤ nearFactor ^ 2 * k * r / 8 by
          rw [hν]
          linarith [show 0 < nearFactor ^ 2 * k * r by positivity])
        (by rw [hRdef]; ring)) hw)
      have hqU : q ∈ U :=
        hfinU (ball_subset_ball (by linarith [show 0 < nearFactor * R / 2 by positivity]) hq)
      rw [← hqw]
      refine (((hH's _ q hqU s hst (hscal q hqU)).mono fun _ _ => le_of_eq ?_).truncate
        htA).mono_time ?_
      · field_simp
        ring
      · show s ≤ t - 1 / 8 * (ν * r) ^ 2
        rw [mul_pow]
        nlinarith [ht.1, pow_le_one₀ (n := 2) hν0.le hν1]
  refine (mul_le_mul_of_nonneg_left hd (pow_nonneg hr2.le _)).trans_eq ?_
  rw [show 4 + 2 * m = 2 * (2 + m) by ring, pow_mul, mul_pow, mul_pow]
  field_simp

/-- **The volume at the time of a slice.** Where the volume of the last ball of radius `r` is at
least `w r³` and the metrics are comparable, the ball of radius `f r / 8` of a slice has volume at
least a fixed multiple of `r³`, by comparison of volumes in the last stage. -/
private theorem ofReal_le_volume_ball_slice {P : SurgeryParams} {S : Stage.{u}} {H : History S}
    (hH : H.IsBubblingOff P) {B : Stage.{u}}
    {Φ : OpenPartialHomeomorph S.space.carrier B.space.carrier} {x : S.space.carrier}
    {s r u f w : ℝ} (hB : H.IsSlice (Riemannian.ball (S.metric S.finish) x r) u u B Φ)
    (hs : r ^ 2 / 4 ≤ s) (hsS : s ≤ S.finish) (hr0 : 0 < r) (hf : 0 < f) (hf1 : f ≤ 1)
    (hscal : ∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
      H.ScalLEBack s (fun _ => 2 * (4 / r ^ 2)) z)
    (hcmp : ∀ z ∈ Riemannian.ball (S.metric S.finish) x r, ∀ v,
      nearFactor ^ 2 * (S.metric S.finish).inner z v v ≤ Global.comapForm (B.metric u) Φ z v v ∧
        Global.comapForm (B.metric u) Φ z v v ≤
          (nearFactor⁻¹) ^ 2 * (S.metric S.finish).inner z v v)
    [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier]
    [MeasurableSpace B.space.carrier] [BorelSpace B.space.carrier]
    (hvolx : ENNReal.ofReal (w * r ^ 3) ≤
      Riemannian.volumeMeasure (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r)) :
    ENNReal.ofReal (nearFactor ^ 3 *
        (w / (6 * Real.exp (2 * (8 + 4 * Real.exp 4)) / (nearFactor * f / 8 / 2)) ^ 3) * r ^ 3) ≤
      Riemannian.volumeMeasure (B.metric u)
        (Riemannian.ball (B.metric u) (Φ x) (f * r / 8)) := by
  have hn := nearFactor_pos
  have hn1 := nearFactor_le_one
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  set a := nearFactor * f / 8 with ha_def
  have ha : 0 < a := by positivity
  set L := 8 + 4 * Real.exp 4
  set v := nearFactor ^ 3 * (w / (6 * Real.exp (2 * L) / (a / 2)) ^ 3) with hv_def
  set g := S.metric S.finish
  set U := Riemannian.ball g x r
  have hUo : IsOpen U := isOpen_ball _ _ _
  have hfwd := (exists_preimage_and_mem_ball hB.contMDiffOn hUo hB.subset_source hn hcmp (p := x)
    (show 0 < a * r by positivity) (fun q hq => ball_subset_ball (by
      nlinarith [mul_le_mul hn1 hf1 hf.le zero_le_one]) hq)).2
  let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Space 3)
      (fun x : S.space.carrier => TangentSpace (𝓡 3) x) := isContinuousRiemannianBundle g
  set K := {q | Manifold.riemannianEDist (𝓡 3) x q ≤ ENNReal.ofReal (a / 2 * r)}
  have hKc : IsCompact K :=
    isCompact_setOf_riemannianEDist_le g (IsComplete.of_compactSpace _) x _
  have hKball : K ⊆ Riemannian.ball g x (a * r) := fun q hq =>
    lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith))
  have hKU : K ⊆ U := hKball.trans (ball_subset_ball (by
    nlinarith [mul_le_mul hn1 hf1 hf.le zero_le_one]))
  let Φ' := Φ.restrOpen U hUo
  have h1 := mul_volumeMeasure_le_image (g := g) (h := B.metric u) (Φ := Φ')
    (hB.contMDiffOn.mono inter_subset_left) hn.le (fun q hq v => (hcmp q hq.2 v).1) hKc
    fun q hq => ⟨hB.subset_source (hKU hq), hKU hq⟩
  refine le_trans (le_trans ?_ h1) (measure_mono ?_)
  · rw [hv_def, mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hn.le]
    refine mul_le_mul_right ?_ _
    -- Bishop and Gromov
    have hpinch := hH.isValid.pinched S.finish (right_mem_Icc.2 S.start_lt_finish.le)
    have hbg := volumeMeasure_ball_le_of_sectional_ge_of_compactSpace g (p := x) (R := r)
      (k := L / r ^ 2) (by positivity) (fun e he y hy hyb u' v' huv => by
        have hsy : Global.scal g (e.symm y) ≤ 8 / r ^ 2 :=
          ((hscal _ hyb).scal_le (by linarith)).trans_eq (by ring)
        have h2 := hpinch.neg_le_sectionalCurvature_of_one_le (x := e.symm y) (ε := 1)
          (by linarith) one_pos (Q := 4 / r ^ 2)
          (by rw [div_mul_eq_mul_div, le_div_iff₀ hr2]; linarith) he (e.map_target hy) huv
        rw [e.right_inv hy] at h2
        refine le_trans (neg_le_neg ?_) h2
        rw [one_mul, inv_one, show (3 : ℝ) + 1 = 4 by norm_num, add_div, mul_comm (Real.exp 4)]
        refine add_le_add (max_le hsy (by positivity)) (le_of_eq ?_)
        ring) (t := a / 2) ⟨by positivity, by
          rw [ha_def]
          nlinarith [mul_le_mul hn1 hf1 hf.le zero_le_one]⟩
    set X := 6 * Real.exp (2 * L) / (a / 2) with hX_def
    have hX : 0 < X := by positivity
    rw [show 2 * (L / r ^ 2) * r ^ 2 = 2 * L by field_simp, ← hX_def,
      ← ENNReal.ofReal_pow hX.le] at hbg
    have h3 := ENNReal.div_le_of_le_mul' (hvolx.trans hbg)
    rw [← ENNReal.ofReal_div_of_pos (pow_pos hX 3)] at h3
    refine le_trans (le_of_eq ?_) (h3.trans (measure_mono fun q hq => ?_))
    · rw [div_mul_eq_mul_div]
    · exact le_of_lt (α := ℝ≥0∞) hq
  · rintro _ ⟨q, hq, rfl⟩
    refine ball_subset_ball (le_of_eq ?_) (hfwd q (hKball hq))
    rw [ha_def]
    field_simp

/-- The neighbourhood at the time of a slice: points unscathed and of bounded curvature for a
definite time, of definite volume, with bounded derivatives of the curvature at the scale `r`. -/
private theorem exists_le_volume_ball_of_slice : ∃ δ₀ > (0 : ℝ), ∀ {w : ℝ}, 0 < w → ∀ A C : ℝ,
    ∃ κ > (0 : ℝ), ∀ rmax μg Λ ρ R₀ DΘ : ℝ, 1 ≤ ρ → ρ ^ 3 ≤ 2 → 0 ≤ R₀ →
      ∃ θ₀ > (0 : ℝ), ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S} {cN : ℝ},
        0 < P.h → 0 < P.δ → P.δ ≤ δ₀ → Real.exp 4 ≤ P.Θ →
        P.Θ ≤ DΘ / P.h ^ 2 → HasHornCoordinates.{u} P C Λ ρ R₀ (2 * rmax ^ 2) →
        H.IsBubblingOff P → H.CanonicalBefore P cN → S.start < cN →
        H.ForallTimes (fun S s => ∀ τ ∈ Ioc 0 (2 * rmax ^ 2), S.EntropyGe s τ μg) →
        ∀ r ∈ Ioc 0 rmax, P.h ≤ θ₀ * r → ∀ (x : S.space.carrier) (s : ℝ), r ^ 2 / 4 ≤ s →
        S.finish - s ≤ r ^ 2 → (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack s (fun _ => 2 * (4 / r ^ 2)) z) →
        ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
        ENNReal.ofReal (w * r ^ 3) ≤
          Riemannian.volumeMeasure (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r) →
        ∀ (B : Stage.{u}) (Φ : OpenPartialHomeomorph S.space.carrier B.space.carrier) (u : ℝ),
          H.IsSlice (Riemannian.ball (S.metric S.finish) x r) u u B Φ →
          s + r ^ 2 / 4 ≤ u → u ≤ S.finish → B.start ≤ S.start → B.finish ≤ S.finish →
          ∀ z ∈ Riemannian.ball (B.metric u) (Φ x) (A * r), ∀ c, 0 < c → c ≤ r →
            B.IsNoncollapsedAt κ u z c := by
  obtain ⟨c₀, hc₀, δ₀, hδ₀, hvol⟩ := History.exists_le_volume_ball_near.{u}
  refine ⟨δ₀, hδ₀, fun {w} hw A C => ?_⟩
  have hn := nearFactor_pos
  have hn1 := nearFactor_le_one
  obtain ⟨Bd, hBd⟩ := exists_derivSq_family_le_of_time.{u} (k := nearFactor / 2) (by positivity)
    (by linarith)
  set f := min (nearFactor / 4) (c₀ / (|Bd 0| + 1)) with hf_def
  have hf : 0 < f := lt_min (by positivity) (by positivity)
  have hf1 : f ≤ 1 := (min_le_left _ _).trans (by linarith)
  have hfB : Bd 0 * f ^ 4 ≤ c₀ := by
    have h1 : f * (|Bd 0| + 1) ≤ c₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith [mul_le_mul_of_nonneg_right (le_abs_self (Bd 0)) (pow_nonneg hf.le 4),
      mul_le_mul_of_nonneg_left (pow_le_of_le_one hf.le hf1 four_ne_zero) (abs_nonneg (Bd 0))]
  -- the radius at the last time that falls into the ball of radius `f r / 8`
  set a := nearFactor * f / 8 with ha_def
  have ha : 0 < a := by positivity
  set L := 8 + 4 * Real.exp 4
  set v := nearFactor ^ 3 * (w / (6 * Real.exp (2 * L) / (a / 2)) ^ 3) with hv_def
  have hv : 0 < v := by positivity
  obtain ⟨κ, hκ, hvol⟩ := hvol Bd hf hf1 hv (show (0 : ℝ) < 1 / 8 by norm_num) hfB (|A| + 1) C
  refine ⟨κ, hκ, fun rmax μg Λ ρ R₀ DΘ hρ hρ3 hR₀ => ?_⟩
  obtain ⟨θ₀, hθ₀, hvol⟩ := hvol rmax μg Λ ρ R₀ DΘ hρ hρ3 hR₀
  refine ⟨θ₀, hθ₀, fun {P S H cN} hh hδ hδ' hΘ hΘD hdata hH hCN hcN hglob r hr hhr x s hs hsfin
    hscal _ _ hvolx B Φ u hB hsu hu hB1 hB2 z hz c hc hcr hRm _ _ => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  set g := S.metric S.finish
  set U := Riemannian.ball g x r
  have hUo : IsOpen U := isOpen_ball _ _ _
  have hcmp := hB.comapForm_bounds hH hUo hr0 (by linarith) hu (by linarith)
    fun q hq => (hscal q hq).mono_time (by linarith)
  obtain ⟨H', hH', hH'p, -, hH's, -⟩ := hB.exists_history
  -- the ball at the time `u` comes from the neighbourhood
  obtain ⟨hback, -⟩ := exists_preimage_and_mem_ball hB.contMDiffOn hUo hB.subset_source hn hcmp
    (p := x) (show 0 < r / 2 by positivity) (fun q hq => by
      rwa [mul_div_cancel₀ r two_ne_zero] at hq)
  have hscal' : ∀ q ∈ Riemannian.ball (B.metric u) (Φ x) (nearFactor / 2 * r),
      H'.ScalLEBack s (fun _ => 2 * (4 / r ^ 2)) q := fun q hq => by
    obtain ⟨q', hq', rfl⟩ := hback q (ball_subset_ball (le_of_eq (by ring)) hq)
    have hqU : q' ∈ U := ball_subset_ball (by linarith) hq'
    exact hH's _ q' hqU s (by linarith) (hscal q' hqU)
  -- its volume
  have hvol' := ofReal_le_volume_ball_slice hH hB hs (by linarith) hr0 hf hf1 hscal hcmp hvolx
  -- the derivatives
  have hRm' := hvol hh hδ hδ' hΘ hΘD hdata (hH' P hH) (hH'p _ hCN) (hB1.trans_lt hcN)
    (hH'p _ hglob) u hB.mem r hr hhr (Φ x) hvol'
    (fun q hq => ((hscal' q (ball_subset_ball (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (by linarith)) hr0.le) hq)).mono_time (by linarith)).isUnscathed)
    (fun φ W hW hφ hi hm m t ht y hy => hBd (hH' P hH) (Φ x) r s u hr0 hs hB.mem hsu
      (by linarith) hscal' φ W hW hφ hi
      (hm.mono_right (ball_subset_ball (mul_le_mul_of_nonneg_right
        ((min_le_left _ _).trans (by linarith)) hr0.le)))
      m t ⟨by linarith [ht.1], ht.2⟩ y hy)
    z c hc hcr (fun q hq => ball_subset_ball (by nlinarith [le_abs_self A])
      (ball_subset_ball_add _ (ball_subset_ball (mul_le_mul_of_nonneg_right (le_abs_self A)
        hr0.le) hz) (by positivity) hc.le hq)) hRm
  have : IsFiniteMeasure (Riemannian.volumeMeasure (B.metric u)) := isFiniteMeasure_volumeMeasure _
  exact (ENNReal.ofReal_le_ofReal hRm').trans (ofReal_measureReal (measure_ne_top _ _)).le

/-- **No local collapsing near a controlled parabolic neighbourhood.** For `w`, `A` and the
constant `C` of the horns there is `κ` such that, for surgeries fine against the horizon and the
scales `[rmin, rmax]`: if the scalar curvature is at most `r⁻²` along the trajectories of the
ball of radius `r` about `x` back to `t - r²`, `r² ≤ t` the last time, and that ball has volume
at least `w r³`, then back to `t - r²/2` every ball of radius `s ≤ r` within `A r` of the
trajectory of `x` has volume at least `κ s³` if `|Rm| ≤ s⁻²` on it. -/
theorem exists_noncollapsed_near : ∃ δ₀ > (0 : ℝ), ∀ {w : ℝ}, 0 < w → ∀ A C : ℝ,
    ∃ κ > (0 : ℝ), ∀ rmax μg Λ ρ R₀ DΘ : ℝ, 1 ≤ ρ → ρ ^ 3 ≤ 2 → 0 ≤ R₀ →
      ∃ θ₀ > (0 : ℝ), ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S} {cN : ℝ},
        0 < P.h → 0 < P.δ → P.δ ≤ δ₀ → Real.exp 4 ≤ P.Θ →
        P.Θ ≤ DΘ / P.h ^ 2 → HasHornCoordinates.{u} P C Λ ρ R₀ (2 * rmax ^ 2) →
        H.IsBubblingOff P → H.CanonicalBefore P cN → S.start < cN →
        H.ForallTimes (fun S s => ∀ τ ∈ Ioc 0 (2 * rmax ^ 2), S.EntropyGe s τ μg) →
        ∀ r ∈ Ioc 0 rmax, P.h ≤ θ₀ * r → r ^ 2 ≤ S.finish → ∀ (x : S.space.carrier),
        (∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
          H.ScalLEBack (S.finish - r ^ 2) (fun _ => (r ^ 2)⁻¹) z) →
        ∀ [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier],
        ENNReal.ofReal (w * r ^ 3) ≤
          Riemannian.volumeMeasure (S.metric S.finish) (Riemannian.ball (S.metric S.finish) x r) →
        H.ForallBack (fun B u y => ∀ z ∈ Riemannian.ball (B.metric u) y (A * r),
          ∀ s, 0 < s → s ≤ r → B.IsNoncollapsedAt κ u z s) (S.finish - r ^ 2 / 2) x := by
  obtain ⟨δ₀, hδ₀, hslice⟩ := exists_le_volume_ball_of_slice.{u}
  refine ⟨δ₀, hδ₀, fun {w} hw A C => ?_⟩
  obtain ⟨κ, hκ, hslice⟩ := hslice hw A C
  refine ⟨κ, hκ, fun rmax μg Λ ρ R₀ DΘ hρ hρ3 hR₀ => ?_⟩
  obtain ⟨θ₀, hθ₀, hslice⟩ := hslice rmax μg Λ ρ R₀ DΘ hρ hρ3 hR₀
  refine ⟨θ₀, hθ₀, fun {P S H cN} hh hδ hδ' hΘ hΘD hdata hH hCN hcN hglob r hr hhr hrS x hscal
    _ _ hvol => ?_⟩
  have hr0 : 0 < r := hr.1
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  have hback : ∀ z ∈ Riemannian.ball (S.metric S.finish) x r,
      H.ScalLEBack (S.finish - 3 * r ^ 2 / 4) (fun _ => 2 * (4 / r ^ 2)) z := fun z hz =>
    ((hscal z hz).mono_time (by linarith)).mono fun _ _ => by
      rw [← one_div, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by norm_num) hr2.le
  exact forallBack_of_forall_isSlice hH (U := Riemannian.ball (S.metric S.finish) x r)
    (fun z hz => ((hscal z hz).mono_time (by linarith)).isUnscathed)
    (Riemannian.mem_ball_self _ x hr0) fun B Φ u hB hu hB1 hB2 =>
      hslice hh hδ hδ' hΘ hΘD hdata hH hCN hcN hglob r hr hhr x _ (by linarith) (by linarith)
        hback hvol B Φ u hB (by linarith [hu.1]) hu.2 hB1 hB2

end History

end Riemannian.Surgery
