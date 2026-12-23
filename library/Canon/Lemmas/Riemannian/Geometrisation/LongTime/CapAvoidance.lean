/-
Distances between points from before a surgery, across it.
-/
import Canon.Lemmas.Riemannian.Cutoff
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.LocalEntropySurgery.Extension
import Canon.Lemmas.Riemannian.Global.LocalIsometry
import Canon.Lemmas.Riemannian.Global.Oscillation
import Canon.Lemmas.Riemannian.Surgery.Existence.CapCurvature

/-!
# Surgery caps are avoided

At a surgery of small quality two points outside the caps come from before the surgery, and they
are no farther apart there than after it.  Points with `R` below a small multiple of `h⁻²` are
outside the caps.

* `Riemannian.Surgery.AvoidsCaps`: a point lies outside all caps of the neck scale at the time a
  stage begins.
* `Riemannian.Surgery.exists_avoidsCaps_of_scal_lt`: points of moderate curvature do.
* `Riemannian.Surgery.exists_mem_ball_old`: balls about such points are mapped into balls.
* `Riemannian.Surgery.exists_mem_ball_old_add`: if only the centre is outside the caps, balls are
  mapped into balls larger by a fixed multiple of `h`.

Route: the distance from the old point, smoothed, is continued over the caps with the same bound of
the gradient; so it is a lower bound for the new distance.  A point in a collar is first moved
along the radius to a sphere so far out in the neck that no cap comes near it.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter Metric
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery

open Coord (Space)
open StandardCap (capCoord isMetricOn_capCoord)

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Space n) N]
  [IsManifold (𝓡 n) ∞ N]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : N => TangentSpace (𝓡 n) x))

/-- The distance from a point, truncated at `d`, is uniformly close to smooth functions with
`|dh|² ≤ Λ²`, for every `Λ > 1`. -/
theorem exists_contMDiff_approx_truncated_edist [CompactSpace N] [T2Space N] (x : N) {d Λ η : ℝ}
    (hΛ : 1 < Λ) (hη : 0 < η) :
    letI : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ h : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ q,
      |h q - (min (Manifold.riemannianEDist (𝓡 n) x q) (ENNReal.ofReal d)).toReal| ≤ η) ∧
      ∀ q, Global.gradInner g h h q ≤ Λ ^ 2 := by
  have hlip := ofReal_abs_toReal_min_riemannianEDist_sub_le g x d
  obtain ⟨h, hhs, hhf, hdh⟩ := exists_contMDiff_approx_of_chart_lipschitz g
    (continuous_of_lipschitz g hlip) (HasCompactSupport.of_compactSpace _) (fun κ hκ p => by
      obtain ⟨r, hr, a, -, hsub, -, hcomp⟩ := exists_closedBall_chartMetric_comparable_of_lt g
        (chart_mem_atlas (Space n) p) (mem_chart_target (Space n) p) hκ
      refine ⟨r, hr, hsub, fun z hz u hu w hw => ?_⟩
      have h1 := riemannianEDist_chart_symm_le g (chart_mem_atlas (Space n) p)
        (convex_closedBall _ _) hsub hu hw fun q hq => Real.sqrt_le_sqrt (hcomp z
          (closedBall_subset_closedBall (half_le_self hr.le) (ball_subset_closedBall hz)) q hq
          (w - u))
      rw [abs_sub_comm]
      exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 ((hlip _ _).trans h1))
    hΛ hη
  exact ⟨h, hhs, hhf, fun q => Coord.gradInner_self_le_sq_of_abs_fderiv_le
    (isMetricOn_chartMetric g (chart_mem_atlas _ _)) (mem_chart_target (Space n) q)
    fun u => hdh _ (chart_mem_atlas _ _) _ (mem_chart_target _ _) u⟩

/-- If all smooth functions with `|df| ≤ 1` differ by at most `c < d` at two points, they are
within `d` of each other. -/
theorem mem_ball_of_forall_gradInner_le [CompactSpace N] [T2Space N] {x y : N} {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c < d)
    (h : ∀ f : N → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → (∀ q, Global.gradInner g f f q ≤ 1) →
      |f y - f x| ≤ c) : y ∈ Riemannian.ball g x d := by
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have hd : 0 < d := hc.trans_lt hcd
  set t := (d - c) / (4 * d)
  have ht : 0 < t := div_pos (sub_pos.2 hcd) (by positivity)
  have htd : 4 * d * t = d - c := by simp only [t]; field_simp
  obtain ⟨k, hk, hkf, hdk⟩ := exists_contMDiff_approx_truncated_edist g x (d := d)
    (show (1 : ℝ) < 1 + t by linarith) (mul_pos ht hd)
  by_contra hfar
  have h1 := h (fun q => (1 + t)⁻¹ * k q) (contMDiff_const.mul hk) fun q => by
    rw [Global.gradInner_const_mul_self g hk]
    refine (mul_le_mul_of_nonneg_left (hdk q) (sq_nonneg _)).trans_eq ?_
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  rw [← mul_sub, abs_mul, abs_inv, abs_of_pos (by linarith : 0 < 1 + t),
    inv_mul_le_iff₀ (by linarith)] at h1
  have hx := (abs_le.1 (hkf x)).2
  have hy := (abs_le.1 (hkf y)).1
  rw [Manifold.riemannianEDist_self, min_eq_left zero_le, ENNReal.toReal_zero] at hx
  rw [min_eq_right (show ENNReal.ofReal d ≤ Manifold.riemannianEDist (𝓡 n) x y from not_lt.1 hfar),
    ENNReal.toReal_ofReal hd.le] at hy
  nlinarith [(le_abs_self _).trans h1]

/-- The triangle inequality: two balls with a common point. -/
theorem mem_ball_of_mem_ball_of_mem_ball {x y z : N} {a b : ℝ} (hy : y ∈ Riemannian.ball g x a)
    (hy' : y ∈ Riemannian.ball g z b) : z ∈ Riemannian.ball g x (a + b) := by
  let _ : RiemannianBundle (fun x : N => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  show Manifold.riemannianEDist (𝓡 n) x z < ENNReal.ofReal (a + b)
  rw [ENNReal.ofReal_add (ENNReal.ofReal_pos.1 (pos_of_gt hy)).le
    (ENNReal.ofReal_pos.1 (pos_of_gt hy')).le]
  refine Manifold.riemannianEDist_triangle.trans_lt (ENNReal.add_lt_add hy ?_)
  rw [Manifold.riemannianEDist_comm]
  exact hy'

/-- **A fixed part of a cap is small.** Along a segment in the ball of radius `ρ` of a cap, a
function of slope at most one there varies by at most a fixed multiple of `1 / √Q`. -/
theorem exists_abs_sub_le_of_hasSlopeLE_cap (ρ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
      [IsManifold (𝓡 3) ∞ M]
      {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
      {δ Q : ℝ} {ψ : Space 3 → M}, IsSurgeryCap g δ Q ψ → 0 < δ → δ ≤ 1 → 0 < Q →
        ρ < Real.exp δ⁻¹ → ∀ {z z' : Space 3}, z ∈ closedBall 0 ρ → z' ∈ closedBall 0 ρ →
        ∀ {f : M → ℝ}, (∀ w ∈ segment ℝ z z', HasSlopeLE g f (ψ w)) →
          |f (ψ z') - f (ψ z)| ≤ C / √Q := by
  obtain ⟨m, hm⟩ := ((isCompact_closedBall (0 : Space 3) ρ).bddAbove_image
    (f := fun z => ‖capCoord z‖) (Continuous.continuousOn (continuous_norm.comp
      (continuousOn_univ.1 isMetricOn_capCoord.contDiffOn.continuousOn))))
  refine ⟨√(|m| + 1) * (2 * |ρ|), by positivity,
    fun {M} _ _ _ g {δ Q ψ} hcap hδ hδ1 hQ hρ {z z'} hz hz' {f} hf => ?_⟩
  set η : ℝ → Space 3 := fun t => z + t • (z' - z) with hη
  have hd : ∀ t : ℝ, HasDerivAt η (z' - z) t := fun t => by
    simpa [hη] using ((hasDerivAt_id t).smul_const (z' - z)).const_add z
  have hmain := abs_sub_le_of_hasSlopeLE (g := g) (f := f) (γ := fun t => ψ (η t))
    (C := √(|m| + 1) * (2 * |ρ|) / √Q) fun t ht => by
      have hseg : η t ∈ segment ℝ z z' := segment_eq_image' ℝ z z' ▸ ⟨t, ht, rfl⟩
      have hb : η t ∈ closedBall (0 : Space 3) ρ := (convex_closedBall _ _).segment_subset hz hz' hseg
      have hm' : η t ∈ Metric.ball (0 : Space 3) (Real.exp δ⁻¹) := closedBall_subset_ball hρ hb
      have hψc : ContinuousAt ψ (η t) :=
        (hcap.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hm')).continuousAt
      obtain ⟨hτ, hpb⟩ := hcap.pullsBackNear_chart hm' (chart_mem_atlas _ _)
        (mem_chart_source (Space 3) (ψ (η t)))
      refine ⟨hf _ hseg, hψc.comp (hd t).continuousAt, _, chart_mem_atlas _ _,
        mem_chart_source _ (ψ (η t)), fderiv ℝ (chartAt (Space 3) (ψ (η t)) ∘ ψ) (η t) (z' - z),
        (hτ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t), ?_⟩
      rw [show chartMetric g.inner (chartAt (Space 3) (ψ (η t)))
          (chartAt (Space 3) (ψ (η t)) (ψ (η t))) _ _ = pullback g ψ (η t) (z' - z) (z' - z) from
        (hpb.self_of_nhds _ _).symm]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hn : ‖z' - z‖ ≤ 2 * |ρ| := (norm_sub_le _ _).trans (by
        linarith [le_abs_self ρ, mem_closedBall_zero_iff.1 hz, mem_closedBall_zero_iff.1 hz'])
      have hup : Q * pullback g ψ (η t) (z' - z) (z' - z) ≤ (|m| + 1) * ‖z' - z‖ ^ 2 := by
        have h1 := (abs_le.1 (hcap.abs_sub_capCoord_le hδ hm' (z' - z) (z' - z))).2
        have h2 : capCoord (η t) (z' - z) (z' - z) ≤ |m| * ‖z' - z‖ * ‖z' - z‖ :=
          (Real.le_norm_self _).trans (((capCoord (η t)).le_opNorm₂ _ _).trans (by
            gcongr
            exact (hm (mem_image_of_mem _ hb)).trans (le_abs_self _)))
        have h3 : δ / (1 + ‖η t‖) ^ 2 ≤ 1 :=
          (div_le_self hδ.le (one_le_pow₀ (by linarith [norm_nonneg (η t)]))).trans hδ1
        nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖z' - z‖)]
      rw [div_pow, mul_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt (by positivity), le_div_iff₀ hQ,
        mul_comm]
      exact hup.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
        (by positivity))
  simpa [hη] using hmain

/-- **A bump in the shell of a cap.** In the shell `1 < |x|` of a cap of small quality a function
of slope at most one everywhere vanishes outside the shell and is `L / √Q` on the sphere of radius
`2 exp L`. -/
theorem exists_shell_bump [T2Space M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {δ Q L : ℝ} {ψ : Space 3 → M} {Φ : OpenPartialHomeomorph (Space 3) M}
    (hcap : IsSurgeryCap g δ Q ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hQ : 0 < Q) (hL : 0 < L)
    (hLδ : 2 * Real.exp (2 * L) < Real.exp δ⁻¹)
    (hΦs : Φ.source = Metric.ball 0 (Real.exp δ⁻¹)) (hΦ : ⇑Φ = ψ)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) :
    ∃ φ : M → ℝ, (∀ p, HasSlopeLE g φ p) ∧
      (∀ z : Space 3, ‖z‖ = 2 * Real.exp L → φ (ψ z) = L / √Q) ∧
      ∀ p ∉ ψ '' {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp δ⁻¹}, φ p = 0 := by
  classical
  set O : Set (Space 3) := {z | 1 < ‖z‖ ∧ ‖z‖ < Real.exp δ⁻¹}
  set K : Set (Space 3) := {z | 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * Real.exp (2 * L)}
  have hOs : O ⊆ Φ.source := fun z hz => hΦs ▸ mem_ball_zero_iff.2 hz.2
  have hKO : K ⊆ O := fun z hz => ⟨by linarith [hz.1], hz.2.trans_lt hLδ⟩
  have hO : IsOpen (ψ '' O) := by
    rw [← hΦ]
    exact Φ.isOpen_image_of_subset_source
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)) hOs
  have hK : IsClosed (ψ '' K) := by
    have hKc : IsCompact K := (isCompact_closedBall (0 : Space 3) (2 * Real.exp (2 * L))).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
    rw [← hΦ]
    exact (hKc.image_of_continuousOn (Φ.continuousOn.mono (hKO.trans hOs))).isClosed
  set G : M → ℝ := fun p =>
    max 0 (min (capHeight Q (Φ.symm p)) (2 * L / √Q - capHeight Q (Φ.symm p)))
  set φ : M → ℝ := fun p => if p ∈ ψ '' O then G p else 0
  have hinv : ∀ z ∈ O, Φ.symm (ψ z) = z := fun z hz => by rw [← hΦ]; exact Φ.left_inv (hOs hz)
  have hzero : ∀ p ∉ ψ '' K, φ p = 0 := fun p hp => by
    simp only [φ]
    split_ifs with h
    · obtain ⟨z, hz, rfl⟩ := h
      simp only [G, hinv z hz]
      rcases le_or_gt ‖z‖ 2 with h2 | h2
      · rw [capHeight_of_norm_le_two h2]
        exact max_eq_left (min_le_left _ _)
      · have h3 : 2 * Real.exp (2 * L) < ‖z‖ := not_le.1 fun h => hp ⟨z, ⟨h2.le, h⟩, rfl⟩
        refine max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 ?_))
        have hlog := Real.log_le_log (by positivity) h3.le
        rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hlog
        refine le_trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg Q)) (le_max_left _ _)
        rw [Real.log_pow]
        push_cast
        linarith
    · rfl
  refine ⟨φ, fun p => ?_, fun z hz => ?_, fun p hp => if_neg hp⟩
  · by_cases hp : p ∈ ψ '' O
    · obtain ⟨z, hz, rfl⟩ := id hp
      have hH : HasSlopeLE g (fun q => capHeight Q (Φ.symm q)) (ψ z) :=
        hasSlopeLE_capHeight hcap hδ hδ1 hQ hΦs hΦ hΦ' (mem_ball_zero_iff.2 hz.2) hz.1.le
      exact ((HasSlopeLE.const 0).max (hH.min (hH.const_sub _))).congr
        (eventually_of_mem (hO.mem_nhds hp) fun q hq => if_pos hq)
    · exact (HasSlopeLE.const 0).congr
        (eventually_of_mem (hK.isOpen_compl.mem_nhds fun h => hp (image_mono hKO h))
          fun q hq => hzero q hq)
  · have h1 := Real.one_lt_exp_iff.2 hL
    have h2 : Real.exp L ≤ Real.exp (2 * L) := Real.exp_le_exp.2 (by linarith)
    have hzO : z ∈ O := ⟨by linarith, by linarith⟩
    have hh : capHeight Q z = L / √Q := by
      rw [capHeight, hz, Real.log_pow, Real.log_mul two_ne_zero (Real.exp_pos L).ne', Real.log_exp]
      push_cast
      rw [show 2 * (Real.log 2 + L) / 2 - Real.log 2 = L by ring]
      exact max_eq_left (by positivity)
    simp only [φ, if_pos (mem_image_of_mem ψ hzO), G, hinv z hzO, hh]
    rw [show 2 * L / √Q - L / √Q = L / √Q by ring, min_self]
    exact max_eq_right (by positivity)

/-- If the stage begins at the time `t`, the point lies outside the balls of radius `capRadius` of
the caps of quality `δ` and scale within the factor `2` of `h⁻²`. -/
def AvoidsCaps (P : SurgeryParams) (S : Stage.{u}) (t : ℝ) (y : S.space.carrier) : Prop :=
  t = S.start → ∀ (Q : ℝ) (ψ : Space 3 → S.space.carrier),
    (P.h ^ 2)⁻¹ / 2 ≤ Q → Q ≤ 2 * (P.h ^ 2)⁻¹ → IsSurgeryCap (S.metric t) P.δ Q ψ →
      y ∉ ψ '' closedBall 0 capRadius

/-- Points where `R < c h⁻²` are outside the caps. -/
theorem exists_avoidsCaps_of_scal_lt :
    ∃ δ₀ > 0, ∃ c > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
      ∀ {S : Stage.{u}} {t : ℝ} {y : S.space.carrier},
        Global.scal (S.metric t) y < c * (P.h ^ 2)⁻¹ → AvoidsCaps P S t y := by
  obtain ⟨δ₀, hδ₀, c, hc, hcap⟩ := exists_le_scal_surgeryCap capRadius
  refine ⟨δ₀, hδ₀, c / 2, half_pos hc, fun {P} hδ hδle hh {S t y} hy _ Q ψ hQ _ hψ => ?_⟩
  rintro ⟨z, hz, rfl⟩
  have h1 := hcap (S.metric t) hψ hδ hδle
    ((half_pos (inv_pos.2 (pow_pos hh 2))).trans_le hQ) z hz
  nlinarith [mul_le_mul_of_nonneg_left hQ hc.le]

/-- The core of `exists_mem_ball_old`: the caps are given for each new point. -/
theorem exists_mem_ball_old_of_caps :
    ∃ δ₀ > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ →
      ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
        IsSurgery P A B old → ∀ {x y : B.space.carrier} {d : ℝ}, x ∈ old.source → y ∈ old.source →
          (∀ p ∉ old.source, ∃ (Q : ℝ) (ψ : Space 3 → B.space.carrier), 0 < Q ∧
            IsSurgeryCap (B.metric B.start) P.δ Q ψ ∧ p ∈ ψ '' closedBall 0 1 ∧
            (∀ z ∈ shell 3 P.δ⁻¹, 1 < ‖z‖ → ψ z ∈ old.source) ∧
            x ∉ ψ '' closedBall 0 capRadius ∧ y ∉ ψ '' closedBall 0 capRadius) →
          y ∈ Riemannian.ball (B.metric B.start) x d →
            old y ∈ Riemannian.ball (A.metric A.finish) (old x) d := by
  obtain ⟨δ₂, hδ₂, hext⟩ := exists_contMDiff_extension_of_surgeryCaps.{u}
  refine ⟨δ₂, hδ₂, fun {P} hδ hδle {A B old} hsurg {x y d} hx hy hcaps hxy => ?_⟩
  set gA := A.metric A.finish
  set gB := B.metric B.start
  have hd : 0 < d := ENNReal.ofReal_pos.1 (pos_of_gt hxy)
  set dB := letI : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨gB.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) x y with hdB
  have hBd : dB < ENNReal.ofReal d := hxy
  set D := dB.toReal
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hDd : D < d := (ENNReal.toReal_lt_toReal hBd.ne_top ENNReal.ofReal_ne_top).2 hBd
    |>.trans_eq (ENNReal.toReal_ofReal hd.le)
  by_contra hfar
  set t := (d - D) / (8 * d)
  have ht : 0 < t := div_pos (sub_pos.2 hDd) (by positivity)
  have ht1 : t ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have htd : 8 * d * t = d - D := by
    simp only [t]
    field_simp
  -- the truncated distance from the old point, smoothed
  set dA : A.space.carrier → ENNReal := fun q =>
    letI : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨gA.toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 3) (old x) q
  set f : A.space.carrier → ℝ := fun q => (min (dA q) (ENNReal.ofReal d)).toReal
  have hf0 : f (old x) = 0 := by
    let _ : RiemannianBundle (fun x : A.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨gA.toRiemannianMetric⟩
    simp only [f, dA, Manifold.riemannianEDist_self, zero_le, min_eq_left, ENNReal.toReal_zero]
  have hfy : f (old y) = d := by
    simp only [f]
    rw [min_eq_right (le_of_not_gt hfar), ENNReal.toReal_ofReal hd.le]
  have hfI : ∀ q, f q ∈ Icc 0 d := fun q => ⟨ENNReal.toReal_nonneg,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right _ _)).trans_eq
      (ENNReal.toReal_ofReal hd.le)⟩
  set Λ := 1 + t
  have hΛ : 1 < Λ := by simp only [Λ]; linarith
  obtain ⟨h, hhs, hhf, hdh⟩ := exists_contMDiff_approx_truncated_edist gA (old x) (d := d) hΛ
    (mul_pos ht hd)
  set v : B.space.carrier → ℝ := fun p => Λ⁻¹ * h (old p) with hv
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun q => Λ⁻¹ * h q := contMDiff_const.mul hhs
  have hvs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ v old.source :=
    hh'.comp_contMDiffOn hsurg.contMDiffOn_old
  have hdv : ∀ p ∈ old.source, Global.gradInner gB v v p ≤ 1 := fun p hp => by
    have hcomp : Global.gradInner gB v v p =
        Global.gradInner gA (fun q => Λ⁻¹ * h q) (fun q => Λ⁻¹ * h q) (old p) :=
      Global.gradInner_comp_eq (f := v) hsurg.contMDiffOn_old hsurg.isometry hp
        ((hh'.of_le (by simp)).contMDiffAt) EventuallyEq.rfl
    rw [hcomp, Global.gradInner_const_mul_self gA hhs]
    have h1 := hdh (old p)
    refine (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq ?_
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  have hab : ∀ p ∈ old.source, v p ∈ Icc (Λ⁻¹ * -(t * d)) (Λ⁻¹ * (d + t * d)) := fun p _ => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hhf (old p))
    obtain ⟨h3, h4⟩ := hfI (old p)
    exact ⟨mul_le_mul_of_nonneg_left (by linarith) (by positivity),
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)⟩
  obtain ⟨w, hws, hwv, -, hdw⟩ := hext gB hδ hδle old.source {x, y}
    old.open_source (Set.toFinite _).isClosed (insert_subset hx (by simpa using hy))
    (fun p hp => by
      obtain ⟨Q, ψ, hQ, hψ, hpψ, hshell, hxψ, hyψ⟩ := hcaps p hp
      refine ⟨Q, ψ, hQ, hψ, hpψ, hshell, Set.disjoint_left.2 ?_⟩
      rintro q (rfl | rfl) hq
      exacts [hxψ hq, hyψ hq])
    v _ _ (mul_le_mul_of_nonneg_left (by linarith [mul_pos ht hd]) (by positivity)) hvs hdv hab t ht
  have hosc := Global.abs_sub_le_mul_of_gradInner_le gB (hws.of_le (by simp))
    (L := Λ) (by positivity) hD0 (fun p => (hdw p).trans (by simp only [Λ]; nlinarith))
    (x := y) (y := x) (by
      let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
        ⟨gB.toRiemannianMetric⟩
      rw [Manifold.riemannianEDist_comm, ENNReal.ofReal_toReal hBd.ne_top])
  rw [(hwv x (by simp)).self_of_nhds, (hwv y (by simp)).self_of_nhds, hv] at hosc
  simp only [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (zero_lt_one.trans hΛ)),
    inv_mul_le_iff₀ (zero_lt_one.trans hΛ)] at hosc
  have h1 : h (old x) - f (old x) ≤ t * d := (abs_le.1 (hhf (old x))).2
  have h2 : -(t * d) ≤ h (old y) - f (old y) := (abs_le.1 (hhf (old y))).1
  rw [hf0] at h1
  rw [hfy] at h2
  have h3 := (le_abs_self _).trans hosc
  have h4 : Λ * (Λ * D) ≤ (1 + 3 * t) * D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simp only [Λ]; nlinarith) hD0
  nlinarith [mul_le_mul_of_nonneg_left hDd.le ht.le]

/-- A point outside the caps comes from before the surgery. -/
theorem AvoidsCaps.mem_source {P : SurgeryParams} {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (hsurg : IsSurgery P A B old)
    {p : B.space.carrier} (hp : AvoidsCaps P B B.start p) : p ∈ old.source := by
  by_contra hps
  obtain ⟨Q, ψ, φ, hQ, hQ', hψ, hpψ, -⟩ := hsurg.exists_cap p hps
  exact hp rfl Q ψ hQ hQ' hψ (image_mono
    (closedBall_subset_closedBall (by linarith [two_lt_capRadius])) hpψ)

/-- **Caps are avoided.** For surgeries of small quality, points outside the caps come from before
the surgery, and their distance there is at most the new one. -/
theorem exists_mem_ball_old :
    ∃ δ₀ > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
      ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
        IsSurgery P A B old → ∀ {x y : B.space.carrier} {d : ℝ},
          AvoidsCaps P B B.start x → AvoidsCaps P B B.start y →
          y ∈ Riemannian.ball (B.metric B.start) x d →
          x ∈ old.source ∧ y ∈ old.source ∧
            old y ∈ Riemannian.ball (A.metric A.finish) (old x) d := by
  obtain ⟨δ₀, hδ₀, hcore⟩ := exists_mem_ball_old_of_caps.{u}
  refine ⟨δ₀, hδ₀, fun {P} hδ hδle hh {A B old} hsurg {x y d} hx hy hxy => ?_⟩
  refine ⟨hx.mem_source hsurg, hy.mem_source hsurg,
    hcore hδ hδle hsurg (hx.mem_source hsurg) (hy.mem_source hsurg) (fun p hp => ?_) hxy⟩
  obtain ⟨Q, ψ, φ, hQ, hQ', hψ, hpψ, -, -, hshell⟩ := hsurg.exists_cap p hp
  exact ⟨Q, ψ, (half_pos (inv_pos.2 (pow_pos hh 2))).trans_le hQ, hψ, hpψ,
    fun z hz h1 => (hshell z hz h1).1, hx rfl Q ψ hQ hQ' hψ, hy rfl Q ψ hQ hQ' hψ⟩

/-- **Crossing a collar.** For surgeries of small quality, if `x` is outside the caps and `y` comes
from before the surgery, the old distance is at most the new one plus a fixed multiple of `h`. -/
theorem exists_mem_ball_old_add :
    ∃ δ₀ > 0, ∃ M ≥ 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
      ∀ {A B : Stage.{u}} {old : OpenPartialHomeomorph B.space.carrier A.space.carrier},
        IsSurgery P A B old → ∀ {x y : B.space.carrier} {d : ℝ},
          AvoidsCaps P B B.start x → y ∈ old.source →
          y ∈ Riemannian.ball (B.metric B.start) x d →
          x ∈ old.source ∧
            old y ∈ Riemannian.ball (A.metric A.finish) (old x) (d + M * P.h) := by
  obtain ⟨δ₁, hδ₁, hcore⟩ := exists_mem_ball_old_of_caps.{u}
  obtain ⟨C₁, hC₁, hseg₁⟩ := exists_abs_sub_le_of_hasSlopeLE_cap capRadius
  -- so far out that the sphere is clear of all caps
  set L := max (4 * C₁ + 1) 9
  have hL9 : 9 ≤ L := le_max_right _ _
  have hL : 4 * C₁ + 1 ≤ L := le_max_left _ _
  set ρ := 2 * Real.exp L with hρ
  obtain ⟨C₂, hC₂, hseg₂⟩ := exists_abs_sub_le_of_hasSlopeLE_cap ρ
  have hρc : capRadius ≤ ρ := by
    rw [capRadius, hρ]
    gcongr
    linarith
  refine ⟨min δ₁ (1 / (2 * L + 1)), by positivity, 8 * C₂ + 1, by positivity,
    fun {P} hδ hδle hh {A B old} hsurg {x y d} hx hy hxy => ⟨hx.mem_source hsurg, ?_⟩⟩
  set gA := A.metric A.finish
  set gB := B.metric B.start
  have hL0 : (0 : ℝ) < 2 * L + 1 := by linarith
  have hδL : P.δ ≤ 1 / (2 * L + 1) := hδle.trans (min_le_right _ _)
  have hδ10 : P.δ ≤ 1 / 10 := hδL.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ1 : P.δ ≤ 1 := hδ10.trans (by norm_num)
  have hexp : 2 * Real.exp (2 * L) < Real.exp P.δ⁻¹ := by
    have h1 : 2 * L + 1 ≤ P.δ⁻¹ := by
      rw [le_inv_comm₀ hL0 hδ, inv_eq_one_div]
      exact hδL
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 h1)
    rw [Real.exp_add, mul_comm]
    exact mul_lt_mul_of_pos_left
      (by linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]) (Real.exp_pos _)
  have hρe : ρ < Real.exp P.δ⁻¹ := lt_of_le_of_lt (by
    rw [hρ]
    gcongr
    linarith) hexp
  have hQh : ∀ {Q : ℝ}, (P.h ^ 2)⁻¹ / 2 ≤ Q → 0 < Q ∧ (√Q)⁻¹ ≤ 2 * P.h := fun {Q} hQ => by
    have hh2 : 0 < (P.h ^ 2)⁻¹ := inv_pos.2 (pow_pos hh 2)
    have hQ0 : 0 < Q := (half_pos hh2).trans_le hQ
    refine ⟨hQ0, (inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 hQ0)).2 ?_⟩
    have h1 : 1 ≤ (2 * P.h) ^ 2 * Q := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ (sq_nonneg _))
      field_simp
      norm_num
    calc (1 : ℝ) ≤ √((2 * P.h) ^ 2 * Q) := Real.one_le_sqrt.2 h1
      _ = 2 * P.h * √Q := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hd : 0 < d := ENNReal.ofReal_pos.1 (pos_of_gt hxy)
  have hxs := hx.mem_source hsurg
  -- outside all caps nothing is lost
  by_cases hout : ∀ p ∉ old.source, ∃ (Q : ℝ) (ψ : Space 3 → B.space.carrier), 0 < Q ∧
      IsSurgeryCap gB P.δ Q ψ ∧ p ∈ ψ '' closedBall 0 1 ∧
      (∀ z ∈ shell 3 P.δ⁻¹, 1 < ‖z‖ → ψ z ∈ old.source) ∧
      x ∉ ψ '' closedBall 0 capRadius ∧ y ∉ ψ '' closedBall 0 capRadius
  · exact ball_subset_ball (le_add_of_nonneg_right (by positivity))
      (hcore hδ (hδle.trans (min_le_left _ _)) hsurg hxs hy hout hxy)
  -- a cap whose collar contains `y`
  push Not at hout
  obtain ⟨p, hp, hall⟩ := hout
  obtain ⟨Q, ψ, φ, hQ, hQ', hψ, hpψ, hdis, -, hshell⟩ := hsurg.exists_cap p hp
  obtain ⟨hQ0, hQi⟩ := hQh hQ
  obtain ⟨z, hz, rfl⟩ := hall Q ψ hQ0 hψ hpψ (fun w hw h1 => (hshell w hw h1).1)
    (hx rfl Q ψ hQ hQ' hψ)
  obtain ⟨Φ, hΦs, hΦ, -, hΦ'⟩ := hψ.exists_openPartialHomeomorph hδ hδ1 hQ0
  have hz1 : 1 ≤ ‖z‖ := by
    by_contra! h
    exact Set.disjoint_left.1 hdis ⟨z, mem_ball_zero_iff.2 h, rfl⟩ hy
  have hzn : ‖z‖ ≠ 0 := by linarith
  set z' := (ρ / ‖z‖) • z
  have hρ0 : 0 < ρ := by positivity
  have hz' : ‖z'‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ0.le (norm_nonneg z)), div_mul_cancel₀ _ hzn]
  have hzρ : ‖z‖ ≤ ρ := (mem_closedBall_zero_iff.1 hz).trans hρc
  -- the radial segment lies in the old part
  have hsegsrc : ∀ w ∈ segment ℝ z z', ψ w ∈ old.source := fun w hw => by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hw
    have hcomb : ‖a • z + b • z'‖ = a * ‖z‖ + b * ρ := by
      rw [smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa [show a = 1 by linarith] using hy
    have h1 : 1 < ‖a • z + b • z'‖ := by
      rw [hcomb]
      have hρ2 : 1 < ρ := by linarith [two_lt_capRadius]
      nlinarith [mul_le_mul_of_nonneg_left hz1 ha, mul_lt_mul_of_pos_left hρ2 hb']
    refine (hshell _ ⟨(Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 hδ.le))).trans_lt h1,
      ?_⟩ h1).1
    rw [hcomb]
    nlinarith [mul_le_mul_of_nonneg_left hzρ ha]
  set q := ψ z'
  have hqs : q ∈ old.source := hsegsrc z' (right_mem_segment ℝ z z')
  have hmemρ : z ∈ closedBall (0 : Space 3) ρ ∧ z' ∈ closedBall (0 : Space 3) ρ :=
    ⟨mem_closedBall_zero_iff.2 hzρ, mem_closedBall_zero_iff.2 hz'.le⟩
  -- it is short in both metrics
  have hC₂h : C₂ / √Q < (8 * C₂ + 1) * P.h / 2 := by
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hQi hC₂, mul_nonneg hC₂ hh.le]
  have hshortB : q ∈ Riemannian.ball gB (ψ z) ((8 * C₂ + 1) * P.h / 2) :=
    mem_ball_of_forall_gradInner_le gB (by positivity) hC₂h fun f hf hdf =>
      hseg₂ hψ hδ hδ1 hQ0 hρe hmemρ.1 hmemρ.2 fun w _ => .of_gradInner_le (hf _) (hdf _)
  have hshortA : old q ∈ Riemannian.ball gA (old (ψ z)) ((8 * C₂ + 1) * P.h / 2) :=
    mem_ball_of_forall_gradInner_le gA (by positivity) hC₂h fun f hf hdf =>
      hseg₂ (f := f ∘ old) hψ hδ hδ1 hQ0 hρe hmemρ.1 hmemρ.2 fun w hw =>
        .of_gradInner_le ((hf _).comp _
          (hsurg.contMDiffOn_old.contMDiffAt (old.open_source.mem_nhds (hsegsrc w hw))))
          ((Global.gradInner_comp_eq hsurg.contMDiffOn_old hsurg.isometry (hsegsrc w hw)
            ((hf _).of_le (by simp)) EventuallyEq.rfl).le.trans (hdf _))
  -- the end of the segment is clear of all caps
  obtain ⟨β, hβ, hβq, hβ0⟩ := exists_shell_bump (L := L) hψ hδ hδ1 hQ0 (by linarith) hexp hΦs hΦ hΦ'
  have hQs : (√Q)⁻¹ ≥ P.h / 2 := by
    have hh2 : 0 < (P.h ^ 2)⁻¹ := inv_pos.2 (pow_pos hh 2)
    rw [ge_iff_le, le_inv_comm₀ (half_pos hh) (Real.sqrt_pos.2 hQ0), Real.sqrt_le_left (by positivity)]
    refine hQ'.trans ?_
    field_simp
    norm_num
  have hclear : ∀ p' ∉ old.source, ∃ (Q' : ℝ) (ψ' : Space 3 → B.space.carrier), 0 < Q' ∧
      IsSurgeryCap gB P.δ Q' ψ' ∧ p' ∈ ψ' '' closedBall 0 1 ∧
      (∀ w ∈ shell 3 P.δ⁻¹, 1 < ‖w‖ → ψ' w ∈ old.source) ∧
      x ∉ ψ' '' closedBall 0 capRadius ∧ q ∉ ψ' '' closedBall 0 capRadius := fun p' hp' => by
    obtain ⟨Q', ψ', φ', hQa, hQb, hψ', hpψ', -, -, hshell'⟩ := hsurg.exists_cap p' hp'
    obtain ⟨hQ'0, hQ'i⟩ := hQh hQa
    refine ⟨Q', ψ', hQ'0, hψ', hpψ', fun w hw h1 => (hshell' w hw h1).1, hx rfl Q' ψ' hQa hQb hψ',
      ?_⟩
    rintro ⟨w', hw', hwq⟩
    obtain ⟨p₀, hp₀, hp₀'⟩ := hpψ'
    have h1 := hseg₁ hψ' hδ hδ1 hQ'0 (capRadius_lt_exp hδ hδ10)
      (closedBall_subset_closedBall (by linarith [two_lt_capRadius]) hp₀) hw' fun w _ => hβ (ψ' w)
    rw [hwq, hp₀', hβq z' hz', hβ0 p' (by
      rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      exact hp' ((hshell v ⟨(Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 hδ.le))).trans_lt
        hv1, hv2⟩ hv1).1)), sub_zero, abs_of_pos (div_pos (by linarith) (Real.sqrt_pos.2 hQ0)),
      div_eq_mul_inv, div_eq_mul_inv] at h1
    nlinarith [mul_le_mul_of_nonneg_left hQ'i hC₁, mul_le_mul_of_nonneg_left hQs
      (show 0 ≤ L by linarith), mul_le_mul_of_nonneg_right hL hh.le]
  have hzq : ψ z ∈ Riemannian.ball gB q ((8 * C₂ + 1) * P.h / 2) := by
    let _ : RiemannianBundle (fun x : B.space.carrier => TangentSpace (𝓡 3) x) :=
      ⟨gB.toRiemannianMetric⟩
    show Manifold.riemannianEDist (𝓡 3) q (ψ z) < _
    rw [Manifold.riemannianEDist_comm]
    exact hshortB
  have hxq := mem_ball_of_mem_ball_of_mem_ball gB hxy hzq
  have hAq := hcore hδ (hδle.trans (min_le_left _ _)) hsurg hxs hqs
    hclear hxq
  refine ball_subset_ball (le_of_eq ?_) (mem_ball_of_mem_ball_of_mem_ball gA hAq hshortA)
  ring

end Riemannian.Surgery
