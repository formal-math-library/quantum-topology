/-
Local control of the normalised metric at a late time of a history.
-/
import Canon.Lemmas.Riemannian.CompactComplete
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.Collapse.Rescaling
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.CurvatureControl
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.Scaling
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.Component
import Canon.Lemmas.Riemannian.Surgery.DistanceDistortion
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl
import Canon.Lemmas.Riemannian.Surgery.Existence.UnscathedFlow
import Canon.Lemmas.Riemannian.Surgery.Shi.BallEstimate

/-!
# Local control at late times

Where the scalar curvature along the trajectories of a ball is at most `B r⁻²` for a time `τ r²`,
pinching bounds the curvature tensor and Shi's estimates bound its derivatives, so the parabolic
curvature control of a history gives local control of the normalised metric `g (t) / (4 (t + d))`,
with constants that depend on the level and on the order of the derivative alone.

* `Riemannian.Surgery.History.exists_derivSq_le_of_scalLEBack`: the derivatives at one point.
* `Riemannian.Surgery.History.exists_hasLocalControl`: local control.
-/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian.Surgery.History

open Coord (Space)

universe u

/-- **Derivatives from a bound backwards.** Where the scalar curvature along the trajectories of
the ball of radius `r / 12` is at most `B r⁻²` for the time `τ r²` before the present `t`, with
`r ≤ r̄ √t`, the squares of the derivatives of order `m` of the curvature at the centre are at
most `C r^{-4-2m}`. -/
theorem exists_derivSq_le_of_scalLEBack (rbar B : ℝ) {τ : ℝ} (hτ : 0 < τ) (m : ℕ) :
    ∃ C, ∀ {P : SurgeryParams} {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
      ∀ (y : S.space.carrier) (r : ℝ), 0 < r → r ≤ rbar * √S.finish →
      (∀ z ∈ Riemannian.ball (S.metric S.finish) y (r / 12),
        H.ScalLEBack (S.finish - τ * r ^ 2) (fun _ => B / r ^ 2) z) →
      Global.derivSq (S.metric S.finish) m y ≤ C * (r ^ (4 + 2 * m))⁻¹ := by
  set c₀ := |B| + 2 * rbar ^ 2 + 1 with hc₀
  set L := (36 + 6 * Real.exp 4) * c₀ with hL
  have hL0 : 0 < L := by positivity
  set τ' := min τ (min (1 / (2 * (rbar ^ 2 + 1))) (Real.log 2 / (3 * L))) with hτ'def
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hτ' : 0 < τ' := lt_min hτ (lt_min (by positivity) (by positivity))
  have hτlog : 3 * L * τ' ≤ Real.log 2 := by
    have h : τ' ≤ Real.log 2 / (3 * L) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at h
  obtain ⟨C, hC⟩ := Shi.exists_derivSq_le_ball 3 (L ^ 2) (τ := τ') (r₀ := 1 / 128) (R := 1 / 64)
    hτ' (by norm_num) (by norm_num) m
  refine ⟨C, fun {P S H} h y r hr hrt hB => ?_⟩
  have hfin : 0 < S.finish := by
    by_contra hle
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hle), mul_zero] at hrt
    linarith
  have hr2 : r ^ 2 ≤ rbar ^ 2 * S.finish := by
    have := pow_le_pow_left₀ hr.le hrt 2
    rwa [mul_pow, Real.sq_sqrt hfin.le] at this
  set s := S.finish - τ' * r ^ 2 with hsdef
  have hτr : τ' * r ^ 2 ≤ S.finish / 2 := by
    have h1 : τ' * (2 * (rbar ^ 2 + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith [mul_le_mul_of_nonneg_left hr2 hτ'.le, mul_le_mul_of_nonneg_right h1 hfin.le]
  have hs : s < S.finish := by
    have : 0 < τ' * r ^ 2 := by positivity
    linarith
  have hs0 : 0 ≤ s := by linarith
  set Q := c₀ / r ^ 2 with hQdef
  have hQ : 1 ≤ Q * (1 + s) := by
    have h1 : 2 * rbar ^ 2 / r ^ 2 * (S.finish / 2) ≤ Q * (1 + s) :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith [abs_nonneg B]) (sq_nonneg r))
        (by linarith) (by positivity) (by positivity)
    refine le_trans ?_ h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  -- the flow on the ball
  let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨(S.metric S.finish).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Space 3) (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
    isContinuousRiemannianBundle (S.metric S.finish)
  let W : TopologicalSpace.Opens S.space.carrier :=
    ⟨{z | Manifold.riemannianEDist (𝓡 3) y z < ENNReal.ofReal (r / 12)},
      Manifold.isOpen_setOf_riemannianEDist_lt y _⟩
  have hW : ∀ z ∈ W, H.ScalLEBack s (fun _ => 2 * Q) z := fun z hz =>
    (hB z hz).mono_time (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sq_nonneg r)) _) |>.mono fun t _ => by
        rw [hQdef, mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
        linarith [le_abs_self B, sq_nonneg rbar, abs_nonneg B]
  obtain ⟨g, A, Ψ, hg, hslice, hinner, hscal⟩ :=
    h.exists_isRicciFlowOn_opens W hs0 hs fun z hz => (hW z hz).isUnscathed
  let p : W := ⟨y, show Manifold.riemannianEDist (𝓡 3) y y < _ by
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.2 (by positivity)⟩
  have hne : Nonempty W := ⟨p⟩
  have hbound : ∀ t ∈ Icc s S.finish, ∀ x : W,
      Global.derivSq (g t) 0 x ≤ ((36 + 6 * Real.exp 4) * Q) ^ 2 := by
    intro t ht x
    obtain ⟨hmem, -, ⟨H', hH', -⟩, hemb, hι, hiso⟩ := hslice t ht
    set Φ := hemb.toOpenPartialHomeomorph (fun z : W => Ψ t z)
    have hR : Global.scal (g t) x ≤ 2 * Q := (hscal x _).1 (hW x x.2) t ht
    rw [Global.scal_comp_eq (Φ := Φ) hι.contMDiffOn (fun z _ v w => hiso z v w) (mem_univ x)] at hR
    rw [Geometrisation.derivSq_comp_eq (Φ := Φ) hι.contMDiffOn (fun z _ v w => hiso z v w)
      (mem_univ x) 0]
    have ht0 : 0 ≤ t := hs0.trans ht.1
    exact (hH'.isValid.pinched t hmem).derivSq_zero_le_of_scal_le ht0 (hQ.trans
      (mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity))) hR
  -- the rescaled flow
  have hr2' : (0 : ℝ) < r ^ 2 := by positivity
  set G : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : W => TangentSpace (𝓡 3) x) :=
    fun u => scaleMetric (g (r ^ 2 * u)) (r ^ 2)⁻¹ with hGdef
  set a := s / r ^ 2 with hadef
  have hmem : ∀ u ∈ Icc a (a + τ'), r ^ 2 * u ∈ Icc s S.finish := fun u hu => by
    have e : s = r ^ 2 * a := by rw [hadef]; field_simp
    constructor
    · rw [e]
      exact mul_le_mul_of_nonneg_left hu.1 hr2'.le
    · nlinarith [mul_le_mul_of_nonneg_left hu.2 hr2'.le]
  have hG : IsRicciFlowOn G (Icc a (a + τ')) := (hg.rescale hr2').mono hmem ordConnected_Icc
    (nontrivial_of_lt (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith))
  set K : Set W := Subtype.val ⁻¹'
    {z | Manifold.riemannianEDist (𝓡 3) y z ≤ ENNReal.ofReal (r / 24)}
  have hK : IsCompact K := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' ?_ fun z hz => ⟨⟨z, ?_⟩, rfl⟩
    · exact isCompact_setOf_riemannianEDist_le (S.metric S.finish) (IsComplete.of_compactSpace _)
        y _
    · exact lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hball : ∀ u ∈ Icc a (a + τ'), Riemannian.ball (G u) p (1 / 64) ⊆ K := by
    intro u hu q hq
    rw [hGdef, ← inv_pow, Geometrisation.ball_rescaled hr] at hq
    have hu' := hmem u hu
    have h1 := hg.riemannianEDist_le_exp_mul hbound hu' (right_mem_Icc.2 hs.le) p q
    have hexp : Real.exp (((3 : ℕ) : ℝ) * √(((36 + 6 * Real.exp 4) * Q) ^ 2) *
        |S.finish - r ^ 2 * u|) ≤ 2 := by
      rw [← Real.exp_log two_pos, Real.exp_le_exp, Real.sqrt_sq (by positivity),
        abs_of_nonneg (by linarith [hu'.2])]
      have h2 : S.finish - r ^ 2 * u ≤ τ' * r ^ 2 := by linarith [hu'.1]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_trans (le_of_eq ?_) hτlog)
      rw [hL, hQdef]
      push_cast
      field_simp
    have h2 := riemannianEDist_map_le (g := g S.finish) (h := S.metric S.finish)
      (Φ := W.openPartialHomeomorphSubtypeCoe hne) (p := p)
      (R := ENNReal.ofReal (r / 24)) (contMDiff_subtype_val (n := ∞)).contMDiffOn zero_le_one
      (fun x _ v => by
        rw [one_pow, one_mul, Global.comapForm_apply]
        exact (hinner x v v).le)
      (fun x _ => mem_univ x) (q := q) ?_
    · show Manifold.riemannianEDist (𝓡 3) y (q : S.space.carrier) ≤ _
      rw [ENNReal.ofReal_one, one_mul] at h2
      refine h2.trans (h1.trans ?_)
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) hq.le).trans ?_
      rw [← ENNReal.ofReal_mul two_pos.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · refine h1.trans_lt ((mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) hq.le).trans_lt ?_)
      rw [← ENNReal.ofReal_mul two_pos.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hL2 : ∀ u ∈ Icc a (a + τ'), ∀ x ∈ K, Global.derivSq (G u) 0 x ≤ L ^ 2 := fun u hu x _ => by
    rw [hGdef, Global.derivSq_scaleMetric (inv_pos.2 hr2')]
    refine (mul_le_mul_of_nonneg_left (hbound _ (hmem u hu) x) (by positivity)).trans_eq ?_
    rw [hL, hQdef, add_zero, inv_pow, inv_inv]
    field_simp
  have hp : p ∈ Riemannian.ball (G (a + τ')) p (1 / 128) := by
    let _ : RiemannianBundle (fun x : W => TangentSpace (𝓡 3) x) :=
      ⟨(G (a + τ')).toRiemannianMetric⟩
    show Manifold.riemannianEDist (𝓡 3) p p < _
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.2 (by norm_num)
  have hend := hC G a p K hG hK hball hL2 m le_rfl p hp
  have hat : r ^ 2 * (a + τ') = S.finish := by
    rw [hadef, hsdef]
    field_simp
    ring
  rw [hGdef, Global.derivSq_scaleMetric (inv_pos.2 hr2'), hat,
    Geometrisation.derivSq_comp_eq (Φ := W.openPartialHomeomorphSubtypeCoe hne)
      (contMDiff_subtype_val (n := ∞)).contMDiffOn (fun z _ v w => hinner z v w) (mem_univ p) m,
    inv_pow, inv_inv,
    ← pow_mul, show 2 * (2 + m) = 4 + 2 * m by ring] at hend
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hend

/-- **Local control at late times.** The parabolic control of the levels `j ≤ k`, with constants
of the level alone, gives local control up to level `k` of the metric divided by `4 (t + d)`, with
constants of the level and of the order alone, when `d ≤ t`. -/
theorem exists_hasLocalControl {rbar τ B : ℕ → ℝ} {K : ℕ → ℕ → ℝ} (hτ : ∀ j, 0 < τ j) :
    ∃ K' : ℕ → ℕ → ℝ, ∀ {P : SurgeryParams} {S : Stage.{u}}
      [MeasurableSpace S.space.carrier] [BorelSpace S.space.carrier] {H : History S},
      H.IsBubblingOff P → ∀ {k : ℕ} {d : ℝ}, 0 < d → d ≤ S.finish →
      (∀ j ≤ k, H.HasCurvatureControl k (1 / (j + 1)) (rbar j) (τ j) (B j) (K j)) →
      Geometrisation.HasLocalControl (scaleMetric (S.metric S.finish) (4 * (S.finish + d))⁻¹) k
        (fun j => rbar j / 3) K' := by
  choose C hC using fun j m => exists_derivSq_le_of_scalLEBack.{u} (rbar j) (B j) (hτ j) m
  refine ⟨fun j m => max (C j m) (K j m), fun {P S _ _ H} h {k d} hd hdS hctrl => ?_⟩
  intro j hj x ρ hρ hρr hsec hvol y hy m hm
  set g := S.metric S.finish
  set σ := 2 * √(S.finish + d) with hσdef
  have hσ : 0 < σ := mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  have hc : (4 * (S.finish + d))⁻¹ = σ⁻¹ ^ 2 := by
    rw [inv_pow, hσdef, mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have hc0 : 0 < σ⁻¹ ^ 2 := by positivity
  rw [hc] at hsec hvol hy ⊢
  rw [Geometrisation.ball_rescaled hσ] at hsec hvol hy
  set r := σ * ρ with hrdef
  have hr : 0 < r := mul_pos hσ hρ
  have hrt : r ≤ rbar j * √S.finish := by
    have h1 : √(S.finish + d) ≤ 3 / 2 * √S.finish := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3 / 2 by norm_num), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc σ * ρ ≤ σ * (rbar j / 3) := mul_le_mul_of_nonneg_left hρr hσ.le
      _ = 2 / 3 * rbar j * √(S.finish + d) := by ring
      _ ≤ 2 / 3 * rbar j * (3 / 2 * √S.finish) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hρ.le.trans hρr])
      _ = rbar j * √S.finish := by ring
  have hsec' : Geometrisation.CurvatureMemOn g (Riemannian.ball g x r) (Ici (-(r ^ 2)⁻¹)) := by
    intro z hz e he hze u v huv
    have := hsec z hz e he hze u v huv
    rw [mem_Ici, show AdmitsCompleteMetricWithCurvatureIn.chartMetric
        (scaleMetric g (σ⁻¹ ^ 2)).inner e =
        fun w => σ⁻¹ ^ 2 • AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e w from
      funext (chartMetric_scaleMetric hc0 e),
      (isMetricOn_chartMetric g he).sectionalCurvature_smul (e.map_source hze) hc0] at this
    rw [mem_Ici]
    have e1 : -(r ^ 2)⁻¹ = (σ ^ 2)⁻¹ * -(ρ ^ 2)⁻¹ := by
      rw [hrdef, mul_pow, mul_inv]
      ring
    rw [e1, inv_mul_le_iff₀ (by positivity)]
    simpa [inv_pow] using this
  have hvol' : 1 / ((j : ℝ) + 1) * r ^ 3 ≤
      (Riemannian.volumeMeasure g).real (Riemannian.ball g x r) := by
    rw [volumeMeasure_scaleMetric hc0, measureReal_ennreal_smul_apply,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_sq (inv_nonneg.2 hσ.le), inv_pow,
      ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hvol
    refine le_trans (le_of_eq ?_) hvol
    rw [hrdef]
    ring
  have key : Global.derivSq g m y ≤ max (C j m) (K j m) * (r ^ (4 + 2 * m))⁻¹ := by
    rcases hctrl j hj x r hr hrt hsec' hvol' y (by rwa [hrdef, mul_div_assoc]) with hback | hcap
    · exact (hC j m h y r hr hrt hback).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hcap m hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  rw [Global.derivSq_scaleMetric hc0]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  rw [hrdef, mul_pow, inv_pow, inv_pow, inv_inv, ← pow_mul,
    show 2 * (2 + m) = 4 + 2 * m by ring]
  field_simp

end Riemannian.Surgery.History
