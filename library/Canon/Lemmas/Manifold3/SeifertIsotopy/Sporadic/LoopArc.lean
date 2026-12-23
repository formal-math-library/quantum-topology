/-
A smooth simple loop of a level near a simple one.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelArc
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.PeriodicGlue

/-!
# A loop through the centre of a disc

A simple path of a level starts and ends near the centre of a disc, and a function tells its two
ends apart. An embedded arc near it is cut where it last leaves a small circle on the side of the
first end and next meets it on the side of the second. Inside the circle its ends are turned to
opposite radii, without meeting, so that a smooth periodic simple loop through the centre results.

## Main results

* `Manifold3.SeifertIsotopy.IsLevelCurve.crossing_of_outside`
* `Manifold3.SeifertIsotopy.IsLevelCurve.exists_crossing_pair`
* `Manifold3.SeifertIsotopy.IsLevelCurve.exists_opposite_ends`
* `Manifold3.SeifertIsotopy.exists_periodic_loop`
* `Manifold3.SeifertIsotopy.exists_levelLoop`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {h : M → ℝ} {T R : ℝ} {q : ℂ → M} {Q : M → ℂ} {O : Set M} {A : ℝ → M} {J : Set ℝ}

omit [T2Space M] in
/-- A curve that comes from outside a disc to a point of it crosses its circle inwards there, if
the radius is a regular one. -/
theorem IsLevelCurve.crossing_of_outside (hA : IsLevelCurve h T A J)
    (hq : IsLevelDisc h T q Q O R) {a v ρ : ℝ} (hav : a < v) (hvJ : v ∈ J) (hρ : 0 < ρ)
    (hρR : ρ < R) (hmem : A v ∈ q '' closedBall 0 ρ)
    (hout : ∀ u ∈ Ioo a v, A u ∉ q '' closedBall 0 ρ)
    (hreg : A v ∈ O → ‖Q (A v)‖ = ρ → deriv (fun u => ‖Q (A u)‖) v ≠ 0) :
    A v ∈ O ∧ ‖Q (A v)‖ = ρ ∧ deriv (fun u => ‖Q (A u)‖) v < 0 := by
  obtain ⟨y, hy, hyv⟩ := hmem
  have hy' : y ∈ ball (0 : ℂ) R := closedBall_subset_ball hρR hy
  have hzy : Q (A v) = y := by rw [← hyv, hq.left_inv y hy']
  have hvO : A v ∈ O := hyv ▸ (hq.mem y hy').2
  set N := J ∩ A ⁻¹' O
  have hN : IsOpen N := hA.smooth.continuousOn.isOpen_inter_preimage hA.isOpen hq.isOpen
  have hzs : ContDiffOn ℝ ∞ (fun u => Q (A u)) N := contMDiffOn_iff_contDiffOn.1
    (hq.smooth_inv.comp (hA.smooth.mono inter_subset_left) fun u hu => hu.2)
  have hzc := hzs.contDiffAt (hN.mem_nhds ⟨hvJ, hvO⟩)
  have hleft : ∀ᶠ u in 𝓝[<] v, ρ ≤ ‖Q (A u)‖ := by
    filter_upwards [nhdsWithin_le_nhds (hN.mem_nhds ⟨hvJ, hvO⟩), Ioo_mem_nhdsLT hav] with u hu hu'
    by_contra hlt
    exact hout u hu' ⟨Q (A u), mem_closedBall_zero_iff.2 (not_le.1 hlt).le,
      (hq.right_inv _ hu.2 (hA.level u hu.1)).2⟩
  have hyρ : ‖Q (A v)‖ = ρ := le_antisymm (hzy ▸ mem_closedBall_zero_iff.1 hy)
    (ge_of_tendsto (hzc.continuousAt.norm.mono_left nhdsWithin_le_nhds) hleft)
  have hne : Q (A v) ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hyρ
    exact hρ.ne hyρ
  refine ⟨hvO, hyρ, lt_of_le_of_ne ?_ (hreg hvO hyρ)⟩
  have hd := (((contDiffAt_norm ℝ hne).comp v hzc).differentiableAt (by simp)).hasDerivAt
  refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono _ (show Iio v ⊆ {v}ᶜ from fun u hu => ne_of_lt hu))) ?_
  filter_upwards [hleft, self_mem_nhdsWithin] with u hu (hu' : u < v)
  rw [slope_def_field]
  refine div_nonpos_of_nonneg_of_nonpos ?_ (by linarith)
  show 0 ≤ ‖Q (A u)‖ - ‖Q (A v)‖
  linarith

variable [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Two crossings of a circle.** An arc from the one side to the other near the centre of a disc
leaves a circle of a regular radius for the last time on the first side and then meets it again on
the second. -/
theorem IsLevelCurve.exists_crossing_pair (hA : IsLevelCurve h T A J)
    (hq : IsLevelDisc h T q Q O R) {a b : ℝ} (hab : a < b) (habJ : Icc a b ⊆ J) {N : Set M}
    (hAN : ∀ u ∈ Icc a b, A u ∈ N) {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (ha : A a ∈ q '' closedBall 0 (r / 4)) (hb : A b ∈ q '' closedBall 0 (r / 4))
    {τ : M → ℝ} (hτ : Continuous τ) {m : ℝ} (hτ₀ : τ (A a) < m) (hτ₂ : m < τ (A b))
    (hτm : ∀ y ∈ N, y ∈ q '' closedBall 0 (r / 2) → τ y ≠ m) :
    ∃ ρ v₁ v₂ : ℝ, 0 < ρ ∧ ρ < r / 3 ∧ v₁ < v₂ ∧ Icc v₁ v₂ ⊆ Icc a b ∧
      (∀ u ∈ Ioo v₁ v₂, A u ∉ q '' closedBall 0 ρ) ∧
      (A v₁ ∈ O ∧ ‖Q (A v₁)‖ = ρ ∧ deriv (fun u => ‖Q (A (-u))‖) (-v₁) < 0 ∧ τ (A v₁) < m) ∧
      A v₂ ∈ O ∧ ‖Q (A v₂)‖ = ρ ∧ deriv (fun u => ‖Q (A u)‖) v₂ < 0 ∧ m < τ (A v₂) := by
  -- a regular radius
  set N₁ := (J ∩ A ⁻¹' O) ∩ (fun u => Q (A u)) ⁻¹' {0}ᶜ
  have hN₀ : IsOpen (J ∩ A ⁻¹' O) :=
    hA.smooth.continuousOn.isOpen_inter_preimage hA.isOpen hq.isOpen
  have hzs : ContDiffOn ℝ ∞ (fun u => Q (A u)) (J ∩ A ⁻¹' O) := contMDiffOn_iff_contDiffOn.1
    (hq.smooth_inv.comp (hA.smooth.mono inter_subset_left) fun u hu => hu.2)
  have hN₁ : IsOpen N₁ := hzs.continuousOn.isOpen_inter_preimage hN₀ isOpen_compl_singleton
  obtain ⟨ρ, hρ, hρreg⟩ := exists_mem_Ioo_forall_deriv_ne_zero hN₁
    (f := fun u => ‖Q (A u)‖) (fun u hu => ((contDiffAt_norm ℝ hu.2).comp u
      ((hzs.contDiffAt (hN₀.mem_nhds hu.1)).of_le (by simp))).contDiffWithinAt)
    (show r / 4 < r / 3 by linarith)
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hρR : ρ < R := by linarith [hρ.2]
  -- the last exit on the first side and the next entry on the second
  set F := Icc a b ∩ A ⁻¹' (q '' closedBall 0 ρ)
  have hF : IsClosed F := (hA.smooth.continuousOn.mono habJ).preimage_isClosed_of_isClosed
    isClosed_Icc (hq.isCompact_image hρR).isClosed
  have hτA : ContinuousOn (fun u => τ (A u)) (Icc a b) :=
    hτ.comp_continuousOn (hA.smooth.continuousOn.mono habJ)
  have hFm : ∀ u ∈ F, τ (A u) ≠ m := fun u hu => hτm _ (hAN u hu.1)
    (image_mono (closedBall_subset_closedBall (by linarith [hρ.2])) hu.2)
  set S := F ∩ (Icc a b ∩ (fun u => τ (A u)) ⁻¹' Iic m)
  have hS : IsClosed S := hF.inter (hτA.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have haS : a ∈ S := ⟨⟨left_mem_Icc.2 hab.le, image_mono
    (closedBall_subset_closedBall hρ.1.le) ha⟩, left_mem_Icc.2 hab.le,
    show τ (A a) ≤ m from hτ₀.le⟩
  set v₁ := sSup S
  have hbdd : BddAbove S := ⟨b, fun u hu => hu.1.1.2⟩
  have hv₁S : v₁ ∈ S := hS.csSup_mem ⟨a, haS⟩ hbdd
  have hv₁τ : τ (A v₁) < m := lt_of_le_of_ne hv₁S.2.2 (hFm _ hv₁S.1)
  set S' := F ∩ (Icc v₁ b ∩ (fun u => τ (A u)) ⁻¹' Ici m)
  have hv₁b : Icc v₁ b ⊆ Icc a b := Icc_subset_Icc hv₁S.1.1.1 le_rfl
  have hS' : IsClosed S' :=
    hF.inter ((hτA.mono hv₁b).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hbS : b ∈ S' := ⟨⟨right_mem_Icc.2 hab.le, image_mono
    (closedBall_subset_closedBall hρ.1.le) hb⟩, right_mem_Icc.2 hv₁S.1.1.2,
    show m ≤ τ (A b) from hτ₂.le⟩
  set v₂ := sInf S'
  have hbdd' : BddBelow S' := ⟨v₁, fun u hu => hu.2.1.1⟩
  have hv₂S : v₂ ∈ S' := hS'.csInf_mem ⟨b, hbS⟩ hbdd'
  have hv₂τ : m < τ (A v₂) := lt_of_le_of_ne hv₂S.2.2 (hFm _ hv₂S.1).symm
  have hv₁₂ : v₁ < v₂ := hv₂S.2.1.1.lt_of_ne fun e => by rw [← e] at hv₂τ; linarith
  have hvJ : Icc v₁ v₂ ⊆ J := fun u hu =>
    habJ ⟨hv₁S.1.1.1.trans hu.1, hu.2.trans hv₂S.2.1.2⟩
  have hout : ∀ u ∈ Ioo v₁ v₂, A u ∉ q '' closedBall 0 ρ := fun u hu hm => by
    have huI : u ∈ Icc a b :=
      ⟨hv₁S.1.1.1.trans hu.1.le, hu.2.le.trans hv₂S.2.1.2⟩
    rcases le_total (τ (A u)) m with h' | h'
    · exact hu.1.not_ge (le_csSup hbdd ⟨⟨huI, hm⟩, huI, h'⟩)
    · exact hu.2.not_ge (csInf_le hbdd' ⟨⟨huI, hm⟩, ⟨hu.1.le, huI.2⟩, h'⟩)
  have hregat : ∀ u ∈ J, A u ∈ O → ‖Q (A u)‖ = ρ → deriv (fun u => ‖Q (A u)‖) u ≠ 0 :=
    fun u hu hO hn => hρreg u ⟨⟨hu, hO⟩, show Q (A u) ≠ 0 from fun h0 => by
      rw [h0, norm_zero] at hn
      exact hρ0.ne hn⟩ hn
  obtain ⟨hv₂O, hv₂ρ, hd₂⟩ := hA.crossing_of_outside hq hv₁₂ (hvJ (right_mem_Icc.2 hv₁₂.le))
    hρ0 hρR hv₂S.1.2 hout (hregat _ (hvJ (right_mem_Icc.2 hv₁₂.le)))
  have hneg : ∀ u, deriv (fun r => ‖Q (A (-r))‖) u = -deriv (fun r => ‖Q (A r)‖) (-u) := fun u =>
    deriv_comp_neg (fun r => ‖Q (A r)‖) u
  obtain ⟨hv₁O, hv₁ρ, hd₁⟩ := hA.comp_neg.crossing_of_outside hq (neg_lt_neg hv₁₂)
    (show -(-v₁) ∈ J from by rw [neg_neg]; exact hvJ (left_mem_Icc.2 hv₁₂.le)) hρ0 hρR
    (by simpa using hv₁S.1.2) (fun u hu => hout (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (fun hO hn => by
      rw [hneg, neg_neg, neg_ne_zero]
      simp only [neg_neg] at hO hn
      exact hregat _ (hvJ (left_mem_Icc.2 hv₁₂.le)) hO hn)
  simp only [neg_neg] at hv₁O hv₁ρ
  exact ⟨ρ, v₁, v₂, hρ0, hρ.2, hv₁₂, Icc_subset_Icc hv₁S.1.1.1 hv₂S.2.1.2, hout,
    ⟨hv₁O, hv₁ρ, hd₁, hv₁τ⟩, hv₂O, hv₂ρ, hd₂, hv₂τ⟩

/-- Two different numbers of one modulus have logarithms whose angles differ by less than a
full turn, and by a half turn up to the angle `φ`. -/
theorem exists_opposite_log {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hn : ‖z₁‖ = ‖z₂‖) (hne : z₂ ≠ z₁) :
    ∃ (φ : ℝ) (L : ℂ), |φ| < Real.pi ∧ Complex.exp L = z₂ ∧
      L.im = (Complex.log z₁).im + φ + Real.pi := by
  have hz₂ : z₂ ≠ 0 := fun h0 => hz₁ (norm_eq_zero.1 (by rw [hn, h0, norm_zero]))
  refine ⟨Complex.arg (-(z₂ / z₁)),
    Complex.log z₁ + Complex.log (-(z₂ / z₁)) + Real.pi * Complex.I, ?_, ?_,
    by simp [Complex.log_im]⟩
  · refine (Complex.abs_arg_le_pi _).lt_of_ne fun he' => ?_
    have hπ : Complex.arg (-(z₂ / z₁)) = Real.pi := by
      rcases (abs_eq Real.pi_pos.le).1 he' with h1 | h1
      · exact h1
      · linarith [Complex.neg_pi_lt_arg (-(z₂ / z₁))]
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.1 hπ
    rw [Complex.neg_re] at hre
    rw [Complex.neg_im, neg_eq_zero] at him
    have h1 : z₂ / z₁ = ((z₂ / z₁).re : ℂ) := Complex.ext rfl (by simp [him])
    have h2 : (z₂ / z₁).re = 1 := by
      have h3 := congrArg (fun w : ℂ => ‖w‖) h1
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs] at h3
      rw [← hn, div_self (norm_ne_zero_iff.2 hz₁), abs_of_pos (by linarith)] at h3
      exact h3.symm
    rw [h2, Complex.ofReal_one, div_eq_one_iff_eq hz₁] at h1
    exact hne h1
  · rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hz₁,
      Complex.exp_log (neg_ne_zero.2 (div_ne_zero hz₂ hz₁)), Complex.exp_pi_mul_I]
    field_simp

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- Near a time at which a curve is in the punctured disc its angle hardly turns. -/
theorem IsLevelCurve.exists_near_angle (hA : IsLevelCurve h T A J)
    (hq : IsLevelDisc h T q Q O R) {v : ℝ} (hv : v ∈ J) (hO : A v ∈ O) (hz : Q (A v) ≠ 0)
    {τ : M → ℝ} (hτ : Continuous τ) {U : Set ℝ} (hU : IsOpen U) (hτv : τ (A v) ∈ U) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η > 0, ∀ u, |u - v| < η → u ∈ J ∧ A u ∈ O ∧ τ (A u) ∈ U ∧ Q (A u) ≠ 0 ∧
      |(Complex.log (Q (A u) / Q (A v))).im| < δ := by
  have hN₀ : IsOpen (J ∩ A ⁻¹' O) :=
    hA.smooth.continuousOn.isOpen_inter_preimage hA.isOpen hq.isOpen
  have hzs : ContDiffOn ℝ ∞ (fun u => Q (A u)) (J ∩ A ⁻¹' O) := contMDiffOn_iff_contDiffOn.1
    (hq.smooth_inv.comp (hA.smooth.mono inter_subset_left) fun u hu => hu.2)
  have hc := (hzs.contDiffAt (hN₀.mem_nhds ⟨hv, hO⟩)).continuousAt
  have hl : ContinuousAt (fun u => |(Complex.log (Q (A u) / Q (A v))).im|) v :=
    (Complex.continuous_im.continuousAt.comp (ContinuousAt.clog (hc.div_const _)
      (by rw [div_self hz]; exact Complex.one_mem_slitPlane))).abs
  refine (Metric.eventually_nhds_iff.1 ?_).imp fun η hη => ⟨hη.1, fun u hu =>
    hη.2 (by rwa [Real.dist_eq])⟩
  filter_upwards [hN₀.mem_nhds ⟨hv, hO⟩,
    (hτ.continuousAt.comp (hA.smooth.continuousOn.continuousAt
      (hA.isOpen.mem_nhds hv))).preimage_mem_nhds (hU.mem_nhds hτv),
    hc.eventually_ne hz, hl.eventually_lt (continuousAt_const (y := δ)) (by simp [hz, hδ])]
    with u h1 h2 h3 h4
  exact ⟨h1.1, h1.2, h2, h3, h4⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The ends of an arc turned to opposite radii.** Between its crossings `v₁` and `v₂` of a
circle the arc is outside it. Inside, its ends are continued to the centre as radii of opposite
angles, without double points. -/
theorem IsLevelCurve.exists_opposite_ends (hA : IsLevelCurve h T A J)
    (hq : IsLevelDisc h T q Q O R) {r ρ v₁ v₂ : ℝ} (hρ0 : 0 < ρ) (hρr : ρ < r / 3) (hrR : r < R)
    (hv₁₂ : v₁ < v₂) (hvJ : Icc v₁ v₂ ⊆ J) (hout : ∀ u ∈ Ioo v₁ v₂, A u ∉ q '' closedBall 0 ρ)
    (hv₁O : A v₁ ∈ O) (hv₁ρ : ‖Q (A v₁)‖ = ρ)
    (hd₁ : deriv (fun u => ‖Q (A (-u))‖) (-v₁) < 0) (hv₂O : A v₂ ∈ O) (hv₂ρ : ‖Q (A v₂)‖ = ρ)
    (hd₂ : deriv (fun u => ‖Q (A u)‖) v₂ < 0) {τ : M → ℝ} (hτ : Continuous τ) {m : ℝ}
    (hv₁τ : τ (A v₁) < m) (hv₂τ : m < τ (A v₂)) :
    ∃ (C : ℝ → M) (c₁ c₂ w₁ w₂ θ κ : ℝ), c₁ < w₁ ∧ w₁ < w₂ ∧ w₂ < c₂ ∧
      (∀ u ∈ Icc c₁ c₂, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ C u ∧ curveVelocity C u ≠ 0 ∧ h (C u) = T) ∧
      InjOn C (Ico c₁ c₂) ∧ 0 < κ ∧ κ < R ∧
      (∀ y ∈ Icc 0 κ, C (c₁ + y) = q ((y : ℂ) * Complex.exp (θ * Complex.I))) ∧
      (∀ y ∈ Icc (-κ) 0, C (c₂ + y) = q ((y : ℂ) * Complex.exp (θ * Complex.I))) ∧
      v₁ ≤ w₁ ∧ w₂ ≤ v₂ ∧ EqOn C A (Icc w₁ w₂) ∧ τ (A w₁) < m ∧ m < τ (A w₂) ∧
      (∀ u ∈ Icc c₁ w₁, C u ∈ q '' ball 0 (r / 2)) ∧
      ∀ u ∈ Icc w₂ c₂, C u ∈ q '' ball 0 (r / 2) := by
  classical
  have hρR : ρ < R := by linarith
  have hzs : ContDiffOn ℝ ∞ (fun u => Q (A u)) (J ∩ A ⁻¹' O) := contMDiffOn_iff_contDiffOn.1
    (hq.smooth_inv.comp (hA.smooth.mono inter_subset_left) fun u hu => hu.2)
  have hN₀ : IsOpen (J ∩ A ⁻¹' O) :=
    hA.smooth.continuousOn.isOpen_inter_preimage hA.isOpen hq.isOpen
  -- the angles of the two crossings
  set z₁ := Q (A v₁)
  set z₂ := Q (A v₂)
  have hz₁ : z₁ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv₁ρ; exact hρ0.ne hv₁ρ
  have hz₂ : z₂ ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv₂ρ; exact hρ0.ne hv₂ρ
  set θ := (Complex.log z₁).im
  obtain ⟨φ, L₂, hφ, hL₂, hL₂im⟩ := exists_opposite_log hz₁ (hv₁ρ.trans hv₂ρ.symm) fun he' =>
    hv₁₂.ne' (hA.injOn (hvJ (right_mem_Icc.2 hv₁₂.le)) (hvJ (left_mem_Icc.2 hv₁₂.le)) (by
      rw [← (hq.right_inv _ hv₂O (hA.level _ (hvJ (right_mem_Icc.2 hv₁₂.le)))).2,
        ← (hq.right_inv _ hv₁O (hA.level _ (hvJ (left_mem_Icc.2 hv₁₂.le)))).2]
      exact congrArg q he'))
  set δ := (Real.pi - |φ|) / 6
  have hδ : 0 < δ := by simp only [δ]; linarith
  -- times near the crossings
  obtain ⟨η, hη, hη₁, hη₂, hηv⟩ : ∃ η > 0,
      (∀ u, |u - v₁| < η → u ∈ J ∧ A u ∈ O ∧ τ (A u) < m ∧ Q (A u) ≠ 0 ∧
        |(Complex.log (Q (A u) / z₁)).im| < δ) ∧
      (∀ u, |u - v₂| < η → u ∈ J ∧ A u ∈ O ∧ m < τ (A u) ∧ Q (A u) ≠ 0 ∧
        |(Complex.log (Q (A u) / z₂)).im| < δ) ∧ 4 * η ≤ v₂ - v₁ := by
    obtain ⟨η₁, hη₁, hb₁⟩ := hA.exists_near_angle hq (hvJ (left_mem_Icc.2 hv₁₂.le)) hv₁O hz₁ hτ
      (U := Iio m) isOpen_Iio hv₁τ hδ
    obtain ⟨η₂, hη₂, hb₂⟩ := hA.exists_near_angle hq (hvJ (right_mem_Icc.2 hv₁₂.le)) hv₂O hz₂ hτ
      (U := Ioi m) isOpen_Ioi hv₂τ hδ
    refine ⟨min (min η₁ η₂) ((v₂ - v₁) / 4),
      lt_min (lt_min hη₁ hη₂) (by linarith), fun u hu => hb₁ u (hu.trans_le
        ((min_le_left _ _).trans (min_le_left _ _))), fun u hu => hb₂ u (hu.trans_le
        ((min_le_left _ _).trans (min_le_right _ _))),
      by linarith [min_le_right (min η₁ η₂) ((v₂ - v₁) / 4)]⟩
  obtain ⟨ρ', hρρ', hρ'R, hgap⟩ := hA.exists_gap hq (a := v₁ + η / 2) (b := v₂ - η / 2)
    (fun u hu => hvJ ⟨by linarith [hu.1], by linarith [hu.2]⟩) hρR
    fun u hu => hout u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set ρ₁ := min ρ' (r / 2)
  have hρρ₁ : ρ < ρ₁ := lt_min hρρ' (by linarith)
  have hρ₁R : ρ₁ ≤ R := (min_le_left _ _).trans hρ'R.le
  -- the second end
  obtain ⟨w₂, hw₂, hw₂O, hw₂0, hend₂⟩ := hA.exists_radialEnd_angle hq (a := v₁ + η / 2) (v := v₂)
    (w₀ := v₂ - η / 2) (by linarith) (by linarith)
    (fun u hu => hvJ ⟨by linarith [hu.1], hu.2⟩) hρ0 hρρ₁ hρ₁R hv₂O hv₂ρ hd₂
    (fun u hu => hout u ⟨by linarith [hu.1], hu.2⟩) hδ
  obtain ⟨A₂, J₂, c₂, κ₂, Λ₂, hA₂, hvc₂, hJ₂, hκ₂, hA₂A, hA₂c, hA₂B, -, -, hA₂v, hA₂end, -,
    hA₂im⟩ := hend₂ (L₂ + Complex.log (Q (A w₂) / z₂)) (by
      rw [Complex.exp_add, hL₂, Complex.exp_log (div_ne_zero hw₂0 hz₂),
        mul_div_cancel₀ _ hz₂]) (θ + Real.pi)
  -- the first end
  obtain ⟨w₁, hw₁, hw₁O, hw₁0, hend₁⟩ := hA.comp_neg.exists_radialEnd_angle hq
    (a := -(v₂ - η / 2)) (v := -v₁) (w₀ := -(v₁ + η / 2)) (by linarith) (by linarith)
    (fun u hu => hvJ ⟨by linarith [hu.2], by linarith [hu.1]⟩) hρ0 hρρ₁ hρ₁R
    (by simpa using hv₁O) (by simpa using hv₁ρ) hd₁
    (fun u hu => hout (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩) hδ
  obtain ⟨A₁, J₁, c₁', κ₁, Λ₁, hA₁, hvc₁, hJ₁, hκ₁, hA₁A, hA₁c, hA₁B, -, -, hA₁v, hA₁end, -,
    hA₁im⟩ := hend₁ (Complex.log z₁ + Complex.log (Q (A (-w₁)) / z₁)) (by
      rw [Complex.exp_add, Complex.exp_log hz₁, Complex.exp_log (div_ne_zero hw₁0 hz₁),
        mul_div_cancel₀ _ hz₁]) θ
  set c₁ := -c₁'
  set mid := (v₁ + v₂) / 2 with hmid
  set C : ℝ → M := fun u => if u ≤ mid then A₁ (-u) else A₂ u
  have hB₁ := hA₁.comp_neg
  have hCA₁ : ∀ u, -w₁ ≤ u → A₁ (-u) = A u := fun u hu => by
    rw [hA₁A (-u) (by linarith), neg_neg]
  have hw₁mid : -w₁ < mid := by linarith [hw₁.1]
  have hw₂mid : mid < w₂ := by linarith [hw₂.1]
  have hC₁ : ∀ u, u < w₂ → C u = A₁ (-u) := fun u hu => by
    simp only [C]
    split_ifs with h'
    · rfl
    · rw [hA₂A u hu.le, hCA₁ u (by linarith [not_le.1 h'])]
  have hC₂ : ∀ u, -w₁ < u → C u = A₂ u := fun u hu => by
    simp only [C]
    split_ifs with h'
    · rw [hA₂A u (by linarith), hCA₁ u hu.le]
    · rfl
  have hCA : ∀ u, -w₁ ≤ u → u ≤ w₂ → C u = A u := fun u h1 h2 => by
    simp only [C]
    split_ifs with h'
    exacts [hCA₁ u h1, hA₂A u h2]
  -- the angle in the two ends
  have hang₁ : ∀ u ∈ Ioo c₁ (v₁ + η), ∃ z : ℂ, z.re < Real.log R ∧ C u = q (Complex.exp z) ∧
      |z.im - θ| ≤ 2 * δ := fun u hu => by
    rcases le_or_gt u (-w₁) with h1 | h1
    · obtain ⟨hv, hre⟩ := hA₁v (-u) ⟨by linarith, by linarith [hu.1]⟩
      refine ⟨Λ₁ (-u), hre.trans_le (Real.log_le_log (by linarith) hρ₁R), ?_, ?_⟩
      · rw [hC₁ u (by linarith)]
        exact hv
      · have h2 := hA₁im (-u) ⟨by linarith, by linarith [hu.1]⟩
        have h3 := abs_lt.1 (hη₁ (-w₁) (by
          rw [abs_lt]; constructor <;> linarith [hw₁.1, hw₁.2])).2.2.2.2
        simp only [Complex.add_im] at h2
        rw [abs_le]
        constructor
        · linarith [h2.1, le_min (show θ - δ ≤ (Complex.log z₁).im +
            (Complex.log (Q (A (-w₁)) / z₁)).im by linarith) (show θ - δ ≤ θ by linarith)]
        · linarith [h2.2, max_le (show (Complex.log z₁).im +
            (Complex.log (Q (A (-w₁)) / z₁)).im ≤ θ + δ by linarith) (show θ ≤ θ + δ by linarith)]
    · obtain ⟨huJ, huO, -, hu0, hul⟩ := hη₁ u (by
        rw [abs_lt]; constructor <;> linarith [hu.2, hw₁.2])
      obtain ⟨hb, he'⟩ := hq.right_inv _ huO (hA.level u huJ)
      refine ⟨Complex.log z₁ + Complex.log (Q (A u) / z₁), ?_, ?_, ?_⟩
      · rw [Real.lt_log_iff_exp_lt hq.pos, ← Complex.norm_exp, Complex.exp_add,
          Complex.exp_log hz₁, Complex.exp_log (div_ne_zero hu0 hz₁), mul_div_cancel₀ _ hz₁]
        exact mem_ball_zero_iff.1 hb
      · rw [hCA u h1.le (by linarith [hu.2, hw₂.1]), Complex.exp_add, Complex.exp_log hz₁,
          Complex.exp_log (div_ne_zero hu0 hz₁), mul_div_cancel₀ _ hz₁, he']
      · rw [Complex.add_im, add_sub_cancel_left]
        linarith
  have hang₂ : ∀ u ∈ Ioo (v₂ - η) c₂, ∃ z : ℂ, z.re < Real.log R ∧ C u = q (Complex.exp z) ∧
      |z.im - (θ + Real.pi)| ≤ |φ| + 2 * δ := fun u hu => by
    rcases le_or_gt w₂ u with h1 | h1
    · obtain ⟨hv, hre⟩ := hA₂v u ⟨h1, hu.2⟩
      refine ⟨Λ₂ u, hre.trans_le (Real.log_le_log (by linarith) hρ₁R), ?_, ?_⟩
      · rw [hC₂ u (by linarith)]
        exact hv
      · have h2 := hA₂im u ⟨h1, hu.2⟩
        have h3 := abs_lt.1 (hη₂ w₂ (by
          rw [abs_lt]; constructor <;> linarith [hw₂.1, hw₂.2])).2.2.2.2
        simp only [Complex.add_im, hL₂im] at h2
        rw [abs_le]
        constructor
        · linarith [h2.1, le_min (show θ + Real.pi - |φ| - δ ≤ θ + φ + Real.pi +
            (Complex.log (Q (A w₂) / z₂)).im by linarith [neg_abs_le φ])
            (show θ + Real.pi - |φ| - δ ≤ θ + Real.pi by linarith [abs_nonneg φ])]
        · linarith [h2.2, max_le (show θ + φ + Real.pi + (Complex.log (Q (A w₂) / z₂)).im ≤
            θ + Real.pi + |φ| + δ by linarith [le_abs_self φ])
            (show θ + Real.pi ≤ θ + Real.pi + |φ| + δ by linarith [abs_nonneg φ])]
    · obtain ⟨huJ, huO, -, hu0, hul⟩ := hη₂ u (by
        rw [abs_lt]; constructor <;> linarith [hu.1, hw₂.2])
      obtain ⟨hb, he'⟩ := hq.right_inv _ huO (hA.level u huJ)
      refine ⟨L₂ + Complex.log (Q (A u) / z₂), ?_, ?_, ?_⟩
      · rw [Real.lt_log_iff_exp_lt hq.pos, ← Complex.norm_exp, Complex.exp_add, hL₂,
          Complex.exp_log (div_ne_zero hu0 hz₂), mul_div_cancel₀ _ hz₂]
        exact mem_ball_zero_iff.1 hb
      · rw [hCA u (by linarith [hu.1, hw₁.1]) h1.le, Complex.exp_add, hL₂,
          Complex.exp_log (div_ne_zero hu0 hz₂), mul_div_cancel₀ _ hz₂, he']
      · rw [Complex.add_im, hL₂im, abs_le]
        have := abs_lt.1 hul
        constructor <;> linarith [neg_abs_le φ, le_abs_self φ]
  have hcen : ∀ z : ℂ, z.re < Real.log R → q (Complex.exp z) ≠ q 0 := fun z hz he' =>
    Complex.exp_ne_zero z (hq.injOn (by
      rw [mem_ball_zero_iff, Complex.norm_exp]
      exact (Real.lt_log_iff_exp_lt hq.pos).1 hz) (mem_ball_self hq.pos) he')
  have hc₁v : c₁ < v₁ := by simp only [c₁]; linarith
  have hCc₁ : C c₁ = q 0 := by rw [hC₁ c₁ (by linarith), neg_neg]; exact hA₁c
  -- the loop is simple
  have hinj : InjOn C (Ico c₁ c₂) := by
    intro u hu v hv he'
    wlog huv : u ≤ v generalizing u v
    · exact (this hv hu he'.symm (le_of_not_ge huv)).symm
    rcases le_or_gt v (v₂ - η / 2) with h1 | h1
    · rw [hC₁ u (by linarith [hw₂.1]), hC₁ v (by linarith [hw₂.1])] at he'
      exact neg_inj.1 (hA₁.injOn (hJ₁ ⟨by linarith, by linarith [hu.1]⟩)
        (hJ₁ ⟨by linarith, by linarith [hv.1]⟩) he')
    rcases le_or_gt (v₁ + η / 2) u with h2 | h2
    · rw [hC₂ u (by linarith [hw₁.1]), hC₂ v (by linarith [hw₁.1])] at he'
      exact hA₂.injOn (hJ₂ ⟨h2, hu.2.le⟩) (hJ₂ ⟨by linarith, hv.2.le⟩) he'
    exfalso
    obtain ⟨z', hz', hCz', him'⟩ := hang₂ v ⟨by linarith, hv.2⟩
    rcases hu.1.eq_or_lt with rfl | hlt
    · rw [hCc₁, hCz'] at he'
      exact hcen z' hz' he'.symm
    obtain ⟨z, hz, hCz, him⟩ := hang₁ u ⟨hlt, by linarith⟩
    rw [hCz, hCz'] at he'
    have hmem : ∀ {z : ℂ}, z.re < Real.log R → Complex.exp z ∈ ball (0 : ℂ) R := fun hz => by
      rw [mem_ball_zero_iff, Complex.norm_exp]
      exact (Real.lt_log_iff_exp_lt hq.pos).1 hz
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hq.injOn (hmem hz) (hmem hz') he')
    have hk' := congrArg Complex.im hk
    simp at hk'
    have h3 := abs_le.1 him
    have h4 := abs_le.1 him'
    have h5 : 6 * δ = Real.pi - |φ| := by simp only [δ]; ring
    rcases le_or_gt 0 k with hk0 | hk0
    · have : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) :=
        mul_nonneg (by exact_mod_cast hk0) Real.two_pi_pos.le
      linarith [abs_nonneg φ]
    · have : (k : ℝ) * (2 * Real.pi) ≤ -1 * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_sub_one_of_lt hk0) Real.two_pi_pos.le
      linarith [abs_nonneg φ]
  have hC1s : ∀ u, c₁ ≤ u → u ≤ mid → ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ C u ∧ curveVelocity C u ≠ 0 ∧
      h (C u) = T := fun u h1 h2 => by
    have hev : C =ᶠ[𝓝 u] fun v => A₁ (-v) :=
      eventually_of_mem (Iio_mem_nhds (h2.trans_lt hw₂mid)) hC₁
    have hu : u ∈ (fun v : ℝ => -v) ⁻¹' J₁ := hJ₁ ⟨by simp only [mid] at h2; linarith, by linarith⟩
    refine ⟨(hB₁.smooth.contMDiffAt (hB₁.isOpen.mem_nhds hu)).congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [curveVelocity_congr hev]
      exact hB₁.velocity u hu
    · rw [hev.self_of_nhds]
      exact hB₁.level u hu
  have hC2s : ∀ u, mid < u → u ≤ c₂ → ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ C u ∧ curveVelocity C u ≠ 0 ∧
      h (C u) = T := fun u h1 h2 => by
    have hev : C =ᶠ[𝓝 u] A₂ :=
      eventually_of_mem (Ioi_mem_nhds (hw₁mid.trans h1)) hC₂
    have hu : u ∈ J₂ := hJ₂ ⟨by simp only [mid] at h1; linarith, h2⟩
    refine ⟨(hA₂.smooth.contMDiffAt (hA₂.isOpen.mem_nhds hu)).congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [curveVelocity_congr hev]
      exact hA₂.velocity u hu
    · rw [hev.self_of_nhds]
      exact hA₂.level u hu
  have hCs : ∀ u ∈ Icc c₁ c₂, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ C u ∧ curveVelocity C u ≠ 0 ∧
      h (C u) = T := fun u hu => by
    rcases le_or_gt u mid with h' | h'
    exacts [hC1s u hu.1 h', hC2s u h' hu.2]
  refine ⟨C, c₁, c₂, -w₁, w₂, θ, min (min κ₁ κ₂) (min (-w₁ - c₁) (min (c₂ - w₂) (R / 2))),
    by linarith [hw₁.2], hw₁mid.trans hw₂mid, by linarith [hw₂.2], hCs, hinj,
    lt_min (lt_min hκ₁ hκ₂) (lt_min (by linarith [hw₁.2])
      (lt_min (by linarith [hw₂.2]) (half_pos hq.pos))),
    by linarith [min_le_right (min κ₁ κ₂) (min (-w₁ - c₁) (min (c₂ - w₂) (R / 2))),
      min_le_right (-w₁ - c₁) (min (c₂ - w₂) (R / 2)), min_le_right (c₂ - w₂) (R / 2), hq.pos],
    fun y hy => ?_, fun y hy => ?_, by linarith [hw₁.2], by linarith [hw₂.2],
    fun u hu => hCA u hu.1 hu.2, (hη₁ _ (by rw [abs_lt]; constructor <;>
      linarith [hw₁.1, hw₁.2])).2.2.1, (hη₂ _ (by rw [abs_lt]; constructor <;>
      linarith [hw₂.1, hw₂.2])).2.2.1, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 := hy.2.trans (min_le_left _ _)
    have h2 := hy.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [hC₁ _ (by linarith [hw₁mid]), hA₁end _ ⟨by simp only [c₁]; linarith [min_le_left κ₁ κ₂],
      by simp only [c₁]; linarith [hy.1]⟩]
    simp [c₁]
  · have h1 := (neg_le.1 hy.1).trans (min_le_left _ _)
    have h2 := (neg_le.1 hy.1).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    rw [hC₂ _ (by linarith), hA₂end _ ⟨by linarith [min_le_right κ₁ κ₂], by linarith [hy.2]⟩]
    simp only [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  · rw [hC₁ _ (by linarith [hu.2])]
    exact image_mono (ball_subset_ball (min_le_right _ _))
      (hA₁B _ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  · rw [hC₂ _ (by linarith [hu.1])]
    exact image_mono (ball_subset_ball (min_le_right _ _)) (hA₂B _ ⟨hu.1, hu.2⟩)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- **An arc with straight ends closed up.** An arc that begins and ends on one line through the
centre of a disc becomes a periodic curve. -/
theorem exists_periodic_loop (hq : IsLevelDisc h T q Q O R) {C : ℝ → M} {c₁ c₂ θ κ₀ : ℝ}
    (hc : c₁ < c₂) (hκ₀ : 0 < κ₀) (hκ₀R : κ₀ < R)
    (hCs : ∀ u ∈ Icc c₁ c₂, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ C u ∧ curveVelocity C u ≠ 0 ∧
      h (C u) = T)
    (hinj : InjOn C (Ico c₁ c₂))
    (hl : ∀ y ∈ Icc 0 κ₀, C (c₁ + y) = q ((y : ℂ) * Complex.exp (θ * Complex.I)))
    (hr : ∀ y ∈ Icc (-κ₀) 0, C (c₂ + y) = q ((y : ℂ) * Complex.exp (θ * Complex.I))) :
    ∃ D : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D ∧ Periodic D 4 ∧ (∀ u, h (D u) = T) ∧
      (∀ u, curveVelocity D u ≠ 0) ∧ (∀ u v, D u = D v → ∃ k : ℤ, v = u + 4 * k) ∧
      ∀ u ∈ Icc (-1 : ℝ) 3, D u = C (c₁ + (c₂ - c₁) * ((u + 1) / 4)) := by
  have hCc₁ : C c₁ = q 0 := by simpa using hl 0 ⟨le_rfl, hκ₀.le⟩
  have hCc₂ : C c₂ = q 0 := by simpa using hr 0 ⟨by linarith, le_rfl⟩
  set P := c₂ - c₁
  have hP : 0 < P := sub_pos.2 hc
  set G : ℝ × ℝ → M := fun p => q (((P * p.2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
  set Φ : ℝ × ℝ → M := fun p => C (c₁ + P * p.2)
  set κ := κ₀ / P
  have hκ : 0 < κ := div_pos hκ₀ hP
  have hPκ : P * κ = κ₀ := by simp only [κ]; field_simp
  have hκR : P * κ < R := hPκ ▸ hκ₀R
  have hGl : ∀ y ∈ Ico 0 κ, C (c₁ + P * y) = G (0, y) := fun y hy => by
    have h1 := mul_lt_mul_of_pos_left hy.2 hP
    exact hl _ ⟨mul_nonneg hP.le hy.1, by linarith⟩
  have hGr : ∀ y ∈ Ioo (-κ) 0, C (c₁ + P * (1 + y)) = G (0, y) := fun y hy => by
    have h1 := mul_lt_mul_of_pos_left hy.1 hP
    rw [mul_neg] at h1
    rw [show c₁ + P * (1 + y) = c₂ + P * y by simp only [P]; ring]
    exact hr _ ⟨by linarith, by nlinarith [hy.2]⟩
  have hI : ∀ y ∈ Icc (0 : ℝ) 1, c₁ + P * y ∈ Icc c₁ c₂ := fun y hy =>
    ⟨by nlinarith [hy.1], by simp only [P] at hP ⊢; nlinarith [hy.2]⟩
  have hsmooth := contMDiff_fract_glue (F := Φ) (G := G) hκ
    (fun p hp => (((hCs _ (hI p.2 ⟨hp.2.1.le, hp.2.2.le⟩)).1).comp p
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)).contMDiffAt)).contMDiffWithinAt)
    ((hq.smooth.comp ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
      contDiff_const)).contMDiff.contMDiffOn) fun p hp => by
        show _ ∈ ball (0 : ℂ) R
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hP]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (abs_le.2 ⟨hp.2.1.le, hp.2.2.le⟩) hP.le) hκR))
    (fun s y hy => hGl y hy) fun s y hy => hGr y hy
  set χ : ℝ → ℝ := fun u => (u + 1) / 4
  set D : ℝ → M := fun u => Φ (0, Int.fract (χ u))
  have hDs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D := hsmooth.comp
    ((contDiff_const.prodMk ((contDiff_id.add contDiff_const).div_const _)).contMDiff)
  have hDC : ∀ u ∈ Ico (-1 : ℝ) 3, D u = C (c₁ + P * χ u) := fun u hu => by
    simp only [D, Φ]
    rw [Int.fract_eq_self.2 ⟨by simp only [χ]; linarith [hu.1],
      by simp only [χ]; linarith [hu.2]⟩]
  have hper : Periodic D 4 := fun u => by
    simp only [D, χ, show (u + 4 + 1) / 4 = (u + 1) / 4 + 1 by ring, Int.fract_add_one]
  have hD3 : D 3 = q 0 := by
    rw [show (3 : ℝ) = -1 + 4 by norm_num, hper, hDC (-1) ⟨le_rfl, by norm_num⟩]
    simp [χ, hCc₁]
  refine ⟨D, hDs, hper, fun u => ?_, fun u => ?_, fun u v he' => ?_, fun u hu => ?_⟩
  · exact (hCs _ (hI _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)).2.2
  · set u' := u - 4 * (⌊χ u⌋ : ℤ)
    have hDu : D =ᶠ[𝓝 u] fun v => D (v - 4 * (⌊χ u⌋ : ℤ)) := Eventually.of_forall fun v => by
      show D v = D (v - 4 * (⌊χ u⌋ : ℤ))
      rw [show (4 : ℝ) * (⌊χ u⌋ : ℤ) = ((⌊χ u⌋ : ℤ) : ℝ) * 4 by ring, hper.sub_int_mul_eq]
    rw [curveVelocity_congr hDu]
    have hu'I : u' ∈ Ico (-1 : ℝ) 3 := by
      have h1 := Int.floor_le (χ u)
      have h2 := Int.lt_floor_add_one (χ u)
      simp only [χ, u'] at h1 h2 ⊢
      constructor <;> linarith
    have hvel : curveVelocity D u' ≠ 0 := by
      rcases hu'I.1.eq_or_lt with h0 | h0
      · have hev : D =ᶠ[𝓝 u'] fun v => q (((P * χ v : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) := by
          filter_upwards [Ioo_mem_nhds (show -1 - 4 * κ < u' by linarith)
            (show u' < -1 + 4 * κ by linarith),
            Ioo_mem_nhds (show (-2 : ℝ) < u' by linarith) (show u' < 0 by linarith)] with v hv hv'
          rcases le_or_gt (-1 : ℝ) v with h1 | h1
          · rw [hDC v ⟨h1, by linarith [hv'.2]⟩]
            exact hGl _ ⟨by simp only [χ]; linarith, by simp only [χ]; linarith [hv.2]⟩
          · rw [← hper v, hDC (v + 4) ⟨by linarith [hv'.1], by linarith⟩,
              show χ (v + 4) = 1 + χ v by simp only [χ]; ring]
            exact hGr _ ⟨by simp only [χ]; linarith [hv.1], by simp only [χ]; linarith⟩
        rw [curveVelocity_congr hev]
        have hd : HasDerivAt (fun v : ℝ => ((P * χ v : ℝ) : ℂ) * Complex.exp (θ * Complex.I))
            (((P * (1 / 4) : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) u' :=
          ((((hasDerivAt_id u').add_const 1).div_const 4).const_mul P).ofReal_comp.mul_const _
        refine hq.curveVelocity_comp_ne_zero hd.differentiableAt ?_ ?_
        · rw [hd.deriv]
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Complex.exp_ne_zero _)
        · simp [χ, ← h0, hq.pos]
      · have hev : D =ᶠ[𝓝 u'] fun v => C (c₁ + P * χ v) :=
          eventually_of_mem (Ioo_mem_nhds h0 hu'I.2) fun v hv => hDC v (Ioo_subset_Ico_self hv)
        have hd : HasDerivAt (fun v : ℝ => c₁ + P * χ v) (P / 4) u' :=
          (((((hasDerivAt_id u').add_const 1).div_const 4).const_mul P).const_add c₁).congr_deriv
            (by ring)
        obtain ⟨h1, h2, -⟩ := hCs _ (hI (χ u') ⟨by simp only [χ]; linarith,
          by simp only [χ]; linarith [hu'I.2]⟩)
        rw [curveVelocity_congr hev, curveVelocity_comp (Φ := C) (k := fun v => c₁ + P * χ v)
          (h1.mdifferentiableAt (by simp)) hd,
          show P / 4 = (P / 4) • (1 : ℝ) by simp]
        exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero (by positivity) h2)
    rw [curveVelocity_comp (Φ := D) (k := fun v => v - 4 * ((⌊χ u⌋ : ℤ) : ℝ))
      (hDs.mdifferentiableAt (by simp)) ((hasDerivAt_id' u).sub_const _)]
    exact hvel
  · have hmem : ∀ u, c₁ + P * Int.fract (χ u) ∈ Ico c₁ c₂ := fun u =>
      ⟨by nlinarith [Int.fract_nonneg (χ u)], by
        have := Int.fract_lt_one (χ u)
        simp only [P] at hP ⊢
        nlinarith⟩
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1
      (mul_left_cancel₀ hP.ne' (add_left_cancel (hinj (hmem u) (hmem v) he')))
    refine ⟨-k, ?_⟩
    simp only [χ] at hk
    push_cast
    linarith
  · rcases hu.2.eq_or_lt with rfl | hlt
    · rw [hD3, show c₁ + P * (((3 : ℝ) + 1) / 4) = c₂ by simp only [P]; ring, hCc₂]
    · exact hDC u ⟨hu.1, hlt⟩

/-- **A smooth simple loop through the centre.** The path `x` runs in `N` between points near the
centre, and the function `τ` is below `m` at its start, above at its end and never `m` in `N` near
the centre. The loop has period `4`, passes the centre at `-1`, and between the times `i₀` and `i₂`
runs in `N` from the one side to the other. Outside these times it is near the centre. -/
theorem exists_levelLoop (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) (hq : IsLevelDisc h T q Q O R)
    {x : ℝ → M} {e₀ e₂ : ℝ} (he : e₀ < e₂) (hx : ContinuousOn x (Icc e₀ e₂))
    (hxt : ∀ u ∈ Icc e₀ e₂, h (x u) = T) (hxi : InjOn x (Icc e₀ e₂)) {N : Set M} (hN : IsOpen N)
    (hxN : ∀ u ∈ Icc e₀ e₂, x u ∈ N) {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hx₀ : x e₀ ∈ q '' closedBall 0 (r / 4)) (hx₂ : x e₂ ∈ q '' closedBall 0 (r / 4))
    {τ : M → ℝ} (hτ : Continuous τ) {m : ℝ} (hτ₀ : τ (x e₀) < m) (hτ₂ : m < τ (x e₂))
    (hτm : ∀ y ∈ N, y ∈ q '' closedBall 0 (r / 2) → τ y ≠ m) :
    ∃ (D : ℝ → M) (i₀ i₂ : ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ D ∧ Periodic D 4 ∧
      (∀ u, h (D u) = T) ∧ (∀ u, curveVelocity D u ≠ 0) ∧
      (∀ u v, D u = D v → ∃ k : ℤ, v = u + 4 * k) ∧ D (-1) = q 0 ∧
      -1 < i₀ ∧ i₀ < i₂ ∧ i₂ < 3 ∧ (∀ u ∈ Icc i₀ i₂, D u ∈ N) ∧
      (∀ u ∈ Icc (-1 : ℝ) i₀, D u ∈ q '' ball 0 (r / 2)) ∧
      (∀ u ∈ Icc i₂ 3, D u ∈ q '' ball 0 (r / 2)) ∧ τ (D i₀) < m ∧ m < τ (D i₂) := by
  obtain ⟨A, J, a, b, hA, hab, habJ, hAa, hAb, hAN⟩ :=
    exists_levelCurve_join hh hreg he hx hxt hxi hN hxN
  obtain ⟨ρ, v₁, v₂, hρ0, hρr, hv₁₂, hvI, hout, ⟨hv₁O, hv₁ρ, hd₁, hv₁τ⟩, hv₂O, hv₂ρ, hd₂, hv₂τ⟩ :=
    hA.exists_crossing_pair hq hab habJ hAN hr hrR (hAa ▸ hx₀) (hAb ▸ hx₂) hτ (hAa ▸ hτ₀)
      (hAb ▸ hτ₂) hτm
  obtain ⟨C, c₁, c₂, w₁, w₂, θ, κ, hcw₁, hw, hwc₂, hCs, hinj, hκ, hκR, hl, hr', hv₁w, hwv₂, hCA,
    hτw₁, hτw₂, hB₁, hB₂⟩ := hA.exists_opposite_ends hq hρ0 hρr hrR hv₁₂ (hvI.trans habJ) hout
      hv₁O hv₁ρ hd₁ hv₂O hv₂ρ hd₂ hτ hv₁τ hv₂τ
  obtain ⟨D, hDs, hper, hDt, hDv, hDinj, hDC⟩ :=
    exists_periodic_loop hq (by linarith) hκ hκR hCs hinj hl hr'
  have hP : 0 < c₂ - c₁ := by linarith
  set i₀ := -1 + 4 * ((w₁ - c₁) / (c₂ - c₁))
  set i₂ := -1 + 4 * ((w₂ - c₁) / (c₂ - c₁))
  set χ : ℝ → ℝ := fun u => c₁ + (c₂ - c₁) * ((u + 1) / 4)
  have hχ : χ i₀ = w₁ ∧ χ i₂ = w₂ := by
    constructor <;> simp only [χ, i₀, i₂] <;> field_simp <;> ring
  have hmono : StrictMono χ := fun u v huv => by
    simp only [χ]
    gcongr
  have hχ1 : χ (-1) = c₁ ∧ χ 3 = c₂ := by constructor <;> simp only [χ] <;> ring
  have hi : -1 < i₀ ∧ i₀ < i₂ ∧ i₂ < 3 :=
    ⟨hmono.lt_iff_lt.1 (by rw [hχ1.1, hχ.1]; exact hcw₁),
      hmono.lt_iff_lt.1 (by rw [hχ.1, hχ.2]; exact hw),
      hmono.lt_iff_lt.1 (by rw [hχ.2, hχ1.2]; exact hwc₂)⟩
  have hDχ : ∀ u ∈ Icc (-1 : ℝ) 3, D u = C (χ u) := hDC
  refine ⟨D, i₀, i₂, hDs, hper, hDt, hDv, hDinj, ?_, hi.1, hi.2.1, hi.2.2, fun u hu => ?_,
    fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · rw [hDχ (-1) ⟨le_rfl, by norm_num⟩, hχ1.1]
    simpa using hl 0 ⟨le_rfl, hκ.le⟩
  · have h1 := hχ.1 ▸ hmono.monotone hu.1
    have h2 := hχ.2 ▸ hmono.monotone hu.2
    rw [hDχ u ⟨by linarith [hu.1, hi.1], by linarith [hu.2, hi.2.2]⟩, hCA ⟨h1, h2⟩]
    exact hAN _ (hvI ⟨hv₁w.trans h1, h2.trans hwv₂⟩)
  · rw [hDχ u ⟨hu.1, by linarith [hu.2, hi.2.1, hi.2.2]⟩]
    exact hB₁ _ ⟨hχ1.1 ▸ hmono.monotone hu.1, hχ.1 ▸ hmono.monotone hu.2⟩
  · rw [hDχ u ⟨by linarith [hu.1, hi.1, hi.2.1], hu.2⟩]
    exact hB₂ _ ⟨hχ.2 ▸ hmono.monotone hu.1, hχ1.2 ▸ hmono.monotone hu.2⟩
  · rw [hDχ i₀ ⟨hi.1.le, by linarith [hi.2.1, hi.2.2]⟩, hχ.1, hCA ⟨le_rfl, hw.le⟩]
    exact hτw₁
  · rw [hDχ i₂ ⟨by linarith [hi.1, hi.2.1], hi.2.2.le⟩, hχ.2, hCA ⟨hw.le, le_rfl⟩]
    exact hτw₂

end Manifold3.SeifertIsotopy
