/-
Limits of the trajectories of regular data without reducible critical points.
-/
import Canon.Lemmas.MonopoleFloer.Stable.LinesBetween
import Canon.Lemmas.MonopoleFloer.Stable.PairLimits

/-!
# Limits of the trajectories of irreducible data

Let all critical points of a regular datum be irreducible.  Then its monopoles form an isolated
system.  The trajectories of one dimension between two classes have the same energy, so their points
at time zero subconverge up to gauge transformations to a point of a trajectory.  Its dimension is
smaller, or the trajectories converge uniformly in the time.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.isIsolatedSystem`: the isolated system.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isFlowLine_of_isTrajectory`:
  trajectories with a given start.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_subseq_isTrajectory`: **the limits**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The trivial change of the perturbation changes nothing. -/
theorem change_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : TameFamily D.isLocalFrameOn D.field E) : (D.change Q 0).perturbation = D.perturbation ∧
      (D.change Q 0).functional = D.functional ∧ (D.change Q 0).flow = D.flow := by
  have key (p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) (hp : p = D.perturbation)
      (hq : IsTame D.isLocalFrameOn D.field p) :
      (D.perturb hq).functional = D.functional ∧ (D.perturb hq).flow = D.flow := by
    subst hp
    exact ⟨rfl, rfl⟩
  have h : (D.change Q 0).perturbation = D.perturbation := by simp
  exact ⟨h, key _ h _⟩

/-- The functional at a gauge transform is determined by the flow there. -/
theorem functional_gaugeField_eq {x y : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (hy : IsSmoothField y) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    D.functional (gaugeField D.isLocalFrameOn D.field g y) = D.functional y +
      2 * Real.pi ^ 2 * (D.flow x (gaugeField D.isLocalFrameOn D.field g y) - D.flow x y) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h1 := flow_gaugeField hg hy
  have h2 := congrArg (Int.cast (R := ℝ)) (flow_add hx hy (isSmoothField_gaugeField hn hg hy))
  push_cast at h2
  linear_combination -h1 + 2 * Real.pi ^ 2 * h2

namespace IsRegular

variable (hD : D.IsRegular)

include hD

/-- All monopoles of an irreducible datum form an isolated system. -/
theorem isIsolatedSystem (hall : D.allowed = univ)
    {x : D.CriticalClass → MonopoleFloer.Field D.Slice}
    (hx : ∀ m : D.CriticalClass, m.IsRepresentedBy (x m)) (A : ℝ) : D.IsIsolatedSystem A x where
  isNondegenerate m := hD.isNondegenerate (hx m).isMonopole
  eq_of_gaugeField {m m' g} hg h := ((hx m).gaugeField hg).eq (h ▸ hx m')
  exists_tendsToField {m y} hy hf hA hl := by
    have h1 (s t : ℝ) : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Icc s t) y :=
      ⟨hy, fun r _ => hf r⟩
    have h2 : D.functional (x m) ≤ D.functional (y 0) := by
      refine le_of_tendsto (D.tendsto_functional (isSmoothField_slice hy) (hx m).isMonopole.smooth
        ((tendsToField_iff D.isLocalFrameOn (isSmoothField_slice hy)
          (hx m).isMonopole.smooth).1 hl)) ((eventually_ge_atTop 0).mono fun t ht => ?_)
      exact functional_le_of_isFlowOn ht (h1 0 t)
    obtain ⟨_, -, h3⟩ := hD.isMorse.exists_tendsToField_atBot D.contMDiff_field D.field_ne_zero
      D.isTame
    obtain ⟨z, hz, hz', -⟩ := h3 y 0 (4 * A) fun a ha => ⟨⟨h1 a 0, fun _ _ => trivial⟩,
      (integral_fieldNorm_sq_le ha (h1 a 0)).trans (by linarith [hA a])⟩
    obtain ⟨m', hm'⟩ := (hD.isGenerator hz (hall ▸ mem_univ z)).exists_isRepresentedBy
    obtain ⟨g, hg, rfl⟩ := (hx m').iff.1 hm'
    exact ⟨m', g, hg, hz'⟩
  one_le_flow {m m' g y} hg hy _ hne := by
    refine hD.flow_pos (hx m).isGenerator ((hx m').gaugeField hg).isGenerator hy ?_
    by_contra! h
    obtain ⟨t, ht⟩ := hne
    refine ht ((h t).trans (hy.tendsto_atBot.eq ?_).symm)
    exact ⟨fun v ε hε => .of_forall fun τ q => by simpa [h τ] using hε,
      fun v ε hε => .of_forall fun τ q => by simpa [h τ] using hε⟩

/-- **Trajectories between two classes** are flow lines from a given monopole to a gauge transform
of another one, up to gauge transformations. -/
theorem exists_isFlowLine_of_isTrajectory {a b : D.CriticalClass}
    {x y : MonopoleFloer.Field D.Slice} (hx : a.IsRepresentedBy x) (hy : b.IsRepresentedBy y)
    {γ : ℝ → BlownUp D.Slice}
    (hγ : IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ) :
    ∃ g ∈ gaugeGroup D.Slice, ∃ k ∈ gaugeGroup D.Slice, ∃ z,
      IsFlowLine D.isLocalFrameOn D.field D.perturbation x
        (gaugeField D.isLocalFrameOn D.field k y) z ∧
      (∀ t, γ t = (blowUp D.frame (z t)).gauge D.isLocalFrameOn D.field g) ∧
      ∀ n : ℕ, HasDimension D.isLocalFrameOn D.field D.perturbation γ n ↔
        n = D.flow x (gaugeField D.isLocalFrameOn D.field k y) := by
  obtain ⟨p, p', w, hp, hp', hw, rfl⟩ := isTrajectory_iff.1 hγ
  obtain ⟨g, hg, rfl⟩ := hp.iff.1 hx
  obtain ⟨k, hk, h2⟩ := hy.iff.1 (hp'.gaugeField hg)
  have h1 := hw.gaugeField D.contMDiff_field D.field_ne_zero D.isTame hp.isMonopole.smooth
    hp'.isMonopole.smooth hg
  have h3 := D.flow_gaugeField_gaugeField hg hp.isMonopole.smooth hp'.isMonopole.smooth
  rw [h2] at h1 h3
  refine ⟨_, inv_mem_gaugeGroup hg, k, hk, _, h1, fun t => ?_, fun n => ?_⟩
  · rw [blowUp_gaugeField D.field_ne_zero hg, gauge_inv_gauge D.field_ne_zero hg]
  · rw [hD.hasDimension_iff hp.isGenerator hp'.isGenerator hw, h3]

/-- **The energy** of the trajectories of one dimension between two classes is bounded. -/
theorem exists_integral_gradient_le (a b : D.CriticalClass) (d : ℕ) : ∃ A, ∀ γ,
    IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ →
    HasDimension D.isLocalFrameOn D.field D.perturbation γ d → ∀ s t, ∫ τ in s..t,
      fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field D.perturbation (γ τ).blowDown) ^ 2 ≤
        A := by
  obtain ⟨x, hx⟩ := a.exists_isRepresentedBy
  obtain ⟨y, hy⟩ := b.exists_isRepresentedBy
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  refine ⟨max (4 * (D.functional x - (D.functional y + 2 * Real.pi ^ 2 * (d - D.flow x y)))) 0,
    fun γ hγ hd s t => ?_⟩
  obtain ⟨g, hg, k, hk, z, hz, hγz, hγd⟩ := hD.exists_isFlowLine_of_isTrajectory hx hy hγ
  have h1 := functional_gaugeField_eq hx.isMonopole.smooth hy.isMonopole.smooth hk
  rw [← (hγd d).1 hd] at h1
  have hzs := isSmoothField_slice hz.smooth
  have h2 (τ : ℝ) : fieldNorm D.frame 0 (gradient D.isLocalFrameOn D.field D.perturbation
      (γ τ).blowDown) = fieldNorm D.frame 0
        (gradient D.isLocalFrameOn D.field D.perturbation (z τ)) := by
    rw [hγz, blowDown_gauge, blowDown_blowUp D.isLocalFrameOn (hzs τ) (hz.spinor_ne_zero
      D.contMDiff_field D.field_ne_zero D.isTame hx.isMonopole.spinor_ne_zero τ),
      gradient_gaugeField D.isTame D.field_ne_zero hn hg (hzs τ),
      fieldNorm_zero_turnField D.field_ne_zero hg]
  simp only [h2]
  rcases le_total s t with hst | hst
  · refine le_trans ?_ (le_max_left _ _)
    have h3 := integral_gradient_le hx.isMonopole.smooth
      (isSmoothField_gaugeField (he := D.isLocalFrameOn) hn hk hy.isMonopole.smooth) hz hst
    rw [h1] at h3
    exact_mod_cast h3
  · refine le_trans ?_ (le_max_right _ _)
    rw [intervalIntegral.integral_symm, neg_nonpos]
    exact intervalIntegral.integral_nonneg hst fun τ _ => sq_nonneg _

/-- **Limits of trajectories** of one dimension between two classes. -/
theorem exists_subseq_isTrajectory (hall : D.allowed = univ) {a b : D.CriticalClass}
    {γ : ℕ → ℝ → BlownUp D.Slice}
    (hγ : ∀ n, IsTrajectory D.isLocalFrameOn D.field D.perturbation a b (γ n)) {d : ℕ}
    (hd : ∀ n, HasDimension D.isLocalFrameOn D.field D.perturbation (γ n) d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∃ L, ∀ n t, |rate D.isLocalFrameOn D.field D.perturbation (γ (φ n) t)| ≤ L) ∧
      ∃ (a' b' : D.CriticalClass) (γ₀ : ℝ → BlownUp D.Slice),
      IsTrajectory D.isLocalFrameOn D.field D.perturbation a' b' γ₀ ∧
      (∃ k : ℕ → D.Slice → ℂ, (∀ n, k n ∈ gaugeGroup D.Slice) ∧ TendsToPair D.frame
        (fun n => (γ (φ n) 0).gauge D.isLocalFrameOn D.field (k n)) (γ₀ 0)) ∧
      ∃ d' ≤ d, HasDimension D.isLocalFrameOn D.field D.perturbation γ₀ d' ∧ (d' = d →
        a' = a ∧ b' = b ∧
          MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun n => γ (φ n)) γ₀) := by
  have := hD.finite_criticalClass
  choose x hx using fun m : D.CriticalClass => m.exists_isRepresentedBy
  choose g hg k hk z hz hγz hγd using fun n => hD.exists_isFlowLine_of_isTrajectory (hx a) (hx b)
    (hγ n)
  replace hγd (n : ℕ) := (hγd n d).1 (hd n)
  obtain ⟨Q, -⟩ := D.isTame.exists_tameFamily
  obtain ⟨h2, h3, h4⟩ := D.change_zero Q
  have h5 (n : ℕ) := functional_gaugeField_eq (hx a).isMonopole.smooth (hx b).isMonopole.smooth
    (hk n)
  simp only [← hγd] at h5
  obtain ⟨φ, hφ, ⟨L, hL⟩, m₀, m₁, g₀, g₁, w, hg₀, hg₁, hw, ⟨l, hl, hlim⟩, h⟩ :=
    (hD.isIsolatedSystem hall hx (D.functional (x a) - (D.functional (x b) + 2 * Real.pi ^ 2 *
      (d - D.flow (x a) (x b))))).exists_tendsToPair (Q := Q) (ε := fun _ => 0) tendsto_const_nhds
      (x' := fun _ => x) (fun _ m => h2.symm ▸ (hx m).isMonopole)
      (fun m k => by simp [fieldNorm_zero_right]) hk (fun n => h2.symm ▸ hz n)
      fun n => by rw [h3, h5]; push_cast; linarith
  have hx₀ := (hx m₀).gaugeField hg₀
  have hx₁ := (hx m₁).gaugeField hg₁
  obtain ⟨d', hd'⟩ := Int.eq_ofNat_of_zero_le
    (hD.flow_nonneg hx₀.isGenerator hx₁.isGenerator hw)
  simp only [h4, ← hγd, hd'] at h
  refine ⟨φ, hφ, ⟨L, fun n t => ?_⟩, m₀, m₁, fun t => blowUp D.frame (w t),
    isTrajectory_iff.2 ⟨_, _, w, hx₀, hx₁, hw, rfl⟩, ⟨fun n y => (g (φ n) y)⁻¹ * l n y, fun n =>
      mul_mem_gaugeGroup (inv_mem_gaugeGroup (hg _)) (hl n), ?_⟩, d', by exact_mod_cast (h 0).1,
        (hD.hasDimension_iff hx₀.isGenerator hx₁.isGenerator hw).2 hd'.symm, fun h6 => ?_⟩
  · rw [hγz, rate_gauge D.contMDiff_field D.field_ne_zero D.isTame (hg _)]
    exacts [hL n t, (isConfiguration_blowUp D.isLocalFrameOn (isSmoothField_slice (hz _).smooth t)
      ((hz _).spinor_ne_zero D.contMDiff_field D.field_ne_zero D.isTame
        (hx a).isMonopole.spinor_ne_zero t)).1.1]
  · simpa only [← gauge_gauge_point D.field_ne_zero (hl _) (inv_mem_gaugeGroup (hg _)), hγz,
      gauge_inv_gauge D.field_ne_zero (hg _)] using hlim
  · obtain ⟨h7, h8, h9⟩ := (h 0).2 (by exact_mod_cast h6.ge)
    refine ⟨h7, h8, ?_⟩
    have h10 := h9.gauge D.field_ne_zero fun n => hg (φ n)
    simpa only [← hγz] using h10

/-- **The rates** of the trajectories of one dimension between two classes are bounded. -/
theorem exists_abs_rate_le (hall : D.allowed = univ) (a b : D.CriticalClass) (d : ℕ) : ∃ L, ∀ γ,
    IsTrajectory D.isLocalFrameOn D.field D.perturbation a b γ →
    HasDimension D.isLocalFrameOn D.field D.perturbation γ d →
      ∀ t, |rate D.isLocalFrameOn D.field D.perturbation (γ t)| ≤ L := by
  by_contra! h
  choose γ hγ hd t ht using fun n : ℕ => h n
  obtain ⟨φ, hφ, ⟨L, hL⟩, -⟩ := hD.exists_subseq_isTrajectory hall hγ hd
  obtain ⟨N, hN⟩ := exists_nat_gt L
  have h1 : (N : ℝ) ≤ φ N := by exact_mod_cast hφ.id_le N
  linarith [hL N (t (φ N)), ht (φ N)]

end IsRegular

end FurtherProofs.MonopoleKnot.SliceDatum
