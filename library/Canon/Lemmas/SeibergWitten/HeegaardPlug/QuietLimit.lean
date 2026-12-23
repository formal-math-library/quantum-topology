/-
Limits of solutions whose energy tends to zero.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreMean
import Canon.Lemmas.EmbeddedContact.ThickCurve.Invariant
import Canon.Lemmas.EmbeddedContact.ThickCurve.InvariantOrder
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurves
import Canon.Lemmas.SeibergWitten.LargeField.TimeForm
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord

/-!
# Limits without energy

Near a point where the fields of a sequence of solutions become steady, let the zeros of the spinors
tend to a holomorphic curve.  If the energies tend to zero there, then the curve does not move with
the time.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.exists_integral_abs_boxForm_le`: the two-form of the
  zeros in the direction of the time.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.eventually_eq_of_energy`: **limits without
  energy** do not move.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The derivative of coordinates in which the time is a part of a variable. -/
theorem boxDeriv_eq_of_raise {Φ : ℂ × ℂ → ℝ × M} {p x : ℂ × ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ p)
    (h : ∀ t : ℝ, Φ (p + t • x) = raise t (Φ p)) : boxDeriv Φ p x = (1, 0) := by
  refine Prod.ext ?_ ?_
  · have h1 := (mdifferentiableAt_iff_differentiableAt.1 hΦ.fst).hasFDerivAt.hasLineDerivAt x
    refine HasDerivAt.unique (f := fun t : ℝ => (Φ (p + t • x)).1) h1 ?_
    simp only [h]
    exact (hasDerivAt_id (0 : ℝ)).const_add _
  · have h1 : HasFDerivAt (fun t : ℝ => p + t • x) ((1 : ℝ →L[ℝ] ℝ).smulRight x) 0 :=
      ((1 : ℝ →L[ℝ] ℝ).smulRight x).hasFDerivAt.const_add p
    have h2 := mfderiv_comp_of_eq (x := (0 : ℝ)) (f := fun t : ℝ => p + t • x) hΦ.snd
      h1.hasMFDerivAt.mdifferentiableAt (by simp)
    have h3 : (fun q => (Φ q).2) ∘ (fun t : ℝ => p + t • x) = fun _ => (Φ p).2 :=
      funext fun t => (congrArg Prod.snd (h t) : (Φ (p + t • x)).2 = _)
    rw [h3, mfderiv_const] at h2
    have h4 (y : ℂ × ℂ) (hy : y = p) (h5 : (0 : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) y x) :
        mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) p x = (0 : EuclideanSpace ℝ (Fin 3)) := by
      rw [← hy]
      exact h5.symm
    refine h4 (p + (0 : ℝ) • x) (by simp) ((DFunLike.congr_fun h2 (1 : ℝ)).trans ?_)
    rw [h1.hasMFDerivAt.mfderiv]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 3) (fun q => (Φ q).2) (p + (0 : ℝ) • x)) (one_smul ℝ x)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

namespace PathSequence

variable {P : PathSequence o} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℂ × S → ℝ × M}
  {N : ℂ → S → ℕ∞} {q : ℂ × S} {κ : OpenPartialHomeomorph S ℂ} {D : ℝ}

omit [T2Space M] in
/-- The energy of late paths moved in the time, for the frame to which the frames tend. -/
theorem IsSteadyOn.eventually_energy_le {N : ℕ} {O : Set M} (hO : P.IsSteadyOn D N O)
    {v : M → Fin 3 → ℝ} (hvO : ∀ y ∈ O, v y = (P.field N).field y) {x : M} (hx : x ∈ O)
    {U : Set M} (hU : O ⊆ U) (a : ℝ) : ∀ᶠ n in atTop,
      (∫ t in (-1)..1, ∫ y in O, (‖imQ fun k => deriv (fun s => (P.path n (s + a)).1 y k) t‖ ^ 2 +
        P.strength n * ‖deriv (fun s => (P.path n (s + a)).2 y) t‖ ^ 2)
          ∂frameVolume (P.field N).frame) / P.strength n ≤
            P.energy n (-(|a| + 1)) (|a| + 1) U := by
  filter_upwards [hO.isPathOn 1, eventually_ge_atTop N, P.tendsto_strength.eventually_ge_atTop 0]
    with n h1 hN hr
  have hE := continuous_energyDensity (r := P.strength n) (h1.isPathAt 0 (by simp) x hx).smooth
  have hE0 (p : ℝ × M) : 0 ≤ ‖imQ fun k => deriv (fun s => (P.path n s).1 p.2 k) p.1‖ ^ 2 +
      P.strength n * ‖deriv (fun s => (P.path n s).2 p.2) p.1‖ ^ 2 := by positivity
  have h2 := abs_le.1 (le_refl |a|)
  rw [integral_energy_comp_add_const, energy]
  refine div_le_div_of_nonneg_right ?_ hr
  refine le_trans ?_ (integral_le_integral_of_subset (he := (P.field n).isFrame) hE hE0 hU le_rfl
    (by positivity))
  rw [(hO.isSameOn hvO hN).restrict_eq subset_rfl]
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (ae_of_all _ fun t => integral_nonneg fun y => hE0 (t, y))
    ((continuous_setIntegral_frameVolume (P.field N).isFrame O ⟨_, hE⟩).intervalIntegrable _ _)

/-- **The two-form of the zeros** in the direction of the time. -/
theorem exists_integral_abs_boxForm_le (hΦ : P.IsBoxAt Φ q)
    (hΦt : ∀ (ζ : ℂ) (p : S) (t : ℝ), Φ (ζ + t * I, p) = raise t (Φ (ζ, p)))
    (hs : P.IsSteadyAt D (Φ q).2) (hb : P.IsBoundedAt (Φ q).2)
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ κ.source) {U : Set M}
    (hU : U ∈ 𝓝 (Φ q).2) : ∃ W, IsOpen W ∧ (q.1, κ q.2) ∈ W ∧ ∃ C, ∀ᶠ n in atTop,
      IntegrableOn (boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n)) W ∧
      ∫ p in W, |boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n) p ![(1, 0), (I, 0)]| ≤
        C * √(P.energy n (-(|(Φ q).1| + 1)) (|(Φ q).1| + 1) U) := by
  set t := (Φ q).1 with ht
  obtain ⟨U', hU', C₀, hC₀⟩ := hb (|t| + 1)
  obtain ⟨N, O, v, V, hO, hqO, hOU, hv, hv1, hvO, hV, hqV, -, hVO, hB⟩ :=
    hs.exists_unit_box hΦ hκ hq (inter_mem hU hU')
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.1 (hV.mem_nhds hqV)
  have hcl : closure (ball (q.1, κ q.2) ρ) = closedBall (q.1, κ q.2) ρ := closure_ball _ hρ.ne'
  have hx (p) (hp : p ∈ ball (q.1, κ q.2) ρ) :
      boxDeriv (raise (-t) ∘ fun x => Φ (x.1, κ.symm x.2)) p (I, 0) = (1, 0) := by
    rw [EmbeddedContact.boxDeriv_raise]
    refine boxDeriv_eq_of_raise ((hB.contMDiffOn.contMDiffAt (hV.mem_nhds
      (hρV (ball_subset_closedBall hp)))).mdifferentiableAt (by simp)) fun s => ?_
    simpa using hΦt p.1 (κ.symm p.2) s
  obtain ⟨C, hC, h1⟩ := LargeField.exists_integral_abs_boxForm_le (he := (P.field N).isFrame)
    (P.contMDiff_direction_field N) (P.direction_field_self N) hv hv1
    (contMDiff_const (c := (0 : Fin 3 → ℝ))) hO.isOpen hV (hB.raise (-t)) (W := ball (q.1, κ q.2) ρ)
    (fun x hx => by
      have h2 : |(Φ (x.1, κ.symm x.2)).1 - t| < 1 := (hVO hx).1
      exact ⟨abs_lt.1 h2, (hVO hx).2⟩) isOpen_ball (hcl ▸ isCompact_closedBall _ _)
    (hcl ▸ hρV) (max 0 (max D C₀)) (isNearlyStandard_smul_id (le_max_left _ _) _) hx (1, 0)
  refine ⟨_, isOpen_ball, mem_ball_self hρ, C, ?_⟩
  filter_upwards [P.tendsto_strength.eventually_ge_atTop C, hC₀, hO.isPathOn (|t| + 1),
    eventually_ge_atTop N, hO.eventually_exists_isWindingForm hv hv1 hvO hqO,
    hO.eventually_mass_le hqO, hO.eventually_energy_le hvO hqO (hOU.trans inter_subset_left) t]
    with n hn hn0 hnO hN ⟨τ, hτ, hτO⟩ hm hE
  have hr : 0 ≤ P.strength n := hC.le.trans hn
  have hs := hO.isSameOn hvO hN
  have hzO := hs.isPathOn subset_rfl hnO
  have hz := (hzO.isPathAt 0 (by simp; positivity) _ hqO).smooth
  have h2 : LargeField.mass (P.field N).isFrame (fun x => (P.field N).vector (P.direction x) x) v
      (P.strength n) (fun s => P.path n (s + t)) 1 O ≤ max 0 (max D C₀) := by
    refine (mass_comp_add_const_le (P.contMDiff_direction_field N) hv hz hr le_rfl
      zero_le_one).trans ?_
    rw [← hs.mass_eq subset_rfl]
    exact ((hm _ _ _ _ (hOU.trans inter_subset_right) le_rfl (by positivity)).trans hn0).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨h3, h4⟩ := h1 (P.strength n) hn _ _
    ((hzO.comp_add_const (a := t) hr le_rfl one_pos).mono hr ((le_max_left _ _).trans
      (le_max_right _ _)) subset_rfl le_rfl one_pos) (hτ.comp_raise t) h2
  have h5 : boxForm (raise (-t) ∘ fun x => Φ (x.1, κ.symm x.2)) (fun p => τ (raise t p)) =
      boxForm (fun x => Φ (x.1, κ.symm x.2)) τ :=
    (boxForm_raise _ _ _).trans (by simp [raise])
  have h6 : EqOn (boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n))
      (boxForm (fun x => Φ (x.1, κ.symm x.2)) τ) (ball (q.1, κ q.2) ρ) := fun x hx => by
    rw [boxForm, boxForm, hτO _ (hVO (hρV (ball_subset_closedBall hx))).2]
  rw [h5] at h3 h4
  refine ⟨h3.congr_fun h6.symm measurableSet_ball, ?_⟩
  refine Eq.trans_le ?_ (h4.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) hC.le))
  refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
  rw [h6 hx, form_swap, abs_neg]

/-- **Limits without energy** do not move. -/
theorem TendstoAt.eventually_eq_of_energy (h : P.TendstoAt Φ N q) (hΦ : P.IsBoxAt Φ q)
    (hΦt : ∀ (ζ : ℂ) (p : S) (t : ℝ), Φ (ζ + t * I, p) = raise t (Φ (ζ, p)))
    (hs : P.IsSteadyAt D (Φ q).2) (hb : P.IsBoundedAt (Φ q).2) {U : Set M} (hU : U ∈ 𝓝 (Φ q).2)
    (hE : ∀ S, Tendsto (fun n => P.energy n (-S) S U) atTop (𝓝 0)) :
    ∀ᶠ x in 𝓝 q, N x.1 x.2 ≠ ⊤ ∧ N x.1 x.2 = N q.1 x.2 := by
  obtain ⟨κ, hκ, hq, W, f, hW, hqW, -, hf, hN⟩ := h
  obtain ⟨W', hW', hqW', C, h1⟩ := exists_integral_abs_boxForm_le hΦ hΦt hs hb hκ hq hU
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h1
  have h2 (n : ℕ) := hn₀ (n + n₀) (by simp)
  have h3 := ((hf.mono inter_subset_left).comp_add_nat n₀).eventually_iff (hW.inter hW')
    (fun n => (h2 n).1.mono_set inter_subset_right) ?_ ⟨hqW, hqW'⟩
  · have h4 := eventually_analyticOrderAt_eq (hf.analyticOnNhd _ hqW) (hf.frequently_ne _ hqW) h3
    have h5 : ContinuousAt κ q.2 := κ.continuousAt hq
    have h6 : Tendsto (fun x : ℂ × S => (x.1, κ x.2)) (𝓝 q) (𝓝 (q.1, κ q.2)) :=
      continuousAt_fst.prodMk (h5.comp continuousAt_snd)
    have h7 : Tendsto (fun x : ℂ × S => (q.1, κ x.2)) (𝓝 q) (𝓝 (q.1, κ q.2)) :=
      continuousAt_const.prodMk (h5.comp continuousAt_snd)
    filter_upwards [h6.eventually (h4.and (hW.mem_nhds hqW)), h7.eventually_mem (hW.mem_nhds hqW),
      continuousAt_snd.eventually_mem (κ.open_source.mem_nhds hq)] with x ⟨h8, h9⟩ h10 h11
    rw [← κ.left_inv h11, hN _ h9, hN (q.1, κ x.2) h10]
    exact h8
  · have h4 : Tendsto (fun n => C * √(P.energy (n + n₀) (-(|(Φ q).1| + 1)) (|(Φ q).1| + 1) U)) atTop
        (𝓝 0) := by
      have h5 := ((hE (|(Φ q).1| + 1)).comp (tendsto_add_atTop_nat n₀)).sqrt.const_mul C
      rwa [Real.sqrt_zero, mul_zero] at h5
    refine squeeze_zero (fun n => integral_nonneg fun p => abs_nonneg _) (fun n => ?_) h4
    exact (setIntegral_mono_set ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ
      ![(1, 0), (I, 0)]).integrable_comp (h2 n).1).abs (ae_of_all _ fun p => abs_nonneg _)
        inter_subset_right.eventuallyLE).trans (h2 n).2

end PathSequence

end SeibergWitten.HeegaardPlug
