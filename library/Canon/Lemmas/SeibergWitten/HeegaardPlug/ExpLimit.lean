/-
Functions on a strip that tend exponentially to functions of the second coordinate.
-/
import Canon.Lemmas.Analysis.DerivBound
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.SeibergWitten.VortexSurface.SteadyEnds

/-!
# Exponential limits at the ends of a strip

At one end of the strip `ℝ × I` a function tends to a function of the second coordinate,
exponentially and with all derivatives. Then the same is true for all smooth functions of it, and of
its derivatives.

## Main definitions

* `SeibergWitten.HeegaardPlug.HasExpLimit`: the limit of a function at an end of the strip.

## Main results

* `SeibergWitten.HeegaardPlug.HasExpLimit.of_tendsto`,
  `SeibergWitten.HeegaardPlug.HasExpLimit.exists_limit`: it is enough that the velocity decays.
* `SeibergWitten.HeegaardPlug.HasExpLimit.comp`,
  `SeibergWitten.HeegaardPlug.HasExpLimit.derivBoundOn_comp`: smooth functions.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {κ ε : ℝ} {I J : Set ℝ} {u u₀ : ℝ × ℝ → F} {v v₀ : ℝ × ℝ → G}

/-- The half over `J` of a strip, at the end `ε`. -/
def endStrip (ε : ℝ) (J : Set ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ ε * x.1 ∧ x.2 ∈ J}

/-- At one end of the strip the function `u` tends to `u₀`, which depends on the second coordinate
only, like `exp (-κ |s|)`, with all derivatives, uniformly for the second coordinates in `J`. -/
structure HasExpLimit (κ ε : ℝ) (I J : Set ℝ) (u u₀ : ℝ × ℝ → F) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u (univ ×ˢ I)
  contDiffOn_limit : ContDiffOn ℝ ∞ u₀ (univ ×ˢ I)
  limit_eq (s : ℝ) (x : ℝ × ℝ) : u₀ (x + (s, 0)) = u₀ x
  derivBoundOn (N : ℕ) : DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) (u - u₀)
    (endStrip ε J)

/-- A function whose velocity decays has a limit at the end of the strip. -/
private theorem exists_norm_sub_le_exp [CompleteSpace F] (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1)
    (hI : IsOpen I) (hu : ContDiffOn ℝ ∞ u (univ ×ˢ I))
    (h : DerivBoundOn 0 (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0))
      (endStrip ε I)) :
    ∃ (L : ℝ → F) (C : ℝ), ∀ s ≥ 0, ∀ t ∈ I, ‖u (ε * s, t) - L t‖ ≤ C * Real.exp (-(κ * s)) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h1 (s : ℝ) {t : ℝ} (ht : t ∈ I) : HasDerivAt (fun s => u (ε * s, t))
      (ε • fderiv ℝ u (ε * s, t) (1, 0)) s := by
    have h2 : HasDerivAt (fun s => u (ε * s, t)) (fderiv ℝ u (ε * s, t) (ε * 1, 0)) s :=
      ((hu.contDiffAt ((isOpen_univ.prod hI).mem_nhds (x := (ε * s, t))
        ⟨mem_univ _, ht⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
          (((hasDerivAt_id s).const_mul ε).prodMk (hasDerivAt_const s t))
    rw [← map_smul]
    simpa using h2
  have h3 {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ I) :
      ‖deriv (fun s => u (ε * s, t)) s‖ ≤ C * Real.exp (-(κ * s)) := by
    rw [(h1 s ht).deriv, norm_smul, show ‖ε‖ = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
    refine (hC (ε * s, t) ⟨by rwa [← mul_assoc, hεε, one_mul], ht⟩).trans_eq ?_
    rw [← mul_assoc ε, hεε, one_mul]
  refine ⟨fun t => limUnder atTop fun s => u (ε * s, t), C / κ, fun s hs t ht => ?_⟩
  have h4 := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun s _ => (h1 s ht).differentiableAt.hasDerivAt)
    (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hκ) 0).const_mul C).mono'
      (aestronglyMeasurable_deriv _ _) ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
        rw [neg_mul]
        exact h3 (le_of_lt hs) ht))
  exact VortexSurface.norm_le_of_norm_deriv_le_exp hκ
    (fun s => (h1 s ht).differentiableAt.sub_const _)
    (fun s hs => by simpa only [deriv_sub_const] using h3 hs ht)
    (tendsto_sub_nhds_zero_iff.2 h4) hs

/-- If the velocity decays with all derivatives, then so does that of the derivative. -/
private theorem derivBoundOn_velocity_fderiv (hI : IsOpen I) (hu : ContDiffOn ℝ ∞ u (univ ×ˢ I))
    (h : ∀ N, DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0))
      (endStrip ε I)) (N : ℕ) : DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1))))
        (fun x => fderiv ℝ (fderiv ℝ u) x (1, 0)) (endStrip ε I) := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ I) := isOpen_univ.prod hI
  refine (h (N + 1)).fderiv.congr_eventuallyEq fun x hx => ?_
  filter_upwards [hO.mem_nhds ⟨mem_univ _, hx.2⟩] with y hy
  have h2 := hu.contDiffAt (hO.mem_nhds hy)
  have h3 := ((hu.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt
    (hO.mem_nhds hy)).differentiableAt (by simp)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [(h3.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simpa using h2.isSymmSndFDerivAt
    (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞)))) (1, 0) v

/-- **Tails**: if the velocity decays with all derivatives and the function tends to zero, then it
decays with all derivatives. -/
private theorem derivBoundOn_of_tendsto (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (hI : IsOpen I) (N : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : ℝ × ℝ → F},
    ContDiffOn ℝ ∞ u (univ ×ˢ I) →
    (∀ N, DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0))
      (endStrip ε I)) → (∀ t ∈ I, Tendsto (fun s => u (ε * s, t)) atTop (𝓝 0)) →
    DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) u (endStrip ε I) := by
  have hlim (C : ℝ) : Tendsto (fun s => C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hO : IsOpen ((univ : Set ℝ) ×ˢ I) := isOpen_univ.prod hI
  have h0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : ℝ × ℝ → F}
      (hu : ContDiffOn ℝ ∞ u (univ ×ˢ I)) (h : DerivBoundOn 0
        (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0)) (endStrip ε I))
      (h' : ∀ t ∈ I, Tendsto (fun s => u (ε * s, t)) atTop (𝓝 0)) :
      ∃ C, ∀ x ∈ endStrip ε I, ‖u x‖ ≤ C * Real.exp (-(κ * (ε * x.1))) := by
    obtain ⟨L, C, hC⟩ := exists_norm_sub_le_exp hκ hε hI hu h
    refine ⟨C, fun x hx => ?_⟩
    have h1 : L x.2 = 0 := tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop 0).mono fun s hs =>
        hC s hs _ hx.2) (hlim C))) (h' _ hx.2)
    have h2 := hC (ε * x.1) hx.1 x.2 hx.2
    rwa [← mul_assoc, hεε, one_mul, h1, sub_zero] at h2
  induction N with
  | zero => exact fun hu h h' => .of_norm_le (h0 hu (h 0) h')
  | succ N ih =>
    intro F _ _ _ u hu h h'
    have hu' := hu.fderiv_of_isOpen hO (m := ∞) (by simp)
    have h1 := derivBoundOn_velocity_fderiv hI hu h
    refine .of_fderiv (h0 hu (h 0) h') (ih hu' h1 ?_)
    obtain ⟨L, C, hC⟩ := exists_norm_sub_le_exp hκ hε hI hu' (h1 0)
    obtain ⟨C', hC'⟩ := (h 0).exists_norm_le
    have h2 (t : ℝ) (ht : t ∈ I) : Tendsto (fun s => fderiv ℝ u (ε * s, t)) atTop (𝓝 (L t)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
        ((eventually_ge_atTop 0).mono fun s hs => hC s hs _ ht) (hlim C))
    have h3 : TendstoUniformlyOn (fun s t => fderiv ℝ u (ε * s, t) (0, 1)) (fun t => L t (0, 1))
        atTop I := by
      refine Metric.tendstoUniformlyOn_iff.2 fun r hr => ?_
      filter_upwards [(hlim C).eventually_lt_const hr, eventually_ge_atTop 0] with s hs hs0 t ht
      rw [dist_comm, dist_eq_norm, ← sub_apply]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans_lt hs
      simpa using hC s hs0 t ht
    have h4 (t : ℝ) (ht : t ∈ I) : L t = 0 := by
      have h5 : L t (0, 1) = 0 := (hasDerivAt_of_tendstoUniformlyOn hI h3
        (f := fun s t => u (ε * s, t)) (g := 0) (.of_forall fun s t ht => ?_) h' ht).unique
          (hasDerivAt_const t 0)
      · have h6 : L t (1, 0) = 0 := by
          refine tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ F (1, 0)).continuous.tendsto
            _).comp (h2 t ht)) ?_
          refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s hs => ?_) (hlim C')
          have h7 := hC' (ε * s, t) ⟨by rwa [← mul_assoc, hεε, one_mul], ht⟩
          rwa [← mul_assoc ε, hεε, one_mul] at h7
        refine ContinuousLinearMap.ext fun v => ?_
        rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by simp, map_add, map_smul, map_smul, h5, h6]
        simp
      · exact ((hu.contDiffAt (hO.mem_nhds (x := (ε * s, t)) ⟨mem_univ _, ht⟩)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt t
            ((hasDerivAt_const t (ε * s)).prodMk (hasDerivAt_id t))
    exact fun t ht => h4 t ht ▸ h2 t ht

/-- The limit is smooth if the velocity decays with all derivatives. -/
private theorem contDiffOn_of_tendsto (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) (hI : IsOpen I)
    (N : ℕ) : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {u : ℝ × ℝ → F}, ContDiffOn ℝ ∞ u (univ ×ˢ I) →
    (∀ N, DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0))
      (endStrip ε I)) → ∀ L : ℝ → F, (∀ t ∈ I, Tendsto (fun s => u (ε * s, t)) atTop (𝓝 (L t))) →
    ContDiffOn ℝ N L I := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ I) := isOpen_univ.prod hI
  have h0 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {u : ℝ × ℝ → F}
      (hu : ContDiffOn ℝ ∞ u (univ ×ˢ I)) (h : DerivBoundOn 0
        (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0)) (endStrip ε I)) :
      ∃ L, TendstoUniformlyOn (fun s t => u (ε * s, t)) L atTop I := by
    obtain ⟨L, C, hC⟩ := exists_norm_sub_le_exp hκ hε hI hu h
    have hlim : Tendsto (fun s => C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul C
    refine ⟨L, Metric.tendstoUniformlyOn_iff.2 fun r hr => ?_⟩
    filter_upwards [hlim.eventually_lt_const hr, eventually_ge_atTop 0] with s hs hs0 t ht
    rw [dist_comm, dist_eq_norm]
    exact (hC s hs0 t ht).trans_lt hs
  have h1 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ × ℝ → F}
      (hu : ContDiffOn ℝ ∞ u (univ ×ˢ I)) (s : ℝ) {t : ℝ} (ht : t ∈ I) :
      HasDerivAt (fun t => u (ε * s, t)) (fderiv ℝ u (ε * s, t) (0, 1)) t :=
    ((hu.contDiffAt (hO.mem_nhds (x := (ε * s, t)) ⟨mem_univ _, ht⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (ε * s)).prodMk (hasDerivAt_id t))
  induction N with
  | zero =>
    intro F _ _ _ u hu h L hL
    obtain ⟨L', hL'⟩ := h0 hu (h 0)
    refine contDiffOn_zero.2 ((hL'.continuousOn (.of_forall fun s t ht =>
      (h1 hu s ht).continuousAt.continuousWithinAt)).congr fun t ht => ?_)
    exact tendsto_nhds_unique (hL t ht) (hL'.tendsto_at ht)
  | succ N ih =>
    intro F _ _ _ u hu h L hL
    have hu' := hu.fderiv_of_isOpen hO (m := ∞) (by simp)
    have h2 := derivBoundOn_velocity_fderiv hI hu h
    obtain ⟨L', hL'⟩ := h0 hu' (h2 0)
    have h3 : TendstoUniformlyOn (fun s t => fderiv ℝ u (ε * s, t) (0, 1)) (fun t => L' t (0, 1))
        atTop I := (ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).uniformContinuous
          |>.comp_tendstoUniformlyOn hL'
    have h4 (t : ℝ) (ht : t ∈ I) : HasDerivAt L (L' t (0, 1)) t :=
      hasDerivAt_of_tendstoUniformlyOn hI h3 (.of_forall fun s t ht => h1 hu s ht) hL ht
    push_cast
    refine (contDiffOn_succ_iff_deriv_of_isOpen hI).2 ⟨fun t ht =>
      (h4 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact ((ih hu' h2 L' fun t ht => hL'.tendsto_at ht).clm_apply contDiffOn_const).congr
      fun t ht => (h4 t ht).deriv

namespace HasExpLimit

/-- The half strip lies in the strip. -/
theorem endStrip_subset (hJI : J ⊆ I) : endStrip ε J ⊆ univ ×ˢ I :=
  fun _ hx => ⟨mem_univ _, hJI hx.2⟩

/-- Functions with a limit tend to it uniformly. -/
theorem tendsto_sub (h : HasExpLimit κ ε I J u u₀) (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun x : ℝ × ℝ => u (ε * x.1, x.2) - u₀ (0, x.2)) (atTop ×ˢ 𝓟 J) (𝓝 0) := by
  obtain ⟨C, hC⟩ := (h.derivBoundOn 0).exists_norm_le
  have hεε (s : ℝ) : ε * (ε * s) = s := by rcases hε with rfl | rfl <;> ring
  have h1 (s t : ℝ) : u₀ (ε * s, t) = u₀ (0, t) := by
    rw [← h.limit_eq (ε * s) (0, t)]
    simp
  refine squeeze_zero_norm' (((eventually_ge_atTop 0).prod_mk (eventually_mem_principal J)).mono
    fun x hx => ?_) (a := fun x => C * Real.exp (-(κ * x.1))) ?_
  · have h2 := hC (ε * x.1, x.2) ⟨(hεε x.1).symm ▸ hx.1, hx.2⟩
    rwa [Pi.sub_apply, h1, hεε] at h2
  · have h2 : Tendsto (fun s => C * Real.exp (-(κ * s))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hκ)).const_mul C
    exact h2.comp tendsto_fst

/-- Functions with a limit tend to it. -/
theorem tendsto (h : HasExpLimit κ ε I J u u₀) (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1) {t : ℝ}
    (ht : t ∈ J) : Tendsto (fun s => u (ε * s, t)) atTop (𝓝 (u₀ (0, t))) :=
  tendsto_sub_nhds_zero_iff.1 ((h.tendsto_sub hκ hε).comp (tendsto_id.prodMk
    (tendsto_principal.2 (.of_forall fun _ => ht))))

/-- Slower convergence. -/
theorem mono_rate (h : HasExpLimit κ ε I J u u₀) {κ' : ℝ} (hκ : κ' ≤ κ) :
    HasExpLimit κ' ε I J u u₀ where
  __ := h
  derivBoundOn N := (h.derivBoundOn N).mono_weight (fun _ _ => (Real.exp_pos _).le) (K := 1)
    fun x hx => by
      rw [one_mul]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hκ hx.1))

variable (hI : IsOpen I) (hJI : J ⊆ I)
include hI hJI

/-- **It is enough that the velocity decays.** -/
theorem of_tendsto [CompleteSpace F] (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1)
    (hu : ContDiffOn ℝ ∞ u (univ ×ˢ I)) (hu₀ : ContDiffOn ℝ ∞ u₀ (univ ×ˢ I))
    (hs : ∀ (s : ℝ) x, u₀ (x + (s, 0)) = u₀ x)
    (h : ∀ N, DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0))
      (endStrip ε I)) (h' : ∀ t ∈ I, Tendsto (fun s => u (ε * s, t)) atTop (𝓝 (u₀ (0, t)))) :
    HasExpLimit κ ε I J u u₀ where
  contDiffOn := hu
  contDiffOn_limit := hu₀
  limit_eq := hs
  derivBoundOn N := by
    have hO : IsOpen ((univ : Set ℝ) ×ˢ I) := isOpen_univ.prod hI
    refine (derivBoundOn_of_tendsto (u := u - u₀) hκ hε hI N (hu.sub hu₀) (fun N => ?_)
      fun t ht => ?_).mono_set fun x hx => ⟨hx.1, hJI hx.2⟩
    · refine (h N).congr_eventuallyEq fun x hx => ?_
      filter_upwards [hO.mem_nhds ⟨mem_univ _, hx.2⟩] with y hy
      have h1 := (hu.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
      have h2 := (hu₀.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)
      have h3 : fderiv ℝ u₀ y (1, 0) = 0 := by
        have h4 : HasDerivAt (fun s : ℝ => u₀ (y + (s, 0))) (fderiv ℝ u₀ y (1, 0)) 0 :=
          h2.hasFDerivAt.comp_hasDerivAt_of_eq 0
            (((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)).const_add y) (by simp)
        simp only [hs] at h4
        exact h4.unique (hasDerivAt_const _ _)
      rw [fderiv_sub h1 h2, sub_apply, h3, sub_zero]
    · have h1 (s : ℝ) : u₀ (ε * s, t) = u₀ (0, t) := by
        rw [← hs (ε * s) (0, t)]
        simp
      have h2 := (h' t ht).sub_const (u₀ (0, t))
      simpa only [Pi.sub_apply, h1, sub_self] using h2

omit hJI in
/-- **Functions whose velocity decays** have a limit. -/
theorem exists_limit [CompleteSpace F] (hκ : 0 < κ) (hε : ε = 1 ∨ ε = -1)
    (hu : ContDiffOn ℝ ∞ u (univ ×ˢ I))
    (h : ∀ N, DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) (fun x => fderiv ℝ u x (1, 0))
      (endStrip ε I)) : ∃ L : ℝ → F, ∀ J ⊆ I, HasExpLimit κ ε I J u fun x => L x.2 := by
  obtain ⟨L, C, hC⟩ := exists_norm_sub_le_exp hκ hε hI hu (h 0)
  have h1 (t : ℝ) (ht : t ∈ I) : Tendsto (fun s => u (ε * s, t)) atTop (𝓝 (L t)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono fun s hs => hC s hs t ht) ?_)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  refine ⟨L, fun J hJI => .of_tendsto hI hJI hκ hε hu ((contDiffOn_infty.2 fun N =>
    contDiffOn_of_tendsto hκ hε hI N hu h L h1).comp contDiffOn_snd fun x hx => hx.2)
      (fun s x => by simp) h h1⟩

/-- **Functions that are given at large times**, with a clock that stops before. -/
theorem of_clock (hε : ε = 1 ∨ ε = -1) (hκ : 0 < κ) (hJ : IsCompact J) {R b : ℝ} {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (hcR : ∀ s, R < ε * c s) (hcb : ∀ s, b ≤ ε * s → c s = s)
    (hu : ContDiffOn ℝ ∞ u ({s | R < ε * s} ×ˢ I)) (hu₀ : ContDiffOn ℝ ∞ u₀ (univ ×ˢ I))
    (hs : ∀ (s : ℝ) x, u₀ (x + (s, 0)) = u₀ x)
    (h : ∀ N, DerivBoundOn N (fun x => Real.exp (-(κ * (ε * x.1)))) (u - u₀)
      ({s | R < ε * s} ×ˢ J)) : HasExpLimit κ ε I J (fun x => u (c x.1, x.2)) u₀ := by
  have hu' : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => u (c x.1, x.2)) (univ ×ˢ I) :=
    hu.comp ((hc.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun x hx => ⟨hcR x.1, hx.2⟩
  refine ⟨hu', hu₀, hs, fun N => ⟨fun k hk => ?_⟩⟩
  obtain ⟨C, hC⟩ := (h N).exists_bound k hk
  obtain ⟨C', hC'⟩ := (DerivBoundOn.of_isCompact (N := N) (isOpen_univ.prod hI) (hu'.sub hu₀)
    ((isCompact_Icc (a := -b) (b := b)).prod hJ) (prod_mono (subset_univ _) hJI)).exists_bound k hk
  refine ⟨max C (|C'| * Real.exp (κ * b)), fun x hx => ?_⟩
  rcases lt_or_ge b (ε * x.1) with hb | hb
  · have h1 : (fun x : ℝ × ℝ => u (c x.1, x.2)) - u₀ =ᶠ[𝓝 x] u - u₀ := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun x : ℝ × ℝ => ε * x.1)).mem_nhds hb] with y hy
      rw [Pi.sub_apply, Pi.sub_apply, hcb y.1 (le_of_lt hy)]
    rw [(h1.iteratedFDeriv ℝ k).self_of_nhds]
    refine (hC x ⟨?_, hx.2⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.exp_pos _).le)
    have h2 := hcR x.1
    rwa [hcb x.1 hb.le] at h2
  · have h1 : x.1 ∈ Icc (-b) b := by
      have := hx.1
      rcases hε with rfl | rfl <;> constructor <;> linarith
    refine (hC' x ⟨h1, hx.2⟩).trans ?_
    rw [mul_one]
    refine (le_abs_self C').trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.exp_pos _).le))
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by nlinarith))

/-- Linear images. -/
theorem clm (h : HasExpLimit κ ε I J u u₀) (L : F →L[ℝ] G) :
    HasExpLimit κ ε I J (fun x => L (u x)) fun x => L (u₀ x) where
  contDiffOn := L.contDiff.comp_contDiffOn h.contDiffOn
  contDiffOn_limit := L.contDiff.comp_contDiffOn h.contDiffOn_limit
  limit_eq s x := by rw [h.limit_eq]
  derivBoundOn N := by
    have h1 := (h.derivBoundOn N).clm (isOpen_univ.prod hI) (endStrip_subset hJI) L
      (h.contDiffOn.sub h.contDiffOn_limit)
    simp only [map_sub] at h1
    exact h1

/-- Sums. -/
theorem add {u' u₀' : ℝ × ℝ → F} (h : HasExpLimit κ ε I J u u₀)
    (h' : HasExpLimit κ ε I J u' u₀') : HasExpLimit κ ε I J (u + u') (u₀ + u₀') where
  contDiffOn := h.contDiffOn.add h'.contDiffOn
  contDiffOn_limit := h.contDiffOn_limit.add h'.contDiffOn_limit
  limit_eq s x := by rw [Pi.add_apply, Pi.add_apply, h.limit_eq, h'.limit_eq]
  derivBoundOn N := by
    have h1 := (h.derivBoundOn N).add (isOpen_univ.prod hI) (endStrip_subset hJI)
      (h.contDiffOn.sub h.contDiffOn_limit) (h'.contDiffOn.sub h'.contDiffOn_limit)
      (h'.derivBoundOn N)
    rwa [add_sub_add_comm]

/-- Pairs. -/
theorem prodMk (h : HasExpLimit κ ε I J u u₀) (h' : HasExpLimit κ ε I J v v₀) :
    HasExpLimit κ ε I J (fun x => (u x, v x)) fun x => (u₀ x, v₀ x) := by
  have h1 := (h.clm hI hJI (.inl ℝ F G)).add hI hJI (h'.clm hI hJI (.inr ℝ F G))
  have e (a : F) (b : G) : ContinuousLinearMap.inl ℝ F G a + ContinuousLinearMap.inr ℝ F G b =
      (a, b) := by simp
  convert h1 using 1 <;> exact funext fun x => (e _ _).symm

/-- Derivatives. -/
theorem fderiv (h : HasExpLimit κ ε I J u u₀) :
    HasExpLimit κ ε I J (fderiv ℝ u) (fderiv ℝ u₀) where
  contDiffOn := h.contDiffOn.fderiv_of_isOpen (isOpen_univ.prod hI) (by simp)
  contDiffOn_limit := h.contDiffOn_limit.fderiv_of_isOpen (isOpen_univ.prod hI) (by simp)
  limit_eq s x := by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f => _root_.fderiv ℝ f x) (funext (h.limit_eq s))
  derivBoundOn N := by
    refine (h.derivBoundOn (N + 1)).fderiv.congr_eventuallyEq fun x hx => ?_
    filter_upwards [(isOpen_univ.prod hI).mem_nhds (endStrip_subset hJI hx)] with y hy
    have hy' := (isOpen_univ.prod hI).mem_nhds hy
    exact (fderiv_sub ((h.contDiffOn.contDiffAt hy').differentiableAt (by simp))
      ((h.contDiffOn_limit.contDiffAt hy').differentiableAt (by simp))).symm

omit hI in
/-- The values stay in a compact set. -/
theorem exists_isCompact [FiniteDimensional ℝ F] (h : HasExpLimit κ ε I J u u₀) (hκ : 0 < κ)
    (hε : ε = 1 ∨ ε = -1) (hJ : IsCompact J) {V : Set (ℝ × F)} (hV : IsOpen V)
    (hu : ∀ x ∈ endStrip ε J, (x.2, u x) ∈ V) (hu₀ : ∀ x ∈ endStrip ε J, (x.2, u₀ x) ∈ V) :
    ∃ Q ⊆ V, IsCompact Q ∧ ∀ x ∈ endStrip ε J, (x.2, u x) ∈ Q ∧ (x.2, u₀ x) ∈ Q := by
  have h0 (x : ℝ × ℝ) : u₀ x = u₀ (0, x.2) := by
    rw [← h.limit_eq x.1 (0, x.2)]
    simp
  have hc {w : ℝ × ℝ → F} (hw : ContDiffOn ℝ ∞ w (univ ×ˢ I)) :
      ContinuousOn (fun x : ℝ × ℝ => (x.2, w x)) (univ ×ˢ J) :=
    continuousOn_snd.prodMk (hw.continuousOn.mono (prod_mono_right hJI))
  have hK : IsCompact ((fun x : ℝ × ℝ => (x.2, u₀ x)) '' ({0} ×ˢ J)) :=
    (isCompact_singleton.prod hJ).image_of_continuousOn
      ((hc h.contDiffOn_limit).mono (prod_mono_left (subset_univ _)))
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open hV (by
    rintro _ ⟨x, ⟨hx0, hx⟩, rfl⟩
    exact hu₀ x ⟨by simp [mem_singleton_iff.1 hx0], hx⟩)
  obtain ⟨C, hC⟩ := (h.derivBoundOn 0).exists_norm_le
  have hlim : Tendsto (fun r => C * Real.exp (-(κ * r))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ)).const_mul C
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hlim.eventually_le_const hδ)
  have h1 (x : ℝ × ℝ) (hx : x ∈ endStrip ε J) :
      (x.2, u₀ x) ∈ (fun x : ℝ × ℝ => (x.2, u₀ x)) '' ({0} ×ˢ J) :=
    ⟨(0, x.2), ⟨rfl, hx.2⟩, Prod.ext rfl (h0 x).symm⟩
  refine ⟨_ ∪ (fun x : ℝ × ℝ => (x.2, u x)) '' (Icc (-R) R ×ˢ J ∩ {x | 0 ≤ ε * x.1}),
    union_subset hδV ?_, hK.cthickening.union (IsCompact.image_of_continuousOn
      ((isCompact_Icc.prod hJ).inter_right (isClosed_le continuous_const (by fun_prop)))
      ((hc h.contDiffOn).mono fun x hx => ⟨mem_univ _, hx.1.2⟩)),
    fun x hx => ⟨?_, .inl (Metric.self_subset_cthickening _ (h1 x hx))⟩⟩
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact hu x ⟨hx', hx.2⟩
  · rcases le_or_gt R (ε * x.1) with hRx | hRx
    · refine .inl (Metric.mem_cthickening_of_dist_le _ (x.2, u₀ x) δ _ (h1 x hx) ?_)
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_le hδ.le ((hC x hx).trans (hR _ hRx))
    · refine .inr ⟨x, ⟨⟨?_, hx.2⟩, hx.1⟩, rfl⟩
      have := hx.1
      rcases hε with rfl | rfl <;> constructor <;> linarith

/-- **Smooth functions of the second coordinate and of `u`.** -/
theorem comp [FiniteDimensional ℝ F] (h : HasExpLimit κ ε I J u u₀) (hκ : 0 < κ)
    (hε : ε = 1 ∨ ε = -1) (hJ : IsCompact J) {V : Set (ℝ × F)} (hV : IsOpen V) {Φ : ℝ × F → G}
    (hΦ : ContDiffOn ℝ ∞ Φ V) (hu : ∀ x : ℝ × ℝ, x.2 ∈ I → (x.2, u x) ∈ V)
    (hu₀ : ∀ x : ℝ × ℝ, x.2 ∈ I → (x.2, u₀ x) ∈ V) :
    HasExpLimit κ ε I J (fun x => Φ (x.2, u x)) fun x => Φ (x.2, u₀ x) where
  contDiffOn := hΦ.comp (contDiffOn_snd.prodMk h.contDiffOn) fun x hx => hu x hx.2
  contDiffOn_limit := hΦ.comp (contDiffOn_snd.prodMk h.contDiffOn_limit) fun x hx => hu₀ x hx.2
  limit_eq s x := by rw [h.limit_eq, Prod.snd_add, add_zero]
  derivBoundOn N := by
    have hO : IsOpen ((univ : Set ℝ) ×ˢ I) := isOpen_univ.prod hI
    have hSO := endStrip_subset (ε := ε) hJI
    obtain ⟨Q, hQV, hQ, hQu⟩ := h.exists_isCompact hJI hκ hε hJ hV (fun x hx => hu x (hJI hx.2))
      fun x hx => hu₀ x (hJI hx.2)
    obtain ⟨χ, hχ, hχc, hχV, -, W, hW, hQW, hχ1⟩ := DiracSystem.exists_cutoff hQ hV hQV
    have hb : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => (x.2, u₀ x)) (univ ×ˢ I) :=
      contDiffOn_snd.prodMk h.contDiffOn_limit
    have hg := h.contDiffOn.sub h.contDiffOn_limit
    have key := DerivBoundOn.comp_add_sub_comp (b := fun x : ℝ × ℝ => (x.2, u₀ x))
      (g := fun x => ((0 : ℝ), (u - u₀) x)) (w := fun x => Real.exp (-(κ * (ε * x.1)))) (N := N)
      hO hSO isOpen_univ (subset_univ univ) convex_univ hb (contDiffOn_const.prodMk hg)
      (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun x _ => (Real.exp_pos _).le)
      (fun x hx => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ.le hx.1))) ?_ ?_
      (fun q => χ q • Φ q) (DiracSystem.contDiff_smul_of_contDiffOn hV hχ hχV hΦ).contDiffOn
      (.of_hasCompactSupport (DiracSystem.contDiff_smul_of_contDiffOn hV hχ hχV hΦ)
        hχc.smul_right _)
    · refine key.congr_eventuallyEq fun x hx => ?_
      have hx' := hO.mem_nhds (hSO hx)
      filter_upwards [(hb.continuousOn.continuousAt hx').eventually_mem
        (hW.mem_nhds (hQW (hQu x hx).2)), ((contDiffOn_snd.prodMk h.contDiffOn).continuousOn
          |>.continuousAt hx').eventually_mem (hW.mem_nhds (hQW (hQu x hx).1))] with y h1 h2
      have h3 : ((y.2, u₀ y) + (0, (u - u₀) y) : ℝ × F) = (y.2, u y) := by simp
      rw [h3, hχ1 _ h1, hχ1 _ h2, one_smul, one_smul, Pi.sub_apply]
    · refine .of_invariant hO (hb.fderiv_of_isOpen hO (by simp))
        (isCompact_singleton (x := (0 : ℝ)).prod hJ) (prod_mono (subset_univ _) hJI)
        fun x hx => ⟨(x.1, 0), ⟨by simp, by simpa using hx.2⟩, fun y => ?_⟩
      rw [← fderiv_comp_add_right]
      simp only [h.limit_eq, Prod.snd_add, add_zero]
    · exact (h.derivBoundOn (N + 1)).clm hO hSO (.inr ℝ ℝ F) hg

/-- **Smooth functions of `u` and further coordinates**, periodic in the first one. -/
theorem derivBoundOn_comp [FiniteDimensional ℝ F] (h : HasExpLimit κ ε I J u u₀) (hκ : 0 < κ)
    (hε : ε = 1 ∨ ε = -1) (hJ : IsCompact J) (hJc : Convex ℝ J) {w : ℝ} (hw : 0 < w)
    {Φ : ℂ × ℝ × F → G} (hΦ : ContDiffOn ℝ ∞ Φ {q | q.2.1 ∈ I})
    (hper : ∀ (n : ℤ) (z : ℂ) (a : ℝ × F), Φ (z + (n * w : ℝ), a) = Φ (z, a)) (Y : ℝ) (N : ℕ) :
    DerivBoundOn N (fun x : ℝ × ℂ × ℝ => Real.exp (-(κ * (ε * x.1))))
      (fun x => Φ (x.2.1, x.2.2, u (x.1, x.2.2)) - Φ (x.2.1, x.2.2, u₀ (x.1, x.2.2)))
        {x | 0 ≤ ε * x.1 ∧ |x.2.1.im| ≤ Y ∧ x.2.2 ∈ J} := by
  have hO : IsOpen {x : ℝ × ℂ × ℝ | x.2.2 ∈ I} := hI.preimage (by fun_prop)
  set S := {x : ℝ × ℂ × ℝ | 0 ≤ ε * x.1 ∧ |x.2.1.im| ≤ Y ∧ x.2.2 ∈ J}
  have hSO : S ⊆ {x : ℝ × ℂ × ℝ | x.2.2 ∈ I} := fun x hx => hJI hx.2.2
  obtain ⟨Q, -, hQ, hQu⟩ := h.exists_isCompact hJI hκ hε hJ isOpen_univ (fun _ _ => mem_univ _)
    fun _ _ => mem_univ _
  obtain ⟨R, hR⟩ := (hQ.image continuous_snd).isBounded.subset_closedBall 0
  set π : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ)))
  have hπ : MapsTo π {x : ℝ × ℂ × ℝ | x.2.2 ∈ I} (univ ×ˢ I) := fun x hx => ⟨mem_univ _, hx⟩
  have hπS : MapsTo π S (endStrip ε J) := fun x hx => ⟨hx.1, hx.2.2⟩
  have hb : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ × ℝ => (x.2.1, x.2.2, u₀ (π x)))
      {x : ℝ × ℂ × ℝ | x.2.2 ∈ I} :=
    (contDiff_snd.fst.contDiffOn).prodMk ((contDiff_snd.snd.contDiffOn).prodMk
      (h.contDiffOn_limit.comp π.contDiff.contDiffOn hπ))
  have hg := h.contDiffOn.sub h.contDiffOn_limit
  have hg' := hg.comp π.contDiff.contDiffOn hπ
  have e (x : ℝ × ℂ × ℝ) : (x.2.1, x.2.2, u₀ (π x)) + ((0 : ℂ), (0 : ℝ), (u - u₀) (π x)) =
      (x.2.1, x.2.2, u (π x)) := by simp
  have hbg : ((fun x : ℝ × ℂ × ℝ => (x.2.1, x.2.2, u₀ (π x))) +
      fun x => ((0 : ℂ), (0 : ℝ), (u - u₀) (π x))) = fun x => (x.2.1, x.2.2, u (π x)) := funext e
  have key := DerivBoundOn.comp_add_sub_comp (b := fun x : ℝ × ℂ × ℝ => (x.2.1, x.2.2, u₀ (π x)))
    (g := fun x => ((0 : ℂ), (0 : ℝ), (u - u₀) (π x))) (N := N)
      (T := (im ⁻¹' Icc (-Y) Y) ×ˢ J ×ˢ Metric.closedBall 0 R)
      (w := fun x : ℝ × ℂ × ℝ => Real.exp (-(κ * (ε * x.1))))
      hO hSO (V := {q | q.2.1 ∈ I}) (hI.preimage (by fun_prop)) (fun q hq => hJI hq.2.1)
      (((convex_Icc (-Y) Y).linear_preimage imLm).prod (hJc.prod (convex_closedBall 0 R))) hb
      (contDiffOn_const.prodMk (contDiffOn_const.prodMk hg')) (fun x hx => hx)
      (hbg ▸ fun x hx => hx)
      (fun x hx => ⟨abs_le.1 hx.2.1, hx.2.2, hR (mem_image_of_mem _ (hQu _ (hπS hx)).2)⟩)
      (hbg ▸ fun x hx => ⟨abs_le.1 hx.2.1, hx.2.2, hR (mem_image_of_mem _ (hQu _ (hπS hx)).1)⟩)
      (fun x _ => (Real.exp_pos _).le)
      (fun x hx => Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ.le hx.1))) ?_ ?_ Φ hΦ ?_
  · simp only [e] at key
    exact key
  · refine .of_invariant hO (hb.fderiv_of_isOpen hO (by simp))
      ((isCompact_singleton (x := (0 : ℝ))).prod ((isCompact_singleton (x := (0 : ℂ))).prod hJ))
      (fun x hx => hJI hx.2.2) fun x hx => ⟨(x.1, x.2.1, 0), by simpa using hx.2.2, fun y => ?_⟩
    have h1 (y : ℝ × ℂ × ℝ) : (((y + (x.1, x.2.1, 0)).2.1, (y + (x.1, x.2.1, 0)).2.2,
        u₀ (π (y + (x.1, x.2.1, 0)))) : ℂ × ℝ × F) =
          (y.2.1, y.2.2, u₀ (π y)) + (x.2.1, 0, 0) := by
      have h2 : π (y + (x.1, x.2.1, 0)) = π y + (x.1, 0) := by simp [π]
      rw [h2, h.limit_eq]
      simp
    rw [← fderiv_comp_add_right, funext h1, fderiv_add_const]
  · exact ((h.derivBoundOn (N + 1)).comp hO hSO (isOpen_univ.prod hI) (endStrip_subset hJI) hg
      π.contDiff.contDiffOn hπ hπS (fun _ _ => (Real.exp_pos _).le) (K := 1)
      (fun x _ => (one_mul _).ge) (.fderiv_clm π S)).clm hO hSO
        ((ContinuousLinearMap.inr ℝ ℂ (ℝ × F)).comp (.inr ℝ ℝ F)) hg'
  · refine .of_invariant (hI.preimage (by fun_prop)) hΦ
      (K := (Icc 0 w ×ℂ Icc (-Y) Y) ×ˢ J ×ˢ Metric.closedBall 0 R)
      ((isCompact_Icc.reProdIm isCompact_Icc).prod (hJ.prod (isCompact_closedBall 0 R)))
      (fun q hq => hJI hq.2.1) fun q hq => ⟨((⌊q.1.re / w⌋ * w : ℝ), 0), ?_, fun y => ?_⟩
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simpa using hq.2⟩
      · simpa using Int.sub_floor_div_mul_nonneg q.1.re hw
      · simpa using (Int.sub_floor_div_mul_lt q.1.re hw).le
      · simpa using hq.1
    · convert hper ⌊q.1.re / w⌋ y.1 y.2 using 2
      exact Prod.ext rfl (add_zero _)

end HasExpLimit

end SeibergWitten.HeegaardPlug
