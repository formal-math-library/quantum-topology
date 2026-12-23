/-
A sweep of a strand across the cocore of a 2-handle is a slide over the handle.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.Fibred.Implant
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.SlideShear
import Canon.Lemmas.Skein.SmoothTransitionHalf
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Skein.WideStrip.Basic

/-!
# Sweeping a strand across a cocore

Let `h` be a 2-handle attached to the region `N` and let `ψ` be a chart of `W` which maps the
standard ball into the interior of `N ∪ h`, in which the cocore of the handle is part of the third
coordinate axis and contains the origin.  If two relative framed links of `N` agree outside the
ball, and inside it are the strips on the two sides of the axis, the first with its centre line
along the middle of the strip, then the sweep of the strip across the axis
(`Skein.exists_isCompactIsotopy_slideStrip`) crosses the cocore once and transversely.  So the
second link is obtained from the first by sliding an arc over the handle.

## Main results

* `Skein.isArcSlide_of_sweep`: the statement above.
-/

open Set Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

open BallStandard

/-- The standard handle is compact. -/
theorem isCompact_standardHandle : IsCompact standardHandle := by
  refine isCompact_standardBall.of_isClosed_subset ?_ fun p hp => ?_
  · have hk : ∀ k : Fin 3, Continuous fun p : E3 => p k := fun k =>
      (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).continuous
    exact (isClosed_le (((hk 0).mul (hk 0)).add ((hk 1).mul (hk 1))) continuous_const).inter
      (isClosed_le (hk 2).abs continuous_const)
  · rw [mem_standardBall_iff]
    exact ⟨abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 1), hp.1],
      by nlinarith [mul_self_nonneg (p 1), hp.1]⟩, abs_le.2 ⟨by nlinarith [mul_self_nonneg (p 0),
      hp.1], by nlinarith [mul_self_nonneg (p 0), hp.1]⟩, hp.2.trans (by norm_num)⟩

/-- The cocore lies in the standard handle. -/
theorem standardCocore_subset : standardCocore ⊆ standardHandle := fun p hp =>
  ⟨by simp [hp.1, hp.2.1], hp.2.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

omit [IsManifold I ∞ W] in
/-- The derivative of a map read in coordinates `g` along a curve of its domain. -/
theorem apply_mfderivWithin_eq_of_hasDerivWithinAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {g : W → E3} {c : V → W} {S : Set V} {q v : V}
    (hg : MDifferentiableAt I 𝓘(ℝ, E3) g (c q)) (hc : MDifferentiableWithinAt 𝓘(ℝ, V) I c S q)
    {ℓ : ℝ → V} {T : Set ℝ} {t : ℝ} (hℓ : HasDerivWithinAt ℓ v T t) (hT : MapsTo ℓ T S)
    (ht : ℓ t = q) (hu : UniqueDiffWithinAt ℝ T t) {w : E3}
    (hw : HasDerivWithinAt (fun z => g (c (ℓ z))) w T t) :
    mfderiv I 𝓘(ℝ, E3) g (c q) (mfderivWithin 𝓘(ℝ, V) I c S q v) = w := by
  have h1 : HasFDerivWithinAt (g ∘ c)
      ((mfderiv I 𝓘(ℝ, E3) g (c q)).comp (mfderivWithin 𝓘(ℝ, V) I c S q) : V →L[ℝ] E3) S q :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (hg.hasMFDerivAt.comp_hasMFDerivWithinAt q hc.hasMFDerivWithinAt)
  subst ht
  exact hu.eq_deriv (F := E3) _ (h1.comp_hasDerivWithinAt t hℓ hT) hw

/-- A component of the derivative of a curve in `ℝ³`. -/
theorem hasDerivWithinAt_coord {γ : ℝ → E3} {w : E3} {T : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt γ w T t) (k : Fin 3) :
    HasDerivWithinAt (fun z => γ z k) (w k) T t :=
  (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

/-- The standard ball is a neighbourhood of the points of norm less than `3`. -/
theorem standardBall_mem_nhds {p : E3} (hp : ‖p‖ < 3) : standardBall ∈ 𝓝 p :=
  Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp))
    fun q hq k => (PiLp.norm_apply_le q k).trans (mem_ball_zero_iff.1 hq).le

/-- The plateau is `1` at `0`. -/
theorem plateau_zero : plateau 0 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

variable [T2Space W] {N h γ : Set W} {η : E3 → W} {ψ : E3 → W}

omit [IsManifold I ∞ W] in
/-- A smooth family which reads in the chart `ψ` as the sweep of the strip moves a band, whose
centre line is the middle of the strip near `(0, -1, 0)`, across the cocore transversely. -/
theorem crossesCocoreAt_of_sweep (hη : IsHandleParam I N h γ η) (hψ : Function.Injective ψ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ ψ) {D : ℝ → E3 → E3}
    (hD : ∀ s (p : E3), p 2 = 0 → p 1 = -plateau (p 0) →
      D s p = p + (2 * Real.smoothTransition s * plateau (p 0)) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    {F : ℝ → W → W} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × W => F z.1 z.2)
    (hFψ : ∀ s x, F s (ψ x) = ψ (D s x))
    (haxis : ∀ x ∈ standardBall, ψ x ∈ η '' standardCocore → x 0 = 0 ∧ x 1 = 0)
    (h0 : ψ 0 ∈ η '' standardCocore) {β : ℝ × ℝ → W} {s₀ : ℝ}
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I β (s₀, 0))
    (hβi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s₀, 0)))
    (hs₀ : β (s₀, 0) = ψ (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
    (hline : ∀ᶠ s in 𝓝 s₀, ∃ p : E3, p 2 = 0 ∧ p 1 = -plateau (p 0) ∧ ψ p = β (s, 0)) :
    CrossesCocoreAt I η (fun q => F q.1 (β (q.2, 0))) (1 / 2, s₀) := by
  set g : W → E3 := Function.invFunOn ψ univ
  have hgψ : ∀ p, g (ψ p) = p := fun p => hψ.injOn.leftInvOn_invFunOn (mem_univ p)
  have hgd : ∀ p, MDifferentiableAt I 𝓘(ℝ, E3) g (ψ p) := fun p =>
    (contMDiffAt_invFunOn isOpen_univ hψ.injOn (mem_univ p) (hloc p)).mdifferentiableAt (by simp)
  have hgi : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, E3) g (ψ p)) := by
    intro p
    have hev : ψ ∘ g =ᶠ[𝓝 (ψ p)] id := by
      filter_upwards [hloc.isOpenMap.isOpen_range.mem_nhds (mem_range_self p)] with _ ⟨z, hz⟩
      rw [← hz, Function.comp_apply, hgψ, id_eq]
    have h1 : mfderiv I I (ψ ∘ g) (ψ p) =
        (mfderiv 𝓘(ℝ, E3) I ψ (g (ψ p))).comp (mfderiv I 𝓘(ℝ, E3) g (ψ p)) :=
      mfderiv_comp (ψ p) (hloc.contMDiff.mdifferentiableAt (by simp)) (hgd p)
    rw [hev.mfderiv_eq, mfderiv_id] at h1
    intro v w hvw
    have h2 := congrArg (fun L => (L v, L w)) h1
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, Prod.mk.injEq, hvw] at h2
    exact h2.1.trans h2.2.symm
  set q₀ : ℝ × ℝ := (1 / 2, s₀)
  set c : ℝ × ℝ → W := fun q => F q.1 (β (q.2, 0))
  set p₁ : E3 := -EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hp₁ : p₁ 2 = 0 ∧ p₁ 1 = -plateau (p₁ 0) ∧ p₁ 0 = 0 := by
    simp [p₁, plateau_zero]
  have hDp₁ : ∀ s, D s p₁ = p₁ + (2 * Real.smoothTransition s) •
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := fun s => by
    rw [hD s p₁ hp₁.1 hp₁.2.1, hp₁.2.2, plateau_zero, mul_one]
  have hcq : c q₀ = ψ 0 := by
    simp only [c, q₀, hs₀, hFψ, hDp₁, smoothTransition_half]
    norm_num [p₁]
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I c q₀ := by
    have hl : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.2, (0 : ℝ))) q₀ :=
      differentiableAt_snd.prodMk (differentiableAt_const 0)
    exact MDifferentiableAt.comp (g := fun z : ℝ × W => F z.1 z.2) q₀
      (hF.mdifferentiableAt (by simp))
      (differentiableAt_fst.mdifferentiableAt.prodMk
        (MDifferentiableAt.comp (g := β) q₀ hβ hl.mdifferentiableAt))
  -- the curve in the chart
  set σ : ℝ → E3 := fun s => g (β (s, 0))
  set w : E3 := mfderiv I 𝓘(ℝ, E3) g (ψ p₁) (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s₀, 0) (1, 0))
  have hσ : HasDerivAt σ w s₀ := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E3) g (β (s₀, 0)) := hs₀ ▸ hgd p₁
    have h2 : HasFDerivAt (g ∘ β) ((mfderiv I 𝓘(ℝ, E3) g (β (s₀, 0))).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I β (s₀, 0)) : ℝ × ℝ →L[ℝ] E3) (s₀, 0) :=
      hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp _ hβ.hasMFDerivAt)
    have h3 := h2.comp_hasDerivAt s₀ ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ)))
    rw [hs₀] at h3
    exact h3
  have hσ0 : σ s₀ = p₁ := by simp only [σ, hs₀, hgψ]
  have hwne : w ≠ 0 := fun hw => by
    have h1 := hgi p₁ (hw.trans (map_zero _).symm)
    have h2 : ((1 : ℝ), (0 : ℝ)) = 0 := hβi (h1.trans (map_zero _).symm)
    simp at h2
  have hw1 : w 1 = 0 := by
    have h0 := (hasDerivWithinAt_coord hσ.hasDerivWithinAt (T := univ) 0)
    rw [hasDerivWithinAt_univ] at h0
    have hpl : HasDerivAt plateau 0 (σ s₀ 0) := by
      have h := hasDerivAt_plateau (σ s₀ 0)
      simpa [hσ0, hp₁.2.2] using h
    have h1 : HasDerivAt (fun s => σ s 1) (-(0 * w 0)) s₀ := by
      refine (hpl.comp s₀ h0).neg.congr_of_eventuallyEq ?_
      filter_upwards [hline] with s ⟨p, _, hp1, hp⟩
      simp only [σ, ← hp, hgψ, hp1, Pi.neg_apply, Function.comp_apply]
    have h1' := hasDerivWithinAt_coord hσ.hasDerivWithinAt (T := univ) 1
    rw [hasDerivWithinAt_univ] at h1'
    rw [h1'.unique h1, zero_mul, neg_zero]
  have hw2 : w 2 = 0 := by
    have h1 : HasDerivAt (fun s => σ s 2) 0 s₀ := by
      refine (hasDerivAt_const s₀ (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hline] with s ⟨p, hp2, _, hp⟩
      simp only [σ, ← hp, hgψ, hp2]
    have h1' := hasDerivWithinAt_coord hσ.hasDerivWithinAt (T := univ) 2
    rw [hasDerivWithinAt_univ] at h1'
    exact h1'.unique h1
  have hw0 : w 0 ≠ 0 := fun h => hwne <| by
    ext k
    fin_cases k
    exacts [h, hw1, hw2]
  -- the velocity and the tangent
  have hvel : mfderiv I 𝓘(ℝ, E3) g (c q₀) (mfderiv 𝓘(ℝ, ℝ × ℝ) I c q₀ (1, 0)) =
      (4 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    rw [← mfderivWithin_univ (f := c)]
    refine apply_mfderivWithin_eq_of_hasDerivWithinAt (hcq ▸ hgd 0) hcd.mdifferentiableWithinAt
      (ℓ := fun u => (u, s₀)) (T := univ) (t := 1 / 2)
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const _ s₀)).hasDerivWithinAt
      (mapsTo_univ _ _) rfl uniqueDiffWithinAt_univ ?_
    have h : HasDerivAt (fun u => p₁ + (2 * Real.smoothTransition u) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        ((4 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (1 / 2) :=
      (((hasDerivAt_smoothTransition_half.const_mul 2).congr_deriv (by norm_num)).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add p₁
    refine HasDerivAt.hasDerivWithinAt (h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_))
    simp only [c, hs₀, hFψ, hgψ, hDp₁]
  have htan : mfderiv I 𝓘(ℝ, E3) g (c q₀) (mfderiv 𝓘(ℝ, ℝ × ℝ) I c q₀ (0, 1)) =
      w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rw [← mfderivWithin_univ (f := c)]
    refine apply_mfderivWithin_eq_of_hasDerivWithinAt (hcq ▸ hgd 0) hcd.mdifferentiableWithinAt
      (ℓ := fun s => ((1 / 2 : ℝ), s)) (T := univ) (t := s₀)
      ((hasDerivAt_const s₀ (1 / 2 : ℝ)).prodMk (hasDerivAt_id s₀)).hasDerivWithinAt
      (mapsTo_univ _ _) rfl uniqueDiffWithinAt_univ ?_
    have h := ((hasDerivWithinAt_coord hσ.hasDerivWithinAt (T := univ) 0).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
    refine h.congr_of_eventuallyEq_of_mem ?_ (mem_univ s₀)
    rw [nhdsWithin_univ]
    filter_upwards [hline] with s ⟨p, hp2, hp1, hp⟩
    simp only [c, σ, ← hp, hFψ, hgψ, hD _ p hp2 hp1, smoothTransition_half]
    ext k
    fin_cases k <;> simp [hp2, hp1]
  -- the tangent of the cocore
  obtain ⟨pc, hpc, hpc0⟩ := h0
  set e₂ : E3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hpce : pc = pc 2 • e₂ := by
    ext k
    fin_cases k <;> simp [e₂, hpc.1, hpc.2.1]
  have hpcI : pc 2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hpc.2.2
  have hpch : pc ∈ standardHandle := standardCocore_subset hpc
  have hℓ : MapsTo (fun z : ℝ => z • e₂) (Icc (-1) 1) standardCocore := fun z hz => by
    refine ⟨by simp [e₂], by simp [e₂], ?_⟩
    simpa [e₂] using abs_le.2 hz
  have hηd : MDifferentiableWithinAt 𝓘(ℝ, E3) I η standardHandle pc :=
    hη.1.mdifferentiableOn (by simp) pc hpch
  set w₂ : E3 := mfderiv I 𝓘(ℝ, E3) g (η pc)
    (mfderivWithin 𝓘(ℝ, E3) I η standardHandle pc e₂)
  have hℓd : HasDerivWithinAt (fun z : ℝ => z • e₂) e₂ (Icc (-1) 1) (pc 2) := by
    simpa using ((hasDerivAt_id (pc 2)).smul_const e₂).hasDerivWithinAt
  have hgη : HasDerivWithinAt (fun z => g (η (z • e₂))) w₂ (Icc (-1) 1) (pc 2) := by
    have h1 : MDifferentiableAt I 𝓘(ℝ, E3) g (η pc) := hpc0 ▸ hgd 0
    have h2 : HasFDerivWithinAt (g ∘ η) ((mfderiv I 𝓘(ℝ, E3) g (η pc)).comp
        (mfderivWithin 𝓘(ℝ, E3) I η standardHandle pc) : E3 →L[ℝ] E3) standardHandle pc :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (h1.hasMFDerivAt.comp_hasMFDerivWithinAt pc hηd.hasMFDerivWithinAt)
    exact h2.comp_hasDerivWithinAt_of_eq (pc 2) hℓd
      (fun z hz => standardCocore_subset (hℓ hz)) hpce
  have hax : ∀ᶠ z in 𝓝[Icc (-1) 1] pc 2, g (η (z • e₂)) 0 = 0 ∧ g (η (z • e₂)) 1 = 0 := by
    have hn : ψ '' standardBall ∈ 𝓝 (η pc) :=
      hpc0 ▸ hloc.isOpenMap.image_mem_nhds (standardBall_mem_nhds (by simp))
    have hcont : ContinuousWithinAt (fun z : ℝ => η (z • e₂)) (Icc (-1) 1) (pc 2) := by
      refine ContinuousWithinAt.comp ?_ hℓd.continuousWithinAt
        fun z hz => standardCocore_subset (hℓ hz)
      rw [← hpce]
      exact hηd.continuousWithinAt
    filter_upwards [hcont.preimage_mem_nhdsWithin (by rwa [← hpce]), self_mem_nhdsWithin]
      with z ⟨x, hx, hxz⟩ hz
    have hxz : ψ x = η (z • e₂) := hxz
    rw [← hxz, hgψ]
    exact haxis x hx ⟨_, hℓ hz, hxz.symm⟩
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) (pc 2) :=
    uniqueDiffOn_Icc (by norm_num) _ hpcI
  have hk : ∀ k : Fin 3, (∀ᶠ z in 𝓝[Icc (-1) 1] pc 2, g (η (z • e₂)) k = 0) → w₂ k = 0 :=
    fun k hk => hu.eq_deriv _ (hasDerivWithinAt_coord hgη k)
      ((hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq_of_mem hk hpcI)
  have h20 := hk 0 (hax.mono fun _ h => h.1)
  have h21 := hk 1 (hax.mono fun _ h => h.2)
  have h22 : w₂ 2 ≠ 0 := by
    intro h
    have h1 : w₂ = 0 := by
      ext k
      fin_cases k
      exacts [h20, h21, h]
    have hinj : Function.Injective (mfderiv I 𝓘(ℝ, E3) g (η pc)) := hpc0 ▸ hgi 0
    have h2 : e₂ = 0 :=
      hη.2.1 pc hpch ((hinj (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
    simpa [e₂] using congrArg (fun p : E3 => p 2) h2
  refine ⟨pc, hpc, hpc0.trans hcq.symm, ?_⟩
  have hηc : η pc = c q₀ := hpc0.trans hcq.symm
  let dg : E →ₗ[ℝ] E3 := ((mfderiv I 𝓘(ℝ, E3) g (η pc) : E →L[ℝ] E3)).toLinearMap
  refine LinearIndependent.of_comp dg ?_
  have hcomp : dg ∘ (![mfderiv 𝓘(ℝ, ℝ × ℝ) I c q₀ (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I c q₀ (0, 1),
      mfderivWithin 𝓘(ℝ, E3) I η standardHandle pc e₂] : Fin 3 → E) =
      ![(4 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ),
        w 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ), w₂] := by
    rw [← hηc] at hvel htan
    funext i
    fin_cases i
    exacts [hvel, htan, rfl]
  refine hcomp ▸ ?_
  rw [Fintype.linearIndependent_iff]
  intro r hr
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hr
  have hr0 := congrArg (fun p : E3 => p 0) hr
  have hr1 := congrArg (fun p : E3 => p 1) hr
  have hr2 := congrArg (fun p : E3 => p 2) hr
  simp [h20, h21, hw0, h22] at hr0 hr1 hr2
  intro i
  fin_cases i
  exacts [hr1, hr0, hr2]

/-- **A sweep across the cocore is an arc slide.**  Let `h` be a 2-handle attached to `N` along
`γ` with the parametrisation `η`, and `ψ` an injective local diffeomorphism of `ℝ³` which maps the
standard ball into the interior of `N ∪ h`, such that in the ball the cocore of `η` lies on the
third coordinate axis and contains the origin.  Let the relative framed links `L`, `L'` of `N`
agree outside the image of the ball and be in it the slide strips on the two sides of the axis,
and let some parametrisation of `L` have its centre lines along the middle of the strip there.
Let a small neighbourhood of the handle, away from the framed points, contain the image of the
cube of half-width `5 / 2`, which supports the sweep.
Then `L'` is obtained from `L` by sliding an arc over the handle. -/
theorem isArcSlide_of_sweep (o : Manifold.Orientation I W)
    (hatt : IsTwoHandleAttachment I N h γ (N ∪ h)) (hη : IsHandleParam I N h γ η) {k : ℕ}
    {ξ : Fin k → ℝ → W} {U : Set W} (hU : IsHandleNhd I η U)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∉ closure U)
    (hψU : ψ '' centredCube (5 / 2) ⊆ U)
    {L L' : Set W} (hL : Directed.IsRelLink I N ξ L) (hL' : Directed.IsRelLink I N ξ L')
    (hψ : Function.Injective ψ) (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ ψ)
    (hψN : ψ '' standardBall ⊆ interior (N ∪ h))
    (haxis : ∀ x ∈ standardBall, ψ x ∈ η '' standardCocore → x 0 = 0 ∧ x 1 = 0)
    (h0 : ψ 0 ∈ η '' standardCocore)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hp : IsRelLinkParam I (N ∪ h) ξ b a) (hLp : L = bandSet b ∪ arcSet a)
    (hcore : relCoreSet b a ∩ ψ '' standardBall =
      ψ '' ({p | p 2 = 0 ∧ p 1 = -plateau (p 0)} ∩ standardBall))
    (hin : L ∩ ψ '' standardBall = ψ '' (slideStrip (-1) ∩ standardBall))
    (hin' : L' ∩ ψ '' standardBall = ψ '' (slideStrip 1 ∩ standardBall))
    (hout : L \ ψ '' standardBall = L' \ ψ '' standardBall) :
    Directed.IsArcSlide o N h γ ξ L L' := by
  obtain ⟨D, hD, hD1, hDline⟩ := exists_isCompactIsotopy_slideStrip
  obtain ⟨Ξ, hΞ, hΞ0, hΞψ, hΞid⟩ := Fibred.exists_diffeomorph_family_of_isCompactIsotopy hψ hloc hD
  have hcube : centredCube (5 / 2) ⊆ standardBall := fun p hp i => (hp i).trans (by norm_num)
  have hfix : ∀ u x, x ∉ ψ '' standardBall → Ξ u x = x := fun u x hx =>
    hΞid u x fun h => hx (image_mono hcube h)
  have hfixU : ∀ u x, x ∉ U → Ξ u x = x := fun u x hx => hΞid u x fun h => hx (hψU h)
  have hmemU : ∀ u, ∀ x ∈ U, Ξ u x ∈ U := by
    intro u x hx
    by_contra hne
    have h1 : Ξ u (Ξ u x) = Ξ u x := hfixU u _ hne
    exact hne (((Ξ u).injective h1).symm ▸ hx)
  have hball : ∀ u, ∀ x ∈ ψ '' standardBall, Ξ u x ∈ ψ '' standardBall := by
    intro u x hx
    by_contra hne
    have h1 : Ξ u (Ξ u x) = Ξ u x := hfix u _ hne
    exact hne (((Ξ u).injective h1).symm ▸ hx)
  have hint : ∀ x ∈ ψ '' standardBall,
      x ∈ interior (N ∪ h) ∧ I.IsInteriorPoint x := by
    rintro _ ⟨p, hp', rfl⟩
    exact ⟨hψN ⟨p, hp', rfl⟩,
      ((hloc p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint⟩
  set B : ℝ → Fin n → ℝ × ℝ → W := fun u i q => Ξ u (b i q)
  set A : ℝ → Fin m → ℝ × ℝ → W := fun u j q => Ξ u (a j q)
  have hset : ∀ u, bandSet (B u) ∪ arcSet (A u) = Ξ u '' L := fun u => by
    rw [hLp, image_union, bandSet_comp, arcSet_map]
  have hsub : L ⊆ N := hL.link_subset
  -- off the ball the link misses the cocore
  have hmiss : ∀ x ∈ L, x ∉ η '' standardCocore := by
    rintro x hx ⟨p, hp', rfl⟩
    have hh : η p ∈ h := hη.2.2.2.1 ▸ mem_image_of_mem η (standardCocore_subset hp')
    have hNh : η p ∈ h ∩ N := ⟨hh, hsub hx⟩
    rw [hη.2.2.2.2.1] at hNh
    obtain ⟨p', hp'', he⟩ := hNh
    have hpp : p' = p :=
      hη.2.2.1 ⟨hp''.1.le, hp''.2⟩ (standardCocore_subset hp') he
    rw [hpp] at hp''
    have := hp''.1
    rw [hp'.1, hp'.2.1] at this
    norm_num at this
  -- the moment and the point of the crossing
  have hline : ∀ u, ∀ x ∈ relCoreSet b a, Ξ u x ∈ η '' standardCocore →
      u = 1 / 2 ∧ x = ψ (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
    intro u x hx hcoc
    by_cases hxB : x ∈ ψ '' standardBall
    · have h1 : x ∈ ψ '' ({p | p 2 = 0 ∧ p 1 = -plateau (p 0)} ∩ standardBall) :=
        hcore ▸ ⟨hx, hxB⟩
      obtain ⟨p, ⟨⟨h2, h1⟩, hpB⟩, rfl⟩ := h1
      obtain ⟨y, hy, hyx⟩ := hball u (ψ p) ⟨p, hpB, rfl⟩
      rw [← hyx] at hcoc
      obtain ⟨hy0, hy1⟩ := haxis y hy hcoc
      rw [hΞψ, hψ.eq_iff, hDline u p h2 h1] at hyx
      subst hyx
      have hp0 : p 0 = 0 := by simpa using hy0
      have hy1' : p 1 + 2 * Real.smoothTransition u * plateau (p 0) = 0 := by simpa using hy1
      rw [h1, hp0, plateau_zero] at hy1'
      refine ⟨eq_half_of_smoothTransition (by linarith), congrArg ψ ?_⟩
      ext k
      fin_cases k <;> simp [hp0, h1, h2, plateau_zero]
    · rw [hfix u x hxB] at hcoc
      exact absurd hcoc (hmiss x (hLp ▸ relCoreSet_subset b a hx))
  set p₁ : E3 := -EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hp₁B : p₁ ∈ standardBall := by
    rw [mem_standardBall_iff]
    simp [p₁]
  have hp₁c : ψ p₁ ∈ relCoreSet b a := by
    have h1 : ψ p₁ ∈ relCoreSet b a ∩ ψ '' standardBall := by
      rw [hcore]
      exact ⟨p₁, ⟨by simp [p₁, plateau_zero], hp₁B⟩, rfl⟩
    exact h1.1
  have hhalf : Ξ (1 / 2) (ψ p₁) = ψ 0 := by
    rw [hΞψ, hDline _ p₁ (by simp [p₁]) (by simp [p₁, plateau_zero])]
    norm_num [p₁, smoothTransition_half, plateau_zero]
  -- a centre line near the crossing is the middle of the strip
  have hnear : ∀ β : ℝ × ℝ → W, ∀ s₀ : ℝ, ContinuousAt (fun s => β (s, 0)) s₀ →
      β (s₀, 0) = ψ p₁ → (∀ᶠ s in 𝓝 s₀, β (s, 0) ∈ relCoreSet b a) →
      ∀ᶠ s in 𝓝 s₀, ∃ p : E3, p 2 = 0 ∧ p 1 = -plateau (p 0) ∧ ψ p = β (s, 0) := by
    intro β s₀ hc he hcores
    have hb : standardBall ∈ 𝓝 p₁ := standardBall_mem_nhds (by simp [p₁])
    filter_upwards [hcores, hc.preimage_mem_nhds (he ▸ hloc.isOpenMap.image_mem_nhds hb)]
      with s hs hsB
    have h1 : β (s, 0) ∈ ψ '' ({p | p 2 = 0 ∧ p 1 = -plateau (p 0)} ∩ standardBall) :=
      hcore ▸ ⟨hs, hsB⟩
    obtain ⟨p, ⟨hp', -⟩, hps⟩ := h1
    exact ⟨p, hp'.1, hp'.2, hps⟩
  refine ⟨hatt, hL, hL', η, hη, n, m, B, A, fun i => ?_, fun j => ?_, fun u _ => ?_, ?_, ?_, ?_,
    1 / 2, by norm_num, fun u hu hne => ?_, ⟨ψ 0, ?_⟩, ?_⟩
  · exact hΞ.comp (contDiff_fst.contMDiff.prodMk ((hp.1.1 i).comp contDiff_snd.contMDiff))
  · exact hΞ.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hp.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2))
  · refine hp.comp_left (Ξ u).contMDiff (Ξ u).injective.injOn
      (fun x _ => injective_mfderiv_of_leftInverse
        ((Ξ u).contMDiff.mdifferentiableAt (by simp))
        ((Ξ u).symm.contMDiff.mdifferentiableAt (by simp)) (Ξ u).symm_apply_apply)
      (fun x hx hxb => ?_) (fun x hx hxb => ?_) fun i t ht _ _ =>
        hfixU u _ fun h => hξ i t ht (subset_closure h)
    · by_cases hxB : x ∈ ψ '' standardBall
      · exact mem_diff_regionBoundary_iff.2 (hint _ (hball u x hxB))
      · rw [hfix u x hxB]
        exact ⟨hp.subset hx, hxb⟩
    · have hxB : x ∉ ψ '' standardBall := fun h =>
        (mem_diff_regionBoundary_iff.2 (hint x h)).2 hxb
      rw [hfix u x hxB]
      exact ⟨hp.subset hx, hxb⟩
  · rw [hset]
    exact ((image_congr fun x _ => hΞ0 x).trans (image_id' L)).symm
  · rw [hset, ← inter_union_sdiff L (ψ '' standardBall), image_union, hin, image_image]
    simp only [hΞψ]
    rw [← image_image ψ (D 1), hD1, (image_congr fun x hx => hfix 1 x hx.2).trans (image_id' _),
      ← hin', hout, inter_union_sdiff]
  · -- the neighbourhood of the handle
    refine ⟨U, hU, hξ, fun u _ => ?_⟩
    rw [hset]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hxU⟩
      by_cases hyU : y ∈ U
      · exact absurd (hmemU u y hyU) hxU
      · rw [hfixU u y hyU] at hxU ⊢
        exact ⟨hy, hxU⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨⟨x, hx, hfixU u x hxU⟩, hxU⟩
  · rw [relCoreSet_comp, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hcoc
    exact hne (hline u x hx hcoc).1
  · rw [relCoreSet_comp]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨ψ p₁, hp₁c, hhalf⟩, h0⟩)
    rintro _ ⟨⟨x, hx, rfl⟩, hcoc⟩
    rw [(hline _ x hx hcoc).2]
    exact hhalf
  · rcases hp₁c with ⟨i, s₀, hs₀⟩ | ⟨j, s₀, hs0, hs1, hs₀⟩
    · refine Or.inl ⟨i, s₀, crossesCocoreAt_of_sweep hη hψ hloc hDline hΞ hΞψ haxis h0
        ((hp.1.1 i).mdifferentiableAt (by simp)) (hp.1.2.2.1 i s₀ 0 (by simp)) hs₀
        (hnear _ s₀ ?_ hs₀ (Eventually.of_forall fun s => Or.inl ⟨i, s, rfl⟩))⟩
      exact (hp.1.1 i).continuous.continuousAt.comp (by fun_prop)
    · have hmem : ((s₀, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨⟨hs0, hs1⟩, by norm_num⟩
      have hnb : a j (s₀, 0) ∉ regionBoundary I (N ∪ h) :=
        (mem_diff_regionBoundary_iff.2 (hint _ (hs₀ ▸ ⟨p₁, hp₁B, rfl⟩))).2
      have hs : s₀ ∈ Ioo (0 : ℝ) 1 := by
        rw [(hp.2.2.2.2.2.2.1 j _ hmem).2] at hnb
        push Not at hnb
        exact ⟨hs0.lt_of_ne' hnb.1, hs1.lt_of_ne hnb.2⟩
      have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((s₀, 0) : ℝ × ℝ) :=
        prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Icc_mem_nhds (by norm_num) (by norm_num))
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (a j) (s₀, 0) :=
        ((hp.2.2.1 j).contMDiffAt hn).mdifferentiableAt (by simp)
      refine Or.inr ⟨j, s₀, hs, crossesCocoreAt_of_sweep hη hψ hloc hDline hΞ hΞψ haxis h0 hd
        ?_ hs₀ (hnear _ s₀ ?_ hs₀ ?_)⟩
      · have h1 := hp.2.2.2.1 j _ hmem
        rwa [mfderivWithin_of_mem_nhds hn] at h1
      · exact hd.continuousAt.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop)
      · filter_upwards [Icc_mem_nhds hs.1 hs.2] with s hs'
        exact Or.inr ⟨j, s, hs'.1, hs'.2, rfl⟩

end Skein
