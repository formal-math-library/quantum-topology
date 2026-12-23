/-
Turned rectangles of a relative framed link are germs of a relative framed link.
-/
import Canon.Lemmas.Supplements.TurnedArcs.GermClass
import Canon.Lemmas.Skein.Relative.Reedge
import Canon.Lemmas.Skein.RelTwist.Frame

/-!
# Turned rectangles are germs

The rectangles of a relative framed link, turned about their centre lines, need not be embedded, but
near the centre lines and on the collars at the ends they are.

## Main results

* `Supplements.TurnedArcs.contMDiffOn_turnRect`: families of turned rectangles are smooth.
* `Supplements.TurnedArcs.injective_mfderiv_turnRect`: turned rectangles are immersed along their
  centre lines.
* `Supplements.TurnedArcs.IsTurn.isRelLinkParamOn`: the turned rectangles are a germ of a relative
  framed link.
* `Supplements.TurnedArcs.IsGermClass.turn_of_family`: the class of the turned rectangles is
  constant along families.
-/

open scoped Manifold ContDiff Topology
open Set Skein KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The parameters of a turned rectangle stay in the parameter rectangle. -/
theorem mul_cos_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (x : ℝ) :
    t * Real.cos x ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  rw [abs_mul]
  exact mul_le_one₀ (abs_le.2 ht) (abs_nonneg _) (Real.abs_cos_le_one x)

/-- **Families of turned rectangles are smooth.** -/
theorem contMDiffOn_turnRect {D : ℝ → ℝ × ℝ × W → W} {θ : ℝ → ℝ → ℝ} {a : ℝ → ℝ × ℝ → W}
    (hD : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))) I ∞
      fun p : ℝ × ℝ × ℝ × W => D p.1 p.2)
    (hθ : ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 q.2)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞
      (fun q : ℝ × ℝ × ℝ => turnRect (D q.1) (θ q.1) (a q.1) q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) := by
  have hθ' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => θ q.1 q.2.1 :=
    hθ.comp (contDiff_fst.prodMk contDiff_snd.fst)
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      ((q.1, (q.2.1, q.2.2 * Real.cos (θ q.1 q.2.1))) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.mul
      (Real.contDiff_cos.comp hθ')))
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ =>
      a q.1 (q.2.1, q.2.2 * Real.cos (θ q.1 q.2.1))) (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)) :=
    ha.comp h1.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2.1, mul_cos_mem hq.2.2 _⟩
  exact hD.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
    (contDiff_snd.fst.contMDiff.contMDiffOn.prodMk
      ((contDiff_snd.snd.mul (Real.contDiff_sin.comp hθ')).contMDiff.contMDiffOn.prodMk h2)))

/-- The differential of a thickened rectangle on the plane of the rectangle. -/
theorem mfderiv_thicken_planeIncl {D : ℝ × ℝ × W → W} (hD : IsPush I D) {a : ℝ × ℝ → W} {s : ℝ}
    (ha : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (s, 0)) (v : ℝ × ℝ) :
    (mfderiv (𝓡 3) I (thicken D a) !₂[s, 0, 0] (planeIncl v) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I a (s, 0) v := by
  have hp := RelTwist.planeIncl_mk s 0
  have heq : thicken D a ∘ planeIncl = a := by
    funext q
    simp [thicken, hD.zero]
  have hNd : MDifferentiableAt (𝓡 3) I (thicken D a) (planeIncl (s, 0)) := by
    rw [hp]
    exact (contMDiffAt_thicken hD ha).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := I) ((s, 0) : ℝ × ℝ)
    (g := thicken D a) (f := planeIncl) hNd planeIncl.differentiableAt.mdifferentiableAt
  rw [heq, mfderiv_eq_fderiv, planeIncl.fderiv, hp] at hcomp
  rw [hcomp]
  rfl

/-- The turn of the parameters of a rectangle, into the thickened rectangle. -/
def turnParam (θ : ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2 * Real.cos (θ p.1), p.2 * Real.sin (θ p.1)]

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- A turned rectangle is the thickened rectangle after the turn of the parameters. -/
theorem thicken_comp_turnParam (D : ℝ × ℝ × W → W) (θ : ℝ → ℝ) (a : ℝ × ℝ → W) :
    thicken D a ∘ turnParam θ = turnRect D θ a := by
  funext p
  simp [thicken, turnParam, turnRect]

/-- The differential of the turn of the parameters at a point of the centre line. -/
theorem hasFDerivAt_turnParam {θ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s) :
    ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivAt (turnParam θ) L (s, 0) ∧
      ∀ v, L v = !₂[v.1, v.2 * Real.cos (θ s), v.2 * Real.sin (θ s)] := by
  have hθ' : DifferentiableAt ℝ (fun p : ℝ × ℝ => θ p.1) (s, 0) :=
    hθ.comp (s, 0) differentiableAt_fst
  have h0 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, 0) :=
    hasFDerivAt_fst
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).mul hθ'.cos.hasFDerivAt
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).mul hθ'.sin.hasFDerivAt
  refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ ℝ ℝ,
      Real.cos (θ s) • ContinuousLinearMap.snd ℝ ℝ ℝ,
      Real.sin (θ s) • ContinuousLinearMap.snd ℝ ℝ ℝ]), ?_, fun v => ?_⟩
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact h0
    · refine h1.congr_fderiv ?_
      ext <;> simp
    · refine h2.congr_fderiv ?_
      ext <;> simp
  · ext i
    fin_cases i <;> simp [mul_comm]

variable [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- **Turned rectangles are immersed along their centre lines.** -/
theorem injective_mfderiv_turnRect {D : ℝ × ℝ × W → W} (hD : IsPush I D) {θ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) {a : ℝ × ℝ → W} (ha : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (s, 0))
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a (s, 0)))
    (hpos : Real.sin (θ s) ≠ 0 → IsPositiveAt o D a s) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (turnRect D θ a) (s, 0)) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_turnParam hθ
  have hp : turnParam θ (s, 0) = !₂[s, 0, 0] := by simp [turnParam]
  have hNd : MDifferentiableAt (𝓡 3) I (thicken D a) (turnParam θ (s, 0)) := by
    rw [hp]
    exact (contMDiffAt_thicken hD ha).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := I) ((s, 0) : ℝ × ℝ)
    (g := thicken D a) (f := turnParam θ) hNd hL.differentiableAt.mdifferentiableAt
  rw [thicken_comp_turnParam, mfderiv_eq_fderiv, hL.fderiv, hp] at hcomp
  have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (turnRect D θ a) (s, 0) v : E) =
      mfderiv (𝓡 3) I (thicken D a) !₂[s, 0, 0] (L v) := fun v => by
    rw [hcomp]
    rfl
  suffices main : ∀ v : ℝ × ℝ,
      (mfderiv (𝓡 3) I (thicken D a) !₂[s, 0, 0] (L v) : E) = 0 → v = 0 from
    (injective_iff_map_eq_zero _).2 fun v hv => main v ((key v).symm.trans hv)
  intro v hv'
  by_cases hs : Real.sin (θ s) = 0
  · have hc : Real.cos (θ s) ≠ 0 := fun hc => by
      have := Real.sin_sq_add_cos_sq (θ s)
      rw [hs, hc] at this
      norm_num at this
    have e : L v = planeIncl (v.1, v.2 * Real.cos (θ s)) := by
      rw [hLv, hs, mul_zero, RelTwist.planeIncl_mk]
    rw [e, mfderiv_thicken_planeIncl hD ha] at hv'
    have h1 : ((v.1, v.2 * Real.cos (θ s)) : ℝ × ℝ) = 0 :=
      (injective_iff_map_eq_zero _).1 hinj _ hv'
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    exact Prod.ext h2 ((mul_eq_zero.1 h3).resolve_right hc)
  · obtain ⟨B, hB, -⟩ := hpos hs
    have h1 : L v = 0 := B.injective (((hB (L v)).trans hv').trans (map_zero B).symm)
    rw [hLv] at h1
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h1
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      PiLp.zero_apply, mul_eq_zero] at e0 e2
    exact Prod.ext (by simpa using e0) (by simpa [hs] using e2)

omit [IsManifold I ∞ W] in
/-- On the collars, where the angle is a multiple of `π`, a turned rectangle is the rectangle, run
through across the band in one of the two directions. -/
theorem turnRect_of_sin {D : ℝ × ℝ × W → W} (hD : IsPush I D) {θ : ℝ → ℝ} {p : ℝ × ℝ}
    (h : Real.sin (θ p.1) = 0) (a : ℝ × ℝ → W) :
    turnRect D θ a p = a (p.1, p.2 * Real.cos (θ p.1)) := by
  rw [turnRect, h, mul_zero, hD.zero]

variable [T2Space W] {N : Set W} {k n m : ℕ} {ξ ζ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {D : Fin m → ℝ × ℝ × W → W} {θ : Fin m → ℝ → ℝ} {η : ℝ}

omit [T2Space W] in
/-- The turned rectangles are smooth. -/
theorem IsTurn.contMDiffOn (ht : IsTurn o ξ a D θ η) {j : Fin m}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (turnRect (D j) (θ j) (a j)) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  have h := contMDiffOn_turnRect (D := fun _ => D j) (θ := fun _ => θ j) (a := fun _ => a j)
    ((ht.push j).contMDiff.comp contMDiff_snd) ((ht.contDiff j).comp contDiff_snd)
    (ha.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((0, q) : ℝ × ℝ × ℝ) := contDiff_const.prodMk contDiff_id
  exact h.comp hc.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq⟩

/-- **The turned rectangles are a germ of a relative framed link.** -/
theorem IsTurn.isRelLinkParamOn (ht : IsTurn o ξ a D θ η) (h : IsRelLinkParam I N ζ b a) :
    IsRelLinkParamOn I N ξ (η / 2) 0 b fun j => turnRect (D j) (θ j) (a j) := by
  have hη := ht.pos
  have hQ := (h.isRelLinkParamOn (η / 2)).mono zero_le_one
  -- near the centre lines and on the collars the turned rectangles are the rectangles
  have hval : ∀ j, ∀ p ∈ rectNear (η / 2) 0, (p.1, p.2 * Real.cos (θ j p.1)) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∧
      turnRect (D j) (θ j) (a j) p = a j (p.1, p.2 * Real.cos (θ j p.1)) ∧
      (p.2 = 0 ∨ Real.cos (θ j p.1) ≠ 0) := by
    intro j p hp
    have hcos : Real.sin (θ j p.1) = 0 → Real.cos (θ j p.1) ≠ 0 := fun hs hc => by
      have := Real.sin_sq_add_cos_sq (θ j p.1)
      rw [hs, hc] at this
      norm_num at this
    refine ⟨⟨hp.1.1, mul_cos_mem hp.1.2 _⟩, ?_⟩
    rcases hp.2 with h0 | h0 | h0
    · have h1 : p.2 = 0 := abs_nonpos_iff.1 h0
      refine ⟨?_, Or.inl h1⟩
      rw [turnRect, h1, zero_mul, zero_mul, (ht.push j).zero]
    · have hs : Real.sin (θ j p.1) = 0 := by rw [ht.left j p.1 (by linarith), ht.sin_left]
      exact ⟨turnRect_of_sin (ht.push j) hs _, Or.inr (hcos hs)⟩
    · have hs : Real.sin (θ j p.1) = 0 := by rw [ht.right j p.1 (by linarith), ht.sin_right]
      exact ⟨turnRect_of_sin (ht.push j) hs _, Or.inr (hcos hs)⟩
  -- the differential on a collar
  have hcol : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Real.sin (θ j p.1) = 0 →
      (∀ᶠ q in 𝓝 p, θ j q.1 = θ j p.1) → Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (turnRect (D j) (θ j) (a j)) (Icc 0 1 ×ˢ Icc (-1) 1) p) := by
    intro j p hp hs hev
    have hc : Real.cos (θ j p.1) ≠ 0 := fun hc => by
      have := Real.sin_sq_add_cos_sq (θ j p.1)
      rw [hs, hc] at this
      norm_num at this
    have hmul : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → Real.cos (θ j p.1) * t ∈ Icc (-1 : ℝ) 1 :=
      fun ht' => by
        rw [mul_comm]
        exact mul_cos_mem ht' _
    rw [KRel.mfderivWithin_eq_of_eqOn_nhds (f := narrowArc (fun j _ => Real.cos (θ j p.1)) a j)
      hev hp fun q hq => ?_]
    · refine injective_mfderivWithin_comp (f := a j)
        (ρ := fun q : ℝ × ℝ => ((q.1, Real.cos (θ j p.1) * q.2) : ℝ × ℝ)) (h.2.2.1 j)
        ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)))
        (fun q hq => ⟨hq.1, hmul hq.2⟩) hp (by fun_prop)
        (injective_fderiv_narrow p (differentiableAt_const _) hc)
        (h.2.2.2.1 j _ ⟨hp.1, hmul hp.2⟩)
    · have hq' : θ j q.1 = θ j p.1 := hq.2
      rw [turnRect_of_sin (ht.push j) (by rw [hq', hs]), hq', mul_comm]
      rfl
  refine ⟨hQ.contMDiff, hQ.periodic, hQ.injective_mfderiv, hQ.band_injective, hQ.band_mem,
    fun j => ht.contMDiffOn (h.2.2.1 j), fun j p hp => ?_, fun j j' p hp p' hp' heq => ?_,
    fun i j s t hst p hp => ?_, fun j p hp => ?_, fun j => ?_, fun i => ?_⟩
  · by_cases h0 : p.1 ≤ η / 2
    · refine hcol j p hp.1 (by rw [ht.left j p.1 (by linarith), ht.sin_left]) ?_
      have : {q : ℝ × ℝ | q.1 < η} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (show p.1 < η by linarith)
      filter_upwards [this] with q hq
      rw [ht.left j q.1 (le_of_lt hq), ht.left j p.1 (by linarith)]
    by_cases h1 : 1 - η / 2 ≤ p.1
    · refine hcol j p hp.1 (by rw [ht.right j p.1 (by linarith), ht.sin_right]) ?_
      have : {q : ℝ × ℝ | 1 - η < q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (show 1 - η < p.1 by linarith)
      filter_upwards [this] with q hq
      rw [ht.right j q.1 (le_of_lt hq), ht.right j p.1 (by linarith)]
    have h2 : p = (p.1, 0) := Prod.ext rfl (abs_nonpos_iff.1 ((hp.2.resolve_right
      fun h' => h'.elim h0 h1)))
    have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((p.1, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds (by norm_num)
        (by norm_num))
    rw [h2, mfderivWithin_of_mem_nhds hn]
    refine injective_mfderiv_turnRect (ht.push j)
      ((ht.contDiff j).differentiable (by simp)).differentiableAt ((h.2.2.1 j).contMDiffAt hn) ?_
      fun hs => ht.positive j p.1 hp.1.1 hs
    rw [← mfderivWithin_of_mem_nhds hn]
    exact h.2.2.2.1 j _ ⟨hp.1.1, by norm_num, by norm_num⟩
  · obtain ⟨hm, he, hc⟩ := hval j p hp
    obtain ⟨hm', he', hc'⟩ := hval j' p' hp'
    obtain ⟨rfl, h1⟩ := h.2.2.2.2.1 j j' _ hm _ hm' (he.symm.trans (heq.trans he'))
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    refine ⟨rfl, Prod.ext h2 ?_⟩
    rw [h2] at h3 hc
    rcases hc with h4 | h4
    · rcases hc' with h5 | h5
      · rw [h4, h5]
      · rw [h4, zero_mul] at h3
        rw [h4, (mul_eq_zero.1 h3.symm).resolve_right h5]
    · exact mul_right_cancel₀ h4 h3
  · obtain ⟨hm, he, -⟩ := hval j p hp
    rw [he]
    exact h.2.2.2.2.2.1 i j s t (hst.trans zero_le_one) _ hm
  · obtain ⟨hm, he, -⟩ := hval j p hp
    rw [he]
    exact h.2.2.2.2.2.2.1 j _ hm
  · obtain ⟨i, i', hii⟩ := ht.ends j
    exact ⟨i, i', fun t htt =>
      ⟨(turnRect_of_sin (p := (0, t)) (ht.push j) (ht.sin_left j) _).trans (hii t htt).1,
        (turnRect_of_sin (p := (1, t)) (ht.push j) (ht.sin_right j) _).trans (hii t htt).2⟩⟩
  · obtain ⟨j, hj⟩ := ht.surjective i
    refine ⟨j, ?_⟩
    simp only [turnRect, zero_mul, (ht.push j).zero]
    exact hj

/-- **The class of the turned rectangles is constant along families.**  Let the pushes, the angles
and the parametrised relative framed links depend smoothly on `u`, so that the rectangles are turned
as they should for all `u` in `[0, 1]`, with collars of one size.  Then the turned rectangles have
the same class for `u = 0` and `u = 1`. -/
theorem IsGermClass.turn_of_family {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    {D : ℝ → Fin m → ℝ × ℝ × W → W} {θ : ℝ → Fin m → ℝ → ℝ} (h : IsRelFamily I N ζ b a)
    (hD : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I))) I ∞
      fun p : ℝ × ℝ × ℝ × W => D p.1 j p.2)
    (hθ : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 j q.2)
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, IsTurn o ξ (a u) (D u) (θ u) η) {R : Type*} [CommRing R] {A : Rˣ}
    {x : Directed.RelSkeinModule o N ξ R A}
    (hx : IsGermClass o N ξ R A (b 0) (fun j => turnRect (D 0 j) (θ 0 j) (a 0 j)) x) :
    IsGermClass o N ξ R A (b 1) (fun j => turnRect (D 1 j) (θ 1 j) (a 1 j)) x := by
  have hη := (ht 0 ⟨le_rfl, zero_le_one⟩).pos
  exact IsGermClass.of_family (b := b) (a := fun u j => turnRect (D u j) (θ u j) (a u j)) h.1
    (fun j => contMDiffOn_turnRect (D := fun u => D u j) (θ := fun u => θ u j) (a := fun u => a u j)
      (hD j) (hθ j) (h.2.1 j)) (half_pos hη)
    (fun u hu => (ht u hu).isRelLinkParamOn (h.2.2 u hu)) hx

end Supplements.TurnedArcs
