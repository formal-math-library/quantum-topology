import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.PolePaths

/-!
# Isotopies off the pole that are isotopic in the sphere

A congruence of isotopies off the pole that contains isotopy off the pole and forgets loops of
rotations of a link holds between any two isotopies off the pole that are isotopic in the sphere.
The moving point that keeps a stage off the pole is let go along the time, so no general position
for families is needed.

## Main results

* `SphereIsotopy.IsOffCongruence.rel_turn`;
* `SphereIsotopy.IsOffCongruence.rel_of_isIsotopic`.
-/

noncomputable section

open scoped ContDiff Topology
open Function Set Filter
open Real (smoothTransition)

namespace Canon

open SphereTurn

namespace SphereIsotopy

variable {L₀ L₁ : SphereLink} {f : SphereIsotopy L₀ L₁}

/-- A continuous moving point that is off the stages at one time of it is off them nearby. -/
theorem eventually_ne {X : Type*} [TopologicalSpace X] (f : SphereIsotopy L₀ L₁)
    {g : X × ℝ → EuclideanSpace ℝ (Fin 4)} (hg : Continuous g) {τ : X × ℝ → ℝ} (hτ : Continuous τ)
    {x₀ : X} (h : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, f.curve i (τ (x₀, a)) t ≠ g (x₀, a)) :
    ∀ᶠ x in 𝓝 x₀, ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, f.curve i (τ (x, a)) t ≠ g (x, a) := by
  have hc : ∀ i, ∀ᶠ x in 𝓝 x₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      f.curve i (τ (x, q.1)) q.2 ≠ g (x, q.1) := fun i => by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    have h₁ : Continuous fun z : X × ℝ × ℝ => f.curve i (τ (z.1, z.2.1)) z.2.2 :=
      (f.smooth i).continuous.comp
        ((hτ.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    have h₂ : Continuous fun z : X × ℝ × ℝ => g (z.1, z.2.1) :=
      hg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact (isOpen_ne_fun h₁ h₂).mem_nhds (h q.1 hq.1 i q.2)
  filter_upwards [eventually_all.2 hc] with x hx a ha i t
  rw [show f.curve i (τ (x, a)) t = f.curve i (τ (x, a)) (Int.fract t) by
    simpa only [Int.fract, mul_one] using ((f.periodic i (τ (x, a))).sub_int_mul_eq ⌊t⌋).symm]
  exact hx i (a, Int.fract t) ⟨ha, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩

theorem exists_isConnector (hf : f.AvoidsPole) {p : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hp : f.IsPolePath p) (c : ℝ) : ∃ γ, f.IsConnector p c γ := by
  obtain ⟨γ, h₁, h₂, h₃, h₄, h₅⟩ := (f.stage c).exists_connector (fun i t => hf i c t)
    (hp.norm_eq c) fun i t => hp.ne_curve i c t
  exact ⟨γ, h₁, h₂, h₃, h₄, h₅⟩

namespace IsOffCongruence

variable {r : ∀ L L', SphereIsotopy L L' → SphereIsotopy L L' → Prop} (hr : IsOffCongruence r)

include hr

/-- Turning along a moving point does not matter. -/
theorem rel_turn (hf : f.AvoidsPole) {p : ℝ → EuclideanSpace ℝ (Fin 4)} (hp : f.IsPolePath p) :
    r L₀ L₁ (f.turn hp.toIsRestingPath) f := by
  let P : ℝ → Prop := fun c => ∀ γ (hγ : f.IsConnector p c γ),
    r L₀ L₁ (truncated hp hf hγ) f
  have hloc : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).2 fun c₀ => ?_
    obtain ⟨γ₀, hγ₀⟩ := exists_isConnector hf hp c₀
    let seg : ℝ × ℝ → ℝ := fun z => z.1 + (c₀ - z.1) * z.2
    have hseg : Continuous seg := by fun_prop
    have h₁ : ∀ᶠ c in 𝓝 c₀, ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, f.curve i c t ≠ p (seg (c, a)) :=
      f.eventually_ne (hp.smooth.continuous.comp hseg) continuous_fst fun a _ i t => by
        simpa [seg] using hp.ne_curve i c₀ t
    have h₂ : ∀ᶠ c in 𝓝 c₀, ∀ a ∈ Icc (0 : ℝ) 1, ∀ i t, f.curve i c t ≠ γ₀ a :=
      f.eventually_ne (hγ₀.smooth.continuous.comp continuous_snd) continuous_fst
        fun a _ i t => hγ₀.ne_curve a i t
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and h₂)
    filter_upwards [Metric.ball_mem_nhds c₀ hδ] with c hc
    let w : ℝ → ℝ := fun u => c₀ + (c - c₀) * smoothTransition u
    have hw : ∀ u, w u ∈ Metric.ball c₀ δ := fun u => by
      rw [Metric.mem_ball, Real.dist_eq] at hc ⊢
      simp only [w, add_sub_cancel_left, abs_mul]
      calc |c - c₀| * |smoothTransition u| ≤ |c - c₀| * 1 := by
            gcongr
            rw [abs_of_nonneg (smoothTransition.nonneg u)]
            exact smoothTransition.le_one u
        _ < δ := by simpa using hc
    let Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun u x =>
      p (seg (w u, smoothTransition (2 * x))) + (γ₀ (2 * x - 1) - p c₀)
    have hΓ : ∀ u, f.IsConnector p (w u) (Γ u) := fun u => by
      have hlo : ∀ x, 2 * x ≤ 1 → Γ u x = p (seg (w u, smoothTransition (2 * x))) := fun x hx => by
        simp [Γ, hγ₀.eq_of_nonpos _ (show 2 * x - 1 ≤ 0 by linarith)]
      have hhi : ∀ x, 1 ≤ 2 * x → Γ u x = γ₀ (2 * x - 1) := fun x hx => by
        simp [Γ, seg, smoothTransition.one_of_one_le hx]
      refine ⟨(hp.smooth.comp ((contDiff_const (c := w u)).add ((contDiff_const (c := c₀ - w u)).mul
        (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))))).add
        ((hγ₀.smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
          contDiff_const),
        fun x => ?_, fun x hx => ?_, fun x hx => ?_, fun x i t => ?_⟩
      · rcases le_total (2 * x) 1 with h | h
        exacts [hlo x h ▸ hp.norm_eq _, hhi x h ▸ hγ₀.norm_eq _]
      · rw [hlo x (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
        simp [seg]
      · rw [hhi x (by linarith), hγ₀.eq_of_one_le _ (by linarith)]
      · rcases le_total (2 * x) 1 with h | h
        · rw [hlo x h]
          exact (hball _ (hw u)).1 _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ i t
        · rw [hhi x h]
          rcases le_total (2 * x - 1) 1 with h' | h'
          · exact (hball _ (hw u)).2 _ ⟨by linarith, h'⟩ i t
          · rw [hγ₀.eq_of_one_le _ h']; exact hf i _ t
    have hmove : r L₀ L₁ (truncated hp hf (hΓ 0)) (truncated hp hf (hΓ 1)) := by
      refine hr.of_isIsotopicOff (isIsotopicOff_turn (F := fun u => phased Phases.standard f (w u))
        (p := fun u => phasePath Phases.standard p (Γ u) (Γ u) (w u) 0)
        (fun u => isPolePath_phase Phases.standard hp hf (hΓ u) (hΓ u)
          fun _ => .inl (zero_mul _)) ?_ (fun _ => rfl) fun i => ?_)
      · have hwd : ContDiff ℝ ∞ fun z : ℝ × ℝ => w z.1 :=
          contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst))
        have hΓd : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun z => Γ z.1 (g z) :=
          fun g hg => (hp.smooth.comp (hwd.add (((contDiff_const (c := c₀)).sub hwd).mul
            (smoothTransition.contDiff.comp (contDiff_const.mul hg))))).add
            ((hγ₀.smooth.comp (((contDiff_const (c := (2 : ℝ))).mul hg).sub
              (contDiff_const (c := (1 : ℝ))))).sub contDiff_const)
        have hpw : ContDiff ℝ ∞ fun z : ℝ × ℝ => p (w z.1) := hp.smooth.comp hwd
        exact ((hp.smooth.comp (hwd.mul (Phases.standard.smoothA.comp contDiff_snd))).add
          ((hΓd (fun z => 0 * excursion z.2) (contDiff_const.mul
            (contDiff_excursion.comp contDiff_snd))).sub hpw)).add
          ((hΓd (fun z => Phases.standard.G z.2)
            (Phases.standard.smoothG.comp contDiff_snd)).sub hpw)
      · have hwd : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => w z.1 :=
          contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst))
        exact (f.smooth i).comp (((hwd.mul (Phases.standard.smoothA.comp
          (contDiff_fst.comp contDiff_snd))).add (((contDiff_const (c := (1 : ℝ))).sub hwd).mul
            (Phases.standard.smoothB.comp (contDiff_fst.comp contDiff_snd)))).prodMk
              (contDiff_snd.comp contDiff_snd))
    have hiff : ∀ u, P (w u) ↔ r L₀ L₁ (truncated hp hf (hΓ u)) f := fun u =>
      ⟨fun h => h _ _, fun h γ hγ => hr.trans (hr.rel_connector hp hf (hΓ u) hγ) h⟩
    have e : P (w 1) ↔ P (w 0) := by
      rw [hiff, hiff]
      exact ⟨hr.trans hmove, hr.trans (hr.symm hmove)⟩
    simpa [w, smoothTransition.one] using propext e
  -- at the two ends the point at the pole is a connector
  have hend : ∀ c, p c = pole → f.IsConnector p c fun _ => pole := fun c hc =>
    ⟨contDiff_const, fun _ => norm_pole, fun _ _ => hc.symm, fun _ _ => rfl,
      fun _ i t => hf i c t⟩
  have hst : ∀ c (hc : p c = pole),
      ∀ s, phasePath Phases.standard p (fun _ => pole) (fun _ => pole) c 0 s =
        p (c * Phases.standard.A s) := fun c hc s => by simp [phasePath, hc]
  have h0 : P 0 := fun γ hγ => by
    refine hr.trans (hr.rel_connector hp hf (hend 0 (hp.eq_of_nonpos 0 le_rfl)) hγ) ?_
    refine hr.trans (hr.of_isIsotopicOff (isIsotopicOff_turn
      (F := fun u => f.retime (fun s => (1 - smoothTransition u) * phaseTime Phases.standard 0 s +
        smoothTransition u * s) ((contDiff_const.mul (contDiff_phaseTime Phases.standard)).add
          (contDiff_const.mul contDiff_id))
        (fun s hs => add_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 (smoothTransition.le_one u)) (phaseTime_of_nonpos _ _ hs))
          (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg u) hs))
        fun s hs => by
          nlinarith [one_le_phaseTime Phases.standard 0 hs, smoothTransition.le_one u,
            smoothTransition.nonneg u])
      (p := fun _ _ => pole) (fun u => ?_) contDiff_const (fun _ => rfl) fun i => ?_) |>
      (hr.trans (hr.of_curve_eq (avoidsPole_turn _ ?_) ?_) ·)) (hr.of_curve_eq ?_ ?_)
    · exact isPolePath_phase Phases.standard hp hf (hend 0 (hp.eq_of_nonpos 0 le_rfl))
        (hend 0 (hp.eq_of_nonpos 0 le_rfl)) fun _ => .inl (zero_mul _)
    · funext i s t
      simp [turn, phased, retime, hst 0 (hp.eq_of_nonpos 0 le_rfl),
        hp.eq_of_nonpos 0 le_rfl, smoothTransition.zero_of_nonpos, turnPoint_pole_left]
    · exact AvoidsPole.isPolePath fun i s t => hf i _ t
    · exact (f.smooth i).comp ((((contDiff_const (c := (1 : ℝ))).sub
        (smoothTransition.contDiff.comp contDiff_fst)).mul ((contDiff_phaseTime _).comp
          (contDiff_fst.comp contDiff_snd)) |>.add ((smoothTransition.contDiff.comp
            contDiff_fst).mul (contDiff_fst.comp contDiff_snd))).prodMk
              (contDiff_snd.comp contDiff_snd))
    · exact avoidsPole_turn _ (AvoidsPole.isPolePath (f := f.retime _ _ _ _) fun i s t =>
        hf i ((1 - smoothTransition 1) * phaseTime Phases.standard 0 s + smoothTransition 1 * s) t)
    · funext i s t
      simp [turn, retime, smoothTransition.one, turnPoint_pole_left]
  have h1 := hloc.apply_eq_of_preconnectedSpace 0 1 ▸ h0
  -- at the time one the isotopy turned all along
  have hp1 := hp.eq_of_one_le 1 le_rfl
  refine hr.trans ?_ (h1 _ (hend 1 hp1))
  have hψ : ∀ u, f.retime (fun s => (1 - smoothTransition u) * phaseTime Phases.standard 1 s +
      smoothTransition u * s) ((contDiff_const.mul (contDiff_phaseTime Phases.standard)).add
          (contDiff_const.mul contDiff_id))
        (fun s hs => add_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 (smoothTransition.le_one u)) (phaseTime_of_nonpos _ _ hs))
          (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg u) hs))
        (fun s hs => by
          nlinarith [one_le_phaseTime Phases.standard 1 hs, smoothTransition.le_one u,
            smoothTransition.nonneg u]) |>.IsPolePath (fun s =>
        p ((1 - smoothTransition u) * phaseTime Phases.standard 1 s + smoothTransition u * s)) :=
    fun u => ⟨⟨hp.smooth.comp ((contDiff_const.mul (contDiff_phaseTime _)).add
      (contDiff_const.mul contDiff_id)), fun s => hp.norm_eq _,
      fun s hs => hp.eq_of_nonpos _ (add_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.2 (smoothTransition.le_one u)) (phaseTime_of_nonpos _ _ hs))
          (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg u) hs)),
      fun s hs => hp.eq_of_one_le _ (by
          nlinarith [one_le_phaseTime Phases.standard 1 hs, smoothTransition.le_one u,
            smoothTransition.nonneg u])⟩, fun i s t => hp.ne_curve i _ t⟩
  refine hr.trans (hr.of_curve_eq (f.avoidsPole_turn hp) ?_) (hr.trans (hr.symm
    (hr.of_isIsotopicOff (isIsotopicOff_turn hψ ?_ (fun _ => rfl) fun i => ?_)))
      (hr.of_curve_eq (avoidsPole_turn _ (hψ 0)) ?_))
  · funext i s t
    simp [turn, retime, smoothTransition.one]
  · exact hp.smooth.comp ((((contDiff_const (c := (1 : ℝ))).sub
      (smoothTransition.contDiff.comp contDiff_fst)).mul
        ((contDiff_phaseTime Phases.standard).comp contDiff_snd)).add
          ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_snd))
  · exact (f.smooth i).comp ((((contDiff_const (c := (1 : ℝ))).sub
      (smoothTransition.contDiff.comp contDiff_fst)).mul ((contDiff_phaseTime _).comp
        (contDiff_fst.comp contDiff_snd)) |>.add ((smoothTransition.contDiff.comp
          contDiff_fst).mul (contDiff_fst.comp contDiff_snd))).prodMk
            (contDiff_snd.comp contDiff_snd))
  · funext i s t
    simp [turn, phased, retime, phaseTime, hst 1 hp1, smoothTransition.zero_of_nonpos]

/-- Isotopies off the pole that are isotopic in the sphere are related. -/
theorem rel_of_isIsotopic {g : SphereIsotopy L₀ L₁} (hf : f.AvoidsPole) (hg : g.AvoidsPole)
    (h : f.IsIsotopic g) : r L₀ L₁ f g := by
  obtain ⟨F, hF0, hF1, hFc, hFs⟩ := h
  have hwd : ∀ (u : ℝ) {p p'} (hp : (F u).IsPolePath p) (hp' : (F u).IsPolePath p'),
      r L₀ L₁ ((F u).turn hp.toIsRestingPath) ((F u).turn hp'.toIsRestingPath) :=
    fun u p p' hp hp' => by
    have hh := avoidsPole_turn _ hp
    have hq : ((F u).turn hp.toIsRestingPath).IsPolePath fun s => turnPoint (p s) (p' s) :=
      ⟨⟨contDiff_turnPoint.comp (hp.smooth.prodMk hp'.smooth),
        fun s => by rw [norm_turnPoint, hp.norm_eq, hp'.norm_eq, one_mul],
        fun s hs => by rw [hp.eq_of_nonpos s hs, hp'.eq_of_nonpos s hs, turnPoint_pole_left],
        fun s hs => by rw [hp.eq_of_one_le s hs, hp'.eq_of_one_le s hs, turnPoint_pole_left]⟩,
        fun i s t e => hp'.ne_curve i s t (by
          have e' := congrArg (fun z => turnPoint (p s) ((F u).curve i s t) - z) e
          simp only [turn, sub_self] at e'
          rw [← turnLinear_apply, ← turnLinear_apply, ← map_sub] at e'
          have := congrArg norm e'.symm
          rw [turnLinear_apply, norm_turnPoint, hp.norm_eq, one_mul, norm_zero] at this
          exact sub_eq_zero.1 (norm_eq_zero.1 this))⟩
    refine hr.trans (hr.symm (hr.rel_turn hh hq)) (hr.of_curve_eq (avoidsPole_turn _ hq) ?_)
    funext i s t
    exact turnPoint_turnPoint (hp.norm_eq s) _ _
  let Q : ℝ → Prop := fun u => ∀ p (hp : (F u).IsPolePath p),
    r L₀ L₁ ((F u).turn hp.toIsRestingPath) f
  have hex : ∀ u, ∃ p, (F u).IsPolePath p := fun u =>
    (F u).exists_isPolePath hf.left hf.right
  have hQ : ∀ u {p} (hp : (F u).IsPolePath p), Q u ↔ r L₀ L₁ ((F u).turn hp.toIsRestingPath) f :=
    fun u p hp => ⟨fun h => h p hp, fun h q hq => hr.trans (hwd u hq hp) h⟩
  have hloc : IsLocallyConstant Q := by
    refine (IsLocallyConstant.iff_eventually_eq Q).2 fun u₀ => ?_
    obtain ⟨p, hp⟩ := hex u₀
    have hnear : ∀ᶠ u in 𝓝 u₀, ∀ i s t, (F u).curve i s t ≠ p s := by
      have hc : ∀ i, ∀ᶠ u in 𝓝 u₀, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
          (F u).curve i q.1 q.2 ≠ p q.1 := fun i => by
        refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
          fun q _ => ?_
        exact (isOpen_ne_fun (hFs i).continuous
          (hp.smooth.continuous.comp (continuous_fst.comp continuous_snd))).mem_nhds
            (hp.ne_curve i q.1 q.2)
      filter_upwards [eventually_all.2 hc] with u hu i s t
      rcases le_total s 0 with hs | hs
      · rw [(F u).start_eq i s hs, hp.eq_of_nonpos s hs]; exact hf.left i t
      rcases le_total 1 s with hs' | hs'
      · rw [(F u).final_eq i s t hs', hp.eq_of_one_le s hs']; exact hf.right _ _
      rw [show (F u).curve i s t = (F u).curve i s (Int.fract t) by
        simpa only [Int.fract, mul_one] using (((F u).periodic i s).sub_int_mul_eq ⌊t⌋).symm]
      exact hu i (s, Int.fract t) ⟨⟨hs, hs'⟩, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    filter_upwards [Metric.ball_mem_nhds u₀ hδ] with u hu
    let w : ℝ → ℝ := fun v => u₀ + (u - u₀) * smoothTransition v
    have hw : ∀ v, w v ∈ Metric.ball u₀ δ := fun v => by
      rw [Metric.mem_ball, Real.dist_eq] at hu ⊢
      simp only [w, add_sub_cancel_left, abs_mul]
      calc |u - u₀| * |smoothTransition v| ≤ |u - u₀| * 1 := by
            gcongr
            rw [abs_of_nonneg (smoothTransition.nonneg v)]
            exact smoothTransition.le_one v
        _ < δ := by simpa using hu
    have hpv : ∀ v, (F (w v)).IsPolePath p := fun v => ⟨hp.toIsRestingPath, hball _ (hw v)⟩
    have hmove := hr.of_isIsotopicOff (isIsotopicOff_turn (F := fun v => F (w v))
      (p := fun _ => p) hpv (hp.smooth.comp contDiff_snd)
      (fun v => (hFc _).trans (hFc _).symm) fun i =>
        (hFs i).comp (((contDiff_const (c := u₀)).add ((contDiff_const (c := u - u₀)).mul
          (smoothTransition.contDiff.comp contDiff_fst))).prodMk contDiff_snd))
    have e : Q (w 1) ↔ Q (w 0) := by
      rw [hQ _ (hpv 1), hQ _ (hpv 0)]
      exact ⟨hr.trans hmove, hr.trans (hr.symm hmove)⟩
    simpa [w, smoothTransition.one] using propext e
  have hpole : ∀ {u} (ha : (F u).AvoidsPole),
      r L₀ L₁ ((F u).turn ha.isPolePath.toIsRestingPath) (F u) := fun {u} ha =>
    hr.of_curve_eq (avoidsPole_turn _ ha.isPolePath)
      (funext fun i => funext fun s => funext fun t => turnPoint_pole_left _)
  have hf0 : (F 0).AvoidsPole := hF0.symm ▸ hf
  have hg1 : (F 1).AvoidsPole := hF1.symm ▸ hg
  have hQ0 : Q 0 := (hQ 0 hf0.isPolePath).2 (hF0 ▸ hpole hf0)
  have h := (hQ 1 hg1.isPolePath).1 (hloc.apply_eq_of_preconnectedSpace 0 1 ▸ hQ0)
  exact hr.symm (hr.trans (hr.symm (hF1 ▸ hpole hg1)) h)

end IsOffCongruence

end SphereIsotopy

end Canon

end
