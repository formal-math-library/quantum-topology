/-
The value of a drawing of a web does not depend on the choice and is invariant along paths.
-/
import Canon.Lemmas.Skein.SLnCounit.AngleShift
import Canon.Lemmas.Skein.SLnCounit.Choices

/-!
# The value of a drawing of a web

The value of a drawing of a web with an adapted choice does not depend on the choice, and it is
constant along smooth paths of drawings of webs with a common margin of straightness.

## Main definitions

* `Skein.SLnCounit.goodVal`: the value of a drawing of a web.

## Main results

* `Skein.SLnCounit.drawingVal_eq_goodVal`: it is the value with any adapted choice.
* `Skein.SLnCounit.goodVal_eq_of_path`: invariance along paths.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n}

omit [NeZero n] in
/-- A smooth family stays smooth after a smooth change of the parameter. -/
theorem IsSmoothFamilyAt.comp {D : ℝ → Drawing N} {C : ℝ → Choice N} {φ : ℝ → ℝ} {u : ℝ}
    (h : IsSmoothFamilyAt D C (φ u)) (hφ : ContDiffAt ℝ ∞ φ u) :
    IsSmoothFamilyAt (fun w => D (φ w)) (fun w => C (φ w)) u := by
  have hp : ∀ s : ℝ, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (φ p.1, p.2)) (u, s) := fun s =>
    (hφ.comp (u, s) contDiffAt_fst).prodMk contDiffAt_snd
  exact
    { loop_contDiffAt := fun i s => ContDiffAt.comp (g := fun p : ℝ × ℝ => (D p.1).loop i p.2)
        (u, s) (h.loop_contDiffAt i s) (hp s)
      loopFraming_contDiffAt := fun i s =>
        ContDiffAt.comp (g := fun p : ℝ × ℝ => (D p.1).loopFraming i p.2)
          (u, s) (h.loopFraming_contDiffAt i s) (hp s)
      edge_contDiffAt := fun j s => ContDiffAt.comp (g := fun p : ℝ × ℝ => (D p.1).edge j p.2)
        (u, s) (h.edge_contDiffAt j s) (hp s)
      edgeFraming_contDiffAt := fun j s =>
        ContDiffAt.comp (g := fun p : ℝ × ℝ => (D p.1).edgeFraming j p.2)
          (u, s) (h.edgeFraming_contDiffAt j s) (hp s)
      up_contDiffAt := fun c =>
        ContDiffAt.comp (g := fun w => (C w).up c) u (h.up_contDiffAt c) hφ
      angle_contDiffAt := fun x =>
        ContDiffAt.comp (g := fun w => (C w).angle x) u (h.angle_contDiffAt x) hφ }

omit [NeZero n] in
/-- The angles of two adapted choices with the same upward directions differ by whole turns. -/
theorem Choice.IsAdapted.exists_int_angle {D : Drawing N} {C C' : Choice N} (hC : C.IsAdapted D)
    (hC' : C'.IsAdapted D) (hup : C'.up = C.up) {x : Fin N.edges × Bool} {c : Fin N.vertices}
    (hx : N.attach x = .inr c) : ∃ k : ℤ, C'.angle x = C.angle x + 2 * Real.pi * k := by
  obtain ⟨e1, e2⟩ := hC.coord_eq x c hx
  obtain ⟨f1, f2⟩ := hC'.coord_eq x c hx
  have hs : legSpeed D C' c x = legSpeed D C c x := by rw [legSpeed, legSpeed, hup]
  rw [hup, hs] at f1 f2
  have hρ := (hC.speed_pos x c hx).ne'
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (θ := C'.angle x) (ψ := C.angle x)
      (mul_left_cancel₀ hρ (f1.symm.trans e1)) (mul_left_cancel₀ hρ (f2.symm.trans e2)))
  exact ⟨k, by linarith⟩

omit [NeZero n] in
/-- The upward directions of an adapted choice fit. -/
theorem Choice.IsAdapted.isUp [NeZero n] {D : Drawing N} {C : Choice N} (hC : C.IsAdapted D) :
    IsUp D C.up :=
  fun c => ⟨hC.up_pos c, hC.cross_ne_zero _ c (N.legEquiv c 0).2⟩

open Classical in
/-- The value with given upward directions. -/
def upVal (D : Drawing N) (up : Fin N.vertices → ℝ × ℝ × ℝ) : ValHom v N :=
  if h : ∃ C : Choice N, C.IsAdapted D ∧ C.up = up then drawingVal v D h.choose else 0

/-- Every adapted choice gives the value with its upward directions. -/
theorem drawingVal_eq_upVal {D : Drawing N} {C : Choice N} (hD : D.IsGood) (hC : C.IsAdapted D) :
    drawingVal v D C = upVal v D C.up := by
  have h : ∃ C' : Choice N, C'.IsAdapted D ∧ C'.up = C.up := ⟨C, hC, rfl⟩
  rw [upVal, dif_pos h]
  exact drawingVal_eq_of_angle_shift v hD hC h.choose_spec.1 h.choose_spec.2
    fun x c hx => hC.exists_int_angle h.choose_spec.1 h.choose_spec.2 hx

/-- The value along a smooth path with smooth upward directions is locally constant. -/
theorem isLocallyConstant_upVal {D : ℝ → Drawing N} {up : ℝ → Fin N.vertices → ℝ × ℝ × ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hgood : ∀ t, (D t).IsGood) (hup : ∀ t, IsUp (D t) (up t))
    (hst : ∀ t, ∀ x : Fin N.edges × Bool, ∀ s, |s - endTime x.2| ≤ δ →
      (D t).edge x.1 s = (D t).reading.pos x + (s - endTime x.2) • (D t).reading.vel x ∧
        (D t).edgeFraming x.1 s = (D t).reading.frame x)
    (hsm : ∀ t (θ : Fin N.edges × Bool → ℝ), IsSmoothFamilyAt D (fun u => ⟨up u, θ⟩) t) :
    IsLocallyConstant fun t => upVal v (D t) (up t) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
  obtain ⟨C₀, hC₀, hC₀up⟩ := (hup t₀).exists_isAdapted (hgood t₀)
  obtain ⟨C, hCt₀, hev⟩ := IsUp.exists_local_choice (upf := up) hC₀ hC₀up
    (Eventually.of_forall fun t => hsm t C₀.angle)
    (Eventually.of_forall fun t => ⟨hup t, hgood t⟩)
  obtain ⟨δ', r, hfits⟩ := (hev.self_of_nhds.2.2).eventually_fits hδ
    (hev.mono fun t ht => ⟨hgood t, ht.2.1, hst t⟩)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hfits
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hev)
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  obtain ⟨_, _, h1⟩ := drawingVal_eq v (hgood t₀) hev.self_of_nhds.2.1
  obtain ⟨_, _, h2⟩ := drawingVal_eq v (hgood t) (hball ht).2.2.1
  obtain ⟨η, ⟨⟨-, e1⟩, ⟨-, e2⟩⟩, hηV, hη⟩ := ((h1.and h2).and
    ((eventually_nhdsWithin_of_eventually_nhds hV).and self_mem_nhdsWithin)).exists
  rw [← hC₀up, ← hCt₀, ← drawingVal_eq_upVal v (hgood t₀) hev.self_of_nhds.2.1, ← (hball ht).2.1,
    ← drawingVal_eq_upVal v (hgood t) (hball ht).2.2.1, ← e1, ← e2]
  have key := shapeVal_eq_of_family v (D := fun w => D (t₀ + w * (t - t₀)))
    (C := fun w => C (t₀ + w * (t - t₀))) (η := fun _ => η) fun w hw => ?_
  · simpa using key.symm
  have hmem : t₀ + w * (t - t₀) ∈ Metric.ball t₀ ε := by
    simpa [smul_eq_mul] using
      (convex_ball t₀ ε).add_smul_sub_mem (Metric.mem_ball_self hε) ht hw
  refine ⟨IsSmoothFamilyAt.comp (φ := fun w => t₀ + w * (t - t₀)) (hball hmem).2.2.2 (by fun_prop),
    contDiffAt_const, ?_⟩
  exact ((by fun_prop : Continuous fun w => t₀ + w * (t - t₀)).continuousAt.eventually
    (Metric.isOpen_ball.mem_nhds hmem)).mono fun z hz =>
      ⟨δ', r, hUV (mk_mem_prod (hball hz).1 hηV) hη⟩

/-- Two upward directions that are joined by a segment of fitting ones give the same value. -/
theorem upVal_eq_of_segment {D : Drawing N} (hD : D.IsGood)
    {a b : Fin N.vertices → ℝ × ℝ × ℝ}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, IsUp D fun c => (1 - τ) • a c + τ • b c) :
    upVal v D a = upVal v D b := by
  obtain ⟨δ, hδ, hst⟩ := hD.straight
  set up : ℝ → Fin N.vertices → ℝ × ℝ × ℝ := fun t c =>
    (1 - smoothStep 0 1 t) • a c + smoothStep 0 1 t • b c with hupdef
  have hcont : ∀ c, ContDiff ℝ ∞ fun t => up t c := fun c =>
    (((contDiff_const.sub (contDiff_smoothStep 0 1)).smul contDiff_const)).add
      ((contDiff_smoothStep 0 1).smul contDiff_const)
  have key := (isLocallyConstant_upVal v (D := fun _ => D) (up := up) hδ (fun _ => hD)
    (fun t => h _ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩) (fun _ => hst)
    fun t θ => ⟨(isSmoothFamilyAt_const hD.toIsSmooth ⟨a, θ⟩ t).loop_contDiffAt,
      (isSmoothFamilyAt_const hD.toIsSmooth ⟨a, θ⟩ t).loopFraming_contDiffAt,
      (isSmoothFamilyAt_const hD.toIsSmooth ⟨a, θ⟩ t).edge_contDiffAt,
      (isSmoothFamilyAt_const hD.toIsSmooth ⟨a, θ⟩ t).edgeFraming_contDiffAt,
      fun c => (hcont c).contDiffAt, fun _ => contDiffAt_const⟩).apply_eq_of_preconnectedSpace 0 1
  simpa [hupdef, smoothStep_of_le zero_lt_one, smoothStep_of_ge zero_lt_one] using key

omit [NeZero n] in
/-- The segment from a vector towards one moved by the vector product avoids the line of `ν`. -/
theorem cross_add_cross_ne_zero {a ν : ℝ × ℝ × ℝ} (h : cross a ν ≠ 0) (κ : ℝ) :
    cross (a + κ • cross a ν) ν ≠ 0 := by
  intro h0
  have hd := det3_cross_pos h
  have e : det3 (cross a ν) a ν = det3 (cross a ν) (a + κ • cross a ν) ν := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e] at hd
  generalize hb : a + κ • cross a ν = b at h0 hd
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg (fun w => w.2.1) h0
  have h3 := congrArg (fun w => w.2.2) h0
  simp only [cross, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  simp only [det3] at hd
  rw [h1] at hd
  have : b.1 * ν.2.2 - b.2.2 * ν.1 = 0 := by linarith
  have h4 : b.1 * ν.2.1 - b.2.1 * ν.1 = 0 := h3
  rw [this, h4] at hd
  simp at hd

omit [NeZero n] in
/-- The vector product with a fixed vector is linear. -/
theorem cross_combination (s r : ℝ) (x y ν : ℝ × ℝ × ℝ) :
    cross (s • x + r • y) ν = s • cross x ν + r • cross y ν := by
  simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

omit [NeZero n] in
/-- A vector transversal to `ν` and its product with `ν`, crossed with `ν`, are independent. -/
theorem eq_zero_of_cross_combination {a ν : ℝ × ℝ × ℝ} (h : cross a ν ≠ 0) {A B : ℝ}
    (e : A • cross a ν + B • cross (cross a ν) ν = 0) : A = 0 ∧ B = 0 := by
  have hq : cross (cross a ν) ν ≠ 0 := by
    intro hq
    have hd := det3_cross_pos h
    have e : det3 (cross a ν) a ν = -(cross (cross a ν) ν).1 * a.1 -
        (cross (cross a ν) ν).2.1 * a.2.1 - (cross (cross a ν) ν).2.2 * a.2.2 := by
      simp only [det3, cross]
      ring
    rw [e, hq] at hd
    simp at hd
  have hperp : (cross a ν).1 * (cross (cross a ν) ν).1 +
      (cross a ν).2.1 * (cross (cross a ν) ν).2.1 +
      (cross a ν).2.2 * (cross (cross a ν) ν).2.2 = 0 := by
    simp only [cross]
    ring
  generalize cross (cross a ν) ν = q at e hq hperp
  generalize cross a ν = p at e h hperp
  have z1 : A * p.1 + B * q.1 = 0 := by simpa using congrArg Prod.fst e
  have z2 : A * p.2.1 + B * q.2.1 = 0 := by simpa using congrArg (fun z => z.2.1) e
  have z3 : A * p.2.2 + B * q.2.2 = 0 := by simpa using congrArg (fun z => z.2.2) e
  obtain rfl : A = 0 := by
    refine (mul_eq_zero.1 (?_ : A * (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) = 0)).resolve_right
      fun hp => ?_
    · linear_combination p.1 * z1 + p.2.1 * z2 + p.2.2 * z3 - B * hperp
    · exact h (Prod.ext (show p.1 = 0 by nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2])
        (Prod.ext (show p.2.1 = 0 by nlinarith [sq_nonneg p.1, sq_nonneg p.2.2])
          (show p.2.2 = 0 by nlinarith [sq_nonneg p.1, sq_nonneg p.2.1])))
  rw [zero_smul, zero_add] at e
  exact ⟨rfl, (smul_eq_zero.1 e).resolve_right hq⟩

omit [NeZero n] in
/-- Two upward vectors transversal to `ν` are joined by two segments of such vectors. -/
theorem exists_relay {a b ν : ℝ × ℝ × ℝ} (ha : 0 < a.2.2 ∧ cross a ν ≠ 0)
    (hb : 0 < b.2.2 ∧ cross b ν ≠ 0) :
    ∃ w : ℝ × ℝ × ℝ, (∀ τ ∈ Icc (0 : ℝ) 1,
      0 < ((1 - τ) • a + τ • w).2.2 ∧ cross ((1 - τ) • a + τ • w) ν ≠ 0) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < ((1 - τ) • w + τ • b).2.2 ∧ cross ((1 - τ) • w + τ • b) ν ≠ 0 := by
  have hheight : ∀ x y : ℝ × ℝ × ℝ, 0 < x.2.2 → 0 < y.2.2 → ∀ τ ∈ Icc (0 : ℝ) 1,
      0 < ((1 - τ) • x + τ • y).2.2 := fun x y hx hy τ hτ => by
    simpa [smul_eq_mul] using (convex_Ioi (0 : ℝ)) hx hy (sub_nonneg.2 hτ.2) hτ.1
      (sub_add_cancel 1 τ)
  by_cases hseg : ∃ τ ∈ Icc (0 : ℝ) 1, cross ((1 - τ) • a + τ • b) ν = 0
  · obtain ⟨τ₀, -, h0⟩ := hseg
    rw [cross_combination] at h0
    have hcont : Continuous fun κ : ℝ => (a + κ • cross a ν).2.2 := by fun_prop
    have h00 : ∀ᶠ κ in 𝓝 (0 : ℝ), 0 < (a + κ • cross a ν).2.2 :=
      hcont.continuousAt.eventually (eventually_gt_nhds (by simpa using ha.1))
    obtain ⟨κ, hκh, hκ⟩ := ((h00.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    refine ⟨a + κ • cross a ν, fun τ hτ => ⟨hheight _ _ ha.1 hκh τ hτ, ?_⟩,
      fun τ hτ => ⟨hheight _ _ hκh hb.1 τ hτ, fun hz => ?_⟩⟩
    · rw [show (1 - τ) • a + τ • (a + κ • cross a ν) = a + (τ * κ) • cross a ν by module]
      exact cross_add_cross_ne_zero ha.2 _
    · have hτ₀ : τ₀ ≠ 0 := fun e => by
        rw [e] at h0
        simp [ha.2] at h0
      obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, cross b ν = μ • cross a ν := by
        refine ⟨-(1 - τ₀) / τ₀, ?_⟩
        calc cross b ν = τ₀⁻¹ • τ₀ • cross b ν := by
              rw [smul_smul, inv_mul_cancel₀ hτ₀, one_smul]
          _ = _ := by
              rw [eq_neg_of_add_eq_zero_right h0, smul_neg, smul_smul, ← neg_smul]
              congr 1
              ring
      have hw : cross (a + κ • cross a ν) ν = cross a ν + κ • cross (cross a ν) ν := by
        simpa using cross_combination 1 κ a (cross a ν) ν
      rw [cross_combination, hw, hμ, smul_add, smul_smul, smul_smul, add_right_comm,
        ← add_smul] at hz
      obtain ⟨hA, hB⟩ := eq_zero_of_cross_combination ha.2 hz
      have hτ1 : τ = 1 := by
        linarith [(mul_eq_zero.1 hB).resolve_right (ne_of_gt hκ)]
      rw [hτ1] at hA
      simp only [sub_self, zero_add, one_mul] at hA
      rw [hA, zero_smul] at hμ
      exact hb.2 hμ
  · push Not at hseg
    refine ⟨b, fun τ hτ => ⟨hheight _ _ ha.1 hb.1 τ hτ, hseg τ hτ⟩, fun τ hτ => ?_⟩
    rw [show (1 - τ) • b + τ • b = b by module]
    exact hb

/-- **The value does not depend on the upward directions.** -/
theorem upVal_eq_upVal {D : Drawing N} (hD : D.IsGood) {a b : Fin N.vertices → ℝ × ℝ × ℝ}
    (ha : IsUp D a) (hb : IsUp D b) : upVal v D a = upVal v D b := by
  choose w h1 h2 using fun c => exists_relay (ha c) (hb c)
  exact (upVal_eq_of_segment v hD fun τ hτ c => h1 c τ hτ).trans
    (upVal_eq_of_segment v hD fun τ hτ c => h2 c τ hτ)

open Classical in
/-- **The value of a drawing of a web.** -/
def goodVal (D : Drawing N) : ValHom v N :=
  if h : ∃ up, IsUp D up then upVal v D h.choose else 0

/-- **The value is that with any adapted choice.** -/
theorem drawingVal_eq_goodVal {D : Drawing N} {C : Choice N} (hD : D.IsGood)
    (hC : C.IsAdapted D) : drawingVal v D C = goodVal v D := by
  have h : ∃ up, IsUp D up := ⟨_, hC.isUp⟩
  rw [goodVal, dif_pos h, drawingVal_eq_upVal v hD hC]
  exact upVal_eq_upVal v hD hC.isUp h.choose_spec

/-- The value with any fitting upward directions. -/
theorem upVal_eq_goodVal {D : Drawing N} {up : Fin N.vertices → ℝ × ℝ × ℝ} (hD : D.IsGood)
    (hup : IsUp D up) : upVal v D up = goodVal v D := by
  have h : ∃ up, IsUp D up := ⟨_, hup⟩
  rw [goodVal, dif_pos h]
  exact upVal_eq_upVal v hD hup h.choose_spec

/-- **The value is constant along smooth paths of drawings of webs.** -/
theorem goodVal_eq_of_path {D : ℝ → Drawing N} {δ : ℝ} (hδ : 0 < δ)
    (hgood : ∀ t, (D t).IsGood)
    (hst : ∀ t, ∀ x : Fin N.edges × Bool, ∀ s, |s - endTime x.2| ≤ δ →
      (D t).edge x.1 s = (D t).reading.pos x + (s - endTime x.2) • (D t).reading.vel x ∧
        (D t).edgeFraming x.1 s = (D t).reading.frame x)
    (hsm : ∀ t (C : Choice N), IsSmoothFamilyAt D (fun _ => C) t) (a b : ℝ) :
    goodVal v (D a) = goodVal v (D b) := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun t => goodVal v (D t))
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_) a b
  obtain ⟨up, hup⟩ := IsUp.exists_isUp (hgood t₀)
  have hev : ∀ᶠ t in 𝓝 t₀, IsUp (D t) up := by
    refine eventually_all.2 fun c => ?_
    have hc : ContinuousAt (fun t => cross (up c) (vertexFrame (D t) c)) t₀ :=
      (contDiffAt_cross contDiffAt_const ((hsm t₀ ⟨up, fun _ => 0⟩).frame _)).continuousAt
    exact (hc.eventually_ne (hup c).2).mono fun t ht => ⟨(hup c).1, ht⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  -- reparametrise the neighbourhood by the line
  set φ : ℝ → ℝ → ℝ := fun t u => t₀ + smoothStep 0 1 u * (t - t₀) with hφ
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  have hmem : ∀ u, φ t u ∈ Metric.ball t₀ ε := fun u => by
    simpa [hφ, smul_eq_mul] using (convex_ball t₀ ε).add_smul_sub_mem (Metric.mem_ball_self hε) ht
      ⟨smoothStep_nonneg 0 1 u, smoothStep_le_one 0 1 u⟩
  have hφs : ∀ u, ContDiffAt ℝ ∞ (φ t) u := fun u =>
    (contDiff_const.add ((contDiff_smoothStep 0 1).mul contDiff_const)).contDiffAt
  have key := (isLocallyConstant_upVal v (D := fun u => D (φ t u)) (up := fun _ => up) hδ
    (fun u => hgood _) (fun u => hball (hmem u)) (fun u => hst _)
    fun u θ => IsSmoothFamilyAt.comp (hsm _ ⟨up, θ⟩) (hφs u)).apply_eq_of_preconnectedSpace 0 1
  have e0 : φ t 0 = t₀ := by simp [hφ, smoothStep_of_le zero_lt_one]
  have e1 : φ t 1 = t := by simp [hφ, smoothStep_of_ge zero_lt_one]
  simp only [e0, e1] at key
  rw [← upVal_eq_goodVal v (hgood t₀) hup, ← upVal_eq_goodVal v (hgood t) (hball ht), key]

end Skein.SLnCounit

end
