import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.Circles
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.SurfaceBlackboard

/-!
# The components among the rims

The circle of a component crosses the rim of the handle of a letter once, at the top of the arc,
if the tunnel of the letter is on the component, and misses it otherwise. Along the circles of
the components the surface is nowhere vertical, so the direction along the surface across one
of them is nowhere at right angles to the blackboard field.

## Main results

* `Canon.SurgeryDiagram.meetsOnce_componentCurve`,
  `Canon.SurgeryDiagram.disjoint_componentCurve`: components against rims;
* `Canon.SurgeryDiagram.fderiv_componentCurve_vertical_ne_zero`;
* `Canon.RegularFunction.LevelCollar.inner_across_blackboardField_ne_zero`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Where the zero set is not vertical, across a band of it is not at right angles to the
blackboard field of the core. -/
theorem RegularFunction.LevelCollar.inner_across_blackboardField_ne_zero {f : RegularFunction}
    (C : f.LevelCollar) (b : SignedBand f.ZeroSet) (t : ℝ)
    (h : fderiv ℝ f.toFun (RegularFunction.incl (b.core t)) (EuclideanSpace.single 2 1) ≠ 0) :
    ⟪C.layerCollar.across b 0 t, blackboardField (C.layerCollar.levelCore b 0) t⟫ ≠ 0 := by
  set c := C.layerCollar
  intro h0
  set v := c.across b 0 t with hv
  set γ := c.levelCore b 0
  have hfr := SurgeryDiagram.isFraming_across c b 0
  -- the band lies in the zero set, so both directions are tangent to it
  have hzero : ∀ q : ℝ × ℝ, f.toFun (c.thickBand b 0 (q, 0)) = 0 := fun q => by
    show f.toFun (C.toFun (b.band q, 0 + 0)) = 0
    rw [add_zero, C.apply_zero, RegularFunction.toFun_incl]
  have hcore : RegularFunction.incl (b.core t) = c.thickBand b 0 ((t, 0), 0) := by
    show _ = C.toFun (b.band (t, 0), 0 + 0)
    rw [add_zero, C.apply_zero]
    rfl
  rw [hcore] at h
  set L := fderiv ℝ f.toFun (c.thickBand b 0 ((t, 0), 0))
  have hL : ∀ a : ℝ × ℝ, L (fderiv ℝ (c.thickBand b 0) ((t, 0), 0) (a, 0)) = 0 := fun a => by
    have hq : HasDerivAt (fun s : ℝ => (((t, 0) + s • a : ℝ × ℝ), (0 : ℝ))) (a, 0) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const a).const_add _).congr_deriv (one_smul _ a)).prodMk
        (hasDerivAt_const _ _)
    have hb := ((c.contDiff_thickBand b 0).differentiable (by simp)
      ((t, 0), 0)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hq (by simp)
    have hf := (f.contDiff.differentiable (by simp)
      (c.thickBand b 0 ((t, 0), 0))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hb (by simp)
    exact hf.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => hzero _))
  have hLv : L v = 0 := hL (0, 1)
  have hLd : L (deriv γ t) = 0 := by
    rw [show deriv γ t = _ from (c.hasDerivAt_thickBand b 0 t).deriv]
    exact hL (1, 0)
  have hdot : v 0 * -(deriv γ t 1) + v 1 * deriv γ t 0 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h0
    simp [blackboardField] at h0
    linarith
  set d := deriv γ t
  -- a tangent vector without plane part is zero
  have hup : ∀ u : E3, L u = 0 → u 0 = 0 → u 1 = 0 → u = 0 := fun u hu u0 u1 => by
    have e : u = u 2 • EuclideanSpace.single 2 1 := by ext i; fin_cases i <;> simp [u0, u1]
    rw [e, map_smul, smul_eq_mul] at hu
    rw [e, (mul_eq_zero.1 hu).resolve_right h, zero_smul]
  have hN : d 0 ^ 2 + d 1 ^ 2 ≠ 0 := fun hN => by
    have e0 : d 0 = 0 := by nlinarith [sq_nonneg (d 1)]
    have e1 : d 1 = 0 := by nlinarith [sq_nonneg (d 0)]
    exact c.deriv_thickBand_ne_zero b 0 t (hup d hLd e0 e1)
  set a := (v 0 * d 0 + v 1 * d 1) / (d 0 ^ 2 + d 1 ^ 2)
  refine hfr.ne_smul_deriv t a (sub_eq_zero.1 (hup (v - a • d) ?_ ?_ ?_))
  · rw [map_sub, map_smul, hLv, hLd, smul_zero, sub_zero]
  all_goals
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, a]
    field_simp
  · linear_combination -(d 1) * hdot
  · linear_combination d 0 * hdot

namespace SurgeryDiagram

open BraidSurgery (flow tunnel overPos)
open RegularFunction (incl unitLoop)

variable {n : ℕ} (w : BraidWord (n + 1)) [NeZero w.length]

omit [NeZero w.length] in
/-- The top of the arc over the hole is on the rim. -/
theorem rimDisc_I : rimDisc Complex.I = (0, 0, overHeight 0) := by
  rw [overHeight, zero_pow two_ne_zero, sub_zero, ← eq_overLevel le_rfl]
  · norm_num [rimDisc]
  · norm_num [potential, holeDist, weight_rim]

theorem injective_fderiv_handlePoint (t : Fin (codeWord w).length) (P : ℝ × ℝ × ℝ) :
    Injective (fderiv ℝ (handlePoint w t) P) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hne => ?_
  have hl : HasDerivAt (fun s : ℝ => P + s • u) u 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add P).congr_deriv (one_smul _ u)
  obtain ⟨d, hd, h⟩ := hasDerivAt_toStrip_comp w (k := ((t : ℕ) : ℤ)) hl hne
  have hc : ContDiff ℝ ∞ (handlePoint w t) := by
    rw [funext (handlePoint_eq w t)]
    exact (contDiff_stripPoint w).comp (contDiff_toStrip w _)
  have hder := (hc.differentiable (by simp) P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by simp)
  rw [hu] at hder
  refine deriv_stripPoint_comp_ne_zero w h hd ?_
  simpa only [← handlePoint_eq, Function.comp_def] using hder.deriv

/-- About a tunnel the strand runs on the arc over the handle. -/
theorem stripPoint_trackLoop_tunnel {x : BraidSurgery.Place (codeWord w)} {i : ℕ}
    {t : Fin (codeWord w).length} (h : (flow (codeWord w) ^ i) x = tunnel (codeWord w) t) {τ : ℝ}
    (hτ : |τ| ≤ 8) :
    stripPoint w (trackLoop w x (i + (1 / 2 + handleScale * τ))) =
      handlePoint w t (0, -(handleSign (codeWord w) t * τ),
        overHeight (-(handleSign (codeWord w) t * τ))) := by
  set u := 1 / 2 + handleScale * τ with hu
  have hu' : u ∈ Icc (0 : ℝ) 1 := by
    rw [abs_le] at hτ
    constructor <;> rw [hu, handleScale] <;> linarith
  have hcode : codeStep w ((x.1 : ℕ) + (i : ℤ)) = t := by
    rw [← placeAt_fst w (strandAt w x), placeAt_strandAt_add, h]
    rfl
  have e : ((x.1 : ℕ) : ℝ) + (i + u) = (((x.1 : ℕ) + (i : ℤ) : ℤ) : ℝ) + u := by
    push_cast; ring
  have hp := Spot.point_ofHandle (w := w) (t := t) (q := overPos (codeWord w) t)
    (r := BraidSurgery.Role.centre) (τ := τ) (.inl ⟨rfl, rfl⟩) hτ
  simp only [Spot.handleCurve, if_true, modelPoint, sideSign, zero_mul, add_zero, ← hu] at hp
  rw [trackLoop, e, strandsOf_laneOf w _ _ hu', placeAt_strandAt_add, hcode, stripPoint_step,
    hcode, h, handlePoint_eq, hp]
  simp [tunnel]

omit [NeZero w.length] in
theorem inBox_rimDisc (t : Fin (codeWord w).length) {z : ℂ} (hz : ‖z‖ = 1) :
    Spot.InBox (w := w) t (rimDisc z) := by
  have h := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
  have : |z.re / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  constructor <;> simp only [rimDisc, abs_zero, mul_zero, add_zero, sub_zero] <;> linarith

/-- A component meets a rim only at the top of the arc, where its tunnel is on it. -/
theorem eq_top_of_trackLoop_eq_rim {x : BraidSurgery.Place (codeWord w)}
    (hx : x ∈ (flow (codeWord w)).support) {t : Fin (codeWord w).length} {z : ℂ} (hz : ‖z‖ = 1)
    {ρ : ℝ} (e : stripPoint w (trackLoop w x ρ) = handlePoint w t (rimDisc z)) :
    z = Complex.I ∧ ∃ i : ℕ, ∃ m : ℤ, i < trackPeriod w x ∧
      (flow (codeWord w) ^ i) x = tunnel (codeWord w) t ∧
      ρ = i + 1 / 2 + m * trackPeriod w x := by
  obtain ⟨S, m, hS, hp, hs⟩ := exists_isTrackSpot w x hx ρ
  rw [← hp, handlePoint_eq] at e
  cases S with
  | lane t' q r u => exact absurd e (Spot.point_lane_ne_box hS (inBox_rimDisc w t hz))
  | handle t' r p =>
    obtain ⟨rfl, hP⟩ := Spot.box_inj hS (inBox_rimDisc w t hz) e
    obtain ⟨i, hi, (⟨rfl, hf, hρ⟩ | ⟨rfl, hf, hρ⟩)⟩ := hs
    · simp only [modelPoint, rimDisc, Prod.mk.injEq] at hP
      obtain ⟨hre, rfl, him⟩ := hP
      have h0 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) rimDisc_I
      simp only [rimDisc, Complex.I_im] at h0
      rw [← h0] at him
      refine ⟨Complex.ext (by simp; linarith) (by simp; linarith), i, m, hi, hf, ?_⟩
      linear_combination hρ
    · simp only [modelPoint, rimDisc, Prod.mk.injEq] at hP
      have := abs_le.1 ((Complex.abs_im_le_norm z).trans hz.le)
      linarith [hP.2.2]

variable {x : BraidSurgery.Place (codeWord w)} (hx : x ∈ (flow (codeWord w)).support)
  {t : Fin (codeWord w).length} {r : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet}
  (hr : ∀ s, incl (r s) = handlePoint w t (rimDisc (unitLoop s)))

include hr

/-- A component misses the rims of the tunnels off it. -/
theorem disjoint_componentCurve (h : ¬ (flow (codeWord w)).SameCycle x (tunnel (codeWord w) t)) :
    Disjoint (componentCurve w x hx).range r.range :=
  disjoint_left.2 fun p ⟨a, ha⟩ ⟨b, hb⟩ => h <| by
    obtain ⟨-, i, m, -, hi, -⟩ := eq_top_of_trackLoop_eq_rim w hx (norm_unitLoop b)
      ((congrArg incl (ha.trans hb.symm)).trans (hr b))
    exact ⟨i, hi⟩

/-- A component crosses the rim of a tunnel on it once. -/
theorem meetsOnce_componentCurve (h : (flow (codeWord w)).SameCycle x (tunnel (codeWord w) t)) :
    (componentCurve w x hx).MeetsOnce r := by
  have hT : (0 : ℝ) < trackPeriod w x := by
    exact_mod_cast Equiv.Perm.length_toList_pos_of_mem_support _ _ hx
  set T := ((trackPeriod w x : ℕ) : ℝ)
  have hc : ∀ a, incl (componentCurve w x hx a) = stripPoint w (trackLoop w x (T * a)) :=
    fun _ => rfl
  have hper : Periodic (fun ρ => stripPoint w (trackLoop w x ρ)) T :=
    fun ρ => stripPoint_trackLoop_add w x ρ
  have key : ∀ a b, componentCurve w x hx a = r b → unitLoop b = Complex.I ∧
      ∃ i : ℕ, ∃ m : ℤ, i < trackPeriod w x ∧
        (flow (codeWord w) ^ i) x = tunnel (codeWord w) t ∧ T * a = i + 1 / 2 + m * T :=
    fun a b e => eq_top_of_trackLoop_eq_rim w hx (norm_unitLoop b)
      ((congrArg incl e).trans (hr b))
  refine ⟨fun a b e => RegularFunction.span_velocity_eq_top e ?_, ?_⟩
  · obtain ⟨hz, i, m, -, hi, hρ⟩ := key a b e
    set ε := handleSign (codeWord w) t
    -- the strand in handle coordinates about the crossing
    set τ : ℝ → ℝ := fun a' => (T * a' - m * T - i - 1 / 2) / handleScale
    have hτ : HasDerivAt τ (T / handleScale) a :=
      ((((((hasDerivAt_id' a).const_mul T).sub_const _).sub_const _).sub_const _).div_const
        _).congr_deriv (by rw [mul_one])
    have hτ0 : τ a = 0 := by simp only [τ, hρ]; ring
    have hA : HasDerivAt (fun a' => -(ε * τ a')) (-(ε * (T / handleScale))) a :=
      (hτ.const_mul ε).fun_neg
    set A : ℝ → ℝ × ℝ × ℝ := fun a' => (0, -(ε * τ a'), overHeight (-(ε * τ a')))
    have hA' : HasDerivAt A (0, -(ε * (T / handleScale)),
        deriv overHeight (-(ε * τ a)) * -(ε * (T / handleScale))) a :=
      (hasDerivAt_const a (0 : ℝ)).prodMk (hA.prodMk
        ((contDiff_overHeight.differentiable (by simp) _).hasDerivAt.comp a hA))
    have hev : (fun a' => incl (componentCurve w x hx a')) =ᶠ[𝓝 a] handlePoint w t ∘ A := by
      filter_upwards [hτ.continuousAt.abs.eventually_lt continuousAt_const
        (show |τ a| < 8 by norm_num [hτ0])] with a' ha
      have e' := stripPoint_trackLoop_tunnel w hi ha.le
      rw [show (i : ℝ) + (1 / 2 + handleScale * τ a') = T * a' - m * T by
        simp only [τ]; field_simp [handleScale_pos.ne']; ring] at e'
      rw [hc, comp_apply, ← e']
      exact (hper.sub_int_mul_eq m).symm
    have hC : ContDiff ℝ ∞ (handlePoint w t) := by
      rw [funext (handlePoint_eq w t)]
      exact (contDiff_stripPoint w).comp (contDiff_toStrip w _)
    have hrd : Differentiable ℝ fun u => rimDisc (unitLoop u) :=
      (contDiff_rimDisc.comp RegularFunction.contDiff_unitLoop).differentiable (by simp)
    have hr0 : (deriv (fun u => rimDisc (unitLoop u)) b).2.1 = 0 :=
      (hasDerivAt_components (hrd b).hasDerivAt).2.1.unique (hasDerivAt_const b 0)
    have hAb : A a = rimDisc (unitLoop b) := by
      rw [hz, rimDisc_I]
      simp only [A, hτ0, mul_zero, neg_zero]
    set F := fderiv ℝ (handlePoint w t) (A a)
    have hH := (hC.differentiable (by simp) (A a)).hasFDerivAt
    have e1 : deriv (fun a' => incl (componentCurve w x hx a')) a = F (deriv A a) :=
      ((hH.comp_hasDerivAt a hA'.differentiableAt.hasDerivAt).congr_of_eventuallyEq hev).deriv
    have e2 : deriv (fun u => incl (r u)) b = F (deriv (fun u => rimDisc (unitLoop u)) b) :=
      ((hH.comp_hasDerivAt_of_eq b (hrd b).hasDerivAt hAb).congr_of_eventuallyEq
        (.of_forall hr)).deriv
    rw [linearIndependent_fin2]
    refine ⟨RegularFunction.deriv_incl_ne_zero r b, fun c hcd => ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, e1, e2, ← map_smul] at hcd
    have h1 := congrArg (fun v : ℝ × ℝ × ℝ => v.2.1) (injective_fderiv_handlePoint w t _ hcd)
    simp only [Prod.smul_snd, Prod.smul_fst, hr0, smul_zero, hA'.deriv] at h1
    exact neg_ne_zero.2 (mul_ne_zero (handleSign_ne_zero _ _)
      (div_ne_zero hT.ne' handleScale_pos.ne')) h1.symm
  · obtain ⟨i, hi, hf⟩ := h.exists_pow_eq'
    have htop : incl (componentCurve w x hx ((i + 1 / 2) / T)) =
        handlePoint w t (rimDisc Complex.I) := by
      have e := stripPoint_trackLoop_tunnel w hf (τ := 0) (by norm_num)
      rw [mul_zero, add_zero, mul_zero, neg_zero] at e
      rw [hc, mul_div_cancel₀ _ hT.ne', e]
      rw [rimDisc_I]
    rw [ncard_eq_one]
    refine ⟨componentCurve w x hx ((i + 1 / 2) / T),
      eq_singleton_iff_unique_mem.2 ⟨⟨mem_range_self _, ?_⟩, ?_⟩⟩
    · obtain ⟨b, hb⟩ : Complex.I ∈ range unitLoop := by simp [RegularFunction.range_unitLoop]
      exact ⟨b, RegularFunction.isEmbedding_incl.injective (by rw [htop, hr, hb])⟩
    · rintro p ⟨⟨a, rfl⟩, b, hb⟩
      refine RegularFunction.isEmbedding_incl.injective ?_
      rw [htop, ← hb, hr, (key a b hb.symm).1]

omit hr

omit [NeZero w.length] in
/-- The vertical derivative of the function at a point in the coordinates of a handle. -/
theorem hasDerivAt_bump_sub_vertical_neg {X W H : ℝ}
    (h : X = 0 ∧ H = overHeight W ∨ W = 0 ∧ H = 0) :
    ∃ d < 0, HasDerivAt (fun h' => bump X W h' - h') d H := by
  have hfar : 2 ≤ W ^ 2 → ∀ᶠ h' in 𝓝 H, bump X W h' - h' = -h' := by
    intro hW
    have : 7 / 4 < H + W ^ 2 := by
      rcases h with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · rw [overHeight_eq_zero hW]; linarith
      · norm_num at hW
    filter_upwards [eventually_gt_nhds (show 7 / 4 - W ^ 2 < H by linarith)] with h' hh
    have hd : 3 / 8 ≤ holeDist X (h' + W ^ 2) := by
      unfold holeDist; nlinarith [sq_nonneg X]
    simp [bump, weight_eq_one hd]
  rcases le_or_gt 2 (W ^ 2) with hW | hW
  · exact ⟨-1, by norm_num, (hasDerivAt_id' H).fun_neg.congr_of_eventuallyEq (hfar hW)⟩
  · have e : ∀ h', bump X W h' - h' = W ^ 2 - potential X (h' + W ^ 2) :=
      fun h' => bump_sub_eq hW.le
    simp only [e]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨_, neg_lt_zero.2 (deriv_potential_zero_pos (three_halves_le_overLevel (W ^ 2))),
        ?_⟩
      exact (((hasDerivAt_potential_zero _).comp_of_eq (overHeight W)
        ((hasDerivAt_id' (overHeight W)).add_const (W ^ 2))
        (overHeight_add_sq W).symm).congr_deriv (mul_one _)).const_sub _
    · refine ⟨-1, by norm_num, (hasDerivAt_id' (0 : ℝ)).fun_neg.congr_of_eventuallyEq ?_⟩
      filter_upwards [eventually_le_nhds (show (0 : ℝ) < 3 / 8 by norm_num)] with h' hh
      rw [zero_pow two_ne_zero, add_zero, potential_eq_self_of_le hh, zero_sub]

/-- Along the components the surface is nowhere vertical. -/
theorem fderiv_componentCurve_vertical_ne_zero (a : ℝ) :
    fderiv ℝ (surfaceFun w) (incl (componentCurve w x hx a)) (EuclideanSpace.single 2 1) ≠ 0 := by
  obtain ⟨S, m, hS, hp, hs⟩ := exists_isTrackSpot w x hx ((trackPeriod w x : ℝ) * a)
  rw [show incl (componentCurve w x hx a) = S.point w from hp.symm]
  set P := S.point w with hP
  set e₂ : E3 := EuclideanSpace.single 2 1
  set γ : ℝ → E3 := fun s => P + s • e₂
  have hγ : HasDerivAt γ e₂ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add P).congr_deriv (one_smul _ e₂)
  have hγ0 : γ 0 = P := by simp [γ]
  suffices h : ∃ d < 0, HasDerivAt (fun s => surfaceFun w (γ s)) d 0 by
    obtain ⟨d, hd, h⟩ := h
    have := ((contDiff_surfaceFun w).differentiable (by simp) P).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hγ hγ0.symm
    exact (this.unique h).trans_ne hd.ne
  have htend : Tendsto γ (𝓝 0) (𝓝 P) := hγ0 ▸ hγ.continuousAt.tendsto
  by_cases hk : ∃ k, P ∈ handleWindow w k
  · obtain ⟨k, hk⟩ := hk
    have hq := handlePoint_handleCoords w k hk.1
    obtain ⟨hpos, ht, hrad, hz⟩ := hk
    set q := handleCoords w k P with hqdef
    have e1 : q.1 - handleSign (codeWord w) k * q.2.1 = timeOffset w k P := by
      simp only [q, handleCoords]
      linear_combination (timeOffset w k P / 2) * handleSign_mul_self w k
    have hbox : Spot.InBox (w := w) k q := by
      refine ⟨?_, by rw [e1]; linarith⟩
      have hε := abs_handleSign (codeWord w) k
      have h1 : |q.1| < 4 := by
        have := abs_add_le (timeOffset w k P) (handleSign (codeWord w) k * radialOffset w k P)
        rw [abs_mul, hε, one_mul] at this
        simp only [q, handleCoords, abs_div, abs_two]
        linarith
      have h2 : |q.2.1| < 4 := by
        have := abs_sub (radialOffset w k P) (handleSign (codeWord w) k * timeOffset w k P)
        rw [abs_mul, hε, one_mul] at this
        simp only [q, handleCoords, abs_div, abs_two]
        linarith
      linarith
    rw [handlePoint_eq] at hq
    have hmodel : q.1 = 0 ∧ q.2.2 = overHeight q.2.1 ∨ q.2.1 = 0 ∧ q.2.2 = 0 := by
      rw [hP] at hq
      cases S with
      | lane t q' r u => exact absurd hq.symm (Spot.point_lane_ne_box hS hbox)
      | handle t' r p =>
        obtain ⟨rfl, e⟩ := Spot.box_inj hbox hS hq
        rw [e]
        obtain ⟨i, -, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ := hs
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨by simp [modelPoint, sideSign], rfl⟩
    obtain ⟨d, hd, hder⟩ := hasDerivAt_bump_sub_vertical_neg hmodel
    refine ⟨d, hd, ?_⟩
    have hline : HasDerivAt (fun s => q.2.2 + s / handleScale) (1 / handleScale) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).div_const _).const_add _
    refine (((hder.comp_of_eq (0 : ℝ) hline (by simp)).const_mul handleScale).congr_deriv (by
      field_simp [handleScale_pos.ne'])).congr_of_eventuallyEq ?_
    filter_upwards [htend.eventually ((isOpen_handleWindow w k).mem_nhds ⟨hpos, ht, hrad, hz⟩)]
      with s hs
    rw [surfaceFun_of_mem_handleWindow w hs]
    simp [γ, e₂, q, handleCoords, timeOffset, radialOffset, alongRay, acrossRay, add_div]
  · simp only [not_exists] at hk
    have hnorm : ‖P‖ ^ 2 < 2 := by
      have hstrip : 0 ≤ (S.strip w).2.1 ∧ |(S.strip w).2.2| ≤ 1 / 4 := by
        cases S with
        | lane t q r u =>
          obtain ⟨-, hd⟩ := hS.2.1
          have hd' := diagStep_mem u
          have hs' := abs_le.1 (abs_sideSign_le r)
          have h1 : ((q : ℕ) : ℝ) ≤ n := by exact_mod_cast Fin.is_le q
          have h2 : (((BraidSurgery.exchange (codeWord w) t q : Fin (n + 1)) : ℕ) : ℝ) ≤ n := by
            exact_mod_cast Fin.is_le _
          refine ⟨?_, by norm_num [Spot.strip]⟩
          show 0 ≤ laneX q (BraidSurgery.exchange (codeWord w) t q) u + sideSign r * sideShift
          norm_num [laneX, sideShift, handleScale]
          nlinarith [hd'.1, hd'.2]
        | handle t r p =>
          obtain ⟨hbox, -⟩ := hS
          have h1 := (abs_le.1 (abs_toStrip_sub_le w ((t : ℕ) : ℤ) hbox.le).2).1
          have h2 := one_le_letterMid w (codeStep w ((t : ℕ) : ℤ))
          set M := modelPoint (handleSign (codeWord w) t) r p with hM
          refine ⟨?_, ?_⟩
          · show 0 ≤ (toStrip w _ M).2.1
            norm_num [handleScale] at h1
            linarith
          · have hb := bump_modelPoint (handleSign_sq (codeWord w) t) r p
            rw [← hM] at hb
            have hH : |M.2.2| < 5 := by
              rcases lt_or_ge |M.2.2| 4 with hH | hH
              · linarith
              · rw [← hb, bump_eq_zero_of_large (.inr (.inr hH)), abs_zero]; norm_num
            show |(toStrip w ((t : ℕ) : ℤ) M).2.2| ≤ 1 / 4
            simp only [toStrip, abs_mul, abs_of_pos handleScale_pos]
            rw [handleScale]
            linarith
      rw [hP, Spot.point, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs, stripPoint, StrandSystem.sweep]
      have hexp : Real.exp (-(S.strip w).2.1) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hstrip.1])
      have hz := sq_le_sq' (abs_le.1 hstrip.2).1 (abs_le.1 hstrip.2).2
      simp
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      nlinarith [Real.exp_pos (-(S.strip w).2.1)]
    refine ⟨-1, by norm_num,
      ((hasDerivAt_id' (0 : ℝ)).const_add (P 2)).fun_neg.congr_of_eventuallyEq ?_⟩
    filter_upwards [htend.eventually (eventually_all.2 fun k =>
        handleBump_eventually_eq_zero w k (hk k)),
      htend.eventually (((continuous_norm.pow 2).continuousAt).eventually_lt continuousAt_const
        hnorm)] with s hs hn
    rw [surfaceFun_eq_neg w hn.le hs]
    simp [γ, e₂]

end SurgeryDiagram

end Canon
