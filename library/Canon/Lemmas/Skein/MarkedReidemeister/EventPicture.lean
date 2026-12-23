/-
The picture over a disc of the shadows of a family of core systems, and the three events of the
shadows read on it.
-/
import Canon.Lemmas.Diagram.EventCurves
import Canon.Lemmas.Skein.Fibred.ClosedEvents
import Canon.Lemmas.Skein.Fibred.ClosedPictureFamily
import Canon.Lemmas.Skein.Fibred.ShadowEvents

/-!
# Events of shadows, read on a picture over a disc

Let `p : M → F` be fibred and let `C u` be a smooth family of core systems of `M` which moves
only over a disc of the base chart `e` of a fibre chart.  The event theorems for families of
closed plane curves use only the curves near the point of the event.  This file provides the
family of closed plane curves on which they are run: a picture `K` which shows the shadows of
the cores over a round disc of the chart about the point of the event, and the proof that a
cusp, a tangency or a triple point of the shadows is one of the picture.

## Main definitions

* `Skein.Fibred.IsDiscPicture`: the family `K` of systems of closed plane curves shows the
  shadows of the family `C` over a closed disc of the chart, at the times of `[0, 1]`.

## Main results

* `Skein.Fibred.IsLocalCoreFamily.exists_isDiscPicture`: a family which moves only over a disc
  of the chart has a picture over every disc about a point of the chart.
* `Skein.Fibred.IsCuspEvent.isLocalCusp`, `Skein.Fibred.IsTangencyEvent.isLocalTangency`,
  `Skein.Fibred.IsTripleEvent.isLocalTriple`: the events of the shadows are events of the
  picture, at the parameters multiplied by `2π`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.Fibred

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {C : ℝ → Fin n → ℝ → M}
  {K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}

/-- The family `K` of systems of closed plane curves of period `2π` **shows the shadows of the
family `C` over the closed disc** with centre `x` and radius `R` of the chart `e`, at the times
of `[0, 1]`: it is jointly smooth; where `K u l (2π s)` lies in the disc, the shadow of
`C u l s` lies in the domain of the chart and is `K u l (2π s)` in the chart; and where the
shadow of `C u l s` lies in the domain of the chart and in the disc, it is `K u l (2π s)`. -/
structure IsDiscPicture (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (C : ℝ → Fin n → ℝ → M) (K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Prop where
  /-- The family is jointly smooth. -/
  contDiff : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 l q.2
  /-- The curves are closed, of period `2π`. -/
  periodic : ∀ u l, Function.Periodic (K u l) (2 * Real.pi)
  /-- Where the picture is in the disc it shows the shadow. -/
  eq_of_mem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, K u l (2 * Real.pi * s) ∈ Metric.closedBall x R →
    p (C u l s) ∈ e.source ∧ e (p (C u l s)) = K u l (2 * Real.pi * s)
  /-- Where the shadow is in the disc the picture shows it. -/
  eq_of_mem' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, p (C u l s) ∈ e.source →
    e (p (C u l s)) ∈ Metric.closedBall x R → K u l (2 * Real.pi * s) = e (p (C u l s))

namespace IsDiscPicture

omit [TopologicalSpace M]

variable {x : EuclideanSpace ℝ (Fin 2)} {R : ℝ}

/-- The curves of a picture over a disc are smooth. -/
theorem contDiff_curve (hK : IsDiscPicture p e C K x R) (u : ℝ) (l : Fin n) :
    ContDiff ℝ ∞ (K u l) :=
  Reidemeister.Smooth.contDiff_of_contDiff_uncurry (f := fun u t => K u l t) (hK.contDiff l) u

/-- The curves of a picture over a disc depend continuously on the time and the rescaled
parameter. -/
theorem continuous_rescaled (hK : IsDiscPicture p e C K x R) (l : Fin n) :
    Continuous fun q : ℝ × ℝ => K q.1 l (2 * Real.pi * q.2) :=
  (hK.contDiff l).continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))

/-- At a parameter whose shadow is the point of the chart over which the disc is centred, the
picture is at the centre of the disc. -/
theorem eq_center {y : F} (hK : IsDiscPicture p e C K (e y) R) (hR : 0 ≤ R) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hy : y ∈ e.source) {l : Fin n} {s : ℝ} (h : p (C u l s) = y) :
    K u l (2 * Real.pi * s) = e y := by
  rw [hK.eq_of_mem' u hu l s (h ▸ hy) (by rw [h]; exact Metric.mem_closedBall_self hR), h]

/-- Near a time of `(0, 1)` and a parameter at which the curve of the picture is inside the
open disc, the shadows and their velocities, read in the chart, are those of the picture. -/
theorem eventually_eq_and_deriv (hK : IsDiscPicture p e C K x R) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) {l : Fin n} {s : ℝ}
    (h : K u l (2 * Real.pi * s) ∈ Metric.ball x R) :
    ∀ᶠ q in 𝓝 (u, s), e (p (C q.1 l q.2)) = K q.1 l (2 * Real.pi * q.2) ∧
      deriv (fun s => e (p (C q.1 l s))) q.2 =
        (2 * Real.pi) • deriv (K q.1 l) (2 * Real.pi * q.2) := by
  have hopen : IsOpen {q : ℝ × ℝ | q.1 ∈ Ioo (0 : ℝ) 1 ∧
      K q.1 l (2 * Real.pi * q.2) ∈ Metric.ball x R} :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (Metric.isOpen_ball.preimage (hK.continuous_rescaled l))
  filter_upwards [hopen.mem_nhds ⟨hu, h⟩] with q hq
  have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq.1
  refine ⟨(hK.eq_of_mem q.1 hq1 l q.2 (Metric.ball_subset_closedBall hq.2)).2, ?_⟩
  have hslice : IsOpen {s' : ℝ | K q.1 l (2 * Real.pi * s') ∈ Metric.ball x R} :=
    Metric.isOpen_ball.preimage
      ((hK.contDiff_curve q.1 l).continuous.comp (continuous_const.mul continuous_id))
  refine deriv_shadow_eq_of_eventually_eq (f := fun s => e (p (C q.1 l s))) ?_
  filter_upwards [hslice.mem_nhds hq.2] with s' hs'
  exact ((hK.eq_of_mem q.1 hq1 l s' (Metric.ball_subset_closedBall hs')).2).symm

/-- The velocity of the shadow, read in the chart, at a time of `(0, 1)` and a parameter at
which the curve of the picture is inside the open disc. -/
theorem deriv_shadow (hK : IsDiscPicture p e C K x R) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {l : Fin n} {s : ℝ} (h : K u l (2 * Real.pi * s) ∈ Metric.ball x R) :
    deriv (fun s => e (p (C u l s))) s = (2 * Real.pi) • deriv (K u l) (2 * Real.pi * s) :=
  (hK.eventually_eq_and_deriv hu h).self_of_nhds.2

/-- The higher derivatives of the shadow, read in the chart, at a time of `(0, 1)` and a
parameter at which the curve of the picture is inside the open disc. -/
theorem iteratedDeriv_shadow (hK : IsDiscPicture p e C K x R) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) {l : Fin n} {s : ℝ}
    (h : K u l (2 * Real.pi * s) ∈ Metric.ball x R) (m : ℕ) :
    iteratedDeriv m (fun s => e (p (C u l s))) s =
      (2 * Real.pi) ^ m • iteratedDeriv m (K u l) (2 * Real.pi * s) := by
  have h1 : (fun s => e (p (C u l s))) =ᶠ[𝓝 s] fun s => K u l (2 * Real.pi * s) :=
    (hK.eventually_eq_and_deriv hu h).curry_nhds.self_of_nhds.mono fun s' hs' => hs'.1
  rw [h1.iteratedDeriv_eq m,
    iteratedDeriv_comp_const_smul ((hK.contDiff_curve u l).of_le (by exact_mod_cast le_top))
      (2 * Real.pi)]

/-- The derivative in the time of the velocity of the shadow, read in the chart, at a time of
`(0, 1)` and a parameter at which the curve of the picture is inside the open disc. -/
theorem deriv_time_deriv_shadow (hK : IsDiscPicture p e C K x R) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) {l : Fin n} {s : ℝ}
    (h : K u l (2 * Real.pi * s) ∈ Metric.ball x R) :
    deriv (fun v => deriv (fun s => e (p (C v l s))) s) u =
      (2 * Real.pi) • deriv (fun v => deriv (K v l) (2 * Real.pi * s)) u := by
  have h1 : (fun v => deriv (fun s => e (p (C v l s))) s) =ᶠ[𝓝 u]
      fun v => (2 * Real.pi) • deriv (K v l) (2 * Real.pi * s) := by
    filter_upwards [(hK.eventually_eq_and_deriv hu h).curry_nhds] with v hv
    exact hv.self_of_nhds.2
  rw [h1.deriv_eq, deriv_fun_const_smul_field]

/-- A point of the circles at which the picture, at a time of `[0, 1]`, is at the centre of the
disc is `2π` times a parameter whose shadow is the point of the chart over which the disc is
centred. -/
theorem exists_proj_eq {y : F} (hK : IsDiscPicture p e C K (e y) R) (hR : 0 ≤ R) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hy : y ∈ e.source) {l : Fin n} {t : ℝ} (h : K u l t = e y) :
    ∃ s, t = 2 * Real.pi * s ∧ p (C u l s) = y := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨s, rfl⟩ : ∃ s, t = 2 * Real.pi * s := ⟨t / (2 * Real.pi), by field_simp⟩
  obtain ⟨hsrc, heq⟩ := hK.eq_of_mem u hu l s (by rw [h]; exact Metric.mem_closedBall_self hR)
  exact ⟨s, rfl, e.injOn hsrc hy (heq.trans h)⟩

end IsDiscPicture

/-- A family of core systems which moves only over a disc of the base chart of a fibre chart,
with regular shadows away from one point at one time, has a picture over every disc about the
image of the point. -/
theorem IsLocalCoreFamily.exists_isDiscPicture [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {r : ℝ} (hC : IsCoreFamily I C)
    (hloc : IsLocalCoreFamily p e r C) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {y₀ : F}
    (hy₀ : y₀ ∈ e.source) (hreg : IsRegularOver o p (C c) {y₀}ᶜ) (R : ℝ) :
    ∃ K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2), IsDiscPicture p e C K (e y₀) R := by
  set x₀ : EuclideanSpace ℝ (Fin 2) := e y₀ with hx₀
  set r' : ℝ := max r ‖x₀‖ with hr'
  have hloc' : IsLocalCoreFamily p e r' C := fun l s =>
    (hloc l s).imp_right fun h2 u hu =>
      image_mono (Metric.closedBall_subset_closedBall (le_max_left r ‖x₀‖)) (h2 u hu)
  have hy₀' : y₀ ∈ e.symm '' Metric.closedBall 0 r' :=
    ⟨x₀, mem_closedBall_zero_iff.2 (le_max_right _ _), e.left_inv hy₀⟩
  have hregc : IsRegularOver o p (C c) (e.symm '' Metric.closedBall 0 r')ᶜ :=
    hreg.mono fun y hy hy' => hy (by rw [mem_singleton_iff.1 hy']; exact hy₀')
  set ρK : ℝ := r' + |R| + 1 with hρK
  have hr'ρ : r' < ρK := by linarith [abs_nonneg R]
  obtain ⟨K, hKs, hKp, hKin, hKout, -, -⟩ := hloc'.exists_closedPicture hp hψ hC hc hregc hr'ρ
  have hx₀ρ : ‖x₀‖ + R < ρK := by linarith [le_max_right r ‖x₀‖, le_abs_self R]
  refine ⟨K, hKs, hKp, fun u hu l s hmem => ?_, fun u hu l s hs hmem => ?_⟩
  · have hn : ‖K u l (2 * Real.pi * s)‖ ≤ ρK :=
      (norm_le_norm_add_norm_sub' _ x₀).trans
        (by linarith [mem_closedBall_iff_norm.1 hmem])
    have h1 : p (C u l s) ∈ e.symm '' Metric.closedBall 0 ρK := by
      by_contra hcon
      exact absurd (hKout u hu l s hcon) (not_lt.2 hn)
    exact ⟨(hψ.mem_symm_image_iff.1 h1).1, (hKin u hu l s h1).symm⟩
  · have hn : ‖e (p (C u l s))‖ ≤ ρK :=
      (norm_le_norm_add_norm_sub' _ x₀).trans
        (by linarith [mem_closedBall_iff_norm.1 hmem])
    exact hKin u hu l s (hψ.mem_symm_image_iff.2 ⟨hs, mem_closedBall_zero_iff.2 hn⟩)

/-! ## The three events on the picture -/

section Events

variable {c : ℝ} {i j k : Fin n} {s₀ s₁ s₂ s₃ R : ℝ}

/-- The picture of a cusp event has a nondegenerate cusp. -/
theorem IsCuspEvent.isLocalCusp (hev : IsCuspEvent o p e C c i s₀) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : 0 < R) (hK : IsDiscPicture p e C K (e (p (C c i s₀))) R) :
    IsLocalCusp K c i (2 * Real.pi * s₀) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hc01 : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hx : K c i (2 * Real.pi * s₀) = e (p (C c i s₀)) :=
    hK.eq_center hR.le hc01 hev.mem_source rfl
  have hb : K c i (2 * Real.pi * s₀) ∈ Metric.ball (e (p (C c i s₀))) R := by
    rw [hx]
    exact Metric.mem_ball_self hR
  have h1 := hK.deriv_shadow hc hb
  have h2 := hK.iteratedDeriv_shadow hc hb 2
  have h3 := hK.iteratedDeriv_shadow hc hb 3
  have ht := hK.deriv_time_deriv_shadow hc hb
  refine ⟨(smul_eq_zero.1 (h1.symm.trans hev.deriv_eq_zero)).resolve_left hpi,
    fun h0 => hev.planeDet_time ?_, fun h0 => hev.planeDet_cusp ?_, fun l t hlt => ?_⟩
  · rw [ht, h2, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right, h0, mul_zero,
      mul_zero]
  · rw [h2, h3, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right, h0, mul_zero,
      mul_zero]
  · obtain ⟨s, rfl, hs⟩ := hK.exists_proj_eq hR.le hc01 hev.mem_source (hlt.trans hx)
    obtain ⟨hl, m, hm⟩ := hev.eq_of_proj_eq l s hs
    exact ⟨hl.symm, -m, by rw [hm]; push_cast; ring⟩

/-- The picture of a tangency event has a nondegenerate tangency. -/
theorem IsTangencyEvent.isLocalTangency (hev : IsTangencyEvent o p e C c i j s₁ s₂)
    (hψ : IsFibreChart o p e ψ) (hc : c ∈ Ioo (0 : ℝ) 1) (hR : 0 < R)
    (hK : IsDiscPicture p e C K (e (p (C c i s₁))) R) :
    IsLocalTangency K c i j (2 * Real.pi * s₁) (2 * Real.pi * s₂) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hc01 : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hx₁ : K c i (2 * Real.pi * s₁) = e (p (C c i s₁)) :=
    hK.eq_center hR.le hc01 hev.mem_source rfl
  have hx₂ : K c j (2 * Real.pi * s₂) = e (p (C c i s₁)) :=
    hK.eq_center hR.le hc01 hev.mem_source hev.proj_eq.symm
  have hb₁ : K c i (2 * Real.pi * s₁) ∈ Metric.ball (e (p (C c i s₁))) R := by
    rw [hx₁]
    exact Metric.mem_ball_self hR
  have hb₂ : K c j (2 * Real.pi * s₂) ∈ Metric.ball (e (p (C c i s₁))) R := by
    rw [hx₂]
    exact Metric.mem_ball_self hR
  have hd₁ := hK.deriv_shadow hc hb₁
  have hd₂ := hK.deriv_shadow hc hb₂
  refine ⟨fun h => hev.ne (Skein.Fibred.sameParam_two_pi_mul_iff.1 h), hx₁.trans hx₂.symm, ?_,
    ?_, fun h0 => ?_, fun h0 => ?_, fun l t hlt => ?_⟩
  · have h := hev.planeDet_eq_zero
    rw [hd₁, hd₂, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right] at h
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hpi)).resolve_left hpi
  · -- the system of the shadows is, near the event, that of the picture with rescaled parameters
    have hks : ∀ l, ContDiff ℝ ∞ (Function.uncurry fun u s => K u l (2 * Real.pi * s)) :=
      fun l => (hK.contDiff l).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
    have hkd : ∀ (l : Fin n) (u s : ℝ), deriv (fun s => K u l (2 * Real.pi * s)) s =
        (2 * Real.pi) • deriv (K u l) (2 * Real.pi * s) :=
      fun l u s => deriv_comp_mul_left (2 * Real.pi) (K u l) s
    have e₁ : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) (𝓝 (c, s₁, s₂)) (𝓝 (c, s₁)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
    have e₂ : Tendsto (fun x : ℝ × ℝ × ℝ => (x.1, x.2.2)) (𝓝 (c, s₁, s₂)) (𝓝 (c, s₂)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
    have heq : (fun x : ℝ × ℝ × ℝ => (e (p (C x.1 i x.2.1)) - e (p (C x.1 j x.2.2)),
        planeDet (deriv (fun s => e (p (C x.1 i s))) x.2.1)
          (deriv (fun s => e (p (C x.1 j s))) x.2.2))) =ᶠ[𝓝 (c, s₁, s₂)]
        fun x => (K x.1 i (2 * Real.pi * x.2.1) - K x.1 j (2 * Real.pi * x.2.2),
          planeDet (deriv (fun s => K x.1 i (2 * Real.pi * s)) x.2.1)
            (deriv (fun s => K x.1 j (2 * Real.pi * s)) x.2.2)) := by
      filter_upwards [e₁.eventually (hK.eventually_eq_and_deriv hc hb₁),
        e₂.eventually (hK.eventually_eq_and_deriv hc hb₂)] with x hx₁ hx₂
      rw [hx₁.1, hx₁.2, hx₂.1, hx₂.2, hkd, hkd]
    have hinj := hev.injective_fderiv
    rw [heq.fderiv_eq] at hinj
    have hinv : ∀ t : ℝ, 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t :=
      fun t => mul_inv_cancel_left₀ hpi t
    refine injective_fderiv_tangency_of_eventually (γ₁ := fun u t => K u i t)
      (γ₂ := fun u t => K u j t) (k₁ := fun u s => K u i (2 * Real.pi * s))
      (k₂ := fun u s => K u j (2 * Real.pi * s)) (inv_ne_zero hpi) (hks i) (hks j)
      (Eventually.of_forall fun q => ⟨?_, ?_⟩) (Eventually.of_forall fun q => ⟨?_, ?_⟩) ?_
    · simp only [hinv]
    · simp only [hkd, hinv, smul_smul, inv_mul_cancel₀ hpi, one_smul]
    · simp only [hinv]
    · simp only [hkd, hinv, smul_smul, inv_mul_cancel₀ hpi, one_smul]
    · rw [inv_mul_cancel_left₀ hpi, inv_mul_cancel_left₀ hpi]
      exact hinj
  · exact hev.immersed e ψ hψ i s₁ hev.mem_source (by rw [hd₁, h0, smul_zero])
  · exact hev.immersed e ψ hψ j s₂ (hev.proj_eq ▸ hev.mem_source) (by rw [hd₂, h0, smul_zero])
  · obtain ⟨s, rfl, hs⟩ := hK.exists_proj_eq hR.le hc01 hev.mem_source (hlt.trans hx₁)
    rcases hev.eq_of_proj_eq l s hs with ⟨hl, m, hm⟩ | ⟨hl, m, hm⟩
    · exact Or.inl ⟨hl.symm, -m, by rw [hm]; push_cast; ring⟩
    · exact Or.inr ⟨hl.symm, -m, by rw [hm]; push_cast; ring⟩

/-- The picture of a triple point event has a nondegenerate triple point. -/
theorem IsTripleEvent.isLocalTriple (hev : IsTripleEvent o p e C c i j k s₁ s₂ s₃)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hR : 0 < R) (hK : IsDiscPicture p e C K (e (p (C c i s₁))) R) :
    IsLocalTriple K c i j k (2 * Real.pi * s₁) (2 * Real.pi * s₂) (2 * Real.pi * s₃) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hc01 : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hx₁ : K c i (2 * Real.pi * s₁) = e (p (C c i s₁)) :=
    hK.eq_center hR.le hc01 hev.mem_source rfl
  have hx₂ : K c j (2 * Real.pi * s₂) = e (p (C c i s₁)) :=
    hK.eq_center hR.le hc01 hev.mem_source hev.proj_eq₁₂.symm
  have hx₃ : K c k (2 * Real.pi * s₃) = e (p (C c i s₁)) :=
    hK.eq_center hR.le hc01 hev.mem_source (hev.proj_eq₁₂.trans hev.proj_eq₂₃).symm
  have hb₁ : K c i (2 * Real.pi * s₁) ∈ Metric.ball (e (p (C c i s₁))) R := by
    rw [hx₁]
    exact Metric.mem_ball_self hR
  have hb₂ : K c j (2 * Real.pi * s₂) ∈ Metric.ball (e (p (C c i s₁))) R := by
    rw [hx₂]
    exact Metric.mem_ball_self hR
  have hb₃ : K c k (2 * Real.pi * s₃) ∈ Metric.ball (e (p (C c i s₁))) R := by
    rw [hx₃]
    exact Metric.mem_ball_self hR
  have hd₁ := hK.deriv_shadow hc hb₁
  have hd₂ := hK.deriv_shadow hc hb₂
  have hd₃ := hK.deriv_shadow hc hb₃
  have hdet : ∀ {v w v' w' : EuclideanSpace ℝ (Fin 2)}, v = (2 * Real.pi) • v' →
      w = (2 * Real.pi) • w' → planeDet v w ≠ 0 → planeDet v' w' ≠ 0 := by
    intro v w v' w' hv hw h h0
    apply h
    rw [hv, hw, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right, h0, mul_zero,
      mul_zero]
  refine ⟨fun h => hev.ne₁₂ (Skein.Fibred.sameParam_two_pi_mul_iff.1 h),
    fun h => hev.ne₁₃ (Skein.Fibred.sameParam_two_pi_mul_iff.1 h),
    fun h => hev.ne₂₃ (Skein.Fibred.sameParam_two_pi_mul_iff.1 h), hx₁.trans hx₂.symm,
    hx₂.trans hx₃.symm, ?_, hdet hd₁ hd₂ hev.planeDet_ne_zero₁₂,
    hdet hd₁ hd₃ hev.planeDet_ne_zero₁₃, hdet hd₂ hd₃ hev.planeDet_ne_zero₂₃,
    fun l t hlt => ?_⟩
  · -- the system of the shadows is, near the event, that of the picture with rescaled parameters
    have hks : ∀ l, ContDiff ℝ ∞ (Function.uncurry fun u s => K u l (2 * Real.pi * s)) :=
      fun l => (hK.contDiff l).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))
    have e₁ : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.1)) (𝓝 (c, s₁, s₂, s₃))
        (𝓝 (c, s₁)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
    have e₂ : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.1)) (𝓝 (c, s₁, s₂, s₃))
        (𝓝 (c, s₂)) :=
      (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto _
    have e₃ : Tendsto (fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2)) (𝓝 (c, s₁, s₂, s₃))
        (𝓝 (c, s₃)) :=
      (continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto _
    have heq : (fun x : ℝ × ℝ × ℝ × ℝ => (e (p (C x.1 i x.2.1)) - e (p (C x.1 j x.2.2.1)),
        e (p (C x.1 j x.2.2.1)) - e (p (C x.1 k x.2.2.2)))) =ᶠ[𝓝 (c, s₁, s₂, s₃)]
        fun x => (K x.1 i (2 * Real.pi * x.2.1) - K x.1 j (2 * Real.pi * x.2.2.1),
          K x.1 j (2 * Real.pi * x.2.2.1) - K x.1 k (2 * Real.pi * x.2.2.2)) := by
      filter_upwards [e₁.eventually (hK.eventually_eq_and_deriv hc hb₁),
        e₂.eventually (hK.eventually_eq_and_deriv hc hb₂),
        e₃.eventually (hK.eventually_eq_and_deriv hc hb₃)] with x hx₁ hx₂ hx₃
      rw [hx₁.1, hx₂.1, hx₃.1]
    have hinj := hev.injective_fderiv
    rw [heq.fderiv_eq] at hinj
    have hinv : ∀ t : ℝ, 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t :=
      fun t => mul_inv_cancel_left₀ hpi t
    refine injective_fderiv_triple_of_eventually (γ₁ := fun u t => K u i t)
      (γ₂ := fun u t => K u j t) (γ₃ := fun u t => K u k t)
      (k₁ := fun u s => K u i (2 * Real.pi * s)) (k₂ := fun u s => K u j (2 * Real.pi * s))
      (k₃ := fun u s => K u k (2 * Real.pi * s)) (inv_ne_zero hpi) (hks i) (hks j) (hks k)
      (Eventually.of_forall fun q => ?_) (Eventually.of_forall fun q => ?_)
      (Eventually.of_forall fun q => ?_) ?_
    · simp only [hinv]
    · simp only [hinv]
    · simp only [hinv]
    · rw [inv_mul_cancel_left₀ hpi, inv_mul_cancel_left₀ hpi, inv_mul_cancel_left₀ hpi]
      exact hinj
  · obtain ⟨s, rfl, hs⟩ := hK.exists_proj_eq hR.le hc01 hev.mem_source (hlt.trans hx₁)
    rcases hev.eq_of_proj_eq l s hs with ⟨hl, m, hm⟩ | ⟨hl, m, hm⟩ | ⟨hl, m, hm⟩
    · exact Or.inl ⟨hl.symm, -m, by rw [hm]; push_cast; ring⟩
    · exact Or.inr (Or.inl ⟨hl.symm, -m, by rw [hm]; push_cast; ring⟩)
    · exact Or.inr (Or.inr ⟨hl.symm, -m, by rw [hm]; push_cast; ring⟩)

end Events

end Skein.Fibred
