/-
The track of a closed curve under an isotopy of the surface, lifted to the covering space of a
developing map.
-/
import Canon.Teichmuller.HolonomyLift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lifted track of an isotopy

Let `dev : X → ℍ` be a developing map of a hyperbolic structure on a surface `S`, on a covering
space `X` of `S` with projection `π` (`Teichmuller.IsDevelopment`), and let `γ` be a closed curve
of `S`, of period `1`, with a continuous lift `κ` to `X`.  A homotopy `H` of `S` which starts at
the identity moves `γ` through the closed curves `t ↦ H (u, γ t)`, and these curves lift to `X`,
continuously in `u`, from the lift `κ`.  Going once around the curve changes all the lifted curves
by one covering transformation, so the developed curves `t ↦ dev (K (u, t))` are all carried to
themselves by one Möbius transformation.

When the curve `γ` is injective near every time and the stages of the homotopy are injective,
the developed curves are injective on all the intervals of one length: a point of a developed
curve is different from the points that follow it for a short time, uniformly in the stage.
This is what is needed to follow the direction of the secants of the developed curves through
the homotopy.

## Main results

* `Teichmuller.IsDevelopment.exists_lift_homotopy`: the lifted track, with one Möbius
  transformation for all stages.
* `Teichmuller.IsDevelopment.exists_pos_forall_dev_ne`: one scale of injectivity for all stages.
* `Teichmuller.IsDevelopment.exists_injOn_of_regular`: a closed curve with a regular development
  is injective near every time.
* `Teichmuller.IsHolonomyLift.exists_lift_homotopy`: the lifted track of a closed curve with a
  holonomy lift, with the three properties together.
-/

open UpperHalfPlane Set
open scoped MatrixGroups unitInterval

namespace Teichmuller

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {π : X → S} {dev : X → ℍ}

/-- **The lifted track of an isotopy.**  Let `κ` be a continuous lift of the closed curve `γ`
of period `1` to the covering space of a developing map, and let `H` be a homotopy of the
surface which starts at the identity.  The curves `t ↦ H (u, γ t)` have lifts `t ↦ K (u, t)`
which depend continuously on `u` and start at `κ`, and one Möbius transformation `T` carries
each developed curve `t ↦ dev (K (u, t))` to itself after one period. -/
theorem IsDevelopment.exists_lift_homotopy (h : IsDevelopment π dev) {γ : ℝ → S}
    (hγ : Function.Periodic γ 1) {κ : ℝ → X} (hκ : Continuous κ) (hπ : ∀ t, π (κ t) = γ t)
    (H : C(I × S, S)) (H0 : ∀ x, H (0, x) = x) :
    ∃ (K : C(I × ℝ, X)) (T : SL(2, ℝ)), (∀ t, K (0, t) = κ t) ∧
      (∀ u t, π (K (u, t)) = H (u, γ t)) ∧ ∀ u t, dev (K (u, t + 1)) = T • dev (K (u, t)) := by
  have cov := h.1
  have hγc : Continuous γ := by
    have e : γ = π ∘ κ := funext fun t => (hπ t).symm
    rw [e]
    exact cov.continuous.comp hκ
  -- the track of the curve, and its lift
  let Hγ : C(I × ℝ, S) :=
    ⟨fun p => H (p.1, γ p.2), H.continuous.comp (continuous_fst.prodMk (hγc.comp continuous_snd))⟩
  let K : C(I × ℝ, X) := cov.liftHomotopy Hγ ⟨κ, hκ⟩ fun t => by
    show H (0, γ t) = π (κ t)
    rw [H0, hπ]
  have hK0 : ∀ t, K (0, t) = κ t := fun t => cov.liftHomotopy_zero _ _ _ t
  have hKπ : ∀ u t, π (K (u, t)) = H (u, γ t) := fun u t =>
    congrFun (cov.liftHomotopy_lifts Hγ ⟨κ, hκ⟩ _) (u, t)
  -- the covering transformation of one period
  obtain ⟨φ, T, hφ, hφπ, hφdev⟩ := h.2.2.2 (κ 0) (κ 1) (by
    rw [hπ, hπ]
    have := hγ 0
    rw [zero_add] at this
    exact this.symm)
  have hshift : (fun p : I × ℝ => K (p.1, p.2 + 1)) = fun p => φ (K p) := by
    refine cov.eq_of_comp_eq
      (K.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
      (φ.continuous.comp K.continuous) (funext fun p => ?_) (0, 0) ?_
    · show π (K (p.1, p.2 + 1)) = π (φ (K p))
      rw [hφπ, hKπ, hKπ, hγ]
    · show K (0, 0 + 1) = φ (K (0, 0))
      rw [hK0, hK0, zero_add, hφ]
  refine ⟨K, T, hK0, hKπ, fun u t => ?_⟩
  have e : K (u, t + 1) = φ (K (u, t)) := congrFun hshift (u, t)
  rw [e, hφdev]

/-- **One scale of injectivity for all the stages.**  Let the closed curve `γ` be injective near
every time, let the stages of the homotopy `H` be injective, and let `K` be a lifted track of
`γ` under `H` whose developed curves are carried to themselves, after one period, by one Möbius
transformation.  Then there is `ε > 0` such that on every developed curve a point is different
from the points which follow it within the time `ε`. -/
theorem IsDevelopment.exists_pos_forall_dev_ne (h : IsDevelopment π dev) {γ : ℝ → S}
    (hloc : ∀ t, ∃ δ > 0, InjOn γ (Ioo (t - δ) (t + δ))) {H : C(I × S, S)}
    (hinj : ∀ u, Function.Injective fun x => H (u, x)) {K : C(I × ℝ, X)}
    (hK : ∀ u t, π (K (u, t)) = H (u, γ t)) {T : SL(2, ℝ)}
    (hT : ∀ u t, dev (K (u, t + 1)) = T • dev (K (u, t))) :
    ∃ ε > 0, ∀ (u : I) (t : ℝ), ∀ s ∈ Ioc (0 : ℝ) ε, dev (K (u, t + s)) ≠ dev (K (u, t)) := by
  -- near every point of the track, different times give different developed points
  have hlocal : ∀ p : I × ℝ, ∃ W : Set (I × ℝ), IsOpen W ∧ p ∈ W ∧
      ∀ (u : I) (t t' : ℝ), (u, t) ∈ W → (u, t') ∈ W → t ≠ t' →
        dev (K (u, t)) ≠ dev (K (u, t')) := by
    intro p
    obtain ⟨V, hV, hVinj⟩ := h.2.2.1 (K p)
    obtain ⟨δ, hδ, hδinj⟩ := hloc p.2
    refine ⟨K ⁻¹' interior V ∩ (univ ×ˢ Ioo (p.2 - δ) (p.2 + δ)),
      (isOpen_interior.preimage K.continuous).inter (isOpen_univ.prod isOpen_Ioo),
      ⟨mem_interior_iff_mem_nhds.2 hV, mem_univ _, by
        show p.2 ∈ Ioo (p.2 - δ) (p.2 + δ)
        exact ⟨by linarith, by linarith⟩⟩, fun u t t' ht ht' hne he => hne ?_⟩
    have e1 : K (u, t) = K (u, t') := hVinj (interior_subset ht.1) (interior_subset ht'.1) he
    have e2 : H (u, γ t) = H (u, γ t') := by rw [← hK, ← hK, e1]
    exact hδinj ht.2.2 ht'.2.2 (hinj u e2)
  choose W hWo hWmem hW using hlocal
  obtain ⟨δ, hδ, hδW⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set I) ×ˢ Icc (0 : ℝ) 1) (isCompact_univ.prod isCompact_Icc) hWo
    fun p _ => mem_iUnion.2 ⟨p, hWmem p⟩
  -- the claim for the times of one period
  have hbase : ∀ (u : I), ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) (δ / 2),
      dev (K (u, t + s)) ≠ dev (K (u, t)) := by
    intro u t ht s hs
    obtain ⟨p, hp⟩ := hδW (u, t) ⟨mem_univ _, ht⟩
    refine hW p u (t + s) t (hp ?_) (hp (Metric.mem_ball_self hδ)) (by linarith [hs.1])
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos hs.1]
    exact max_lt hδ (by linarith [hs.2])
  -- the claim is invariant under a shift by one period
  have hstep : ∀ (n : ℕ) (u : I) (t : ℝ),
      dev (K (u, t + n)) = (T ^ n) • dev (K (u, t)) := by
    intro n
    induction n with
    | zero => intro u t; simp
    | succ n ih =>
      intro u t
      rw [Nat.cast_succ, ← add_assoc, hT, ih, pow_succ', mul_smul]
  refine ⟨δ / 2, by linarith, fun u t s hs he => ?_⟩
  -- move the time to the first period
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 ≤ t + n := ⟨⌈-t⌉₊, by linarith [Nat.le_ceil (-t)]⟩
  have hfl : t + n - ⌊t + n⌋₊ ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [Nat.floor_le hn], by linarith [Nat.lt_floor_add_one (t + n)]⟩
  refine hbase u _ hfl s hs (MulAction.injective (T ^ ⌊t + n⌋₊) ?_)
  show T ^ ⌊t + n⌋₊ • dev (K (u, t + n - ⌊t + n⌋₊ + s)) =
    T ^ ⌊t + n⌋₊ • dev (K (u, t + n - ⌊t + n⌋₊))
  rw [← hstep, ← hstep]
  have e1 : t + n - ⌊t + n⌋₊ + s + ⌊t + n⌋₊ = t + s + n := by ring
  have e2 : t + n - ⌊t + n⌋₊ + ⌊t + n⌋₊ = t + n := by ring
  rw [e1, e2, hstep, hstep, he]

/-- A curve of the complex plane which is continuously differentiable with a velocity that does
not vanish is injective near every time. -/
theorem exists_injOn_of_contDiff_of_deriv_ne_zero {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c)
    (hd : ∀ t, deriv c t ≠ 0) (t : ℝ) : ∃ δ > 0, InjOn c (Ioo (t - δ) (t + δ)) := by
  -- the component of the curve along its velocity at the time `t` increases near `t`
  set v := deriv c t with hv
  let f : ℝ → ℝ := fun s => (c s * (starRingEnd ℂ) v).re
  have hdiff : Differentiable ℝ c := hc.differentiable one_ne_zero
  have hf : ∀ s, HasDerivAt f ((deriv c s * (starRingEnd ℂ) v).re) s := fun s =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((hdiff s).hasDerivAt.mul_const _)
  have hderiv : deriv f = fun s => (deriv c s * (starRingEnd ℂ) v).re :=
    funext fun s => (hf s).deriv
  have hcont : Continuous (deriv f) := by
    rw [hderiv]
    exact Complex.continuous_re.comp
      (hc.continuous_deriv_one.mul continuous_const)
  have hpos : 0 < deriv f t := by
    rw [hderiv]
    show 0 < (v * (starRingEnd ℂ) v).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (hd t)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hcont) t hpos
  refine ⟨δ, hδ, fun s hs s' hs' he => ?_⟩
  have hmono : StrictMonoOn f (Ioo (t - δ) (t + δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s _ => (hf s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1],
      by linarith [hs.2]⟩)
  exact hmono.injOn hs hs' (by show (c s * _).re = (c s' * _).re; rw [he])

/-- A closed curve of the surface with a lift whose development is regular, continuously
differentiable with a velocity that does not vanish, is injective near every time. -/
theorem IsDevelopment.exists_injOn_of_regular (h : IsDevelopment π dev) {γ : ℝ → S} {κ : ℝ → X}
    (hκ : Continuous κ) (hπ : ∀ t, π (κ t) = γ t)
    (hc : ContDiff ℝ 1 (fun t => (dev (κ t) : ℂ)))
    (hd : ∀ t, deriv (fun s => (dev (κ s) : ℂ)) t ≠ 0) (t : ℝ) :
    ∃ δ > 0, InjOn γ (Ioo (t - δ) (t + δ)) := by
  obtain ⟨δ₁, hδ₁, hinj₁⟩ := exists_injOn_of_contDiff_of_deriv_ne_zero hc hd t
  -- the projection is injective near the point of the lift
  obtain ⟨U, hU, hUinj⟩ := (isLocallyInjective_iff_nhds.1
    h.1.isLocalHomeomorph.isLocallyInjective) (κ t)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.1 (hκ.continuousAt.preimage_mem_nhds hU)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs s' hs' he => ?_⟩
  have hsU : ∀ r ∈ Ioo (t - min δ₁ δ₂) (t + min δ₁ δ₂), κ r ∈ U := fun r hr =>
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1, min_le_right δ₁ δ₂], by linarith [hr.2, min_le_right δ₁ δ₂]⟩)
  have hs₁ : ∀ r ∈ Ioo (t - min δ₁ δ₂) (t + min δ₁ δ₂), r ∈ Ioo (t - δ₁) (t + δ₁) := fun r hr =>
    ⟨by linarith [hr.1, min_le_left δ₁ δ₂], by linarith [hr.2, min_le_left δ₁ δ₂]⟩
  have e : κ s = κ s' := hUinj (hsU s hs) (hsU s' hs') (by rw [hπ, hπ, he])
  exact hinj₁ (hs₁ s hs) (hs₁ s' hs') (by show (dev (κ s) : ℂ) = dev (κ s'); rw [e])

/-- **The lifted track of a curve with a holonomy lift.**  Let `M` be the canonical lift of the
holonomy along the closed curve `γ`, and let `H` be a homotopy of the surface which starts at
the identity and has injective stages.  The curves `t ↦ H (u, γ t)` have lifts `t ↦ K (u, t)`
to the covering space, continuous in `u`, such that

* one Möbius transformation `T` carries each developed curve `t ↦ dev (K (u, t))` to itself
  after one period;
* on each developed curve a point is different from the points that follow it within the time
  `ε`, for one `ε > 0`;
* the first developed curve is regular, and following its direction gives `M`. -/
theorem IsHolonomyLift.exists_lift_homotopy {γ : ℝ → S} {M : SL(2, ℝ)}
    (hM : IsHolonomyLift π dev γ M) (H : C(I × S, S)) (H0 : ∀ x, H (0, x) = x)
    (hinj : ∀ u, Function.Injective fun x => H (u, x)) :
    ∃ (K : C(I × ℝ, X)) (T : SL(2, ℝ)) (ε : ℝ), 0 < ε ∧
      (∀ u t, π (K (u, t)) = H (u, γ t)) ∧
      (∀ u t, dev (K (u, t + 1)) = T • dev (K (u, t))) ∧
      (∀ (u : I) (t : ℝ), ∀ s ∈ Ioc (0 : ℝ) ε, dev (K (u, t + s)) ≠ dev (K (u, t))) ∧
      ContDiff ℝ 1 (fun t => (dev (K (0, t)) : ℂ)) ∧
      (∀ t, deriv (fun s => (dev (K (0, s)) : ℂ)) t ≠ 0) ∧
      IsTangentLift (fun t => dev (K (0, t))) M := by
  obtain ⟨hdev, hγ, κ, hκ, hπ, hc, hd, hlift⟩ := hM
  obtain ⟨K, T, hK0, hKπ, hKT⟩ := hdev.exists_lift_homotopy hγ hκ hπ H H0
  obtain ⟨ε, hε, hne⟩ := hdev.exists_pos_forall_dev_ne
    (hdev.exists_injOn_of_regular hκ hπ hc hd) hinj hKπ hKT
  have e : (fun t => K (0, t)) = κ := funext hK0
  have e1 : (fun t => (dev (K (0, t)) : ℂ)) = fun t => (dev (κ t) : ℂ) :=
    funext fun t => by rw [hK0]
  have e2 : (fun t => dev (K (0, t))) = fun t => dev (κ t) := funext fun t => by rw [hK0]
  refine ⟨K, T, ε, hε, hKπ, hKT, hne, ?_, ?_, ?_⟩
  · rw [e1]
    exact hc
  · rw [e1]
    exact hd
  · rw [e2]
    exact hlift

end Teichmuller
