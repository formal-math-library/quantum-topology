/-
The length function of a closed curve as a function of the trace.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.DisplacementInf
import Canon.Lemmas.Teichmuller.Penner.MetricClass
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lengths of closed curves and traces

Let a closed curve on a uniformised surface lift to a path from `w` to `M w`, with `M` in the
group. The curves freely homotopic to it lift to the paths between a point and its image under a
conjugate of `M`, and every point `z` with `M z` occurs. So its length is the least displacement
of `M`, `2 arcosh (max 1 (|tr M| / 2))`.

* `Teichmuller.straightenedLengths_eq_range`: the lengths are the displacements.
* `Teichmuller.FiniteAreaSpace.lengthFunction_mk`: the length function and the trace.
-/

open UpperHalfPlane Topology Set
open scoped MatrixGroups unitInterval ContinuousMap

namespace Teichmuller

open FiniteAreaSpace

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}

/-- The exponential map of the circle, one turn at a time. -/
theorem circle_exp_two_pi_add_one (s : ℝ) :
    Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s) := by
  rw [mul_add, mul_one, Circle.exp_add_two_pi]

/-- A lift of a closed curve moves on by one element of the group in each turn. -/
theorem IsUniformization.lift_add_one (hp : IsUniformization Δ p) {c : C(Circle, S)}
    {l : C(ℝ, ℍ)} (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) {M : SL(2, ℝ)}
    (hM : M ∈ Δ) (h : M • l 0 = l 1) (s : ℝ) : l (s + 1) = M • l s := by
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  refine congrFun (cov.eq_of_comp_eq (g₁ := fun s => l (s + 1)) (g₂ := fun s => M • l s)
    (by fun_prop) ((continuous_const_smul M).comp l.continuous) (funext fun s => ?_) 0 ?_) s
  · simp only [Function.comp_apply]
    rw [hp.apply_smul hM, hl, hl, circle_exp_two_pi_add_one]
  · simp [h]

/-- Points in the upper half-plane joined inside it: the combination of the real parts and of the
logarithms of the heights. -/
noncomputable def logMix (t : ℝ) (a b : ℝ × ℝ) : ℍ :=
  ⟨⟨(1 - t) * a.1 + t * b.1, Real.exp ((1 - t) * a.2 + t * b.2)⟩, Real.exp_pos _⟩

/-- The coordinates of a point for `Teichmuller.logMix`. -/
noncomputable def logCoord (z : ℍ) : ℝ × ℝ := (z.re, Real.log z.im)

/-- The mixture is continuous. -/
theorem continuous_logMix : Continuous fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => logMix x.1 x.2.1 x.2.2 := by
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have e : (fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => ((logMix x.1 x.2.1 x.2.2 : ℍ) : ℂ)) =
      fun x : ℝ × (ℝ × ℝ) × (ℝ × ℝ) => (((1 - x.1) * x.2.1.1 + x.1 * x.2.2.1 : ℝ) : ℂ) +
        (Real.exp ((1 - x.1) * x.2.1.2 + x.1 * x.2.2.2) : ℝ) * Complex.I :=
    funext fun x => Complex.ext (by simp [logMix, -Complex.ofReal_exp, -Complex.ofReal_add])
      (by simp [logMix, -Complex.ofReal_exp, -Complex.ofReal_add])
  simp only [Function.comp_def, e]
  fun_prop

/-- The coordinates are continuous. -/
theorem continuous_logCoord : Continuous logCoord :=
  UpperHalfPlane.continuous_re.prodMk
    (UpperHalfPlane.continuous_im.log fun z => z.im_pos.ne')

/-- At time `0` the mixture is the first point. -/
theorem logMix_zero (a : ℍ) (b : ℝ × ℝ) : logMix 0 (logCoord a) b = a :=
  UpperHalfPlane.ext (Complex.ext (by simp [logMix, logCoord])
    (by simp [logMix, logCoord, Real.exp_log a.im_pos]))

/-- At time `1` the mixture is the second point. -/
theorem logMix_one (a : ℝ × ℝ) (b : ℍ) : logMix 1 a (logCoord b) = b :=
  UpperHalfPlane.ext (Complex.ext (by simp [logMix, logCoord])
    (by simp [logMix, logCoord, Real.exp_log b.im_pos]))

/-- A closed curve can be moved freely so that its lift starts at any given point and moves on by
the same element. -/
theorem IsUniformization.exists_homotopic_lift (hp : IsUniformization Δ p) [T2Space S]
    {c : C(Circle, S)} {l : C(ℝ, ℍ)} (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s)))
    {M : SL(2, ℝ)} (hM : M ∈ Δ) (h : M • l 0 = l 1) (z : ℍ) :
    ∃ (c' : C(Circle, S)) (l' : C(ℝ, ℍ)), c'.Homotopic c ∧
      (∀ s : ℝ, p (l' s) = c' (Circle.exp (2 * Real.pi * s))) ∧ l' 0 = z ∧ l' 1 = M • z := by
  classical
  -- the ends move together, and the path is stretched between them
  let zA : ℝ → ℍ := fun t => logMix t (logCoord (l 0)) (logCoord z)
  let zB : ℝ → ℍ := fun t => M • zA t
  have hzA : Continuous zA :=
    continuous_logMix.comp
      (f := fun t : ℝ => (t, (logCoord (l 0), logCoord z))) (by fun_prop)
  have hzB : Continuous zB := (continuous_const_smul M).comp hzA
  let L : ℝ × ℝ → ℍ := fun x => logMix 1 0
    (logCoord (l x.2) + (1 - x.2) • (logCoord (zA x.1) - logCoord (l 0)) +
      x.2 • (logCoord (zB x.1) - logCoord (l 1)))
  have hL : Continuous L := by
    refine continuous_logMix.comp (continuous_const.prodMk (continuous_const.prodMk ?_))
    have h1 := continuous_logCoord.comp (l.continuous.comp (continuous_snd (X := ℝ) (Y := ℝ)))
    have h2 := continuous_logCoord.comp (hzA.comp (continuous_fst (X := ℝ) (Y := ℝ)))
    have h3 := continuous_logCoord.comp (hzB.comp (continuous_fst (X := ℝ) (Y := ℝ)))
    simp only [Function.comp_def] at h1 h2 h3
    fun_prop
  have hL0 : ∀ t, L (t, 0) = zA t := fun t => by
    simp only [L, sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel, logMix_one]
  have hL1 : ∀ t, L (t, 1) = zB t := fun t => by
    simp only [L, sub_self, zero_smul, add_zero, one_smul, add_sub_cancel, logMix_one]
  have hLs : ∀ s, L (0, s) = l s := fun s => by
    have e0 : zA 0 = l 0 := logMix_zero _ _
    simp only [L, zB, e0, h, sub_self, smul_zero, add_zero, logMix_one]
  have hends : ∀ t, p (L (t, 0)) = p (L (t, 1)) := fun t => by
    rw [hL0, hL1, hp.apply_smul hM]
  -- descend to the circle
  let π : I × I → I × Circle := fun x => (x.1, Circle.exp (2 * Real.pi * x.2))
  have hπc : Continuous π := by fun_prop
  have hπs : Function.Surjective π := by
    rintro ⟨t, u⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
    refine ⟨(t, ⟨Int.fract (θ / (2 * Real.pi)),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩), Prod.ext rfl ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * Real.pi)⌋, ?_⟩
    simp only [Int.fract]
    field_simp
    push_cast
    ring
  have hq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
  have hwell : ∀ x y : I × I, π x = π y → p (L (x.1, x.2)) = p (L (y.1, y.2)) := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ e
    obtain rfl : t = t' := congrArg Prod.fst e
    replace e := congrArg Prod.snd e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    have hm' : (s : ℝ) = s' + m := by
      have := Real.pi_pos
      nlinarith
    have hm0 : (-2 : ℤ) < m ∧ m < 2 := by
      constructor <;> exact_mod_cast (by push_cast; linarith [s.2.1, s.2.2, s'.2.1, s'.2.2] :
        ((_ : ℤ) : ℝ) < (_ : ℤ))
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · have h1 : (s : ℝ) = 0 := by push_cast at hm'; linarith [s.2.1, s'.2.2]
      have h2 : (s' : ℝ) = 1 := by push_cast at hm'; linarith
      simp only [h1, h2, hends]
    · simp at hm'
      simp [hm']
    · have h1 : (s' : ℝ) = 0 := by push_cast at hm'; linarith [s.2.2, s'.2.1]
      have h2 : (s : ℝ) = 1 := by push_cast at hm'; linarith
      simp only [h1, h2, hends]
  obtain ⟨r, hr⟩ := hπs.hasRightInverse
  let K : I × Circle → S := fun y => p (L ((r y).1, (r y).2))
  have hK : ∀ x, K (π x) = p (L (x.1, x.2)) := fun x => hwell _ _ (hr (π x))
  have hKc : Continuous K := by
    refine hq.continuous_iff.2 ?_
    simp only [Function.comp_def, hK]
    exact hp.2.1.continuous.comp (hL.comp (by fun_prop))
  let c' : C(Circle, S) := ⟨fun u => K (1, u), hKc.comp (continuous_const.prodMk continuous_id)⟩
  have hc0 : ∀ u, K (0, u) = c u := fun u => by
    obtain ⟨⟨t, s⟩, hx⟩ := hπs (0, u)
    obtain rfl : t = 0 := congrArg Prod.fst hx
    have hu : Circle.exp (2 * Real.pi * s) = u := congrArg Prod.snd hx
    rw [← hu]
    refine (hK (0, s)).trans ?_
    show p (L ((0 : ℝ), (s : ℝ))) = _
    rw [hLs, hl]
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hz : p z = c' (Circle.exp (2 * Real.pi * 0)) := by
    refine Eq.trans ?_ (hK (1, 0)).symm
    simp [hL0, zA, logMix_one]
  obtain ⟨l', ⟨hl'0, hl'⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (c'.comp ⟨fun s : ℝ => Circle.exp (2 * Real.pi * s), by fun_prop⟩) 0 z hz
  have hl'' : ∀ s : ℝ, p (l' s) = c' (Circle.exp (2 * Real.pi * s)) := congrFun hl'
  refine ⟨c', l', ContinuousMap.Homotopic.symm ⟨⟨⟨K, hKc⟩, hc0, fun _ => rfl⟩⟩, hl'', hl'0, ?_⟩
  have hev : (fun s : I => l' s) = fun s : I => L (1, s) :=
    cov.eq_of_comp_eq (l'.continuous.comp continuous_subtype_val) (hL.comp (by fun_prop))
      (funext fun s => (hl'' s).trans (hK (1, s)))
      0 (by simp [hl'0, hL0, zA, logMix_one])
  simpa [hL1, zB, zA, logMix_one] using congrFun hev 1

/-- The straightened lengths of a closed curve are the displacements of the element of a lift. -/
theorem straightenedLengths_eq_range (hp : IsUniformization Δ p) [T2Space S] {c : C(Circle, S)}
    {l : C(ℝ, ℍ)} (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) {M : SL(2, ℝ)}
    (hM : M ∈ Δ) (h : M • l 0 = l 1) :
    straightenedLengths p c = range fun z : ℍ => dist z (M • z) := by
  ext x
  constructor
  · rintro ⟨c', l', ⟨K⟩, hl', rfl⟩
    have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
    obtain ⟨N, hN, hNl⟩ := (hp.2.2.2 (l' 0) (l' 1)).1 (by
      rw [hl', hl', ← circle_exp_two_pi_add_one 0, zero_add])
    have hρc : Continuous fun x : I × ℝ => K (x.1, Circle.exp (2 * Real.pi * x.2)) := by fun_prop
    have hρ0 : ∀ s, (⟨_, hρc⟩ : C(I × ℝ, S)) (0, s) = p (l' s) := fun s =>
      (K.apply_zero _).trans (hl' s).symm
    set H := cov.liftHomotopy ⟨_, hρc⟩ l' hρ0
    have hH : ∀ t s, p (H (t, s)) = K (t, Circle.exp (2 * Real.pi * s)) :=
      fun t s => congrFun (cov.liftHomotopy_lifts _ _ hρ0) (t, s)
    have hH0 : ∀ s, H (0, s) = l' s := fun s => cov.liftHomotopy_zero _ _ hρ0 s
    have hturn : (fun x : I × ℝ => H (x.1, x.2 + 1)) = fun x => N • H x := by
      refine cov.eq_of_comp_eq (by fun_prop) ((continuous_const_smul N).comp H.continuous)
        (funext fun x => ?_) (0, 0) (by simp [hH0, hNl])
      simp only [Function.comp_apply]
      rw [hp.apply_smul hN, hH, circle_exp_two_pi_add_one, ← hH]
    obtain ⟨δ, hδ, hδl⟩ := (hp.2.2.2 (l 0) (H (1, 0))).1
      (by rw [hH, hl]; exact (K.apply_one _).symm)
    have hend : (fun s => H (1, s)) = fun s => δ • l s :=
      cov.eq_of_comp_eq (by fun_prop) ((continuous_const_smul δ).comp l.continuous)
        (funext fun s => by
          simp only [Function.comp_apply]
          rw [hp.apply_smul hδ, hH, hl]
          exact K.apply_one _) 0 hδl.symm
    have e1 : N • δ • l 0 = δ • M • l 0 := by
      have h1 := congrFun hturn (1, 0)
      simp only [zero_add] at h1
      rw [show H (1, 1) = δ • l 1 from congrFun hend 1,
        show H (1, 0) = δ • l 0 from congrFun hend 0] at h1
      rw [h, ← h1]
    have hact := hp.smul_eq_smul hN (Δ.mul_mem (Δ.mul_mem hδ hM) (Δ.inv_mem hδ))
      (z := δ • l 0) (by rw [e1, mul_smul, mul_smul, inv_smul_smul]) (l' 0)
    refine ⟨δ⁻¹ • l' 0, ?_⟩
    show dist (δ⁻¹ • l' 0) (M • δ⁻¹ • l' 0) = _
    rw [← hNl, hact, mul_smul, mul_smul]
    conv_rhs => rw [← dist_smul δ⁻¹, inv_smul_smul]
  · rintro ⟨z, rfl⟩
    obtain ⟨c', l', hc', hl', h0, h1⟩ := hp.exists_homotopic_lift hl hM h z
    exact ⟨c', l', hc', hl', by rw [h0, h1]⟩

namespace FiniteAreaSpace

/-- Straightened lengths do not depend on the projection that represents the point. -/
theorem straightenedLengths_subset_of_mk_eq {p' : ℍ → S} {hp : IsFiniteAreaUniformization p}
    {hp' : IsFiniteAreaUniformization p'} (he : mk p' hp' = mk p hp) (c : C(Circle, S)) :
    straightenedLengths p' c ⊆ straightenedLengths p c := by
  obtain ⟨h, f, hh, hhf⟩ := mk_eq_mk_iff.1 he
  rintro r ⟨c', l', hc', hl', rfl⟩
  refine ⟨(h : C(S, S)).comp c', ⟨fun s => f (l' s), f.continuous.comp l'.continuous⟩, ?_,
    fun s => ?_, (f.dist_eq _ _).symm⟩
  · obtain ⟨F⟩ := hh
    have hid : ((h : C(S, S)).comp c').Homotopic ((ContinuousMap.id S).comp c') :=
      ContinuousMap.Homotopic.comp ⟨F.toHomotopy⟩ (ContinuousMap.Homotopic.refl c')
    exact hid.trans hc'
  · show p (f (l' s)) = h (c' _)
    rw [← hl']
    exact (congrFun hhf (l' s)).symm

/-- **Lengths and traces.** The length function of a closed curve that lifts to a path from a
point to its image under `M` is `2 arcosh (max 1 (|tr M| / 2))`. -/
theorem lengthFunction_mk [T2Space S] (hp : IsUniformization Δ p)
    (hpA : IsFiniteAreaUniformization p) {c : C(Circle, S)} {l : C(ℝ, ℍ)}
    (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) {M : SL(2, ℝ)} (hM : M ∈ Δ)
    (h : M • l 0 = l 1) :
    lengthFunction c (mk p hpA) = 2 * Real.arcosh (max 1 (|M 0 0 + M 1 1| / 2)) := by
  have e : {r | ∃ p' hp', mk p' hp' = mk p hpA ∧ r ∈ straightenedLengths p' c} =
      straightenedLengths p c := Set.Subset.antisymm
    (fun r ⟨p', hp', he, hr⟩ => straightenedLengths_subset_of_mk_eq he c hr)
    fun r hr => ⟨p, hpA, rfl, hr⟩
  rw [lengthFunction, e, straightenedLengths_eq_range hp hl hM h, sInf_range_dist_smul]

end FiniteAreaSpace

end Teichmuller
