/-
A trajectory with distinct ends meets no gauge class twice and has no symmetries.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeDistance
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FlowGauge
import Canon.Lemmas.InstantonFloer.Closed.DegreeAdditive
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Trajectories with distinct ends

By uniqueness in both directions of time a trajectory with distinct ends moves at every time, so
the perturbed functional falls strictly along it.  A gauge transformation between two of its
connections fixes both ends, hence has degree zero and does not change the functional: the two
times are equal.  One that fixes a connection of the trajectory fixes both ends; if it is not
`±1` both are `g · 0`, with the relating gauge transformation in the centraliser of a non-central
constant up to a constant, of degree zero, so that the functional would take one value at the ends.

## Main results

* `FarTopology.InstantonClosed.formVelocity_ne_zero_of_isFlowLine`: the trajectory moves.
* `FarTopology.InstantonClosed.strictAnti_perturbedChernSimons`: the functional falls strictly.
* `FarTopology.InstantonClosed.formVelocity_ne_covDeriv`: it moves transversely to the orbits.
* `FarTopology.InstantonClosed.gaugeTransform_ne_of_isFlowLine`: distinct gauge classes.
* `FarTopology.InstantonClosed.isIrreducible_of_isFlowLine`: its connections are irreducible.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A function whose derivatives along the frame all vanish is constant on a connected
manifold. -/
theorem eq_of_forall_deriv_eq_zero [PreconnectedSpace M] {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (h : ∀ a x, e.deriv a f x = 0) (x y : M) :
    f x = f y := by
  refine Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
    (fun z _ => (hf z).mdifferentiableAt (by simp)) (fun z _ => ?_) (mem_univ x) (mem_univ y)
  refine ContinuousLinearMap.coe_injective ((e.isFrame.toBasisAt (mem_univ z)).ext fun a => ?_)
  rw [IsLocalFrameOn.toBasisAt_coe]
  exact h a z

/-- A gauge transformation that fixes `g · 0` is conjugate to a constant by `g`. -/
theorem exists_const_of_fixes_gaugeTransform_zero [ConnectedSpace M] {g h : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) (hh : h ∈ gaugeGroup M)
    (hfix : gaugeTransform e h (gaugeTransform e g 0) = gaugeTransform e g 0) :
    ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ x, g x * h x = q * g x := by
  set u := fun x => g x * h x * star (g x) with hu
  have hgh := mul_mem_gaugeGroup hg hh
  have huG : u ∈ gaugeGroup M := mul_mem_gaugeGroup hgh (star_mem_gaugeGroup hg)
  have h0 : gaugeTransform e u 0 = 0 := by
    rw [hu, gaugeTransform_mul e hgh (star_mem_gaugeGroup hg), gaugeTransform_mul e hg hh, hfix,
      gaugeTransform_star_gaugeTransform hg]
  have hd : ∀ a x, e.deriv a u x = 0 := fun a x => by
    have h1 := congrFun (congrFun h0 a) x
    simp only [gaugeTransform, Pi.zero_apply, mul_zero, zero_mul, zero_add, mul_eq_zero,
      inv_eq_zero] at h1
    exact h1.resolve_left fun h2 => by simpa [h2] using huG.2 x
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  refine ⟨u x₀, huG.2 x₀, fun x => ?_⟩
  rw [eq_of_forall_deriv_eq_zero huG.1 hd x₀ x, hu]
  simp only [mul_assoc, star_mul_of_mem_gaugeGroup hg, mul_one]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Imaginary quaternions that commute with one non-central quaternion have triple product
zero. -/
theorem inner_mul_eq_zero_of_commute {q w₀ w₁ w₂ : ℍ[ℝ]} (hq : q.im ≠ 0) (h₀ : w₀.re = 0)
    (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) (c₁ : w₁ * q = q * w₁) (c₂ : w₂ * q = q * w₂) :
    ⟪w₀, w₁ * w₂⟫ = 0 := by
  have a₁ := congrArg QuaternionAlgebra.imI c₁
  have b₁ := congrArg QuaternionAlgebra.imJ c₁
  have d₁ := congrArg QuaternionAlgebra.imK c₁
  have a₂ := congrArg QuaternionAlgebra.imI c₂
  have b₂ := congrArg QuaternionAlgebra.imJ c₂
  have d₂ := congrArg QuaternionAlgebra.imK c₂
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h₁, h₂]
    at a₁ b₁ d₁ a₂ b₂ d₂
  have hne : q.imI ≠ 0 ∨ q.imJ ≠ 0 ∨ q.imK ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq (by ext <;> simp [hc.1, hc.2.1, hc.2.2])
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, h₀, h₁, h₂]
  rcases hne with hI | hJ | hK
  · refine mul_left_cancel₀ hI ?_
    grind
  · refine mul_left_cancel₀ hJ ?_
    grind
  · refine mul_left_cancel₀ hK ?_
    grind

variable [MeasurableSpace M] [BorelSpace M]

/-- A gauge transformation that conjugates one non-central constant to another has degree
zero. -/
theorem gaugeDegree_eq_zero_of_conj {v : M → ℍ[ℝ]} (hv : v ∈ gaugeGroup M) {q q' : ℍ[ℝ]}
    (hq : q.im ≠ 0) (h : ∀ x, v x * q = q' * v x) : gaugeDegree e v = 0 := by
  refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (ae_of_all _ fun x => ?_))
  have hcomm : ∀ a, (v x)⁻¹ * e.deriv a v x * q = q * ((v x)⁻¹ * e.deriv a v x) := fun a => by
    have hm := (hv.1 x).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hc : ∀ c : ℍ[ℝ], MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun _ : M => c) x :=
      fun c => mdifferentiableAt_const
    have h1 := congrFun (congrArg (e.deriv a) (funext h)) x
    rw [e.deriv_fun_mul a hm (hc q), e.deriv_fun_mul a (hc q') hm, deriv_const', deriv_const',
      mul_zero, zero_add, zero_mul, add_zero] at h1
    have h2 : (v x)⁻¹ * q' = q * (v x)⁻¹ := by
      rw [inv_eq_star_of_mem_gaugeGroup hv]
      calc star (v x) * q' = star (v x) * (q' * v x) * star (v x) := by
            rw [mul_assoc, mul_assoc q', mul_star_of_mem_gaugeGroup hv, mul_one]
        _ = _ := by rw [← h x, ← mul_assoc, star_mul_of_mem_gaugeGroup hv, one_mul]
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
  have hre : ∀ a, ((v x)⁻¹ * e.deriv a v x).re = 0 := fun a => by
    rw [inv_eq_star_of_mem_gaugeGroup hv]
    exact re_star_mul_deriv e hv a x
  exact inner_mul_eq_zero_of_commute hq (hre 0) (hre 1) (hre 2) (hcomm 1) (hcomm 2)

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- A gauge transformation other than `±1` is conjugate only to non-central constants. -/
theorem im_ne_zero_of_conj {g₁ k : M → ℍ[ℝ]} (hg₁ : g₁ ∈ gaugeGroup M) (hk1 : ¬(k = 1 ∨ k = -1))
    {q : ℍ[ℝ]} (hq1 : ‖q‖ = 1) (hq : ∀ x, g₁ x * k x = q * g₁ x) : q.im ≠ 0 := fun him => hk1 <| by
  have hqr : q = (q.re : ℍ[ℝ]) := by
    conv_lhs => rw [← Quaternion.re_add_im q, him, add_zero]
  have hkq : ∀ x, k x = q := fun x => by
    have h1 := congrArg (star (g₁ x) * ·) (hq x)
    rw [hqr, Quaternion.coe_commutes, ← hqr] at h1
    simpa [← mul_assoc, star_mul_of_mem_gaugeGroup hg₁] using h1
  have hq2 : |q.re| = 1 := by rwa [← Real.norm_eq_abs, ← Quaternion.norm_coe, ← hqr]
  rcases (abs_eq zero_le_one).1 hq2 with h1 | h1
  · exact Or.inl (funext fun x => by rw [hkq x, hqr, h1]; simp)
  · exact Or.inr (funext fun x => by rw [hkq x, hqr, h1]; simp)

variable [CompactSpace M] [T2Space M]

/-- Two gauge transformations that conjugate one gauge transformation other than `±1` to
constants have the same degree. -/
theorem gaugeDegree_eq_of_conj_consts {g₁ g₂ k : M → ℍ[ℝ]} (hg₁ : g₁ ∈ gaugeGroup M)
    (hg₂ : g₂ ∈ gaugeGroup M) {q q' : ℍ[ℝ]} (hqim : q.im ≠ 0) (hq : ∀ x, g₁ x * k x = q * g₁ x)
    (hq' : ∀ x, g₂ x * k x = q' * g₂ x) : gaugeDegree e g₂ = gaugeDegree e g₁ := by
  set v := fun x => g₂ x * star (g₁ x) with hv
  have hvG : v ∈ gaugeGroup M := mul_mem_gaugeGroup hg₂ (star_mem_gaugeGroup hg₁)
  have hconj : ∀ x, v x * q = q' * v x := fun x => by
    have h1 : star (g₁ x) * q = k x * star (g₁ x) := by
      calc star (g₁ x) * q = star (g₁ x) * (q * g₁ x) * star (g₁ x) := by
            rw [mul_assoc, mul_assoc q, mul_star_of_mem_gaugeGroup hg₁, mul_one]
        _ = _ := by rw [← hq x, ← mul_assoc, star_mul_of_mem_gaugeGroup hg₁, one_mul]
    rw [hv, mul_assoc, h1, ← mul_assoc, hq' x, mul_assoc]
  have hprod : g₂ = fun x => v x * g₁ x := funext fun x => by
    rw [hv, mul_assoc, star_mul_of_mem_gaugeGroup hg₁, mul_one]
  have hv0 := gaugeDegree_eq_zero_of_conj (e := e) hvG hqim hconj
  rw [hprod, gaugeDegree, integral_tripleProduct_mul e hvG hg₁, mul_add, ← gaugeDegree,
    ← gaugeDegree, hv0, zero_add]

variable {P : PerturbationFamily e} {π : P.Element}
  {α β : Form M} {A : ℝ → Form M}

/-- **A trajectory with distinct ends moves at every time.** -/
theorem formVelocity_ne_zero_of_isFlowLine (h : IsFlowLine P π α β A) (hne : α ≠ β) (t : ℝ) :
    formVelocity A t ≠ 0 := fun h0 => by
  have hconst : ∀ s, formVelocity (fun _ : ℝ => A t) s = vectorField P π (A t) := fun s => by
    rw [← formVelocity_of_isFlowLine h t, h0]
    funext a x
    exact deriv_const _ _
  have hA : A = fun _ => A t := eq_of_flow_of_eq (isSmoothPath_of_isFlowLine h) h.1
    (formVelocity_of_isFlowLine h) (fun a => (h.1 t a).1.comp contMDiff_snd) (fun _ => h.1 t)
    hconst (c := t) rfl
  refine hne (funext fun a => funext fun x => ?_)
  obtain ⟨hb, ht⟩ := tendsto_ends_of_isFlowLine h a x
  rw [hA] at hb ht
  exact (tendsto_nhds_unique hb tendsto_const_nhds).trans
    (tendsto_nhds_unique ht tendsto_const_nhds).symm

/-- **The perturbed functional falls strictly along a trajectory with distinct ends.** -/
theorem strictAnti_perturbedChernSimons (h : IsFlowLine P π α β A) (hne : α ≠ β) :
    StrictAnti fun t => perturbedChernSimons P π (A t) :=
  strictAnti_of_hasDerivAt_neg (fun t => hasDerivAt_perturbedChernSimons_of_flow h t) fun t =>
    mul_neg_of_neg_of_pos (by simp only [neg_lt_zero]; positivity)
      ((l2Inner_self_nonneg _).lt_of_ne fun h0 => formVelocity_ne_zero_of_isFlowLine h hne t
        (eq_zero_of_l2Inner_self_eq_zero
          (fun a => (contMDiff_slice (isSmoothPath_formVelocity
            (isSmoothPath_of_isFlowLine h) a) t).continuous) h0.symm))

/-- A trajectory with distinct ends lowers the functional. -/
theorem perturbedChernSimons_lt_of_isFlowLine (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hne : α ≠ β) :
    perturbedChernSimons P π β < perturbedChernSimons P π α :=
  (perturbedChernSimons_le_of_isFlowLine h hα hβ).lt_of_ne fun heq =>
    formVelocity_ne_zero_of_isFlowLine h hne 0 (eq_of_perturbedChernSimons_eq h hα hβ heq.symm 0)

/-- **The velocity of a trajectory with distinct ends is not tangent to the gauge orbit.** -/
theorem formVelocity_ne_covDeriv (h : IsFlowLine P π α β A) (hne : α ≠ β) (t : ℝ)
    {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) :
    formVelocity A t ≠ covDeriv e (A t) ξ := fun he => by
  have h0 := l2Inner_vectorField_covDeriv P π (h.1 t) hξ hre
  rw [← formVelocity_of_isFlowLine h t, ← he] at h0
  exact formVelocity_ne_zero_of_isFlowLine h hne t (eq_zero_of_l2Inner_self_eq_zero
    (fun a => (contMDiff_slice (isSmoothPath_formVelocity (isSmoothPath_of_isFlowLine h) a)
      t).continuous) h0)

/-- **No connection of a trajectory with distinct ends is gauge equivalent to a critical
point.** -/
theorem gaugeTransform_notMem_criticalSet (h : IsFlowLine P π α β A) (hne : α ≠ β) (t : ℝ)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) : gaugeTransform e g (A t) ∉ criticalSet P π :=
  fun hc => by
    have hc' := gaugeTransform_mem_criticalSet P π (star_mem_gaugeGroup hg) hc
    rw [gaugeTransform_star_gaugeTransform hg] at hc'
    exact formVelocity_ne_zero_of_isFlowLine h hne t
      ((formVelocity_of_isFlowLine h t).trans hc'.2)

/-- A gauge transformation between two connections of a trajectory is a translation of it and
fixes its ends. -/
theorem gaugeTransform_line_eq (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {t s : ℝ}
    (heq : gaugeTransform e g (A t) = A s) :
    (fun r => gaugeTransform e g (A r)) = (fun r => A (r + (s - t))) ∧
      gaugeTransform e g α = α ∧ gaugeTransform e g β = β := by
  have h₁ := isFlowLine_gaugeTransform hg hα hβ h
  have h₂ := isFlowLine_translate h hα hβ (s - t)
  have hr := eq_of_isFlowLine_of_eq h₁ h₂ (c := t) (by simpa using heq)
  exact ⟨hr, ends_eq_of_isFlowLine (hr ▸ h₁) h₂⟩

/-- **A trajectory with distinct ends meets no gauge class twice.** -/
theorem gaugeTransform_ne_of_isFlowLine (h : IsFlowLine P π α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hne : α ≠ β) {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {t s : ℝ}
    (hts : t ≠ s) : gaugeTransform e g (A t) ≠ A s := fun heq => by
  have hd := perturbedChernSimons_gaugeTransform P π hα hg
  rw [(gaugeTransform_line_eq h hα hβ hg heq).2.1] at hd
  have hts' := perturbedChernSimons_gaugeTransform P π (h.1 t) hg
  rw [heq] at hts'
  exact hts ((strictAnti_perturbedChernSimons h hne).injective
    (show perturbedChernSimons P π (A t) = perturbedChernSimons P π (A s) by linarith))

/-- **The connections of a trajectory with distinct ends are irreducible** when the trivial
connection is the only reducible critical point. -/
theorem isIrreducible_of_isFlowLine [ConnectedSpace M] (hred : HasOnlyTrivialReducible P π)
    (h : IsFlowLine P π α β A) (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π)
    (hne : α ≠ β) (t : ℝ) : IsIrreducible e (A t) := fun k hk heq => by
  by_contra hk1
  obtain ⟨-, hfα, hfβ⟩ := gaugeTransform_line_eq h hα.1 hβ.1 hk heq
  obtain ⟨g₁, hg₁, rfl⟩ := hred.2.2 α hα fun hi => hk1 (hi k hk hfα)
  obtain ⟨g₂, hg₂, rfl⟩ := hred.2.2 β hβ fun hi => hk1 (hi k hk hfβ)
  obtain ⟨q, hq1, hq⟩ := exists_const_of_fixes_gaugeTransform_zero hg₁ hk hfα
  obtain ⟨q', -, hq'⟩ := exists_const_of_fixes_gaugeTransform_zero hg₂ hk hfβ
  have hdeg := gaugeDegree_eq_of_conj_consts (e := e) hg₁ hg₂ (im_ne_zero_of_conj hg₁ hk1 hq1 hq) hq hq'
  have hlt := perturbedChernSimons_lt_of_isFlowLine h hα.1 hβ.1 hne
  rw [perturbedChernSimons_gaugeTransform P π isConnection_trivial hg₁,
    perturbedChernSimons_gaugeTransform P π isConnection_trivial hg₂, hdeg] at hlt
  exact lt_irrefl _ hlt

end FarTopology.InstantonClosed
