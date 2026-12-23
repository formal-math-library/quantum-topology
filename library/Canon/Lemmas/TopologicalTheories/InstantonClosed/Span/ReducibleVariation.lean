/-
Forms orthogonal to the first and second variations at a reducible connection.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallReducible
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.ParallelUnit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.SecondVariation

/-!
# Second variations at a reducible connection

Let `n` be a parallel imaginary unit of `A`, and let `⟨grad_i A, a⟩ + ⟨D grad_i A [b], c⟩ = 0` for
all cylinder functions of a perturbation space.  The invariant functions of transports round loops
with no first differential at those of `A` show the second summand alone.  For `b`, `c` along `n`
one of them is then covariantly exact.  For `b`, `c` transverse to `n`, where some holonomy is not
central, `b` is exact or `c` differs from a multiple of `n b` by an exact form.  The multiples of
`n b` are orthogonal to all these derivatives, as these commute with `n` and are symmetric.

## Main results

* `FarTopology.InstantonClosed.fderiv_fderiv_transportChange_eq_zero`: the second differentials.
* `FarTopology.InstantonClosed.covDeriv_eq_or_of_commute`: forms along `n`.
* `FarTopology.InstantonClosed.covDeriv_eq_or_of_anticommute`: forms transverse to `n`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- The inner product of two functions with a common zero there has no first differential, and
its second one is the symmetrised product of the differentials. -/
theorem fderiv_inner_of_eq_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {x : E} (hf0 : f x = 0) (hg0 : g x = 0) :
    fderiv ℝ (fun w => ⟪f w, g w⟫) x = 0 ∧ ∀ u v,
      fderiv ℝ (fderiv ℝ fun w => ⟪f w, g w⟫) x u v =
        ⟪fderiv ℝ f x u, fderiv ℝ g x v⟫ + ⟪fderiv ℝ f x v, fderiv ℝ g x u⟫ := by
  have hdf := hf.differentiable (by simp)
  have hdg := hg.differentiable (by simp)
  have hval : ∀ w v, fderiv ℝ (fun w => ⟪f w, g w⟫) w v =
      ⟪f w, fderiv ℝ g w v⟫ + ⟪fderiv ℝ f w v, g w⟫ := fun w v =>
    fderiv_inner_apply ℝ (hdf w) (hdg w) v
  refine ⟨ContinuousLinearMap.ext fun v => by simp [hval, hf0, hg0], fun u v => ?_⟩
  have h2 : DifferentiableAt ℝ (fderiv ℝ fun w => ⟪f w, g w⟫) x :=
    ((hf.inner ℝ hg).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).differentiable (by simp) x
  have hf1 : DifferentiableAt ℝ (fun w => fderiv ℝ f w v) x :=
    ((hf.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) x
  have hg1 : DifferentiableAt ℝ (fun w => fderiv ℝ g w v) x :=
    ((hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const).differentiable
      (by simp) x
  have h3 : fderiv ℝ (fun w => fderiv ℝ (fun w => ⟪f w, g w⟫) w v) x u =
      fderiv ℝ (fderiv ℝ fun w => ⟪f w, g w⟫) x u v := by
    rw [fderiv_clm_apply h2 (differentiableAt_const v)]
    simp
  rw [← h3, funext fun w => hval w v, fderiv_fun_add ((hdf x).inner ℝ hg1) (hf1.inner ℝ (hdg x)),
    _root_.add_apply, fderiv_inner_apply ℝ (hdf x) hg1, fderiv_inner_apply ℝ hf1 (hdg x)]
  simp [hf0, hg0]

/-- Conjugation by a unit quaternion keeps inner products. -/
theorem inner_conj_conj {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (u v : ℍ[ℝ]) :
    ⟪g * u * star g, g * v * star g⟫ = ⟪u, v⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← add_mul, ← mul_add, norm_mul, norm_star, hg, one_mul, mul_one]

/-- The real part as a linear map. -/
def realPartMap : ℍ[ℝ] →L[ℝ] ℝ := innerSL ℝ (1 : ℍ[ℝ])

@[simp]
theorem realPartMap_apply (q : ℍ[ℝ]) : realPartMap q = q.re := by
  simp [realPartMap, Quaternion.inner_def]

/-- Multiplication by a unit quaternion keeps inner products. -/
theorem inner_mul_left_of_norm_eq_one {g : ℍ[ℝ]} (hg : ‖g‖ = 1) (u v : ℍ[ℝ]) :
    ⟪g * u, g * v⟫ = ⟪u, v⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← mul_add, norm_mul, hg, one_mul]

/-- If the symmetrised product of two functions vanishes, one of them does. -/
theorem eq_zero_or_eq_zero_of_symm {α : Type*} {P : α → Prop} {φ ψ : α → ℝ}
    (h : ∀ i j, P i → P j → φ i * ψ j + ψ i * φ j = 0) :
    (∀ i, P i → φ i = 0) ∨ ∀ i, P i → ψ i = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨i, hi, hφ⟩, j, hj, hψ⟩ := hc
  have h0 : φ i * ψ i = 0 := by linarith [h i i hi hi, mul_comm (φ i) (ψ i)]
  have h1 : ψ i = 0 := (mul_eq_zero.1 h0).resolve_left hφ
  have h2 := h i j hi hj
  rw [h1, zero_mul, add_zero] at h2
  exact mul_ne_zero hφ hψ h2

/-- Commutators with a combination of `1` and a unit that `v` anticommutes with. -/
theorem mul_sub_mul_eq_of_anticommute {n v : ℍ[ℝ]} {p t : ℝ} (h : n * v = -(v * n)) :
    ((p : ℍ[ℝ]) + t • n) * v - v * ((p : ℍ[ℝ]) + t • n) = (2 * t) • (n * v) := by
  rw [add_mul, mul_add, Quaternion.coe_commutes, smul_mul_assoc, mul_smul_comm,
    ← neg_eq_iff_eq_neg.2 h]
  module

/-- The conjugate of a combination of `1` and an imaginary unit. -/
theorem star_coe_add_smul {n : ℍ[ℝ]} (hn : n.re = 0) (p t : ℝ) :
    star ((p : ℍ[ℝ]) + t • n) = (p : ℍ[ℝ]) + (-t) • n := by
  ext <;> simp [hn]

/-- Moving `v` across a combination of `1` and a unit that it anticommutes with. -/
theorem mul_eq_star_mul_of_anticommute {n v : ℍ[ℝ]} (hn : n.re = 0) {p t : ℝ}
    (h : n * v = -(v * n)) : v * ((p : ℍ[ℝ]) + t • n) = star ((p : ℍ[ℝ]) + t • n) * v := by
  rw [star_coe_add_smul hn, add_mul, mul_add, Quaternion.coe_commutes, smul_mul_assoc,
    mul_smul_comm, h]
  module

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The change of the transport of `A` along the loop `c` in the direction `b`. -/
def transportChange (A b : Form M) (c : ℝ → M) : ℍ[ℝ] :=
  -(curveTransport e A c 1 * curveVariation e A b c 1)

variable {A a b u : Form M} {n : M → ℍ[ℝ]} {x₀ : M}

/-- The variation by the change. -/
theorem curveVariation_eq_neg_star_mul (hA : IsConnection A) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) :
    curveVariation e A b c 1 = -(star (curveTransport e A c 1) * transportChange e A b c) := by
  rw [transportChange, mul_neg, neg_neg, ← mul_assoc, (star_mul_curveTransport e hc hA 1).1,
    one_mul]

variable (hA : IsConnection A) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
  (hn1 : ∀ x, (n x).re = 0 ∧ ‖n x‖ = 1)
  (hd : ∀ k x, e.deriv k n x = n x * A k x - A k x * n x)

include hA hn hn1 hd

/-- The transports round loops are combinations of `1` and the unit. -/
theorem curveTransport_eq_of_parallel {c : ℝ → M} (hc : IsFlatPath x₀ x₀ c) :
    curveTransport e A c 1 = ((curveTransport e A c 1).re : ℍ[ℝ]) +
      ⟪curveTransport e A c 1, n x₀⟫ • n x₀ := by
  refine eq_coe_re_add_inner_smul_of_commute (hn1 x₀).1 (hn1 x₀).2 ?_
  have h := parallel_mul_curveTransport e hA hn hd hc.1 1
  rw [hc.2.2 1 (by norm_num), hc.2.1 0 (by norm_num)] at h
  exact h.symm

/-- The changes along a form which commutes or anticommutes with the unit do so with its value. -/
theorem parallel_mul_transportChange (hb : IsConnection b) {s : ℝ}
    (hbn : ∀ k x, n x * b k x = s • (b k x * n x)) {c : ℝ → M} (hc : IsFlatPath x₀ x₀ c) :
    n x₀ * transportChange e A b c = s • (transportChange e A b c * n x₀) := by
  have hT := parallel_mul_curveTransport e hA hn hd hc.1 1
  have hI := parallel_mul_curveVariation e hA hn hd hc.1 (fun x => (hn1 x).1) hb hbn 1
  rw [hc.2.2 1 (by norm_num), hc.2.1 0 (by norm_num)] at hT
  rw [hc.2.1 0 (by norm_num)] at hI
  simp only [transportChange, mul_neg, neg_mul, smul_neg]
  rw [← mul_assoc, hT, mul_assoc, hI, mul_smul_comm, mul_assoc]

omit hn hn1 hd in
/-- A form with the periods of a constant is exact. -/
theorem exists_covDeriv_eq_of_curveVariation_eq [PreconnectedSpace M] (hb : IsConnection b)
    {ξ₀ : ℍ[ℝ]} (hξ₀ : ξ₀.re = 0)
    (h : ∀ c, IsFlatPath x₀ x₀ c → curveVariation e A b c 1 =
      ξ₀ - star (curveTransport e A c 1) * ξ₀ * curveTransport e A c 1) :
    ∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = b := by
  obtain ⟨ξ, hξ, hξre, -, hξA⟩ := exists_covDeriv_eq_neg e hA hb x₀ hξ₀ h
  refine ⟨fun x => -ξ x, hξ.neg, fun x => by simp [hξre x],
    funext fun k => funext fun x => ?_⟩
  have h1 := congrFun (congrFun hξA k) x
  simp only [covDeriv, Pi.neg_apply] at h1 ⊢
  have hneg : e.deriv k (fun y => -ξ y) x = -e.deriv k ξ x :=
    Manifold.frameDeriv_clm_apply e.toFun k (-ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((hξ x).mdifferentiableAt (by simp))
  rw [Ring.lie_def] at h1
  rw [hneg, Ring.lie_def, mul_neg, neg_mul]
  linear_combination (norm := abel) -h1

/-- A form transverse to the unit whose changes are in the ratio of the parts of the transports
along the unit is exact. -/
theorem exists_covDeriv_eq_of_anticommute [PreconnectedSpace M] (hb : IsConnection b)
    (hbn : ∀ k x, n x * b k x = -(b k x * n x)) {c₀ : ℝ → M} (hc₀ : IsFlatPath x₀ x₀ c₀)
    (hs₀ : ⟪curveTransport e A c₀ 1, n x₀⟫ ≠ 0)
    (hX : ∀ c, IsFlatPath x₀ x₀ c → ⟪curveTransport e A c₀ 1, n x₀⟫ • transportChange e A b c -
      ⟪curveTransport e A c 1, n x₀⟫ • transportChange e A b c₀ = 0) :
    ∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = b := by
  set n₀ := n x₀
  set s₀ := ⟪curveTransport e A c₀ 1, n₀⟫
  set v₀ := transportChange e A b c₀
  have hs : star n₀ = -n₀ := Quaternion.star_eq_neg.2 (hn1 x₀).1
  have hnn : n₀ * n₀ = -1 := unit_mul_self (hn1 x₀).1 (hn1 x₀).2
  have hv₀ : n₀ * v₀ = -(v₀ * n₀) := by
    simpa using parallel_mul_transportChange e hA hn hn1 hd hb (s := -1) (by simpa using hbn) hc₀
  set ξ₀ := (2 * s₀)⁻¹ • (n₀ * v₀) with hξ₀
  have hξn : n₀ * ξ₀ = -(ξ₀ * n₀) := by
    simp only [hξ₀, mul_smul_comm, smul_mul_assoc, hv₀, neg_mul, mul_neg, ← mul_assoc, smul_neg,
      neg_neg]
  have hre : ξ₀.re = 0 := by
    have h1 := congrArg (fun q : ℍ[ℝ] => q.re) (show n₀ * (ξ₀ * n₀) = ξ₀ by
      rw [← mul_assoc, hξn, neg_mul, mul_assoc, hnn, mul_neg, neg_neg, mul_one])
    rw [re_mul_swap, mul_assoc, hnn, mul_neg, mul_one, Quaternion.re_neg] at h1
    linarith
  refine exists_covDeriv_eq_of_curveVariation_eq e (x₀ := x₀) hA hb hre fun c hc => ?_
  have hv : transportChange e A b c =
      (s₀⁻¹ * ⟪curveTransport e A c 1, n₀⟫) • v₀ := by
    rw [mul_smul, ← sub_eq_zero.1 (hX c hc), smul_smul, inv_mul_cancel₀ hs₀, one_smul]
  have hT := curveTransport_eq_of_parallel e hA hn hn1 hd hc
  rw [curveVariation_eq_neg_star_mul e hA hc.1, hv]
  set p := (curveTransport e A c 1).re
  set t := ⟪curveTransport e A c 1, n₀⟫
  have hξT : ξ₀ * curveTransport e A c 1 = star (curveTransport e A c 1) * ξ₀ := by
    rw [hT]
    exact mul_eq_star_mul_of_anticommute (hn1 x₀).1 hξn
  have h1 := (star_mul_curveTransport e hc.1 hA 1).1
  have hξ : ξ₀ - star (curveTransport e A c 1) * ξ₀ * curveTransport e A c 1 =
      star (curveTransport e A c 1) *
        ((curveTransport e A c 1 - star (curveTransport e A c 1)) * ξ₀) := by
    rw [mul_assoc _ ξ₀, hξT, sub_mul, mul_sub,
      ← mul_assoc _ (curveTransport e A c 1) ξ₀, h1, one_mul]
  rw [hξ, ← mul_neg]
  congr 1
  rw [hT, star_coe_add_smul (hn1 x₀).1, add_sub_add_left_eq_sub, ← sub_smul, sub_neg_eq_add,
    smul_mul_assoc, hξ₀, mul_smul_comm, ← mul_assoc, hnn, neg_one_mul]
  module

/-- The change along a difference with a multiple of `n b`. -/
theorem transportChange_sub_smul (hu : IsConnection u)
    (hbn : IsConnection fun k x => n x * b k x) {c : ℝ → M} (hc : IsFlatPath x₀ x₀ c) (r : ℝ) :
    transportChange e A (fun k x => u k x - r • (n x * b k x)) c =
      transportChange e A u c - r • (n x₀ * transportChange e A b c) := by
  have hI := curveVariation_parallel_mul e (b := b) hA hn hd hc.1 (fun x => (hn1 x).1) 1
  have hT := parallel_mul_curveTransport e hA hn hd hc.1 1
  rw [hc.2.1 0 (by norm_num)] at hI
  rw [hc.2.2 1 (by norm_num), hc.2.1 0 (by norm_num)] at hT
  have hsub : curveVariation e A (fun k x => u k x - r • (n x * b k x)) c 1 =
      curveVariation e A u c 1 - r • curveVariation e A (fun k x => n x * b k x) c 1 := by
    simp only [curveVariation]
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub
      ((continuous_variationIntegrand e hc.1 hA hu).intervalIntegrable _ _)
      (((continuous_variationIntegrand e hc.1 hA hbn).fun_const_smul r).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun σ _ => ?_
    have h1 : alongCurve e (fun k x => u k x - r • (n x * b k x)) c σ =
        alongCurve e u c σ - r • alongCurve e (fun k x => n x * b k x) c σ := by
      simp only [alongCurve_eq_frameSpeed, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
        smul_comm r]
    simp only [h1, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  simp only [transportChange, hsub, hI, mul_sub, mul_smul_comm, neg_sub, mul_neg, smul_neg,
    ← mul_assoc, hT, sub_neg_eq_add]
  abel

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (P : PerturbationSpace e) (ha : IsConnection a) (hb : IsConnection b) (hu : IsConnection u)
  (h0 : ∀ i, l2Inner e (P.grad i A) a +
    l2Inner e (fun k x => deriv (fun r : ℝ => P.grad i (A + r • b) k x) 0) u = 0)

include ha hb hu h0

omit hn hn1 hd in
/-- **The second differentials vanish on the two changes** where the first does. -/
theorem fderiv_fderiv_transportChange_eq_zero {l : ℕ} {c : Fin l → ℝ → M}
    (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (g : ℍ[ℝ]) (w : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * w j * star g) = h w)
    (hT : fderiv ℝ h (fun j => curveTransport e A (c j) 1) = 0) :
    fderiv ℝ (fderiv ℝ h) (fun j => curveTransport e A (c j) 1)
      (fun j => transportChange e A b (c j)) (fun j => transportChange e A u (c j)) = 0 := by
  obtain ⟨i, hl, ε, C, hi⟩ := exists_isTubeSequence e P hc hh hinv
  have : Nonempty M := ⟨x₀⟩
  have h1 := ((hi.tendsto_l2Inner_grad e hh).1 A a hA ha).add
    (hi.tendsto_l2Inner_deriv_grad e hh (fun j => (hc j).1) hA hb hu hT)
  simp only [h0, loopVariation, hT, _root_.zero_apply, zero_add] at h1
  exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

/-- **Forms along the unit**: one of them is covariantly exact. -/
theorem covDeriv_eq_or_of_commute [PreconnectedSpace M] (hbn : ∀ k x, n x * b k x = b k x * n x)
    (hun : ∀ k x, n x * u k x = u k x * n x) (x₀ : M) :
    (∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = b) ∨
    ∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = u := by
  set n₀ := n x₀
  have hnn : n₀ * n₀ = -1 := unit_mul_self (hn1 x₀).1 (hn1 x₀).2
  set T : (ℝ → M) → ℍ[ℝ] := fun c => curveTransport e A c 1
  set s : (ℝ → M) → ℝ := fun c => ⟪T c, n₀⟫
  -- the variations are multiples of the unit
  have key : ∀ {b : Form M}, IsConnection b → (∀ k x, n x * b k x = b k x * n x) →
      ∀ c, IsFlatPath x₀ x₀ c → curveVariation e A b c 1 =
        ⟪curveVariation e A b c 1, n₀⟫ • n₀ := fun {b} hb hbn c hc => by
    refine eq_inner_smul_of_commute ?_ (hn1 x₀).1 (hn1 x₀).2 ?_
    · rw [curveVariation, ← realPartMap_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
        ((continuous_variationIntegrand e hc.1 hA hb).intervalIntegrable _ _)]
      refine intervalIntegral.integral_zero_ae (ae_of_all _ fun σ _ => ?_)
      rw [realPartMap_apply, re_mul_swap, ← mul_assoc,
        (star_mul_curveTransport e hc.1 hA σ).2, one_mul, re_alongCurve e hb]
    · have h := parallel_mul_curveVariation e hA hn hd hc.1 (fun x => (hn1 x).1) hb (s := 1)
        (by simpa using hbn) 1
      rw [hc.2.1 0 (by norm_num), one_smul] at h
      exact h.symm
  set α : Form M → (ℝ → M) → ℝ := fun b c => ⟪curveVariation e A b c 1, n₀⟫
  have hchange : ∀ {b : Form M}, IsConnection b → (∀ k x, n x * b k x = b k x * n x) →
      ∀ c, IsFlatPath x₀ x₀ c → transportChange e A b c =
        ((s c * α b c : ℝ) : ℍ[ℝ]) - ((T c).re * α b c) • n₀ := fun {b} hb hbn c hc => by
    rw [transportChange, key hb hbn c hc]
    conv_lhs => rw [curveTransport_eq_of_parallel e hA hn hn1 hd hc]
    rw [add_mul, smul_mul_smul_comm, hnn, Quaternion.coe_mul_eq_smul, smul_smul, smul_neg,
      neg_add, neg_neg, ← Quaternion.coe_mul_eq_smul _ (1 : ℍ[ℝ]), mul_one]
    simp only [s, T, α]
    abel
  -- the test functions
  have hprod : ∀ c₁ c₂, IsFlatPath x₀ x₀ c₁ → IsFlatPath x₀ x₀ c₂ →
      s c₁ * α b c₁ * (s c₂ * α u c₂) + s c₁ * α u c₁ * (s c₂ * α b c₂) = 0 := by
    intro c₁ c₂ hc₁ hc₂
    have hf : ∀ j : Fin 2, ContDiff ℝ ∞
        fun w : Fin 2 → ℍ[ℝ] => realPartMap (w j) - (T (![c₁, c₂] j)).re :=
      fun j => (realPartMap.contDiff.comp (contDiff_apply ℝ ℍ[ℝ] j)).sub contDiff_const
    have hd' : ∀ (j : Fin 2) (w v : Fin 2 → ℍ[ℝ]),
        fderiv ℝ (fun w : Fin 2 → ℍ[ℝ] => realPartMap (w j) - (T (![c₁, c₂] j)).re) w v =
          realPartMap (v j) :=
      fun j w v => by
        rw [fderiv_sub_const]
        exact DFunLike.congr_fun
          ((realPartMap.comp (ContinuousLinearMap.proj (R := ℝ) j)).fderiv (x := w)) v
    obtain ⟨h1, h2⟩ := fderiv_inner_of_eq_zero (x := fun j => T (![c₁, c₂] j)) (hf 0) (hf 1)
      (by simp) (by simp)
    have h3 := fderiv_fderiv_transportChange_eq_zero e hA P ha hb hu h0 (c := ![c₁, c₂])
      (Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩) ((hf 0).inner ℝ (hf 1)) (fun g w hg => by
        have hn' : Quaternion.normSq g = 1 := by
          rw [Quaternion.normSq_eq_norm_mul_self, hg, one_mul]
        simp only [realPartMap_apply, re_mul_swap _ (star g), ← mul_assoc,
          Quaternion.star_mul_self, hn', Quaternion.coe_one, one_mul]) h1
    rw [h2, hd', hd', hd', hd'] at h3
    simpa [(hn1 x₀).1, n₀, hchange hb hbn _ hc₁, hchange hb hbn _ hc₂, hchange hu hun _ hc₁,
      hchange hu hun _ hc₂, mul_comm] using h3
  have hprod' : ∀ c₁ c₂, IsFlatPath x₀ x₀ c₁ → IsFlatPath x₀ x₀ c₂ → s c₁ = 0 → s c₂ = 0 →
      α b c₁ * α u c₂ + α u c₁ * α b c₂ = 0 := by
    intro c₁ c₂ hc₁ hc₂ hs₁ hs₂
    have hre : ∀ c, IsFlatPath x₀ x₀ c → s c = 0 → T c = ((T c).re : ℍ[ℝ]) ∧ (T c).re ≠ 0 :=
      fun c hc hs => by
      have h := curveTransport_eq_of_parallel e hA hn hn1 hd hc
      simp only [s, T, n₀] at hs h ⊢
      rw [hs, zero_smul, add_zero] at h
      refine ⟨h, fun h' => ?_⟩
      have h1 := norm_curveTransport e hc.1 hA 1
      rw [h, h'] at h1
      simp at h1
    set f : Fin 2 → (Fin 2 → ℍ[ℝ]) →L[ℝ] ℍ[ℝ] := fun j =>
      (ContinuousLinearMap.id ℝ ℍ[ℝ] - (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℍ[ℝ])).comp
        realPartMap).comp (ContinuousLinearMap.proj j)
    have hf0 : ∀ j, f j (fun j => T (![c₁, c₂] j)) = 0 := fun j => by
      have h : T (![c₁, c₂] j) = ((T (![c₁, c₂] j)).re : ℍ[ℝ]) := by
        fin_cases j
        exacts [(hre c₁ hc₁ hs₁).1, (hre c₂ hc₂ hs₂).1]
      simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        _root_.sub_apply, ContinuousLinearMap.id_apply, realPartMap_apply,
        ContinuousLinearMap.toSpanSingleton_apply]
      rw [← Quaternion.coe_mul_eq_smul, mul_one, ← h, sub_self]
    obtain ⟨h1, h2⟩ := fderiv_inner_of_eq_zero (f := f 0) (g := f 1) (f 0).contDiff (f 1).contDiff
      (hf0 0) (hf0 1)
    have h3 := fderiv_fderiv_transportChange_eq_zero e hA P ha hb hu h0 (c := ![c₁, c₂])
      (Fin.forall_fin_two.2 ⟨hc₁, hc₂⟩) ((f 0).contDiff.inner ℝ (f 1).contDiff)
      (fun g w hg => by
        have h' := (LinearTransport.star_mul_self_of_norm_eq_one hg)
        have hr : ∀ q : ℍ[ℝ], g * q * star g - ((g * q * star g).re : ℍ[ℝ]) =
            g * (q - (q.re : ℍ[ℝ])) * star g := fun q => by
          rw [re_mul_swap (g * q), ← mul_assoc, h'.1, one_mul, mul_sub, sub_mul,
            ← Quaternion.coe_commutes, mul_assoc _ g, h'.2, mul_one]
        simp only [f, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          _root_.sub_apply, ContinuousLinearMap.id_apply, realPartMap_apply,
          ContinuousLinearMap.toSpanSingleton_apply, ← Quaternion.coe_mul_eq_smul, mul_one, hr]
        exact inner_conj_conj hg _ _) h1
    rw [h2, (f 0).fderiv, (f 1).fderiv] at h3
    simp [f, (hn1 x₀).1, inner_neg_left, inner_neg_right,
      hchange hb hbn _ hc₁, hchange hb hbn _ hc₂, hchange hu hun _ hc₁,
      hchange hu hun _ hc₂, hs₁, hs₂, inner_smul_left, inner_smul_right,
      (hn1 x₀).2, n₀] at h3
    refine mul_left_cancel₀ (mul_ne_zero (hre c₁ hc₁ hs₁).2 (hre c₂ hc₂ hs₂).2) ?_
    linear_combination h3
  have hexact : ∀ {b : Form M}, IsConnection b → (∀ k x, n x * b k x = b k x * n x) →
      (∀ c, IsFlatPath x₀ x₀ c → α b c = 0) → ∃ ξ : M → ℍ[ℝ],
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧ covDeriv e A ξ = b :=
    fun {b} hb hbn h => exists_covDeriv_eq_of_curveVariation_eq e (x₀ := x₀) (ξ₀ := 0) hA hb rfl
      fun c hc => by
      rw [key hb hbn c hc, show ⟪curveVariation e A b c 1, n₀⟫ = 0 from h c hc]
      simp
  by_cases hs : ∀ c, IsFlatPath x₀ x₀ c → s c = 0
  · -- all holonomies are central
    rcases eq_zero_or_eq_zero_of_symm (fun c c' hc hc' => hprod' c c' hc hc' (hs c hc) (hs c' hc'))
      with h | h
    exacts [Or.inl (hexact hb hbn h), Or.inr (hexact hu hun h)]
  push Not at hs
  obtain ⟨c₀, hc₀, hs₀⟩ := hs
  have hzero : ∀ {b : Form M}, IsConnection b → (∀ k x, n x * b k x = b k x * n x) →
      (∀ c, IsFlatPath x₀ x₀ c → s c * α b c = 0) → ∀ c, IsFlatPath x₀ x₀ c → α b c = 0 := by
    intro b hb hbn h c hc
    rcases mul_eq_zero.1 (h c hc) with hsc | hα
    · obtain ⟨w, hw, hwTI⟩ := IsFlatPath.exists_trans e hc₀ hc
      obtain ⟨hT, hI⟩ := hwTI A b hA hb
      have hα₀ := (mul_eq_zero.1 (h c₀ hc₀)).resolve_left hs₀
      have hT₀ := parallel_mul_curveTransport e hA hn hd hc₀.1 1
      rw [hc₀.2.2 1 (by norm_num), hc₀.2.1 0 (by norm_num)] at hT₀
      have hαw : α b w = α b c := by
        simp only [α] at hα₀ ⊢
        rw [hI, key hb hbn c₀ hc₀, hα₀, zero_smul, zero_add, key hb hbn c hc, mul_smul_comm,
          smul_mul_assoc, mul_assoc, hT₀, ← mul_assoc,
          (star_mul_curveTransport e hc₀.1 hA 1).1, one_mul]
      have hsw : s w ≠ 0 := by
        have h' := curveTransport_eq_of_parallel e hA hn hn1 hd hc
        simp only [s, T, n₀] at hsc ⊢
        rw [hsc, zero_smul, add_zero] at h'
        have hp : (curveTransport e A c 1).re ≠ 0 := fun hp => by
          have h1 := norm_curveTransport e hc.1 hA 1
          rw [h', hp] at h1
          simp at h1
        rw [hT, h', Quaternion.coe_mul_eq_smul, inner_smul_left]
        exact mul_ne_zero hp hs₀
      rw [← hαw]
      exact (mul_eq_zero.1 (h w hw)).resolve_left hsw
    · exact hα
  rcases eq_zero_or_eq_zero_of_symm (P := IsFlatPath x₀ x₀) (φ := fun c => s c * α b c)
    (ψ := fun c => s c * α u c) (fun c c' hc hc' => hprod c c' hc hc') with h | h
  exacts [Or.inl (hexact hb hbn (hzero hb hbn h)), Or.inr (hexact hu hun (hzero hu hun h))]

/-- **Forms transverse to the unit**, with a holonomy that is not central: the first is exact or
the second differs from a multiple of `n b` by an exact form. -/
theorem covDeriv_eq_or_of_anticommute [PreconnectedSpace M]
    (hbn : ∀ k x, n x * b k x = -(b k x * n x)) (hun : ∀ k x, n x * u k x = -(u k x * n x))
    {c₀ : ℝ → M} (hc₀ : IsFlatPath x₀ x₀ c₀)
    (hne : curveTransport e A c₀ 1 ≠ ((curveTransport e A c₀ 1).re : ℍ[ℝ])) :
    (∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = b) ∨
    ∃ (r : ℝ) (ξ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      covDeriv e A ξ = fun k x => u k x - r • (n x * b k x) := by
  set n₀ := n x₀
  have hnn : n₀ * n₀ = -1 := unit_mul_self (hn1 x₀).1 (hn1 x₀).2
  set T : (ℝ → M) → ℍ[ℝ] := fun c => curveTransport e A c 1
  set s : (ℝ → M) → ℝ := fun c => ⟪T c, n₀⟫
  have hs₀ : s c₀ ≠ 0 := fun h => hne (by
    conv_lhs => rw [curveTransport_eq_of_parallel e hA hn hn1 hd hc₀]
    simp only [s, T, n₀] at h
    rw [h, zero_smul, add_zero])
  set X : Form M → (ℝ → M) → ℍ[ℝ] := fun b c =>
    s c₀ • transportChange e A b c - s c • transportChange e A b c₀
  have hX : ∀ {b : Form M}, IsConnection b → (∀ k x, n x * b k x = -(b k x * n x)) →
      ∀ c, IsFlatPath x₀ x₀ c → n₀ * X b c = -(X b c * n₀) := fun {b} hb hbn c hc => by
    have h := fun {c : ℝ → M} (hc : IsFlatPath x₀ x₀ c) => parallel_mul_transportChange e hA hn
      hn1 hd hb (s := -1) (by simpa using hbn) hc
    simp only [X, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h hc, h hc₀, neg_smul,
      one_smul, smul_neg, n₀]
    abel
  -- the two quadratic forms
  have hforms : ∀ c₁ c₂, IsFlatPath x₀ x₀ c₁ → IsFlatPath x₀ x₀ c₂ →
      ⟪X b c₁, X u c₂⟫ + ⟪X u c₁, X b c₂⟫ = 0 ∧
        ⟪n₀ * X b c₁, X u c₂⟫ + ⟪n₀ * X u c₁, X b c₂⟫ = 0 := by
    intro c₁ c₂ hc₁ hc₂
    set cc : Fin 3 → ℝ → M := ![c₀, c₁, c₂]
    have hcc : ∀ j, IsFlatPath x₀ x₀ (cc j) := by
      intro j
      fin_cases j <;> simpa [cc]
    set x : Fin 3 → ℍ[ℝ] := fun j => T (cc j)
    set f : Fin 3 → (Fin 3 → ℍ[ℝ]) → ℍ[ℝ] := fun j w => w 0 * w j - w j * w 0
    have hf : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
      ((contDiff_apply ℝ ℍ[ℝ] 0).mul (contDiff_apply ℝ ℍ[ℝ] j)).sub
        ((contDiff_apply ℝ ℍ[ℝ] j).mul (contDiff_apply ℝ ℍ[ℝ] 0))
    set g : (Fin 3 → ℍ[ℝ]) → ℍ[ℝ] := fun w => w 0 * f 2 w - f 2 w * w 0
    have hg : ContDiff ℝ ∞ g := ((contDiff_apply ℝ ℍ[ℝ] 0).mul (hf 2)).sub
      ((hf 2).mul (contDiff_apply ℝ ℍ[ℝ] 0))
    have hx : ∀ j, x j = ((x j).re : ℍ[ℝ]) + s (cc j) • n₀ := fun j =>
      curveTransport_eq_of_parallel e hA hn hn1 hd (hcc j)
    have hf0 : ∀ j, f j x = 0 := fun j => by
      simp only [f]
      rw [hx 0, hx j]
      ext <;> simp <;> ring
    have hg0 : g x = 0 := by simp [g, hf0]
    have hdf : ∀ (j : Fin 3) (v : Fin 3 → ℍ[ℝ]),
        fderiv ℝ (f j) x v = x 0 * v j + v 0 * x j - (x j * v 0 + v j * x 0) := fun j v => by
      have h0' := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ]) 0).hasFDerivAt
        (x := x)
      have hj' := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ]) j).hasFDerivAt
        (x := x)
      refine (DFunLike.congr_fun ((h0'.mul' hj').fun_sub (hj'.mul' h0')).fderiv v).trans ?_
      simp
    have hdg : ∀ v, fderiv ℝ g x v = x 0 * fderiv ℝ (f 2) x v - fderiv ℝ (f 2) x v * x 0 :=
      fun v => by
      have h0' := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℍ[ℝ]) 0).hasFDerivAt
        (x := x)
      have h2' := ((hf 2).differentiable (by simp) x).hasFDerivAt
      refine (DFunLike.congr_fun ((h0'.mul' h2').fun_sub (h2'.mul' h0')).fderiv v).trans ?_
      simp [hf0]
    have hval : ∀ {b : Form M}, IsConnection b → (∀ k x, n x * b k x = -(b k x * n x)) → ∀ j,
        fderiv ℝ (f j) x (fun j => transportChange e A b (cc j)) =
          (2 : ℝ) • (n₀ * X b (cc j)) := fun {b} hb hbn j => by
      have h := fun k => parallel_mul_transportChange e hA hn hn1 hd hb (s := -1)
        (by simpa using hbn) (hcc k)
      simp only [neg_smul, one_smul] at h
      rw [hdf, show ∀ p q r t : ℍ[ℝ], p + q - (r + t) = p - t - (r - q) from fun _ _ _ _ => by abel,
        hx 0, hx j, mul_sub_mul_eq_of_anticommute (h j), mul_sub_mul_eq_of_anticommute (h 0),
        show X b (cc j) = s (cc 0) • transportChange e A b (cc j) -
          s (cc j) • transportChange e A b (cc 0) from rfl, mul_sub, mul_smul_comm, mul_smul_comm]
      module
    have hinv : ∀ (j : Fin 3) (p : ℍ[ℝ]) (w : Fin 3 → ℍ[ℝ]), ‖p‖ = 1 →
        f j (fun k => p * w k * star p) = p * f j w * star p := fun j p w hp => by
      have h1 := (LinearTransport.star_mul_self_of_norm_eq_one hp).1
      simp only [f, mul_sub, sub_mul, mul_assoc, ← mul_assoc (star p) p, h1, one_mul]
    constructor
    · obtain ⟨h1, h2⟩ := fderiv_inner_of_eq_zero (hf 1) (hf 2) (hf0 1) (hf0 2)
      have h3 := fderiv_fderiv_transportChange_eq_zero e hA P ha hb hu h0 hcc
        ((hf 1).inner ℝ (hf 2)) (fun p w hp => by
          rw [hinv 1 p w hp, hinv 2 p w hp, inner_conj_conj hp]) h1
      rw [h2, hval hb hbn 1, hval hb hbn 2, hval hu hun 1, hval hu hun 2] at h3
      simp only [inner_smul_left, inner_smul_right, conj_trivial,
        inner_mul_left_of_norm_eq_one (hn1 x₀).2, n₀] at h3
      simp only [cc, Matrix.cons_val] at h3
      linarith
    · obtain ⟨h1, h2⟩ := fderiv_inner_of_eq_zero (hf 1) hg (hf0 1) hg0
      have h3 := fderiv_fderiv_transportChange_eq_zero e hA P ha hb hu h0 hcc
        ((hf 1).inner ℝ hg) (fun p w hp => by
          have h' := (LinearTransport.star_mul_self_of_norm_eq_one hp).1
          have hg' : g (fun k => p * w k * star p) = p * g w * star p := by
            simp only [g]
            rw [hinv 2 p w hp]
            simp only [mul_sub, sub_mul, mul_assoc, ← mul_assoc (star p) p, h', one_mul]
          rw [hinv 1 p w hp, hg', inner_conj_conj hp]) h1
      have hcomm : ∀ {b : Form M}, IsConnection b → (∀ k x, n x * b k x = -(b k x * n x)) →
          fderiv ℝ g x (fun j => transportChange e A b (cc j)) =
            (-4 * s c₀) • X b c₂ := fun {b} hb hbn => by
        have h := hX hb hbn c₂ hc₂
        rw [hdg, hval hb hbn 2, show cc 2 = c₂ from rfl, hx 0, show cc 0 = c₀ from rfl,
          mul_sub_mul_eq_of_anticommute (n := n₀), mul_smul_comm, ← mul_assoc, hnn, neg_one_mul]
        · module
        · rw [mul_smul_comm, smul_mul_assoc, ← smul_neg, mul_assoc n₀,
            show X b c₂ * n₀ = -(n₀ * X b c₂) by rw [h, neg_neg], mul_neg, neg_neg]
      rw [h2, hval hb hbn 1, hval hu hun 1, hcomm hb hbn, hcomm hu hun] at h3
      simp only [inner_smul_left, inner_smul_right, conj_trivial, show cc 1 = c₁ from rfl] at h3
      refine mul_left_cancel₀ (mul_ne_zero (by norm_num : (-8 : ℝ) ≠ 0) hs₀) ?_
      linear_combination h3
  by_cases hXb : ∀ c, IsFlatPath x₀ x₀ c → X b c = 0
  · exact Or.inl (exists_covDeriv_eq_of_anticommute e hA hn hn1 hd hb hbn hc₀ hs₀ hXb)
  push Not at hXb
  obtain ⟨c₁, hc₁, hX₁⟩ := hXb
  right
  have hne' : ‖X b c₁‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hX₁)
  refine ⟨⟪X u c₁, n₀ * X b c₁⟫ / ‖X b c₁‖ ^ 2, ?_⟩
  set r : ℝ := ⟪X u c₁, n₀ * X b c₁⟫ / ‖X b c₁‖ ^ 2
  have hnb : IsConnection fun k x => n x * b k x := fun k =>
    ⟨contDiff_mul.comp_contMDiff (hn.prodMk_space (hb k).1), fun x => by
    have h := congrArg (fun q : ℍ[ℝ] => q.re) (hbn k x)
    rw [Quaternion.re_neg, re_mul_swap (b k x)] at h
    linarith⟩
  have hv : IsConnection fun k x => u k x - r • (n x * b k x) := fun k =>
    ⟨(hu k).1.sub ((contDiff_const_smul r).comp_contMDiff (hnb k).1), fun x => by
      rw [Quaternion.re_sub, Quaternion.re_smul, (hu k).2, (hnb k).2, smul_zero, sub_zero]⟩
  have hvn : ∀ k x, n x * (u k x - r • (n x * b k x)) = -((u k x - r • (n x * b k x)) * n x) :=
    fun k x => by
      rw [mul_sub, sub_mul, neg_sub, hun, mul_smul_comm, smul_mul_assoc, mul_assoc (n x) (b k x),
        ← neg_eq_iff_eq_neg.2 (hbn k x), mul_neg, smul_neg]
      abel
  have hXv : ∀ c, IsFlatPath x₀ x₀ c →
      X (fun k x => u k x - r • (n x * b k x)) c = X u c - r • (n₀ * X b c) := fun c hc => by
    simp only [X, transportChange_sub_smul e hA hn hn1 hd hu hnb hc,
      transportChange_sub_smul e hA hn hn1 hd hu hnb hc₀, mul_sub, mul_smul_comm, smul_sub,
      smul_smul, mul_comm r, n₀]
    module
  have hperp : ⟪X b c₁, X u c₁⟫ = 0 := by
    linarith [(hforms c₁ c₁ hc₁ hc₁).1, real_inner_comm (X b c₁) (X u c₁)]
  have hisom : ∀ p q : ℍ[ℝ], ⟪n₀ * p, n₀ * q⟫ = ⟪p, q⟫ :=
    inner_mul_left_of_norm_eq_one (hn1 x₀).2
  have hskew : ∀ p q : ℍ[ℝ], ⟪n₀ * p, q⟫ = -⟪p, n₀ * q⟫ := fun p q => by
    rw [← hisom p (n₀ * q), ← mul_assoc, hnn, neg_one_mul, inner_neg_right, neg_neg]
  have hself : ∀ p : ℍ[ℝ], ⟪n₀ * p, p⟫ = 0 := fun p => by
    linarith [hskew p p, real_inner_comm p (n₀ * p)]
  have hD₁ : X u c₁ - r • (n₀ * X b c₁) = 0 := by
    refine eq_zero_of_anticommute_orthogonal (hn1 x₀).1 (hn1 x₀).2 (hX hb hbn c₁ hc₁) ?_ hX₁ ?_ ?_
    · rw [← hXv c₁ hc₁]
      exact hX hv hvn c₁ hc₁
    · rw [inner_sub_left, inner_smul_left, hself, real_inner_comm (X b c₁), hperp]
      simp
    · rw [inner_sub_left, inner_smul_left, hisom, real_inner_self_eq_norm_sq, conj_trivial]
      simp only [r]
      rw [div_mul_cancel₀ _ hne', sub_self]
  have hYu : X u c₁ = r • (n₀ * X b c₁) := sub_eq_zero.1 hD₁
  refine exists_covDeriv_eq_of_anticommute e hA hn hn1 hd hv hvn hc₀ hs₀ fun c hc => ?_
  show X (fun k x => u k x - r • (n x * b k x)) c = 0
  rw [hXv c hc]
  obtain ⟨h1, h2⟩ := hforms c₁ c hc₁ hc
  rw [hYu] at h1 h2
  refine eq_zero_of_anticommute_orthogonal (hn1 x₀).1 (hn1 x₀).2 (hX hb hbn c₁ hc₁) ?_ hX₁ ?_ ?_
  · rw [← hXv c hc]
    exact hX hv hvn c hc
  · rw [inner_sub_left, inner_smul_left, conj_trivial, hskew]
    rw [inner_smul_left, conj_trivial, hskew] at h1
    rw [real_inner_comm (X b c₁) (X u c), real_inner_comm (n₀ * X b c₁) (X b c), hskew]
    linarith
  · rw [inner_sub_left, inner_smul_left, conj_trivial, hisom]
    rw [mul_smul_comm, ← mul_assoc, hnn, neg_one_mul, inner_smul_left, conj_trivial,
      inner_neg_left] at h2
    rw [real_inner_comm (n₀ * X b c₁) (X u c), real_inner_comm (X b c₁) (X b c)]
    linarith

end FarTopology.InstantonClosed
