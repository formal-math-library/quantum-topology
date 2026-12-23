/-
Families of functions of one variable with finitely many critical points at every time.
-/
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Generic families of functions with finitely many critical points

Let `f` be finitely many smooth functions of a time and of a parameter, and let `ψ` be finitely
many perturbations of them, such that at every critical point in the unit square of one of them
the first three derivatives of three of the perturbations are independent.  Then there are
arbitrarily small combinations of the perturbations after which, at every time, every function
has finitely many critical points on the unit interval: the combinations for which the first
three derivatives vanish together at some point form a set of dimension at most one less than the
number of the perturbations.

## Main definitions

* `RibbonGraphB.Generic.partialSnd`: the derivative in the parameter.
* `RibbonGraphB.Generic.jet`: the first three derivatives in the parameter.

## Main results

* `RibbonGraphB.Generic.finite_zeros_of_deriv`: a function whose first two derivatives do not
  vanish together at a zero has finitely many zeros on the unit interval.
* `RibbonGraphB.Generic.zero_mem_closure_finite_critical`: the genericity.
-/

open Set Filter Function Module
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.Generic

/-- A function whose first and second derivative do not both vanish at a zero has finitely many
zeros in the unit interval. -/
theorem finite_zeros_of_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, g s = 0 → deriv g s ≠ 0 ∨ deriv (deriv g) s ≠ 0) :
    {s ∈ Icc (0 : ℝ) 1 | g s = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, hxI, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    fun s hs => hs.1
  have hclosed : IsClosed {s ∈ Icc (0 : ℝ) 1 | g s = 0} :=
    isClosed_Icc.inter (isClosed_eq hg.continuous continuous_const)
  have hx0 : g x = 0 := (hclosed.closure_subset (mem_closure_iff_clusterPt.2 hx.clusterPt)).2
  have hfreq : ∃ᶠ s in 𝓝[≠] x, g s = 0 :=
    (accPt_iff_frequently_nhdsNE.1 hx).mono fun s hs => hs.2
  have hd : ∀ y, HasDerivAt g (deriv g y) y := fun y =>
    ((hg.differentiable (by simp)) y).hasDerivAt
  refine hfreq ?_
  rcases h x hxI hx0 with h1 | h2
  · exact (hd x).eventually_ne h1
  · by_cases h1 : deriv g x = 0
    · have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
      have hne : ∀ᶠ s in 𝓝[≠] x, deriv g s ≠ 0 :=
        ((hg'.differentiable (by simp)) x).hasDerivAt.eventually_ne h2
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hne)
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ), self_mem_nhdsWithin]
        with y hy (hyx : y ≠ x) hy0
      rcases lt_or_gt_of_ne hyx with hlt | hlt
      · obtain ⟨z, hz, hz0⟩ :=
          exists_deriv_eq_zero hlt hg.continuous.continuousOn (hy0.trans hx0.symm)
        refine hball z ?_ hz.2.ne hz0
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · obtain ⟨z, hz, hz0⟩ :=
          exists_deriv_eq_zero hlt hg.continuous.continuousOn (hx0.trans hy0.symm)
        refine hball z ?_ hz.1.ne' hz0
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy ⊢
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · exact (hd x).eventually_ne h1

/-- The derivative in the second variable of a function of two real variables. -/
def partialSnd (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ f x (0, 1)

/-- The derivative in the second variable of a smooth function is smooth. -/
theorem contDiff_partialSnd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialSnd f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- It is the derivative along a vertical line. -/
theorem hasDerivAt_partialSnd {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t s : ℝ) :
    HasDerivAt (fun y => f (t, y)) (partialSnd f (t, s)) s :=
  ((hf.differentiable (by simp)) (t, s)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))

/-- The derivative along a vertical line, as a function. -/
theorem deriv_fun_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun y => f (t, y)) = fun s => partialSnd f (t, s) :=
  funext fun s => (hasDerivAt_partialSnd hf t s).deriv

/-- The derivative in the second variable of a combination. -/
theorem partialSnd_add_sum {ι : Type*} [Fintype ι] {f : ℝ × ℝ → ℝ} {ψ : ι → ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ι → ℝ) :
    partialSnd (fun x => f x + ∑ i, p i * ψ i x) =
      fun x => partialSnd f x + ∑ i, p i * partialSnd (ψ i) x := by
  funext x
  have h : HasFDerivAt (fun x => f x + ∑ i, p i * ψ i x)
      (fderiv ℝ f x + ∑ i, p i • fderiv ℝ (ψ i) x) x :=
    ((hf.differentiable (by simp)) x).hasFDerivAt.add
      (HasFDerivAt.fun_sum fun i _ =>
        (((hψ i).differentiable (by simp)) x).hasFDerivAt.const_mul (p i))
  simp [partialSnd, h.fderiv]

/-- The first three derivatives in the second variable. -/
def jet (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![partialSnd f x, partialSnd (partialSnd f) x, partialSnd (partialSnd (partialSnd f)) x]

/-- The jet of a smooth function is smooth. -/
theorem contDiff_jet {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (jet f) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_partialSnd hf
  · exact contDiff_partialSnd (contDiff_partialSnd hf)
  · exact contDiff_partialSnd (contDiff_partialSnd (contDiff_partialSnd hf))

/-- The jet of a combination. -/
theorem jet_add_sum {ι : Type*} [Fintype ι] {f : ℝ × ℝ → ℝ} {ψ : ι → ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ι → ℝ) (x : ℝ × ℝ) :
    jet (fun x => f x + ∑ i, p i * ψ i x) x = jet f x + ∑ i, p i • jet (ψ i) x := by
  have h1 := fun i => contDiff_partialSnd (hψ i)
  have h2 := fun i => contDiff_partialSnd (h1 i)
  funext j
  fin_cases j <;>
    simp [jet, partialSnd_add_sum hf hψ p, partialSnd_add_sum (contDiff_partialSnd hf) h1 p,
      partialSnd_add_sum (contDiff_partialSnd (contDiff_partialSnd hf)) h2 p]

variable {ι : Type*} [Fintype ι]

/-- The combination of the jets of three perturbations. -/
def jetMap (ψ : ι → ℝ × ℝ → ℝ) (e : Fin 3 → ι) (x : ℝ × ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ∑ b, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) b).smulRight (jet (ψ (e b)) x)

omit [Fintype ι] in
theorem jetMap_apply (ψ : ι → ℝ × ℝ → ℝ) (e : Fin 3 → ι) (x : ℝ × ℝ) (a : Fin 3 → ℝ) :
    jetMap ψ e x a = ∑ b, a b • jet (ψ (e b)) x := by
  simp [jetMap]

omit [Fintype ι] in
/-- The combination of the jets depends smoothly on the point. -/
theorem contDiff_jetMap {ψ : ι → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (e : Fin 3 → ι) :
    ContDiff ℝ ∞ (jetMap ψ e) :=
  ContDiff.sum fun _ _ => contDiff_const.smulRight (contDiff_jet (hψ _))

open Classical in
/-- The combinations with the three given coefficients put back. -/
def insertThree (e : Fin 3 → ι) : (Fin 3 → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  ∑ b, (LinearMap.single ℝ (fun _ : ι => ℝ) (e b)).comp (LinearMap.proj b)

omit [Fintype ι] in
theorem insertThree_apply {e : Fin 3 → ι} (he : Injective e) (a : Fin 3 → ℝ) (b : Fin 3) :
    insertThree e a (e b) = a b := by
  classical
  simp [insertThree, Pi.single_apply, he.eq_iff]

omit [Fintype ι] in
theorem sum_smul_insertThree [Fintype ι] (e : Fin 3 → ι) (a : Fin 3 → ℝ)
    (v : ι → Fin 3 → ℝ) : ∑ i, insertThree e a i • v i = ∑ b, a b • v (e b) := by
  classical
  simp only [insertThree, LinearMap.coe_sum, LinearMap.coe_comp, LinearMap.coe_proj,
    LinearMap.coe_single, Finset.sum_apply, Function.comp_apply, Function.eval, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [Pi.single_apply]

open Classical in
/-- The combinations at which the first three derivatives of one function vanish together, at a
point where three given perturbations have independent jets, have dimension less than the
number of perturbations. -/
theorem dimH_bad_lt {f : ℝ × ℝ → ℝ} {ψ : ι → ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) {e : Fin 3 → ι} (he : Injective e) :
    dimH {p : ι → ℝ | ∃ x, IsUnit (jetMap ψ e x) ∧ jet f x + ∑ i, p i • jet (ψ i) x = 0} ≤
      ((Fintype.card ι - 1 : ℕ) : ℕ∞) := by
  let π : (ι → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.funLeft ℝ ℝ e
  have hπ : ∀ a, π (insertThree e a) = a := fun a => funext (insertThree_apply he a)
  let W : Submodule ℝ (ι → ℝ) := LinearMap.ker π
  let J : (Fin 3 → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (insertThree e)
  let Ψ : (ℝ × ℝ) × W → ι → ℝ := fun z => W.subtypeL z.2 +
    J (-((Ring.inverse (jetMap ψ e z.1)) (jet f z.1 + ∑ i, W.subtypeL z.2 i • jet (ψ i) z.1)))
  let S : Set ((ℝ × ℝ) × W) := {z | IsUnit (jetMap ψ e z.1)}
  have hfin : finrank ℝ ((ℝ × ℝ) × W) = Fintype.card ι - 1 := by
    have hs : Surjective π := fun a => ⟨insertThree e a, hπ a⟩
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    have h2 : finrank ℝ ((ℝ × ℝ) × W) = 2 + finrank ℝ W := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    change 3 + finrank ℝ W = Fintype.card ι at h
    omega
  have hsub : {p : ι → ℝ | ∃ x, IsUnit (jetMap ψ e x) ∧
      jet f x + ∑ i, p i • jet (ψ i) x = 0} ⊆ Ψ '' S := by
    rintro p ⟨x, hx, hp⟩
    have hq : p - insertThree e (π p) ∈ W := by
      change π (p - insertThree e (π p)) = 0
      rw [map_sub, hπ, sub_self]
    refine ⟨(x, ⟨_, hq⟩), hx, ?_⟩
    have hsum : ∑ i, (p - insertThree e (π p)) i • jet (ψ i) x =
        ∑ i, p i • jet (ψ i) x - jetMap ψ e x (π p) := by
      rw [jetMap_apply, ← sum_smul_insertThree e (π p) fun i => jet (ψ i) x,
        ← Finset.sum_sub_distrib]
      simp [sub_smul]
    have hsol : Ring.inverse (jetMap ψ e x)
        (jet f x + ∑ i, (p - insertThree e (π p)) i • jet (ψ i) x) = -π p := by
      rw [hsum, ← add_sub_assoc, hp, zero_sub, map_neg]
      exact congrArg Neg.neg (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hx) (π p))
    change (p - insertThree e (π p)) + J (-(Ring.inverse (jetMap ψ e x)
      (jet f x + ∑ i, (p - insertThree e (π p)) i • jet (ψ i) x))) = p
    rw [hsol, neg_neg]
    exact sub_add_cancel p _
  refine (dimH_mono hsub).trans ((dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans
    ((dimH_mono (subset_univ _)).trans ?_))
  · have hΨ : ContDiffAt ℝ 1 Ψ z := by
      refine ((W.subtypeL.contDiff.comp contDiff_snd).contDiffAt).add
        (J.contDiff.contDiffAt.comp z (ContDiffAt.neg (ContDiffAt.clm_apply ?_ ?_)))
      · obtain ⟨u, hu⟩ := hz
        exact ContDiffAt.comp z (hu ▸ contDiffAt_ringInverse ℝ u)
          (((contDiff_jetMap hψ e).of_le (m := (1 : WithTop ℕ∞)) (by simp)).comp
            contDiff_fst).contDiffAt
      · refine (ContDiff.contDiffAt ?_).of_le (m := 1) (n := (∞ : WithTop ℕ∞)) (by simp)
        exact ((contDiff_jet hf).comp contDiff_fst).add (ContDiff.sum fun i _ =>
          ((contDiff_apply ℝ ℝ i).comp (W.subtypeL.contDiff.comp contDiff_snd)).smul
            ((contDiff_jet (hψ i)).comp contDiff_fst))
    obtain ⟨K, t, ht, hK⟩ := hΨ.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  · rw [Real.dimH_univ_eq_finrank, hfin]
    simp

/-- **Arbitrarily small combinations of enough perturbations leave finitely many critical points
at every time.** -/
theorem zero_mem_closure_finite_critical {R : Type*} [Finite R] {f : R → ℝ × ℝ → ℝ}
    {ψ : R → ι → ℝ × ℝ → ℝ} (hf : ∀ r, ContDiff ℝ ∞ (f r))
    (hψ : ∀ r i, ContDiff ℝ ∞ (ψ r i))
    (hcov : ∀ r, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, partialSnd (f r) x = 0 →
      ∃ e : Fin 3 → ι, Injective e ∧ IsUnit (jetMap (ψ r) e x)) :
    (0 : ι → ℝ) ∈ closure {p : ι → ℝ | ∀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      {s ∈ Icc (0 : ℝ) 1 |
        partialSnd (fun x => f r x + ∑ i, p i * ψ r i x) (t, s) = 0}.Finite} := by
  classical
  let B : R × {e : Fin 3 → ι // Injective e} → Set (ι → ℝ) := fun a => {p | ∃ x,
    IsUnit (jetMap (ψ a.1) a.2.1 x) ∧ jet (f a.1) x + ∑ i, p i • jet (ψ a.1 i) x = 0}
  have hdense : Dense (⋃ a, B a)ᶜ := by
    cases isEmpty_or_nonempty (R × {e : Fin 3 → ι // Injective e}) with
    | inl h =>
      simp only [iUnion_of_empty, compl_empty]
      exact dense_univ
    | inr h =>
      refine dense_compl_of_dimH_lt_finrank ?_
      obtain ⟨⟨_, e, he⟩⟩ := h
      have h3 : 3 ≤ Fintype.card ι := by
        simpa using Fintype.card_le_of_injective e he
      rw [dimH_iUnion]
      refine lt_of_le_of_lt (iSup_le fun a => dimH_bad_lt (hf a.1) (hψ a.1) a.2.2) ?_
      rw [Module.finrank_pi]
      simp only [ENat.toENNReal_coe, Nat.cast_lt]
      omega
  have hnear : ∀ r, ∀ᶠ p in 𝓝 (0 : ι → ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      partialSnd (f r) x + ∑ i, p i * partialSnd (ψ r i) x = 0 →
        ∃ e : Fin 3 → ι, Injective e ∧ IsUnit (jetMap (ψ r) e x) := by
    intro r
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases h0 : partialSnd (f r) x = 0
    · obtain ⟨e, he, hu⟩ := hcov r x hx h0
      have hev : ∀ᶠ z in 𝓝 ((0 : ι → ℝ), x), IsUnit (jetMap (ψ r) e z.2) :=
        (((contDiff_jetMap (hψ r) e).continuous.comp continuous_snd).tendsto _).eventually
          (Units.isOpen.mem_nhds hu)
      exact hev.mono fun z hz _ => ⟨e, he, hz⟩
    · have hc : Continuous fun z : (ι → ℝ) × ℝ × ℝ =>
          partialSnd (f r) z.2 + ∑ i, z.1 i * partialSnd (ψ r i) z.2 :=
        ((contDiff_partialSnd (hf r)).continuous.comp continuous_snd).add
          (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
            ((contDiff_partialSnd (hψ r i)).continuous.comp continuous_snd))
      have hev : ∀ᶠ z in 𝓝 ((0 : ι → ℝ), x),
          partialSnd (f r) z.2 + ∑ i, z.1 i * partialSnd (ψ r i) z.2 ≠ 0 :=
        (hc.tendsto _).eventually (isOpen_ne.mem_nhds (by simpa using h0))
      exact hev.mono fun z hz h => absurd h hz
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨V, hVsub, hV, h0V⟩ :=
    mem_nhds_iff.1 (inter_mem hU (eventually_all.2 hnear))
  obtain ⟨p, hp, hpV⟩ := hdense.exists_mem_open hV ⟨0, h0V⟩
  obtain ⟨hpU, hpn⟩ := hVsub hpV
  refine ⟨p, hpU, fun r t ht => ?_⟩
  have hF : ContDiff ℝ ∞ fun x => f r x + ∑ i, p i * ψ r i x :=
    (hf r).add (ContDiff.sum fun i _ => contDiff_const.mul (hψ r i))
  have hF1 := contDiff_partialSnd hF
  refine finite_zeros_of_deriv (hF1.comp (contDiff_const.prodMk contDiff_id)) fun s hs h0 => ?_
  have h0' : partialSnd (f r) (t, s) + ∑ i, p i * partialSnd (ψ r i) (t, s) = 0 :=
    (congrFun (partialSnd_add_sum (hf r) (hψ r) p) (t, s)).symm.trans h0
  obtain ⟨e, he, hu⟩ := hpn r (t, s) ⟨ht, hs⟩ h0'
  by_contra hboth
  rw [not_or, not_not, not_not] at hboth
  refine hp (mem_iUnion.2 ⟨(r, ⟨e, he⟩), (t, s), hu, ?_⟩)
  rw [← jet_add_sum (hf r) (hψ r) p]
  obtain ⟨hd1, hd2⟩ := hboth
  rw [deriv_fun_eq hF1 t] at hd1 hd2
  rw [deriv_fun_eq (contDiff_partialSnd hF1) t] at hd2
  funext j
  fin_cases j
  · exact h0
  · exact hd1
  · exact hd2

end RibbonGraphB.Generic

end
