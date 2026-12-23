/-
Linear forms on observables that vanish on the evaluations at distinct points.
-/
import Canon.Lemmas.FieldTheory.LocalConstancy.Homogeneous
import Canon.Lemmas.RefinedNotions.LocalConstancy.PointTerm
import Canon.Lemmas.RefinedNotions.LocalConstancy.Slices
import Canon.Lemmas.FurtherNotions.ConvenientIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# The evaluations at points are dense among the observables

A linear form on the functionals of one degree with compact support in an open set is *bounded* if
it is bounded on the sets with a common compact support that are bounded at every smooth array.  A
bounded form that vanishes on the evaluations at distinct points is zero: every functional is a
limit, at a fixed rate, of averages over one coordinate, each of these is an integral of functionals
that see one value of this coordinate only, and after all coordinates one tuple of points is left.

## Main definitions

* `BVTheory.IsBoundedForm`: bounded linear forms.

## Main results

* `BVTheory.IsBoundedForm.eq_zero_of_slices`: the step of one coordinate.
* `BVTheory.eq_zero_of_pointTerm`: the density, for the coefficients of observables.
-/

open scoped Manifold ContDiff Topology
open Set Function MeasureTheory Filter

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {F : Functional E k}
  {v : Fin k → EuclideanSpace ℝ (Fin n)} {C U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ}
  {l : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ}

/-! ### Bounded forms -/

/-- A linear form on the functionals with compact support in the power of a set is bounded if it is
bounded on the sets with supports in one compact set that are bounded at every smooth array. -/
def IsBoundedForm (L : slotTerms E (fun _ : Fin k => U) d →ₗ[ℝ] ℝ) : Prop :=
  ∀ C ⊆ U, IsCompact C → ∀ B : Set (slotTerms E (fun _ : Fin k => U) d),
    (∀ G ∈ B, (G : Functional E k) ∈ slotTerms E (fun _ : Fin k => C) d) →
    (∀ s, IsSmoothKernel s → ∃ c : ℝ, ∀ G ∈ B, |(G : Functional E k) s| ≤ c) →
    ∃ c : ℝ, ∀ G ∈ B, |L G| ≤ c

variable {L : slotTerms E (fun _ : Fin k => U) d →ₗ[ℝ] ℝ}

/-- A bounded form vanishes at a limit, of rate `1 / m` at every smooth array, of functionals at
which it vanishes. -/
theorem IsBoundedForm.eq_zero_of_forall_le (hL : IsBoundedForm L) (hCU : C ⊆ U) (hC : IsCompact C)
    {H : slotTerms E (fun _ : Fin k => U) d}
    (hH : (H : Functional E k) ∈ slotTerms E (fun _ => C) d)
    {G : ℕ → slotTerms E (fun _ : Fin k => U) d}
    (hG : ∀ m, (G m : Functional E k) ∈ slotTerms E (fun _ => C) d)
    (hle : ∀ s, IsSmoothKernel s →
      ∃ c : ℝ, ∀ m : ℕ, |(G m : Functional E k) s - (H : Functional E k) s| ≤ c * (m + 1 : ℝ)⁻¹)
    (h0 : ∀ m, L (G m) = 0) : L H = 0 := by
  obtain ⟨c, hc⟩ := hL C hCU hC (range fun m : ℕ => (m + 1 : ℝ) • (G m - H))
    (by
      rintro _ ⟨m, rfl⟩
      exact Submodule.smul_mem _ _ (sub_mem (hG m) hH))
    fun s hs => (hle s hs).imp fun c hc => by
      rintro _ ⟨m, rfl⟩
      have hm : (0 : ℝ) < m + 1 := by positivity
      show |(m + 1 : ℝ) * ((G m : Functional E k) s - (H : Functional E k) s)| ≤ c
      rw [abs_mul, abs_of_pos hm]
      calc (m + 1 : ℝ) * |(G m : Functional E k) s - (H : Functional E k) s|
          ≤ (m + 1 : ℝ) * (c * (m + 1 : ℝ)⁻¹) := by gcongr; exact hc m
        _ = c := by field_simp
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_gt (c / |L H|)
  have h := hc _ ⟨m, rfl⟩
  rw [map_smul, map_sub, h0, zero_sub, smul_eq_mul, mul_neg, abs_neg, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < m + 1)] at h
  rw [div_lt_iff₀ (abs_pos.2 hne)] at hm
  nlinarith [abs_pos.2 hne]

/-- A bounded form vanishes at the integral of a smooth family at which it vanishes. -/
theorem IsBoundedForm.eq_zero_of_integral (hL : IsBoundedForm L) (hCU : C ⊆ U) (hC : IsCompact C)
    {H : slotTerms E (fun _ : Fin k => U) d}
    (hH : (H : Functional E k) ∈ slotTerms E (fun _ => C) d)
    {G : ℝ → slotTerms E (fun _ : Fin k => U) d}
    (hG : ∀ r, (G r : Functional E k) ∈ slotTerms E (fun _ => C) d)
    (hsm : ∀ s, IsSmoothKernel s → ContDiff ℝ ∞ fun r => (G r : Functional E k) s)
    (hint : ∀ s, IsSmoothKernel s →
      (H : Functional E k) s = ∫ r in (0 : ℝ)..1, (G r : Functional E k) s)
    (h0 : ∀ r, L (G r) = 0) : L H = 0 := by
  refine hL.eq_zero_of_forall_le hCU hC hH
    (G := fun m => (m + 1 : ℝ)⁻¹ • ∑ j ∈ Finset.range (m + 1), G (j * (m + 1 : ℝ)⁻¹))
    (fun m => ?_) (fun s hs => ?_) fun m => by simp [h0]
  · rw [Submodule.coe_smul, Submodule.coe_sum]
    exact Submodule.smul_mem _ _ (sum_mem fun j _ => hG _)
  · have hf := hsm s hs
    obtain ⟨K, hK⟩ := ((hf.of_le (m := 1) (by simp)).contDiffOn
      (s := Icc 0 1)).exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
    refine ⟨K, fun m => ?_⟩
    have h := FurtherNotions.ConvenientIntegral.abs_riemannSum_sub_le
      (g := fun t => ∫ r in (0 : ℝ)..t, (G r : Functional E k) s)
      (fun t => (hf.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt)
      (fun r hr t ht => hK.dist_le_mul r hr t ht) m
    rw [intervalIntegral.integral_same, sub_zero, ← hint s hs] at h
    simpa [Finset.sum_apply] using h

/-! ### One coordinate after the other -/

/-- **One coordinate.** A bounded form that vanishes on the functionals that see one value only of
a coordinate vanishes on the others. -/
theorem IsBoundedForm.eq_zero_of_slices (hL : IsBoundedForm L) (hU : IsOpen U)
    (hl : ContDiff ℝ ∞ l) (hv : ∀ i, ‖v i‖ ≤ 1) {S : Set (Fin k → EuclideanSpace ℝ (Fin n))}
    (h0 : ∀ (y : ℝ) (G : slotTerms E (fun _ : Fin k => U) d),
      SeesOnly (G : Functional E k) ((fun x => x + (y - l x) • v) '' S) → L G = 0)
    {H : slotTerms E (fun _ : Fin k => U) d} (hH : SeesOnly (H : Functional E k) S) : L H = 0 := by
  obtain ⟨F, hF⟩ := H
  obtain ⟨hd, hc, hsub, hdeg⟩ := id hF
  -- a compact set and its neighbourhood
  let C₀ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i, (fun x : Fin k → _ => x i) '' distSupport F
  have hC₀ : IsCompact C₀ := isCompact_iUnion fun i => hc.image (continuous_apply i)
  have hC₀U : C₀ ⊆ U := iUnion_subset fun i => by
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx i trivial
  obtain ⟨δ, hδ, hδU⟩ := hC₀.exists_cthickening_subset_open hU hC₀U
  set C := Metric.cthickening δ C₀
  have hC : IsCompact C := hC₀.cthickening
  have hFC : F ∈ slotTerms E (fun _ : Fin k => C) d :=
    ⟨hd, hc, fun x hx i _ => Metric.self_subset_cthickening _ (mem_iUnion.2 ⟨i, x, hx, rfl⟩), hdeg⟩
  -- the weight
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := b.normed volume
  have hρ : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρs : support ρ ⊆ Ioc 0 1 := by
    rw [b.support_normed_eq, Real.ball_eq_Ioo]
    norm_num
    exact Ioo_subset_Ioc_self
  have hρ1 : ∫ z in (0 : ℝ)..1, ρ z = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset hρs]
    exact b.integral_normed
  have hclose : ∀ t ≤ δ, 0 < t → ∀ x ∈ distSupport F, ∀ y, |y - l x| ≤ t →
      ∀ i, (x + (y - l x) • v) i ∈ C := fun t htδ ht x hx y hy i => by
    refine Metric.mem_cthickening_of_dist_le _ (x i) _ _ (mem_iUnion.2 ⟨i, x, hx, rfl⟩) ?_
    rw [dist_eq_norm, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul]
    exact (mul_le_mul hy (hv i) (norm_nonneg _) ht.le).trans (by rw [mul_one]; exact htδ)
  have hpos : ∀ m : ℕ, 0 < δ * (m + 1 : ℝ)⁻¹ := fun m => by positivity
  have hle : ∀ m : ℕ, δ * (m + 1 : ℝ)⁻¹ ≤ δ := fun m =>
    mul_le_of_le_one_right hδ.le (inv_le_one_of_one_le₀ (by simp))
  choose I hI a c hIs using fun m : ℕ => exists_integral_sliceFunctional hFC hρ hρs hl (hpos m) hC
    (hclose _ (hle m) (hpos m))
  refine hL.eq_zero_of_forall_le hδU hC hFC
    (G := fun m => ⟨I m, slotTerms_mono (fun _ => hδU) d (hI m)⟩) hI (fun s hs => ?_) fun m => ?_
  · have hΦ := hd.contDiff_apply hc (σ := fun t => lineAverage ρ v t s) (contDiff_lineAverage hρ hs)
    obtain ⟨K, hK⟩ := ((hΦ.of_le (m := 1) (by simp)).contDiffOn
      (s := Icc 0 δ)).exists_lipschitzOnWith one_ne_zero (convex_Icc 0 δ) isCompact_Icc
    have h0' : F (lineAverage ρ v 0 s) = F s := by
      rw [← hd.apply_projectKernel s ((isAdmissible_iff hc).2 hs)]
      refine congrArg F (funext fun x => ?_)
      simp only [lineAverage, zero_mul, zero_smul, sub_zero]
      rw [intervalIntegral.integral_smul_const, hρ1, one_smul]
    refine ⟨K * δ, fun m => ?_⟩
    have h := hK.dist_le_mul (δ * (m + 1 : ℝ)⁻¹) ⟨(hpos m).le, hle m⟩ 0 ⟨le_rfl, hδ.le⟩
    rw [h0', Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (hpos m), ← mul_assoc] at h
    show |I m s - F s| ≤ _
    rw [(hIs m s hs).1]
    exact h
  · have hmem := sliceFunctional_mem hFC hρ hρs hl (hpos m) (hclose _ (hle m) (hpos m))
    refine hL.eq_zero_of_integral hδU hC (hI m)
      (G := fun r => c m • ⟨_, slotTerms_mono (fun _ => hδU) d (hmem (a m + c m * r))⟩)
      (fun r => Submodule.smul_mem _ _ (hmem _)) (fun s hs => (hIs m s hs).2.1)
      (fun s hs => (hIs m s hs).2.2) fun r => ?_
    rw [map_smul, h0 _ _ (hH.sliceFunctional hρ hl (a m + c m * r)), smul_zero]

/-- A bounded form that vanishes on the functionals that see one tuple of points vanishes. -/
theorem IsBoundedForm.eq_zero_of_singleton (hL : IsBoundedForm L) (hU : IsOpen U)
    (h0 : ∀ (c : Fin k → EuclideanSpace ℝ (Fin n)) (G : slotTerms E (fun _ : Fin k => U) d),
      SeesOnly (G : Functional E k) {c} → L G = 0) : L = 0 := by
  classical
  suffices h : ∀ (J : Finset (Fin k × Fin n)) (c : Fin k → EuclideanSpace ℝ (Fin n))
      (G : slotTerms E (fun _ : Fin k => U) d),
      SeesOnly (G : Functional E k) {x | ∀ p, p ∉ J → x p.1 p.2 = c p.1 p.2} → L G = 0 by
    refine LinearMap.ext fun G => h Finset.univ 0 G fun s t _ _ he =>
      congrArg _ (funext fun x => ?_)
    exact he fun p hp => absurd (Finset.mem_univ p) hp
  intro J
  induction J using Finset.induction_on with
  | empty =>
    refine fun c G hG => h0 c G (hG.mono fun x hx => ?_)
    exact funext fun i => PiLp.ext fun j => hx (i, j) (Finset.notMem_empty _)
  | insert p J hp ih =>
    intro c G hG
    let v : Fin k → EuclideanSpace ℝ (Fin n) := Pi.single p.1 (EuclideanSpace.single p.2 1)
    have hv : ∀ q : Fin k × Fin n, v q.1 q.2 = if q = p then 1 else 0 := fun q => by
      rcases eq_or_ne q.1 p.1 with h1 | h1
      · simp only [v, h1, Pi.single_eq_same, PiLp.single_apply, Prod.ext_iff, true_and]
      · simp only [v, Pi.single_eq_of_ne h1, PiLp.zero_apply, Prod.ext_iff, h1, false_and, if_false]
    have hl : ContDiff ℝ ∞ fun x : Fin k → EuclideanSpace ℝ (Fin n) => x p.1 p.2 := by fun_prop
    refine hL.eq_zero_of_slices hU hl (v := v) (fun i => ?_) (fun y G' hG' => ?_) hG
    · rcases eq_or_ne i p.1 with rfl | h1
      · simp [v]
      · simp [v, Pi.single_eq_of_ne h1]
    · refine ih (c + (y - c p.1 p.2) • v) G' (hG'.mono ?_)
      rintro _ ⟨x, hx, rfl⟩ q hq
      show x q.1 q.2 + (y - x p.1 p.2) * v q.1 q.2 = c q.1 q.2 + (y - c p.1 p.2) * v q.1 q.2
      rw [hv]
      split_ifs with h
      · subst h; ring
      · rw [hx q (by simp [h, hq])]; ring

/-- The evaluation at points of the set, not made symmetric, is a functional of the right degree. -/
theorem pointValue_mem_slotTerms {c : Fin k → EuclideanSpace ℝ (Fin n)} {α : Fin k → Fin E.size}
    (hc : ∀ i, c i ∈ U) (hα : E.wordDegree α + d = 0) :
    (onSmooth fun s : Kernel E k => E.projectKernel s c α) ∈
      slotTerms E (fun _ : Fin k => U) d := by
  obtain ⟨h1, h2⟩ := isDistribution_pointValue (E := E) c α
  refine ⟨h1, isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) h2,
    h2.trans fun x hx i _ => by rw [hx]; exact hc i, fun s hs h0 => ?_⟩
  rw [onSmooth_apply _ hs.1]
  refine Finset.sum_eq_zero fun β _ => ?_
  by_cases h : ∏ i, E.proj (c i) (α i) (β i) = 0
  · rw [h, zero_mul]
  · rw [h0 _ β (by rw [← wordDegree_eq_of_prod_proj_ne_zero h, hα]), mul_zero]

/-- **A bounded form that vanishes on the evaluations at points vanishes.** -/
theorem IsBoundedForm.eq_zero_of_pointValue (hL : IsBoundedForm L) (hU : IsOpen U)
    (h0 : ∀ (c : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) (hc : ∀ i, c i ∈ U)
      (hα : E.wordDegree α + d = 0), L ⟨_, pointValue_mem_slotTerms hc hα⟩ = 0) : L = 0 := by
  classical
  refine hL.eq_zero_of_singleton hU fun c G hG => ?_
  obtain ⟨F, hF⟩ := G
  obtain ⟨hd, hcs, hsub, hdeg⟩ := id hF
  by_cases hcU : ∀ i, c i ∈ U
  · let e : (Fin k → Fin E.size) → Kernel E k := fun α _ β => if β = α then 1 else 0
    have he : ∀ α, IsSmoothKernel (e α) := fun α => contMDiff_const
    have hsum : (⟨F, hF⟩ : slotTerms E (fun _ : Fin k => U) d) =
        ∑ α, if hα : E.wordDegree α + d = 0 then
          F (e α) • (⟨_, pointValue_mem_slotTerms hcU hα⟩ : slotTerms E (fun _ : Fin k => U) d)
        else 0 := by
      refine Subtype.ext (funext fun s => ?_)
      rw [Submodule.coe_sum, Finset.sum_apply]
      by_cases hs : IsSmoothKernel s
      · have h1 : F s = F (∑ α, E.projectKernel s c α • e α) := by
          rw [← hd.apply_projectKernel s ((isAdmissible_iff hcs).2 hs)]
          refine hG _ _ hs.projectKernel
            (isSmoothKernel_sum _ fun α _ => (he α).const_smul _) fun x hx => funext fun β => ?_
          rw [mem_singleton_iff.1 hx]
          simp [Finset.sum_apply, e]
        show F s = _
        rw [h1, hd.map_sum hcs _ fun α _ => (he α).const_smul _]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hd.map_smul _ _ ((isAdmissible_iff hcs).2 (he α))]
        split_ifs with hα
        · show _ = F (e α) * onSmooth (fun s : Kernel E k => E.projectKernel s c α) s
          rw [onSmooth_apply _ hs, mul_comm]
        · rw [hdeg.apply_eq_zero hd hcs (he α) fun x β hβ =>
            if_neg fun h : β = α => hα (h ▸ hβ), mul_zero]
          rfl
      · rw [show (⟨F, hF⟩ : slotTerms E (fun _ : Fin k => U) d).1 s = 0 from
          hd.apply_of_not_isAdmissible s fun h => hs h.1]
        refine (Finset.sum_eq_zero fun α _ => ?_).symm
        split_ifs with hα
        · show F (e α) * onSmooth (fun s : Kernel E k => E.projectKernel s c α) s = 0
          rw [onSmooth_of_not _ hs, mul_zero]
        · rfl
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    split_ifs with hα
    · rw [map_smul, h0 c α hcU hα, smul_zero]
    · exact map_zero L
  · have hz : (⟨F, hF⟩ : slotTerms E (fun _ : Fin k => U) d) = 0 := by
      refine Subtype.ext (funext fun s => ?_)
      show F s = 0
      by_cases hs : IsSmoothKernel s
      · obtain ⟨φ, hφ, -, hφc, h1⟩ := exists_pow_cutoff (n := n) hcs
          (isClosed_singleton (x := c)).isOpen_compl fun x hx (hxc : x = c) =>
            hcU fun i => hxc ▸ hsub hx i trivial
        rw [← hd.apply_mul_fun hcs hφ h1 hs, ← hd.map_zero]
        refine hG _ _ (hs.mul_fun hφ) isSmoothKernel_zero fun x hx => ?_
        have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hφc h hx
        simp [hφ0]
      · exact hd.apply_of_not_isAdmissible s fun h => hs h.1
    rw [hz, map_zero]

/-! ### Distinct points and symmetric functionals -/

/-- Any points become distinct when they are moved a little. -/
theorem eventually_injective_add_smul (c w : Fin k → EuclideanSpace ℝ (Fin n)) (hw : Injective w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Injective (c + t • w) := by
  have h : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      ∀ᶠ t : ℝ in 𝓝[>] 0, (c + t • w) p.1 ≠ (c + t • w) p.2 := by
    intro p hp
    by_cases hc : c p.1 = c p.2
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) he
      simp only [Pi.add_apply, hc, Pi.smul_apply, add_right_inj] at he
      exact hp (hw (smul_right_injective _ ht.ne' he))
    · have h1 : ∀ i, Tendsto (fun t : ℝ => (c + t • w) i) (𝓝 0) (𝓝 (c i)) := fun i =>
        Continuous.tendsto' (by simp only [Pi.add_apply, Pi.smul_apply]; fun_prop) _ _ (by simp)
      exact nhdsWithin_le_nhds ((((h1 p.1).sub (h1 p.2)).eventually_ne (sub_ne_zero.2 hc)).mono
        fun _ ht => sub_ne_zero.1 ht)
  have h' : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      (c + t • w) p.1 ≠ (c + t • w) p.2 :=
    eventually_all.2 fun p => by
      by_cases hp : p.1 = p.2
      · exact .of_forall fun _ h => absurd hp h
      · exact (h p hp).mono fun _ ht _ => ht
  filter_upwards [h'] with t ht i j hij
  by_contra hne
  exact ht (i, j) hne hij

/-- A bounded form that vanishes on the evaluations at distinct points vanishes on all of them. -/
theorem IsBoundedForm.pointValue_eq_zero {L : slotTerms E (fun _ : Fin k => U) d →ₗ[ℝ] ℝ}
    (hL : IsBoundedForm L) (hU : IsOpen U) (hn : 0 < n)
    (h0 : ∀ (c : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) (hc : ∀ i, c i ∈ U)
      (hα : E.wordDegree α + d = 0), Injective c → L ⟨_, pointValue_mem_slotTerms hc hα⟩ = 0)
    (c : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) (hc : ∀ i, c i ∈ U)
    (hα : E.wordDegree α + d = 0) : L ⟨_, pointValue_mem_slotTerms hc hα⟩ = 0 := by
  let w : Fin k → EuclideanSpace ℝ (Fin n) := fun i =>
    ((i : ℝ) / k) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
  have hw : Injective w := fun i j hij => by
    have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.2).ne'
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn⟩) hij
    simp only [w, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one] at h1
    exact Fin.ext (by exact_mod_cast (div_left_inj' hk).1 h1)
  have hw1 : ∀ i, ‖w i‖ ≤ 1 := fun i => by
    have h1 : (i : ℝ) / k ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast i.2.le) (by positivity)
    simp only [w, norm_smul, PiLp.norm_single, norm_one, mul_one]
    rwa [Real.norm_of_nonneg (by positivity)]
  obtain ⟨δ₁, hδ₁, hδU⟩ := (finite_range c).isCompact.exists_cthickening_subset_open hU
    (range_subset_iff.2 hc)
  have hC : IsCompact (Metric.cthickening δ₁ (range c)) := (finite_range c).isCompact.cthickening
  obtain ⟨δ₂, hδ₂, hinj⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_injective_add_smul c w hw)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hpos : ∀ m : ℕ, 0 < δ * (m + 1 : ℝ)⁻¹ := fun m => by positivity
  have hle : ∀ m : ℕ, δ * (m + 1 : ℝ)⁻¹ ≤ δ := fun m =>
    mul_le_of_le_one_right hδ.le (inv_le_one_of_one_le₀ (by simp))
  have hmem : ∀ t, 0 ≤ t → t ≤ δ → ∀ i, (c + t • w) i ∈ Metric.cthickening δ₁ (range c) :=
    fun t ht htδ i => by
      refine Metric.mem_cthickening_of_dist_le _ (c i) _ _ (mem_range_self i) ?_
      rw [dist_eq_norm, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_right ht (hw1 i)).trans (htδ.trans (min_le_left _ _))
  refine hL.eq_zero_of_forall_le hδU hC (G := fun m => ⟨_, pointValue_mem_slotTerms
    (c := c + (δ * (m + 1 : ℝ)⁻¹) • w) (fun i => hδU (hmem _ (hpos m).le (hle m) i)) hα⟩)
    (pointValue_mem_slotTerms (by simpa using hmem 0 le_rfl hδ.le) hα)
    (fun m => pointValue_mem_slotTerms (hmem _ (hpos m).le (hle m)) hα) (fun s hs => ?_)
    fun m => h0 _ α (fun i => hδU (hmem _ (hpos m).le (hle m) i)) hα
      (hinj ⟨hpos m, (hle m).trans (min_le_right _ _)⟩)
  have hf : ContDiff ℝ ∞ fun t : ℝ => E.projectKernel s (c + t • w) α :=
    (contDiff_pi.1 (isSmoothKernel_iff_contDiff.1 hs.projectKernel) α).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  obtain ⟨K, hK⟩ := ((hf.of_le (m := 1) (by simp)).contDiffOn
    (s := Icc 0 δ)).exists_lipschitzOnWith one_ne_zero (convex_Icc 0 δ) isCompact_Icc
  refine ⟨K * δ, fun m => ?_⟩
  have h := hK.dist_le_mul (δ * (m + 1 : ℝ)⁻¹) ⟨(hpos m).le, hle m⟩ 0 ⟨le_rfl, hδ.le⟩
  rw [zero_smul, add_zero, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (hpos m),
    ← mul_assoc] at h
  show |onSmooth (fun s : Kernel E k => E.projectKernel s _ α) s -
    onSmooth (fun s : Kernel E k => E.projectKernel s c α) s| ≤ _
  rw [onSmooth_apply _ hs, onSmooth_apply _ hs]
  exact h

/-- The average over the permutations as a linear map to the coefficients of observables. -/
def symmetriseLinear (U : Set (EuclideanSpace ℝ (Fin n))) (d : ℤ) :
    slotTerms E (fun _ : Fin k => U) d →ₗ[ℝ] observableTerms E k U d where
  toFun F := ⟨symmetrise F, mem_observableTerms_of_slotTerms (symmetrise_mem F.2)
    (isSymmetric_symmetrise _)⟩
  map_add' F G := Subtype.ext (funext fun s => by
    by_cases hs : IsSmoothKernel s <;>
      simp [symmetrise, permuteFunctional, hs, Finset.sum_add_distrib, mul_add])
  map_smul' c F := Subtype.ext (funext fun s => by
    by_cases hs : IsSmoothKernel s <;>
      simp [symmetrise, permuteFunctional, hs, ← Finset.mul_sum, mul_left_comm])

/-- **Density of the point evaluations.** A linear form on the coefficients of observables that is
bounded on the sets with common compact support that are bounded at every smooth array, and that
vanishes on the evaluations at distinct points, is zero. -/
theorem eq_zero_of_pointTerm (hn : 0 < n) (hU : IsOpen U) {L : observableTerms E k U d →ₗ[ℝ] ℝ}
    (hL : ∀ C ⊆ U, IsCompact C → ∀ B : Set (observableTerms E k U d),
      (∀ G ∈ B, distSupport G.1 ⊆ univ.pi fun _ => C) →
      (∀ s, IsSmoothKernel s → ∃ c : ℝ, ∀ G ∈ B, |G.1 s| ≤ c) → ∃ c : ℝ, ∀ G ∈ B, |L G| ≤ c)
    (h0 : ∀ (y : Fin k → EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) (hy : ∀ i, y i ∈ U)
      (hα : E.wordDegree α + d = 0), Injective y → L ⟨pointTerm y α, pointTerm_mem hy hα⟩ = 0) :
    L = 0 := by
  have hb : IsBoundedForm (L.comp (symmetriseLinear U d)) := fun C hCU hC B hB hs => by
    obtain ⟨c, hc⟩ := hL C hCU hC (symmetriseLinear U d '' B)
      (by
        rintro _ ⟨G, hG, rfl⟩
        exact (symmetrise_mem (hB G hG)).2.2.1)
      fun s hsm => by
        choose c hc using fun π : Equiv.Perm (Fin k) => hs _ (hsm.reindex π)
        refine ⟨(k.factorial : ℝ)⁻¹ * ∑ π, c π, ?_⟩
        rintro _ ⟨G, hG, rfl⟩
        show |symmetrise (G : Functional E k) s| ≤ _
        simp only [symmetrise, Pi.smul_apply, Finset.sum_apply, permuteFunctional, if_pos hsm,
          smul_eq_mul, abs_mul]
        rw [abs_of_pos (by positivity)]
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => hc π G hG)
    exact ⟨c, fun G hG => hc _ ⟨G, hG, rfl⟩⟩
  have hz : L.comp (symmetriseLinear U d) = 0 := by
    refine hb.eq_zero_of_pointValue hU (hb.pointValue_eq_zero hU hn fun c α hc hα hinj => ?_)
    have h : symmetriseLinear U d ⟨_, pointValue_mem_slotTerms hc hα⟩ =
        (k.factorial : ℝ)⁻¹ • ⟨pointTerm c α, pointTerm_mem hc hα⟩ :=
      Subtype.ext (funext fun s => by
        show symmetrise (onSmooth fun s : Kernel E k => E.projectKernel s c α) s =
          (k.factorial : ℝ)⁻¹ * pointTerm c α s
        by_cases hs : IsSmoothKernel s
        · simp only [symmetrise, Pi.smul_apply, Finset.sum_apply, permuteFunctional, if_pos hs,
            smul_eq_mul, pointTerm_apply _ _ hs, onSmooth_apply _ (hs.reindex _)]
        · simp [symmetrise, permuteFunctional, hs, pointTerm, onSmooth_of_not _ hs])
    rw [LinearMap.comp_apply, h, map_smul, h0 c α hc hα hinj, smul_zero]
  refine LinearMap.ext fun G => ?_
  have h : symmetriseLinear U d ⟨G, observableTerms_le_slotTerms G.2⟩ = G :=
    Subtype.ext (symmetrise_eq_self (observableTerms_le_slotTerms G.2) G.2.2.2.1)
  rw [← h]
  exact LinearMap.congr_fun hz _

end BVTheory
