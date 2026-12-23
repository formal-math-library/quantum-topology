/-
Homogeneous weak solutions of the system of a model along a straight knot.
-/
import Canon.Lemmas.Analysis.DiracSystem.LocalSolution
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.EdgeBound

/-!
# Homogeneous weak solutions

A root of the system of a model is the degree of a nonzero homogeneous solution on three
coordinates that vanishes at the edge.  A weak solution on the half space that is homogeneous and
square integrable near the edge away from the origin is smooth and `O(√y)` at the edge, so it
vanishes unless its degree is a root.

## Main definitions

* `KapustinWitten.KnotEstimate.System.HasRoot`: the degree of a homogeneous solution.

## Main results

* `KapustinWitten.KnotEstimate.System.eq_zero_of_weak`: the vanishing.
-/

open Set MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The number `d` is the degree of a nonzero homogeneous solution on the three coordinates that
vanishes at the edge off the knot. -/
def HasRoot (d : ℝ) : Prop :=
  ∃ u : (Fin 3 → ℝ) → F, ContDiffOn ℝ ∞ u upperThree ∧
    (∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x) ∧
    (∀ x ∈ upperThree, S.opThree u x = 0) ∧
    (∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
      ‖u x‖ ≤ C * Real.sqrt (x 2)) ∧
    ∃ x ∈ upperThree, u x ≠ 0

/-- There are no roots in `[-3/2, -1/2]`. -/
theorem not_hasRoot {d : ℝ} (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) : ¬S.HasRoot d := by
  rintro ⟨u, hu, hhom, heq, hedge, x, hx, hne⟩
  refine hne (S.noKernel d hd u hu hhom (fun y hy => ?_) hedge x hx)
  rw [← heq y hy]
  simp [opThree, spatial, Fin.sum_univ_three]
  abel

/-- A weak solution that is locally square integrable is a smooth solution. -/
theorem exists_contDiffOn_of_weak [FiniteDimensional ℝ F] {k : (Fin 3 → ℝ) → F}
    (hk : ∀ K ⊆ upperThree, IsCompact K → MemLp k 2 (volume.restrict K))
    (hweak : ∀ ψ : (Fin 3 → ℝ) → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ upperThree → ∫ x, ⟪k x, S.opThreeAdj ψ x⟫ = 0) :
    ∃ u : (Fin 3 → ℝ) → F, ContDiffOn ℝ ∞ u upperThree ∧
      u =ᵐ[volume.restrict upperThree] k ∧ ∀ x ∈ upperThree, S.opThree u x = 0 := by
  classical
  set v : Fin 3 → Fin 3 → ℝ := fun b => Pi.single b 1
  have hbv : ∀ b, Pi.basisFun ℝ (Fin 3) b = v b := fun b => by simp [v]
  have key : ∀ w : (Fin 3 → ℝ) → F,
      (∀ K ⊆ upperThree, IsCompact K → MemLp w 2 (volume.restrict K)) →
      (∀ ψ : (Fin 3 → ℝ) → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ upperThree →
        ∫ x, ⟪w x, S.opThreeAdj ψ x⟫ = 0) →
      ∀ ψ : (Fin 3 → ℝ) → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ upperThree →
        (∑ i, ∫ x, ⟪fderiv ℝ ψ x (v i), S.spatial i (w x)⟫) +
          ∫ x, ⟪ψ x, (-S.zero x) (w x)⟫ = 0 := by
    intro w hw hwk ψ hψ hψs hψU
    have hint : ∀ g : (Fin 3 → ℝ) → F, ContinuousOn g (tsupport ψ) →
        (∀ x ∉ tsupport ψ, g x = 0) → Integrable fun x => ⟪g x, w x⟫ := by
      intro g hg hg0
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport ψ) fun x hx => ?_).1 ?_
      · by_contra h
        exact hx (by simp [hg0 x h])
      · obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn hψs hg
        have hfin : Fact (volume (tsupport ψ) < ⊤) :=
          ⟨IsCompact.measure_lt_top hψs⟩
        refine Integrable.mono' (((hw _ hψU hψs).integrable one_le_two).norm.const_mul B)
          ((hg.aestronglyMeasurable (isClosed_tsupport ψ).measurableSet).inner
            (hw _ hψU hψs).aestronglyMeasurable)
          ((ae_restrict_mem (isClosed_tsupport ψ).measurableSet).mono fun x hx => ?_)
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _))
    have hd : ∀ i, ∀ x ∉ tsupport ψ, fderiv ℝ ψ x (v i) = 0 := fun i x hx => by
      simp [fderiv_of_notMem_tsupport ℝ hx]
    have i1 : ∀ i, Integrable fun x => ⟪S.spatialAdj i (fderiv ℝ ψ x (v i)), w x⟫ := fun i =>
      hint _ ((S.spatialAdj i).continuous.comp
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)).continuousOn
        fun x hx => by simp [hd i x hx]
    have i2 : Integrable fun x => ⟪S.zero x (ψ x), w x⟫ :=
      hint _ ((S.contDiffOn_zero.continuousOn.mono hψU).clm_apply hψ.continuous.continuousOn)
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
    have e1 : ∀ i x, ⟪fderiv ℝ ψ x (v i), S.spatial i (w x)⟫ =
        ⟪S.spatialAdj i (fderiv ℝ ψ x (v i)), w x⟫ := fun i x => by
      rw [real_inner_comm, S.inner_spatial, real_inner_comm]
    have e2 : ∫ x, ⟪ψ x, (-S.zero x) (w x)⟫ = -∫ x, ⟪S.zero x (ψ x), w x⟫ := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport ψ
      · simp [S.symm x (hψU hx)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ (e1 i)), e2,
      ← integral_finsetSum _ fun i _ => i1 i, ← integral_neg,
      ← integral_add (integrable_finsetSum _ fun i _ => i1 i)
        (show Integrable fun x => -⟪S.zero x (ψ x), w x⟫ from i2.neg)]
    refine Eq.trans ?_ (neg_eq_zero.2 (hwk ψ hψ hψs hψU))
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [opThreeAdj, inner_add_right, inner_neg_right, inner_sum, v,
      real_inner_comm (w x)]
    ring
  have hsym : ∀ i j, ∀ x ∈ upperThree, ∀ p q : F,
      ⟪S.spatial i p, S.spatial j q⟫ + ⟪S.spatial j p, S.spatial i q⟫ =
        2 * (if i = j then 1 else 0) * ⟪p, q⟫ := fun i j x _ p q => by
    have e : ⟪S.spatial i p, S.spatial j q⟫ + ⟪S.spatial j p, S.spatial i q⟫ =
        ⟪p, S.spatialAdj i (S.spatial j q) + S.spatialAdj j (S.spatial i q)⟫ := by
      rw [inner_add_right, S.inner_spatial, S.inner_spatial]
    rw [e, S.spatialAdj_spatial]
    split_ifs <;> simp [real_inner_smul_right]
  have hpos : ∀ x ∈ upperThree, ∀ p : Fin 3 → F, p ≠ 0 →
      0 < ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * ⟪p i, p j⟫ := fun x _ p hp => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact Finset.sum_pos' (fun j _ => real_inner_self_nonneg)
      ⟨i, Finset.mem_univ _, real_inner_self_pos.2 hi⟩
  obtain ⟨u, hu, hue⟩ := DiracSystem.exists_contDiffOn_ae_eq_of_compact (μ := volume)
    (Pi.basisFun ℝ (Fin 3)) isOpen_upperThree (a := fun b _ => S.spatial b)
    (G := fun i j _ => if i = j then 1 else 0) (fun i => contDiffOn_const)
    hsym (fun i j => contDiffOn_const) hpos
    (b := fun x => -S.zero x) S.contDiffOn_zero.neg hk
    (fun ψ hψ hψs hψU => by simpa only [hbv] using key k hk hweak ψ hψ hψs hψU)
  refine ⟨u, hu, hue, fun x hx => ?_⟩
  have hcont : ∀ K ⊆ upperThree, IsCompact K → MemLp u 2 (volume.restrict K) := fun K hKU hK =>
    (hk K hKU hK).ae_eq (hue.filter_mono (ae_mono (Measure.restrict_mono hKU le_rfl))).symm
  have hw : ∀ ψ : (Fin 3 → ℝ) → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ upperThree → ∫ y, ⟪u y, S.opThreeAdj ψ y⟫ = 0 := by
    intro ψ hψ hψs hψU
    rw [← hweak ψ hψ hψs hψU]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' isOpen_upperThree.measurableSet).1 hue] with y hy
    by_cases hyU : y ∈ upperThree
    · rw [hy hyU]
    · have hy' : y ∉ tsupport ψ := fun h => hyU (hψU h)
      simp [opThreeAdj, fderiv_of_notMem_tsupport ℝ hy', image_eq_zero_of_notMem_tsupport hy']
  have h := DiracSystem.sum_fderiv_apply_eq_of_weak (μ := volume) (a := fun b _ => S.spatial b) v
    isOpen_upperThree (fun i => contDiffOn_const) (b := fun y => -S.zero y)
    S.contDiffOn_zero.neg.continuousOn (hu.of_le (by simp)) (key u hcont hw) hx
  have hud : DifferentiableAt ℝ u x :=
    (hu.contDiffAt (isOpen_upperThree.mem_nhds hx)).differentiableAt (by simp)
  have e : ∀ i, fderiv ℝ (fun y => S.spatial i (u y)) x (v i) =
      S.spatial i (fderiv ℝ u x (v i)) := fun i => by
    rw [show fderiv ℝ (fun y => S.spatial i (u y)) x = _ from
      ((S.spatial i).hasFDerivAt.comp x hud.hasFDerivAt).fderiv]
    rfl
  simp only [e, neg_apply] at h
  simp only [v] at h
  simp only [opThree]
  rw [h, neg_add_cancel]

/-- **Homogeneous weak solutions vanish.** -/
theorem eq_zero_of_weak [FiniteDimensional ℝ F] {k : (Fin 3 → ℝ) → F} {d : ℝ}
    (hd : ¬S.HasRoot d)
    (hm : AEStronglyMeasurable k (volume.restrict upperThree))
    (hk : ∀ K, IsCompact K → (0 : Fin 3 → ℝ) ∉ K →
      IntegrableOn (fun x => ‖k x‖ ^ 2) (K ∩ upperThree))
    (hhom : ∀ c : ℝ, 0 < c → ∀ᵐ x ∂volume.restrict upperThree, k (c • x) = c ^ d • k x)
    (hweak : ∀ ψ : (Fin 3 → ℝ) → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ upperThree → ∫ x, ⟪k x, S.opThreeAdj ψ x⟫ = 0) :
    k =ᵐ[volume.restrict upperThree] 0 := by
  have hU := isOpen_upperThree
  obtain ⟨u, hu, hue, heq⟩ := S.exists_contDiffOn_of_weak (fun K hKU hK => by
    refine (memLp_two_iff_integrable_sq_norm (hm.mono_measure
      (Measure.restrict_mono hKU le_rfl))).2 ?_
    have h0 : (0 : Fin 3 → ℝ) ∉ K := fun h => (lt_irrefl (0 : ℝ)) (hKU h)
    simpa [IntegrableOn, inter_eq_left.2 hKU] using hk K hK h0) hweak
  have hhomu : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x := by
    intro c hc
    have hmaps : MapsTo (fun x : Fin 3 → ℝ => c • x) upperThree upperThree :=
      fun x (hx : 0 < x 2) => show 0 < (c • x) 2 from mul_pos hc hx
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU
      (hu.continuousOn.comp (continuous_const_smul c).continuousOn hmaps)
      (hu.continuousOn.const_smul (c ^ d))
    have hq : Measure.QuasiMeasurePreserving (fun x : Fin 3 → ℝ => c • x) volume volume := by
      refine ⟨measurable_const_smul c, ?_⟩
      rw [Measure.map_addHaar_smul volume hc.ne']
      exact Measure.smul_absolutelyContinuous
    have h1 := (ae_restrict_iff' hU.measurableSet).1 hue
    filter_upwards [hhom c hc, ae_restrict_of_ae (hq.ae h1), hue,
      ae_restrict_mem hU.measurableSet] with x hx hcx hux hxU
    rw [hcx (hmaps hxU), hx, hux]
  refine hue.symm.trans ((ae_restrict_mem hU.measurableSet).mono
    fun x hx => by_contra fun hne => hd ⟨u, hu, hhomu, heq, ?_, x, hx, hne⟩)
  exact S.exists_edge_bound hu hhomu heq fun K hK h0 => (hk K hK h0).congr_fun_ae (by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hue] with y hy
    rw [hy])

end KapustinWitten.KnotEstimate.System

end
