/-
Multicurves on a marked surface which may touch the boundary, and their images.
-/
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy

/-!
# Multicurves which may touch the boundary

The curves of a transverse multicurve on a marked surface lie in its interior and leave the boundary
transversely. Without these two conditions the multicurve is called regular here. A map of the
surface which spreads the points, in charts, sends regular multicurves to regular ones when their
images are smooth.

## Main definitions and results

* `Published3.Links.MarkedLink.IsRegular`: regular multicurves.
* `Published3.Links.MarkedLink.IsRegular.map`: the images of regular multicurves.
-/

open Set Filter Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.MarkedLink

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {n : ℕ}

/-- A multicurve is regular when it satisfies the conditions on transverse multicurves that do not
involve the boundary of the surface. -/
structure IsRegular (S : Canon.MarkedSurface) (isArc : Fin n → Bool)
    (c : Fin n → ℝ → S.carrier) : Prop where
  periodic : ∀ i, isArc i = false → Function.Periodic (c i) 1
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (c i) (paramDomain (isArc i))
  velocity_ne_zero : ∀ i, ∀ t ∈ paramDomain (isArc i),
    curveVelocityWithin S (isArc i) (c i) t ≠ 0
  end_mem : ∀ i, isArc i = true → ∀ b, c i (endParam b) ∈ S.marked
  notMem : ∀ i, ∀ t ∈ innerDomain (isArc i), c i t ∉ S.marked
  linearIndependent : ∀ i j, ∀ s ∈ innerDomain (isArc i), ∀ t ∈ innerDomain (isArc j),
    c i s = c j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
    LinearIndependent ℝ ![curveVelocityWithin S (isArc i) (c i) s,
      curveVelocityWithin S (isArc j) (c j) t]
  triple : ∀ i j k, ∀ r ∈ innerDomain (isArc i), ∀ s ∈ innerDomain (isArc j),
    ∀ t ∈ innerDomain (isArc k), c i r = c j s → c j s = c k t →
    (i = j ∧ ∃ m : ℤ, s = r + m) ∨ (j = k ∧ ∃ m : ℤ, t = s + m) ∨ (i = k ∧ ∃ m : ℤ, t = r + m)
  end_ne : ∀ i j, isArc i = true → isArc j = true → ∀ a b,
    c i (endParam a) = c j (endParam b) → ¬(i = j ∧ a = b) →
    ∀ r : ℝ, 0 < r → endVelocity S (c i) a ≠ r • endVelocity S (c j) b

/-- A transverse multicurve is a regular one in the interior which leaves the boundary
transversely. -/
theorem isTransverseMulticurve_iff {isArc : Fin n → Bool} {c : Fin n → ℝ → S.carrier} :
    IsTransverseMulticurve S isArc c ↔ IsRegular S isArc c ∧
      (∀ i, ∀ t ∈ innerDomain (isArc i), (𝓡∂ 2).IsInteriorPoint (c i t)) ∧
      ∀ i, isArc i = true → ∀ b, (𝓡∂ 2).IsBoundaryPoint (c i (endParam b)) →
        endVelocity S (c i) b 0 ≠ 0 := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨h1, h2, h3, fun i hi b => (h4 i hi b).1, fun i t ht => (h5 i t ht).2, h6, h7, h8⟩,
      fun i t ht => (h5 i t ht).1, fun i hi b => (h4 i hi b).2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨h.periodic, h.contMDiffOn, h.velocity_ne_zero, fun i hi b => ⟨h.end_mem i hi b,
      h2 i hi b⟩, fun i t ht => ⟨h1 i t ht, h.notMem i t ht⟩, h.linearIndependent, h.triple,
      h.end_ne⟩

/-- The velocity of a curve in a chart. -/
theorem hasDerivWithinAt_chart (q : S.carrier) {a : Bool} {c : ℝ → S.carrier} {t : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t)
    (hq : c t ∈ (chartAt (EuclideanHalfSpace 2) q).source) :
    HasDerivWithinAt (fun u => extChartAt (𝓡∂ 2) q (c u))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) q) (c t)
        (curveVelocityWithin S a c t)) (paramDomain a) t := by
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (extChartAt (𝓡∂ 2) q) (c t)).comp (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t)
  have h : HasFDerivWithinAt (fun u => extChartAt (𝓡∂ 2) q (c u)) A (paramDomain a) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((mdifferentiableAt_extChartAt hq).hasMFDerivAt.comp_hasMFDerivWithinAt t
        hc.hasMFDerivWithinAt)
  exact h.hasDerivWithinAt

/-- The map `R` spreads the points near `x`, in some chart. -/
def IsSpreadingAt (R : S.carrier → S.carrier) (x : S.carrier) : Prop :=
  ∃ q, x ∈ (chartAt (EuclideanHalfSpace 2) q).source ∧
    R x ∈ (chartAt (EuclideanHalfSpace 2) q).source ∧
    ∃ k > 0, ∀ᶠ p : S.carrier × S.carrier in 𝓝 (x, x),
      k * ‖extChartAt (𝓡∂ 2) q p.1 - extChartAt (𝓡∂ 2) q p.2‖ ≤
        ‖extChartAt (𝓡∂ 2) q (R p.1) - extChartAt (𝓡∂ 2) q (R p.2)‖

/-- Where a map spreads the points, velocities whose images are proportional are proportional. -/
theorem IsSpreadingAt.smul_velocity_eq {R : S.carrier → S.carrier} {a a' : Bool}
    {c d : ℝ → S.carrier} {t u μ ν : ℝ} (hR : IsSpreadingAt R (c t)) (he : c t = d u)
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (paramDomain a) t)
    (hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) d (paramDomain a') u)
    (hRc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => R (c t)) (paramDomain a) t)
    (hRd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => R (d t)) (paramDomain a') u)
    (ht : ∀ᶠ r in 𝓝[≥] (0 : ℝ), t + r * μ ∈ paramDomain a)
    (hu : ∀ᶠ r in 𝓝[≥] (0 : ℝ), u + r * ν ∈ paramDomain a')
    (h : μ • curveVelocityWithin S a (fun t => R (c t)) t =
      ν • curveVelocityWithin S a' (fun t => R (d t)) u) :
    μ • curveVelocityWithin S a c t = ν • curveVelocityWithin S a' d u := by
  obtain ⟨q, hq, hRq, k, hk, hp⟩ := hR
  set A : Set ℝ := {r | t + r * μ ∈ paramDomain a ∧ u + r * ν ∈ paramDomain a'} with hA
  have hA0 : A ∈ 𝓝[≥] (0 : ℝ) := ht.and hu
  set B : Set ℝ := Ici 0 ∩ A with hB
  have hB0 : 𝓝[B] (0 : ℝ) = 𝓝[≥] 0 := nhdsWithin_inter_of_mem' hA0
  have hlin : ∀ x y : ℝ, HasDerivWithinAt (fun r => x + r * y) y B 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x |>.hasDerivWithinAt (s := B)
  have hmt : MapsTo (fun r => t + r * μ) B (paramDomain a) := fun r hr => hr.2.1
  have hmu : MapsTo (fun r => u + r * ν) B (paramDomain a') := fun r hr => hr.2.2
  -- the difference of the curves in the chart, before and after the map
  have h1 := ((hasDerivWithinAt_chart q hc hq).scomp_of_eq (0 : ℝ) (hlin t μ) hmt (by simp)).sub
    ((hasDerivWithinAt_chart q hd (he ▸ hq)).scomp_of_eq (0 : ℝ) (hlin u ν) hmu (by simp))
  have h2 := ((hasDerivWithinAt_chart q hRc hRq).scomp_of_eq (0 : ℝ) (hlin t μ) hmt (by simp)).sub
    ((hasDerivWithinAt_chart q hRd (he ▸ hRq)).scomp_of_eq (0 : ℝ) (hlin u ν) hmu (by simp))
  set V := curveVelocityWithin S a c t
  set W := curveVelocityWithin S a' d u
  set V' := curveVelocityWithin S a (fun t => R (c t)) t
  set W' := curveVelocityWithin S a' (fun t => R (d t)) u
  rw [← he] at h1 h2
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) q) (c t)
  set L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (extChartAt (𝓡∂ 2) q) (R (c t))
  set f := (fun r => extChartAt (𝓡∂ 2) q (c r)) ∘ (fun r => t + r * μ) -
    (fun r => extChartAt (𝓡∂ 2) q (d r)) ∘ fun r => u + r * ν
  set f' := (fun r => extChartAt (𝓡∂ 2) q (R (c r))) ∘ (fun r => t + r * μ) -
    (fun r => extChartAt (𝓡∂ 2) q (R (d r))) ∘ fun r => u + r * ν
  have h1' : HasDerivWithinAt f (L (μ • V - ν • W)) B 0 := by
    rw [map_sub, map_smul, map_smul]; exact h1
  have h2' : HasDerivWithinAt f' (L' (μ • V' - ν • W')) B 0 := by
    rw [map_sub, map_smul, map_smul]; exact h2
  rw [h, sub_self, map_zero] at h2'
  have hf0 : f 0 = 0 := by simp [f, he]
  have hf0' : f' 0 = 0 := by simp [f', he]
  have htend : Tendsto (fun r => (c (t + r * μ), d (u + r * ν))) (𝓝[B] 0) (𝓝 (c t, c t)) := by
    have e1 := (hlin t μ).continuousWithinAt.tendsto_nhdsWithin hmt
    have e2 := (hlin u ν).continuousWithinAt.tendsto_nhdsWithin hmu
    simp only [zero_mul, add_zero] at e1 e2
    refine (hc.continuousWithinAt.tendsto.comp e1).prodMk_nhds ?_
    rw [he]
    exact hd.continuousWithinAt.tendsto.comp e2
  have hO : f =O[𝓝[B] 0] f' := by
    refine .of_bound k⁻¹ ?_
    filter_upwards [htend.eventually hp] with r hr
    rw [inv_mul_eq_div, le_div_iff₀ hk, mul_comm]
    exact hr
  have h3 : HasDerivWithinAt f 0 B 0 := by
    rw [hasDerivWithinAt_iff_isLittleO] at h2' ⊢
    simp only [hf0, hf0', smul_zero, sub_zero] at h2' ⊢
    exact hO.trans_isLittleO h2'
  have h4 := UniqueDiffWithinAt.eq_deriv B ((uniqueDiffWithinAt_Ici (0 : ℝ)).mono_nhds hB0.ge)
    h1' h3
  have hinj : Function.Injective L := (isInvertible_mfderiv_extChartAt
    (by rwa [extChartAt_source])).injective
  exact sub_eq_zero.1 (hinj (h4.trans (map_zero L).symm))

/-- **Images of regular multicurves.** An injective map which fixes the marked points and spreads
the points everywhere sends a regular multicurve to a regular one when the images of the curves are
smooth. -/
theorem IsRegular.map {isArc : Fin n → Bool} {c : Fin n → ℝ → S.carrier} (hc : IsRegular S isArc c)
    {R : S.carrier → S.carrier} (hinj : Function.Injective R) (hM : ∀ p ∈ S.marked, R p = p)
    (hR : ∀ x, IsSpreadingAt R x)
    (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t => R (c i t)) (paramDomain (isArc i))) :
    IsRegular S isArc fun i t => R (c i t) := by
  have hd : ∀ i, ∀ t ∈ paramDomain (isArc i),
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i) (paramDomain (isArc i)) t ∧
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => R (c i t)) (paramDomain (isArc i)) t :=
    fun i t ht => ⟨(hc.contMDiffOn i t ht).mdifferentiableWithinAt (by simp),
      (hsm i t ht).mdifferentiableWithinAt (by simp)⟩
  have hin : ∀ i, ∀ t ∈ innerDomain (isArc i), ∀ μ : ℝ,
      ∀ᶠ r in 𝓝[≥] (0 : ℝ), t + r * μ ∈ paramDomain (isArc i) := fun i t ht μ => by
    have h : Tendsto (fun r : ℝ => t + r * μ) (𝓝[≥] 0) (𝓝 t) := by
      have : Continuous fun r : ℝ => t + r * μ := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h.eventually_mem ((isOpen_innerDomain _).mem_nhds ht)] with r hr
      using innerDomain_subset _ hr
  have hen : ∀ (b : Bool) (r : ℝ), 0 ≤ r → ∀ᶠ x in 𝓝[≥] (0 : ℝ),
      endParam b + x * (r * bif b then (-1 : ℝ) else 1) ∈ paramDomain true := fun b r hr => by
    have h : Tendsto (fun x : ℝ => x * r) (𝓝[≥] 0) (𝓝 0) := by
      have : Continuous fun x : ℝ => x * r := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), self_mem_nhdsWithin] with x h1 h2
    have h3 : 0 ≤ x * r := mul_nonneg h2 hr
    cases b <;> simp only [endParam, paramDomain, cond_true, cond_false, mem_Icc] <;>
      constructor <;> nlinarith
  have hM' : ∀ x, R x ∈ S.marked → x ∈ S.marked := fun x hx => by
    rwa [← hinj (hM _ hx)]
  refine ⟨fun i hi t => congrArg R (hc.periodic i hi t), hsm, fun i t ht h => ?_,
    fun i hi b => ?_, fun i t ht h => hc.notMem i t ht (hM' _ h), fun i j s hs t ht e hne => ?_,
    fun i j k r hr s hs t ht e e' => hc.triple i j k r hr s hs t ht (hinj e) (hinj e'),
    fun i j hi hj a b e hne r hr h => ?_⟩
  · obtain ⟨μ, hμ, hμt⟩ : ∃ μ : ℝ, μ ≠ 0 ∧
        ∀ᶠ r in 𝓝[≥] (0 : ℝ), t + r * μ ∈ paramDomain (isArc i) := by
      rcases mem_innerDomain_or_eq_endParam ht with ht' | ⟨hi, b, rfl⟩
      · exact ⟨1, one_ne_zero, hin i t ht' 1⟩
      · exact ⟨_, by cases b <;> simp, hi.symm ▸ hen b 1 zero_le_one⟩
    have h1 := (hR (c i t)).smul_velocity_eq (μ := μ) (ν := 0) rfl (hd i t ht).1 (hd i t ht).1
      (hd i t ht).2 (hd i t ht).2 hμt (.of_forall fun r => by simpa using ht)
      (by rw [h, smul_zero, zero_smul])
    rw [zero_smul] at h1
    exact hc.velocity_ne_zero i t ht ((smul_eq_zero.1 h1).resolve_left hμ)
  · rw [hM _ (hc.end_mem i hi b)]
    exact hc.end_mem i hi b
  · have hs' := innerDomain_subset _ hs
    have ht' := innerDomain_subset _ ht
    have h0 := hc.linearIndependent i j s hs t ht (hinj e) hne
    rw [LinearIndependent.pair_iff] at h0 ⊢
    intro μ ν h
    refine h0 μ ν ?_
    have h1 := (hR (c i s)).smul_velocity_eq (μ := μ) (ν := -ν) (hinj e) (hd i s hs').1
      (hd j t ht').1 (hd i s hs').2 (hd j t ht').2 (hin i s hs μ) (hin j t ht (-ν))
      (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
    rw [h1, neg_smul, neg_add_cancel]
  · have ha := endParam_mem_paramDomain a
    have hb := endParam_mem_paramDomain b
    have hdi := hd i
    have hdj := hd j
    rw [hi] at hdi
    rw [hj] at hdj
    refine hc.end_ne i j hi hj a b (hinj e) hne r hr ?_
    rw [endVelocity, endVelocity, smul_smul] at h ⊢
    have h1 := hen a 1 zero_le_one
    rw [one_mul] at h1
    exact (hR (c i (endParam a))).smul_velocity_eq (hinj e) (hdi _ ha).1 (hdj _ hb).1
      (hdi _ ha).2 (hdj _ hb).2 h1 (hen b r hr.le) h

end Published3.Links.MarkedLink
