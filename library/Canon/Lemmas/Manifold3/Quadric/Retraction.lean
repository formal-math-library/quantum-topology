/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold3.Quadric.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# The retraction of the quadric onto its zero section

A point `(a, b)` of the quadric `a ⬝ b = 0`, `|a|² = 1 + |b|²` moves to the zero section `b = 0`
along the path `(√(1 + t² |b|²) a / |a|, t b)`, `t` from `1` to `0`, on which `|b|` does not
grow.  So every closed disc bundle `|b|² ≤ c` in the quadric retracts by deformation onto the
zero section, a two-sphere.

## Main definitions and results

* `Manifold3.Quadric.retractPair`: the deformation `(t, (a, b)) ↦ (√((1 + t² |b|²) / (1 + |b|²)) a,
  t b)` of the pairs of vectors.
* `Manifold3.Quadric.exists_homotopy_of_range_eq`: a compact space mapped injectively and
  continuously onto the disc bundle `|b|² ≤ 1/64` of the quadric has maps to and from the
  two-sphere whose composite on it is homotopic to the identity.
-/

noncomputable section

namespace Manifold3

namespace Quadric

/-- The deformation of the pairs `(a, b)`: at the parameter `t` the pair goes to
`(√((1 + t² |b|²) / (1 + |b|²)) a, t b)`. On the quadric `|a|² = 1 + |b|²`, so the first vector
is `√(1 + t² |b|²) a / |a|`. -/
def retractPair (t : ℝ) (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt ((1 + t ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) /
    (1 + (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2))) • p.1, t • p.2)

/-- The deformation is continuous in the parameter and the pair. -/
theorem continuous_retractPair :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      retractPair q.1 q.2 := by
  have hβ : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      q.2.2 0 ^ 2 + q.2.2 1 ^ 2 + q.2.2 2 ^ 2 := by fun_prop
  have hne : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      1 + (q.2.2 0 ^ 2 + q.2.2 1 ^ 2 + q.2.2 2 ^ 2) ≠ 0 := fun q => by positivity
  exact ((Real.continuous_sqrt.comp ((continuous_const.add ((continuous_fst.pow 2).mul hβ)).div
    (continuous_const.add hβ) hne)).smul (continuous_fst.comp continuous_snd)).prodMk
    (continuous_fst.smul (continuous_snd.comp continuous_snd))

/-- At the parameter `1` the deformation is the identity. -/
theorem retractPair_one (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    retractPair 1 p = p := by
  have h : (1 + (1 : ℝ) ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) /
      (1 + (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) = 1 := by
    rw [one_pow, one_mul]
    exact div_self (by positivity)
  rw [retractPair, h, Real.sqrt_one, one_smul, one_smul]

/-- The deformation stays in the quadric, for parameters in the unit interval. -/
theorem retractPair_mem_region {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ region) :
    retractPair t p ∈ region := by
  obtain ⟨h1, h2, h3⟩ := hp
  have hβ : 0 ≤ p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 := by positivity
  have hc : 0 ≤ (1 + t ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) /
      (1 + (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) := by positivity
  have hsq := Real.sq_sqrt hc
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht0 ht1
  simp only [region, retractPair, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (Real.sqrt ((1 + t ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) /
      (1 + (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2))) * t) * h1
  · have e : (1 + t ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) /
        (1 + (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) * (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) =
        1 + t ^ 2 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) := by
      rw [h2]
      field_simp
    linear_combination (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) * hsq + e
  · nlinarith

/-- **The disc bundle retracts by deformation onto the zero section.**  A compact space `W` with
an injective continuous map `j` onto the disc bundle `|b|² ≤ 1/64` of the quadric has maps
`r : W → S²` (`j` followed by `(a, b) ↦ a / |a|`) and `s : S² → W` (`x ↦ j⁻¹ (x, 0)`) with
`s ∘ r` homotopic to the identity of `W`; `s` is the zero section. -/
theorem exists_homotopy_of_range_eq {W : Type} [TopologicalSpace W] [CompactSpace W]
    (j : C(W, Space)) (hj : Function.Injective j)
    (hr : Set.range j = {x : Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64}) :
    ∃ (r : C(W, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W)),
      (∀ x, (j (s x)).val = ((x : EuclideanSpace ℝ (Fin 3)), 0)) ∧
        Nonempty ((s.comp r).Homotopy (ContinuousMap.id W)) := by
  have hemb : Topology.IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
  let e : W ≃ₜ Set.range j := hemb.toHomeomorph
  have he : ∀ w, (e w : Space) = j w := fun w => rfl
  have hmem : ∀ (t : unitInterval) (w : W), retractPair t (j w).val ∈ region := fun t w =>
    retractPair_mem_region t.2.1 t.2.2 (j w).val_mem
  have hrange : ∀ (t : unitInterval) (w : W),
      Space.mk (retractPair t (j w).val) (hmem t w) ∈ Set.range j := fun t w => by
    have hw : j w ∈ Set.range j := ⟨w, rfl⟩
    rw [hr] at hw ⊢
    have hw' : (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 ≤ 1 / 64 := hw
    have ht2 : (t : ℝ) ^ 2 ≤ 1 := pow_le_one₀ t.2.1 t.2.2
    simp only [Set.mem_ofPred_eq, Space.val_mk, retractPair, PiLp.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg ((j w).val.2 0), sq_nonneg ((j w).val.2 1), sq_nonneg ((j w).val.2 2)]
  have hK₀ : Continuous fun q : unitInterval × W => retractPair q.1 (j q.2).val :=
    continuous_retractPair.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (Space.continuous_val.comp (j.continuous.comp continuous_snd)))
  have hK₁ : Continuous fun q : unitInterval × W =>
      Space.mk (retractPair q.1 (j q.2).val) (hmem q.1 q.2) :=
    Space.isEmbedding_val.continuous_iff.2 hK₀
  have hK : Continuous fun q : unitInterval × W =>
      (⟨Space.mk (retractPair q.1 (j q.2).val) (hmem q.1 q.2), hrange q.1 q.2⟩ : Set.range j) :=
    hK₁.subtype_mk _
  have hnorm : ∀ w : W, (retractPair 0 (j w).val).1 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w => by
    obtain ⟨-, h2, -⟩ := retractPair_mem_region le_rfl zero_le_one (j w).val_mem
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [h2]
    simp [retractPair]
  have hzero : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((x : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 3))) ∈ region := fun x => by
    have hx := norm_eq_of_mem_sphere x
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one] at hx
    simp only [Real.norm_eq_abs, sq_abs] at hx
    simp only [region, Set.mem_ofPred_eq, PiLp.zero_apply]
    refine ⟨by ring, by linarith, by norm_num⟩
  have hzero' : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      Space.mk ((x : EuclideanSpace ℝ (Fin 3)), 0) (hzero x) ∈ Set.range j := fun x => by
    rw [hr]
    simp only [Set.mem_ofPred_eq, Space.val_mk, PiLp.zero_apply]
    norm_num
  have hS₀ : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((x : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 3))) :=
    continuous_subtype_val.prodMk continuous_const
  have hS₁ : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      Space.mk ((x : EuclideanSpace ℝ (Fin 3)), 0) (hzero x) :=
    Space.isEmbedding_val.continuous_iff.2 hS₀
  refine ⟨⟨fun w => ⟨(retractPair 0 (j w).val).1, hnorm w⟩, Continuous.subtype_mk
      (continuous_fst.comp (continuous_retractPair.comp (continuous_const.prodMk
        (Space.continuous_val.comp j.continuous)))) _⟩,
    ⟨fun x => e.symm ⟨Space.mk ((x : EuclideanSpace ℝ (Fin 3)), 0) (hzero x), hzero' x⟩,
      e.symm.continuous.comp (hS₁.subtype_mk _)⟩,
    fun x => ?_,
    ⟨{ toFun := fun q => e.symm
          ⟨Space.mk (retractPair q.1 (j q.2).val) (hmem q.1 q.2), hrange q.1 q.2⟩
       continuous_toFun := e.symm.continuous.comp hK
       map_zero_left := fun w => ?_
       map_one_left := fun w => ?_ }⟩⟩
  · exact congrArg (fun p : Space => p.val)
      (congrArg Subtype.val (e.apply_symm_apply ⟨_, hzero' x⟩))
  · refine congrArg e.symm (Subtype.ext (Space.val_injective ?_))
    simp only [Space.val_mk, Set.Icc.coe_zero]
    exact Prod.ext rfl (zero_smul ℝ _)
  · have h1 : (⟨Space.mk (retractPair ((1 : unitInterval) : ℝ) (j w).val) (hmem 1 w),
        hrange 1 w⟩ : Set.range j) = e w :=
      Subtype.ext (Space.val_injective (by
        rw [he]
        simp only [Space.val_mk, Set.Icc.coe_one]
        exact retractPair_one _))
    change e.symm _ = w
    rw [h1, e.symm_apply_apply]

end Quadric

end Manifold3
