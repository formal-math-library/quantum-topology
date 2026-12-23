/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Bending a product with the line

Near some points of its zero level a map of the product of the line and a compact manifold fixes the
level and runs across it in the given direction.  A map with these properties along the whole level
agrees with it near these points.

## Main results

* `Supplements.GraphHQFT.exists_bend`: the map.
-/

open Set Topology Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

/-- A map of the product of the line and a manifold **crosses the zero level at `p`**: it is smooth,
keeps the side of the level, fixes its points and runs across it. -/
structure CrossesAt (J : ModelWithCorners ℝ F G) (e : ℝ × N → ℝ × N) (p : ℝ × N) : Prop where
  contMDiffAt : ContMDiffAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) ∞ e p
  nonneg : 0 ≤ p.1 * (e p).1
  zero : p.1 = 0 → e p = p
  deriv_pos : p.1 = 0 → 0 < deriv (fun t => (e (t, p.2)).1) 0

omit [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space N] [CompactSpace N] in
theorem CrossesAt.congr {e e' : ℝ × N → ℝ × N} {p : ℝ × N} (h : CrossesAt J e p)
    (he : e' =ᶠ[𝓝 p] e) : CrossesAt J e' p where
  contMDiffAt := h.contMDiffAt.congr_of_eventuallyEq he
  nonneg := he.self_of_nhds ▸ h.nonneg
  zero h₀ := he.self_of_nhds ▸ h.zero h₀
  deriv_pos h₀ := by
    have h₁ : (fun t => (e' (t, p.2)).1) =ᶠ[𝓝 0] fun t => (e (t, p.2)).1 := by
      have h₂ : Tendsto (fun t : ℝ => (t, p.2)) (𝓝 0) (𝓝 p) := by
        have h₃ : Continuous fun t : ℝ => (t, p.2) := by fun_prop
        exact h₃.tendsto' 0 p (Prod.ext h₀.symm rfl)
      exact (h₂.eventually he).mono fun t ht => congrArg Prod.fst ht
    rw [h₁.deriv_eq]
    exact h.deriv_pos h₀

/-- **A map that crosses the zero level near some of its points** agrees there with one that does so
everywhere. -/
theorem exists_bend {e : ℝ × N → ℝ × N} {A : Set N} (hA : IsClosed A)
    (he : ∀ y ∈ A, ∀ᶠ p in 𝓝 (0, y), CrossesAt J e p) :
    ∃ E : ℝ × N → ℝ × N, (∀ p, CrossesAt J E p) ∧ ∀ y ∈ A, E =ᶠ[𝓝 (0, y)] e := by
  set O : Set (ℝ × N) := interior {p | CrossesAt J e p}
  have hO : ∀ p ∈ O, CrossesAt J e p := fun p hp => interior_subset hp
  set U : Set N := {y | ((0 : ℝ), y) ∈ O}
  have hU : IsOpen U := isOpen_interior.preimage (by fun_prop)
  have hAU : A ⊆ U := fun y hy => mem_interior_iff_mem_nhds.2 (he y hy)
  obtain ⟨ρ, h₀, h₁, hρ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed J (n := ⊤)
    hU.isClosed_compl hA (disjoint_compl_left_iff_subset.2 hAU)
  set K : Set N := tsupport ρ
  have hK : IsCompact K := (isClosed_tsupport ρ).isCompact
  have hKU : K ⊆ U := fun y hy => by_contra fun hn => by
    have h₂ : ∀ᶠ y' in 𝓝 y, ρ y' = 0 := h₀.filter_mono (nhds_le_nhdsSet hn)
    exact (notMem_tsupport_iff_eventuallyEq.2 h₂) hy
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ y ∈ K, (t, y) ∈ O := by
    have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, (t, y) ∈ O :=
      hK.eventually_forall_of_forall_eventually fun y hy => isOpen_interior.mem_nhds (hKU hy)
    obtain ⟨δ, hδ, h₃⟩ := Metric.eventually_nhds_iff.1 h₂
    exact ⟨δ, hδ, fun t ht => h₃ (by simpa using ht)⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  have hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1 := fun t => ⟨χ.nonneg, χ.le_one⟩
  let σ : ℝ × N → ℝ := fun p => χ p.1 * ρ p.2 * p.1
  have hσ : ∀ p, |σ p| < δ := fun p => by
    rcases lt_or_ge |p.1| (δ / 2) with h | h
    · have h₂ : |χ p.1 * ρ p.2| ≤ 1 := by
        rw [abs_of_nonneg (mul_nonneg (hχ _).1 (hρ _).1)]
        exact mul_le_one₀ (hχ _).2 (hρ _).1 (hρ _).2
      rw [show σ p = χ p.1 * ρ p.2 * p.1 from rfl, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans_lt (by linarith)
    · have h₂ : χ p.1 = 0 := χ.zero_of_le_dist (by simpa using h)
      simp [σ, h₂, hδ]
  have hσO : ∀ p, p.2 ∈ K → (σ p, p.2) ∈ O := fun p hp => hδO _ (hσ p) _ hp
  have hσs : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ σ :=
    ((χ.contDiff.contMDiff.comp contMDiff_fst).mul (ρ.contMDiff.comp contMDiff_snd)).mul
      contMDiff_fst
  let B : ℝ × N → ℝ × N := fun p => ((e (σ p, p.2)).1 + (p.1 - σ p), (e (σ p, p.2)).2)
  have hB : ∀ p, p.2 ∈ K → ContMDiffAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) ∞ B p := fun p hp => by
    have h₂ := (hO _ (hσO p hp)).contMDiffAt.comp p
      (hσs.contMDiffAt.prodMk contMDiffAt_snd)
    exact (h₂.fst.add (contMDiffAt_fst.sub hσs.contMDiffAt)).prodMk h₂.snd
  classical
  let E : ℝ × N → ℝ × N := fun p => if p.2 ∈ K then B p else p
  have hEB : ∀ p, p.2 ∈ K → E =ᶠ[𝓝 p] B := fun p hp => by
    filter_upwards [(hU.preimage continuous_snd).mem_nhds (hKU hp)] with q hq
    by_cases hqK : q.2 ∈ K
    · exact if_pos hqK
    · have h₂ : σ q = 0 := by simp [σ, image_eq_zero_of_notMem_tsupport hqK]
      have h₃ : e (0, q.2) = (0, q.2) := (hO _ hq).zero rfl
      refine (if_neg hqK).trans ?_
      show q = ((e (σ q, q.2)).1 + (q.1 - σ q), (e (σ q, q.2)).2)
      rw [h₂, h₃, sub_zero, zero_add]
  have hEI : ∀ p, p.2 ∉ K → E =ᶠ[𝓝 p] id := fun p hp => by
    filter_upwards [((isClosed_tsupport ρ).isOpen_compl.preimage continuous_snd).mem_nhds hp]
      with q hq using if_neg hq
  refine ⟨E, fun p => ?_, fun y hy => ?_⟩
  · by_cases hp : p.2 ∈ K
    · refine CrossesAt.congr ⟨hB p hp, ?_, fun h₂ => ?_, fun h₂ => ?_⟩ (hEB p hp)
      · have h₂ := (hO _ (hσO p hp)).nonneg
        obtain ⟨h₃, h₄⟩ : χ p.1 * ρ p.2 ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg (hχ _).1 (hρ _).1, mul_le_one₀ (hχ _).2 (hρ _).1 (hρ _).2⟩
        show 0 ≤ p.1 * ((e (σ p, p.2)).1 + (p.1 - σ p))
        have h₅ : 0 ≤ p.1 * (e (σ p, p.2)).1 := by
          rcases h₃.eq_or_lt with h | h
          · have h₆ : σ p = 0 := by simp only [σ, ← h, zero_mul]
            rw [h₆, (hO _ (hKU hp)).zero rfl, mul_zero]
          · exact (mul_nonneg_iff_of_pos_left h).1 (h₂.trans_eq (mul_assoc _ _ _))
        have h₆ : 0 ≤ (1 - χ p.1 * ρ p.2) * (p.1 * p.1) :=
          mul_nonneg (sub_nonneg.2 h₄) (mul_self_nonneg _)
        calc (0 : ℝ) ≤ p.1 * (e (σ p, p.2)).1 + (1 - χ p.1 * ρ p.2) * (p.1 * p.1) :=
              add_nonneg h₅ h₆
          _ = _ := by simp only [σ]; ring
      · have h₃ : σ p = 0 := by simp only [σ, h₂, mul_zero]
        show ((e (σ p, p.2)).1 + (p.1 - σ p), (e (σ p, p.2)).2) = p
        rw [h₃, (hO _ (hKU hp)).zero rfl, h₂]
        exact Prod.ext (by simp [h₂]) rfl
      · have h₃ := (hO _ (hKU hp)).deriv_pos rfl
        have h₄ := (differentiableAt_of_deriv_ne_zero h₃.ne').hasDerivAt
        set g : ℝ → ℝ := fun t => (e (t, p.2)).1
        have h₅ : HasDerivAt (fun t => g (ρ p.2 * t) + (t - ρ p.2 * t))
            (deriv g 0 * ρ p.2 + (1 - ρ p.2)) 0 := by
          have h₆ : HasDerivAt (fun t : ℝ => ρ p.2 * t) (ρ p.2) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ρ p.2)
          refine HasDerivAt.add (HasDerivAt.comp (0 : ℝ) (h₂ := g) ?_ h₆) ((hasDerivAt_id _).sub h₆)
          rwa [mul_zero]
        have h₆ : (fun t => (B (t, p.2)).1) =ᶠ[𝓝 0] fun t => g (ρ p.2 * t) + (t - ρ p.2 * t) := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ / 3 by positivity)] with t ht
          have h₇ : χ t = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)
          simp only [B, σ, h₇, one_mul, g]
        rw [h₆.deriv_eq, h₅.deriv]
        rcases (hρ p.2).1.eq_or_lt with h | h
        · rw [← h]
          norm_num
        · exact add_pos_of_pos_of_nonneg (mul_pos h₃ h) (sub_nonneg.2 (hρ _).2)
    · refine CrossesAt.congr ⟨contMDiffAt_id, mul_self_nonneg _, fun _ => rfl, fun _ => ?_⟩
        (hEI p hp)
      simp only [id]
      rw [deriv_id'']
      exact one_pos
  · have hyK : y ∈ K := subset_tsupport ρ (by
      rw [mem_support, subset_of_mem_nhdsSet h₁ hy]
      exact one_ne_zero)
    refine (hEB (0, y) hyK).trans ?_
    have h₂ : ∀ᶠ p : ℝ × N in 𝓝 (0, y), ρ p.2 = 1 :=
      (continuous_snd.tendsto ((0 : ℝ), y)).eventually (h₁.filter_mono (nhds_le_nhdsSet hy))
    have h₃ : ∀ᶠ p : ℝ × N in 𝓝 (0, y), |p.1| < δ / 3 :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt_const (by simpa using hδ)
    filter_upwards [h₂, h₃] with p h₂ h₃
    have h₄ : χ p.1 = 1 := χ.one_of_mem_closedBall (by simpa using h₃.le)
    have h₅ : σ p = p.1 := by simp [σ, h₂, h₄]
    simp only [B, h₅, sub_self, add_zero]

end Supplements.GraphHQFT
