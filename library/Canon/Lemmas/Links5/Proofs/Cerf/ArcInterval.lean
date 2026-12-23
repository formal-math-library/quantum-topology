/-
Arcs on closed curves.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Arcs on closed curves

An arc on an embedded closed curve is a segment of the curve, of less than one period.

## Main results

* `Links5.Cerf.exists_arc_parameter`.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Links5.Cerf

variable {X : Type*} [TopologicalSpace X] [T2Space X] {κ : ℝ → X}

/-- An arc on an embedded closed curve of period `2π` is a segment of the curve, in a monotone
parameter. -/
theorem exists_arc_parameter (hκ : Continuous κ) (hp : ∀ t, κ (t + 2 * π) = κ t)
    (hi : ∀ s t, κ s = κ t → ∃ k : ℤ, s - t = k * (2 * π)) {σ : ℝ → X} {p q : ℝ} (hpq : p < q)
    (hσ : ContinuousOn σ (Icc p q)) (hσi : InjOn σ (Icc p q)) (hm : ∀ u ∈ Icc p q, σ u ∈ range κ) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∀ u ∈ Icc p q, κ (F u) = σ u) ∧
      (StrictMonoOn F (Icc p q) ∨ StrictAntiOn F (Icc p q)) ∧ |F q - F p| < 2 * π := by
  have := Fact.mk Real.two_pi_pos
  have hper : Periodic κ (2 * π) := hp
  set G : AddCircle (2 * π) → X := hper.lift
  have hG : Continuous G := continuous_coinduced_dom.2 hκ
  have hGi : Injective G := fun x y => by
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    intro h
    obtain ⟨k, hk⟩ := hi s t h
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩)
    rw [zsmul_eq_mul, hk]
  have hemb := hG.isClosedEmbedding hGi
  let g : ℝ → AddCircle (2 * π) := fun t =>
    hemb.isEmbedding.toHomeomorph.symm ⟨σ (projIcc p q hpq.le t), by
      obtain ⟨s, hs⟩ := hm _ (projIcc p q hpq.le t).2
      exact ⟨s, hs⟩⟩
  have hg : Continuous g := hemb.isEmbedding.toHomeomorph.symm.continuous.comp
    ((hσ.domRestrict.comp continuous_projIcc).subtype_mk _)
  have hgG : ∀ t, G (g t) = σ (projIcc p q hpq.le t) := fun t =>
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply _)
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (g p)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (2 * π)).existsUnique_continuousMap_lifts ⟨g, hg⟩ p s₀ hs₀
  have hu : ∀ u ∈ Icc p q, κ (F u) = σ u := fun u hu => by
    have h := hgG u
    rw [projIcc_of_mem hpq.le hu, ← show ((F u : ℝ) : AddCircle (2 * π)) = g u from
      congrFun hF u] at h
    exact h
  have hFk : ∀ u ∈ Icc p q, ∀ v ∈ Icc p q, ∀ k : ℤ, F v = F u + k * (2 * π) → v = u :=
    fun u hu' v hv k hk => hσi hv hu' (by rw [← hu u hu', ← hu v hv, hk, hper.int_mul k (F u)])
  have hFi : InjOn F (Icc p q) := fun u hu' v hv h =>
    (hFk u hu' v hv 0 (by rw [h]; simp)).symm
  have hFc : ContinuousOn F (Icc p q) := F.continuous.continuousOn
  refine ⟨F, F.continuous, hu, hFc.strictMonoOn_of_injOn_Icc' hpq.le hFi, ?_⟩
  by_contra hge
  rw [not_lt] at hge
  have hpI := left_mem_Icc.2 hpq.le
  have h2π := Real.two_pi_pos
  rcases le_abs.1 hge with h | h
  · obtain ⟨v, hv, e⟩ := intermediate_value_Icc hpq.le hFc
      (show F p + 2 * π ∈ Icc (F p) (F q) from ⟨by linarith, by linarith⟩)
    have := hFk p hpI v hv 1 (by rw [e]; norm_num)
    rw [this] at e
    linarith
  · obtain ⟨v, hv, e⟩ := intermediate_value_Icc' hpq.le hFc
      (show F p - 2 * π ∈ Icc (F q) (F p) from ⟨by linarith, by linarith⟩)
    have := hFk p hpI v hv (-1) (by rw [e]; push_cast; ring)
    rw [this] at e
    linarith

end Links5.Cerf
