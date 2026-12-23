/-
Degrees of critical classes relative to a fixed operator.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Dimension
import Canon.Lemmas.MonopoleFloer.Degrees.GaugeIndex
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Tower.Numbers

/-!
# Relative degrees

For a torsion class the relative index from the operator of a critical point to a fixed operator
depends on the class of the point only.  The dimensions of the moduli spaces are differences of these
degrees.  Over a single reducible zero they grow in steps of two.

## Main results

* `Supplements.Monopole.exists_isRelativeDegree`: the degrees exist.
* `Supplements.Monopole.IsRelativeDegree.eq_of_hasDimension`,
  `Supplements.Monopole.IsRelativeDegree.eq_of_hasReducibleDimension`: dimensions.
* `Supplements.Monopole.IsRelativeDegree.sub_eq_two_mul`: the degrees over a single reducible
  zero.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Filter MonopoleFloer UniformSpace SemilinearFlow
open FurtherProofs.InstantonKnot (HasGap)
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace Supplements.Monopole

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The numbers `deg` are the relative indices from the terms of the critical points to the term
`C`. -/
def IsRelativeDegree (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y)
    (C : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair))
    (deg : CriticalClass he u q → ℤ) : Prop :=
  ∀ ⦃x c B⦄, x.IsRepresentedBy he u q c → IsPointTerm hn q c B →
    relativeIndex (freeOperator (he := he) hn) B C = deg x

variable [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {C : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
  (hC : HasGap (freeOperator (he := he) hn) 0 C)

include hu hu0 hq hC

/-- **The critical classes of a torsion class have relative degrees.** -/
theorem exists_isRelativeDegree (hf : HasFlatConnection he u)
    (ha : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) :
    ∃ deg, IsRelativeDegree hn q C deg := by
  choose B hB using fun x : CriticalClass he u q =>
    exists_isPointTerm hn hu hu0 hq (Quot.out x).2.1
  refine ⟨fun x => relativeIndex (freeOperator (he := he) hn) (B x) C, fun x c B' hc hB' => ?_⟩
  have h0 : x.IsRepresentedBy he u q (Quot.out x).1 := ⟨(Quot.out x).2, Quot.out_eq x⟩
  obtain ⟨g, hg, rfl⟩ := h0.areGaugeEquivalent hu0 hc
  beta_reduce
  rw [← relativeIndex_add (solvable_freeOperator hn hu hu0).toRegularOperator
    ((hB x).hasGap hu hu0 hq (ha _ h0.1)) (hB'.hasGap hu hu0 hq (ha _ hc.1)) hC,
    (hB x).relativeIndex_gauge hu hu0 hq hf (ha _ h0.1) hg hB', zero_add]

variable {deg : CriticalClass he u q → ℤ} (hdeg : IsRelativeDegree hn q C deg)
  (ha : IsAdmissiblePerturbation he u q)

namespace IsRelativeDegree

include hdeg ha

/-- The terms of the ends of a trajectory. -/
private theorem exists_relativeIndex {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q x y γ) : ∃ (c c' : BlownUp Y) (B B' : _),
      TendsToPoint e atBot γ c ∧ TendsToPoint e atTop γ c' ∧ IsPointTerm hn q c B ∧
        IsPointTerm hn q c' B' ∧
          relativeIndex (freeOperator (he := he) hn) B B' = deg x - deg y := by
  obtain ⟨c, hc, h0⟩ := hγ.2.2.2.1
  obtain ⟨c', hc', h1⟩ := hγ.2.2.2.2
  obtain ⟨B, hB⟩ := exists_isPointTerm hn hu hu0 hq hc.1.1
  obtain ⟨B', hB'⟩ := exists_isPointTerm hn hu hu0 hq hc'.1.1
  refine ⟨c, c', B, B', h0, h1, hB, hB', ?_⟩
  rw [← hdeg hc hB, ← hdeg hc' hB',
    ← relativeIndex_add (solvable_freeOperator hn hu hu0).toRegularOperator
      (hB.hasGap hu hu0 hq (ha.1 _ hc.1)) (hB'.hasGap hu hu0 hq (ha.1 _ hc'.1)) hC,
    add_sub_cancel_right]

/-- **The dimension of a moduli space** is the difference of the degrees. -/
theorem eq_of_hasDimension {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q x y γ)
    (hxy : ¬ (x ∈ stableClasses he u q ∧ y ∈ unstableClasses he u q)) {m : ℕ}
    (hm : HasDimension he u q γ m) : deg x - deg y = m := by
  obtain ⟨c, c', B, B', h0, h1, hB, hB', h⟩ := hdeg.exists_relativeIndex hu hu0 hq hC ha hγ
  exact h.symm.trans (hm.relativeIndex_eq hu hu0 hq hγ h0 h1 hB hB' ha hxy)

/-- **The dimension of a moduli space inside the boundary** is the difference of the degrees, up to
the directions normal to the boundary. -/
theorem eq_of_hasReducibleDimension {x y : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q x y γ) (hr : ∀ t, (γ t).radius = 0) {m : ℕ}
    (hm : HasReducibleDimension he u q γ m) :
    deg x - deg y = m + boundaryShift he u q x - boundaryShift he u q y := by
  obtain ⟨c, c', B, B', h0, h1, hB, hB', h⟩ := hdeg.exists_relativeIndex hu hu0 hq hC ha hγ
  exact h.symm.trans (hm.relativeIndex_eq hu hu0 hq hγ h0 h1 hB hB' ha hr)

omit ha in
/-- **The degrees over a single reducible zero** grow in steps of two, up to the directions normal to
the boundary. -/
theorem sub_eq_two_mul {a : Y → Fin 3 → ℝ} (h : HasOneZero he u q a) (F : DiracBasis he u q a)
    {N : ℤ ≃ CriticalClass he u q} (hN : ∀ n, (N n).IsRepresentedBy he u q ⟨a, 0, F.vector n⟩)
    (i j : ℤ) : deg (N j) - deg (N i) =
      2 * (j - i) + boundaryShift he u q (N j) - boundaryShift he u q (N i) := by
  wlog hij : i < j generalizing i j
  · obtain rfl | hji := (not_lt.1 hij).eq_or_lt
    · ring
    · linarith [this j i hji]
  -- a trajectory
  let z : ℤ →₀ ℂ := .single j 1 + .single i 1
  have h0 : z.support = {j, i} :=
    Finsupp.support_single_add_single hij.ne' one_ne_zero one_ne_zero
  have hz : z.support.Nonempty := ⟨j, by simp [h0]⟩
  have h1 : z.support.max' hz = j := le_antisymm (Finset.max'_le _ _ _ fun n hn => by
    rw [h0] at hn; simp at hn; omega) (Finset.le_max' _ _ (by simp [h0]))
  have h2 : z.support.min' hz = i := le_antisymm (Finset.min'_le _ _ (by simp [h0]))
    (Finset.le_min' _ _ _ fun n hn => by rw [h0] at hn; simp at hn; omega)
  have hγ : IsTrajectory he u q (N j) (N i) (F.path z) :=
    (h.isTrajectory_iff F fun _ => ⟨rfl, rfl⟩).2 ⟨z, hz, rfl, h1.symm ▸ hN j, h2.symm ▸ hN i⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij.le)
  have h3 : HasReducibleDimension he u q (F.path z) (2 * m) :=
    (h.hasDimensionWithin_path_iff F hz subset_rfl).2 (by rw [h1, h2, hm]; simp)
  have h5 := hdeg.eq_of_hasReducibleDimension hu hu0 hq hC h.isAdmissiblePerturbation hγ
    (fun _ => rfl) h3
  rw [h5, hm]
  push_cast
  ring

end IsRelativeDegree

end Supplements.Monopole
