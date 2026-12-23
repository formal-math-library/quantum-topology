/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Basic
import Canon.Lemmas.Skein.Cut.LiftCrossing
import Canon.Lemmas.Skein.JointTransverse
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A cut tangle is transverse to the other walls

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`).  A tangle of
`S × ℝ` which crosses `W × ℝ` vertically is cut into a tangle of `S₁ × ℝ`: every closed band of
the cut tangle covers a closed band, and every rectangle covers a piece of a band between two
consecutive crossings of the wall, run through at constant speed.  This file shows that such a
cut tangle crosses the preimage of every set `c` away from the wall and from the boundary as the
tangle crosses `c`: vertically and transversally, and with distinct heights.  This is what lets
two cuts along disjoint walls be made one after the other.

## Main results

* `Skein.IsCutMap.isVerticalCrossing_preimage`: the bands of the cut tangle cross the preimage
  of `c` vertically and transversally.
* `Skein.IsCutMap.isJointlyVerticallyTransverse_preimage`: the cut tangle is jointly vertically
  transverse to the preimages of a family of sets over which the tangle is vertical, with
  distinct heights over each of them.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

section Crossing

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The cut bands are vertical over the other walls.**  Let `j : S₁ → S` cut `S` along the
wall `W`, and let the bands `cl₁`, `a₁` of a tangle of `S₁` cover the bands `cl`, `a` of a tangle
of `S` as the pieces of the bands divided at the wall do: every closed band covers a closed band,
and every rectangle covers a piece of a band, run through at constant speed.  If the bands of
`S` cross a set `c`, which meets neither `W` nor the boundary, vertically and transversally, then
the bands of `S₁` cross the preimage of `c` vertically and transversally. -/
theorem IsCutMap.isVerticalCrossing_preimage {j : S₁ → S} {W : Set S} (hj : IsCutMap j W)
    {c : Set S} (hcW : Disjoint c W) (hcb : Disjoint c ((𝓡∂ 2).boundary S)) {n m : ℕ}
    {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hcl : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ c →
      IsVerticalCrossing (𝓡∂ 2) c (cl i) p)
    (ha : ∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ c → IsVerticalCrossing (𝓡∂ 2) c (a j) p)
    {n₁ m₁ : ℕ} {cl₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) cl₁ a₁)
    (hc₁ : ∀ i₁, ∃ i, ∀ s t, |t| ≤ 1 → Prod.map j id (cl₁ i₁ (s, t)) = cl i (s, t))
    (ha₁ : ∀ k, ∃ (b : ℝ × ℝ → S × ℝ) (u v : ℝ),
      ((∃ i, b = cl i) ∨ ∃ j, b = a j ∧ 0 ≤ u ∧ v ≤ 1) ∧ u < v ∧
      ∀ p ∈ bandRect, Prod.map j id (a₁ k p) = b (u + p.1 * (v - u), p.2)) :
    (∀ i₁, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl₁ i₁ p).1 ∈ j ⁻¹' c →
      IsVerticalCrossing (𝓡∂ 2) (j ⁻¹' c) (cl₁ i₁) p) ∧
    ∀ k, ∀ p ∈ bandRect, (a₁ k p).1 ∈ j ⁻¹' c →
      IsVerticalCrossing (𝓡∂ 2) (j ⁻¹' c) (a₁ k) p := by
  have hinj : ∀ x y, j x = j y → j x ∈ c → x = y := fun x y hxy hx =>
    hj.eq_of_notMem_wall hxy fun hw => Set.disjoint_left.1 hcW hx hw
  refine ⟨fun i₁ p hp hmem => ?_, fun k p hp hmem => ?_⟩
  · obtain ⟨i, hi⟩ := hc₁ i₁
    have hpc : (cl i p).1 ∈ c := by
      rw [← hi p.1 p.2 (abs_le.2 hp)]
      exact hmem
    exact IsVerticalCrossing.of_prodMap_comp_eq (ρ := id) hj.contMDiff hinj hp hmem
      (hasDerivAt_id p.1) one_ne_zero
      (Filter.Eventually.of_forall fun t s hs => hi t s (abs_le.2 hs)) (hcl i p hp hpc)
  · obtain ⟨b, u, v, hb, huv, hcov⟩ := ha₁ k
    -- the parameter is not at an end of the rectangle
    have hp1 : p.1 ∈ Ioo (0 : ℝ) 1 := by
      have hne : ∀ t ∈ ({0, 1} : Set ℝ), p.1 ≠ t := by
        intro t ht hpt
        have hbd : (a₁ k (t, p.2)).1 ∈ (𝓡∂ 2).boundary S₁ := (h₁.2.1 k t ht p.2 hp.2).1
        have hpe : p = (t, p.2) := Prod.ext hpt rfl
        rw [← hpe] at hbd
        rcases (hj.mem_boundary_iff _).1 hbd with h' | h'
        · exact Set.disjoint_left.1 hcb hmem h'
        · exact Set.disjoint_left.1 hcW hmem h'
      exact ⟨lt_of_le_of_ne hp.1.1 fun h => hne 0 (by simp) h.symm,
        lt_of_le_of_ne hp.1.2 fun h => hne 1 (by simp) h⟩
    have hderiv : HasDerivAt (fun t : ℝ => u + t * (v - u)) (v - u) p.1 := by
      simpa using ((hasDerivAt_id p.1).mul_const (v - u)).const_add u
    have hev : ∀ᶠ t in 𝓝 p.1, ∀ s ∈ Icc (-1 : ℝ) 1,
        Prod.map j id (a₁ k (t, s)) = b (u + t * (v - u), s) := by
      filter_upwards [Ioo_mem_nhds hp1.1 hp1.2] with t ht s hs
      exact hcov (t, s) ⟨⟨ht.1.le, ht.2.le⟩, hs⟩
    have hpc : (b (u + p.1 * (v - u), p.2)).1 ∈ c := by
      rw [← hcov p hp]
      exact hmem
    refine IsVerticalCrossing.of_prodMap_comp_eq (ρ := fun t : ℝ => u + t * (v - u))
      hj.contMDiff hinj hp.2 hmem hderiv (sub_ne_zero.2 huv.ne') hev ?_
    rcases hb with ⟨i, rfl⟩ | ⟨j', rfl, hu, hv⟩
    · exact hcl i _ hp.2 hpc
    · refine ha j' _ ⟨⟨?_, ?_⟩, hp.2⟩ hpc
      · have := mul_nonneg hp.1.1 (sub_nonneg.2 huv.le)
        simp only
        linarith
      · have : p.1 * (v - u) ≤ 1 * (v - u) :=
          mul_le_mul_of_nonneg_right hp.1.2 (sub_nonneg.2 huv.le)
        simp only
        linarith

end Crossing

section Joint

variable {S₁ S : Type*} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- **A cut tangle is transverse to the other walls.**  Let `j : S₁ → S` cut `S` along the wall
`W`, let the bands of the stated tangle `T₁` of `S₁` be the preimage of the bands of the stated
tangle `T` of `S`, and let `T₁` have a parametrisation whose bands cover the bands of a
parametrisation of `T` as the pieces of the bands divided at the wall do.  If the parametrisation
of `T` is vertical over the sets `c k`, with distinct heights over each of them, and no `c k`
meets `W` or the boundary, then `T₁` is jointly vertically transverse to the preimages of the
`c k`. -/
theorem IsCutMap.isJointlyVerticallyTransverse_preimage {j : S₁ → S} {W : Set S}
    (hj : IsCutMap j W) {ι : Type*} {c : ι → Set S} (hcW : ∀ k, Disjoint (c k) W)
    (hcb : ∀ k, Disjoint (c k) ((𝓡∂ 2).boundary S)) {T : StatedSurfaceTangle (𝓡∂ 2) S}
    {T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} (hB : T₁.1.1 = Prod.map j id ⁻¹' T.1.1) {n m : ℕ}
    {cl : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hk : ∀ k, (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (cl i p).1 ∈ c k →
        IsVerticalCrossing (𝓡∂ 2) (c k) (cl i) p) ∧
      (∀ j, ∀ p ∈ bandRect, (a j p).1 ∈ c k → IsVerticalCrossing (𝓡∂ 2) (c k) (a j) p) ∧
      ∀ x ∈ T.1.1, ∀ y ∈ T.1.1, x.1 ∈ c k → y.1 ∈ c k → x.2 = y.2 → x = y)
    {n₁ m₁ : ℕ} {cl₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    {σ₁ : Fin m₁ → Bool → ℤˣ} (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) cl₁ a₁)
    (hT₁ : T₁.1 = (bandSystemSet cl₁ a₁, bandEnds a₁ σ₁))
    (hc₁ : ∀ i₁, ∃ i, ∀ s t, |t| ≤ 1 → Prod.map j id (cl₁ i₁ (s, t)) = cl i (s, t))
    (ha₁ : ∀ k, ∃ (b : ℝ × ℝ → S × ℝ) (u v : ℝ),
      ((∃ i, b = cl i) ∨ ∃ j, b = a j ∧ 0 ≤ u ∧ v ≤ 1) ∧ u < v ∧
      ∀ p ∈ bandRect, Prod.map j id (a₁ k p) = b (u + p.1 * (v - u), p.2)) :
    T₁.IsJointlyVerticallyTransverse fun k => j ⁻¹' c k := by
  refine ⟨n₁, m₁, cl₁, a₁, σ₁, h₁, hT₁, fun k => ?_⟩
  obtain ⟨hc, ha⟩ := hj.isVerticalCrossing_preimage (hcW k) (hcb k) (hk k).1 (hk k).2.1 h₁ hc₁ ha₁
  exact ⟨hc, ha, StatedTangle.eq_of_snd_eq_of_fst_eq_preimage
    (fun x y hxy hx => hj.eq_of_notMem_wall hxy fun hw => Set.disjoint_left.1 (hcW k) hx hw)
    hB (hk k).2.2⟩

end Joint

end Skein
