/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.EndRibbonMove
import Canon.Lemmas.Skein.TangleConnected

/-!
# The points of a boundary tangle near one of its ends

Let `(c, a)` be a parametrisation of a boundary tangle of a Hausdorff surface, and let the end
`e` of the rectangle `j` be the vertical segment `halfChart ψ f ((0, y₀), z₀ + s / 4)`,
`|s| ≤ 1`, of a chart `ψ` at the boundary and a change of heights `f`.  The rest of the tangle,
that is the closed bands, the other rectangles and the part of the rectangle `j` at a distance at
least `w > 0` from the end, is compact and does not meet this segment.  So the points of the
tangle in a small box of the chart about the segment are points of the end window of width `w`.

## Main results

* `Skein.KRel.exists_pos_forall_eq_endWindow`: the box.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **The points of a tangle near an end are points of the end window.**  If the end `e` of the
rectangle `j` of a boundary tangle is the segment `halfChart ψ f ((0, y₀), z₀ + s / 4)`,
`|s| ≤ 1`, then for every `w > 0` there is `η > 0` such that every point
`halfChart ψ f ((x, y), z + s / 4)` of the tangle with `|x| ≤ η`, `|y - y₀| ≤ η`, `|z - z₀| ≤ η`
and `|s| ≤ 1` is a point of the rectangle `j` at a distance less than `w` from the end `e`. -/
theorem exists_pos_forall_eq_endWindow [T2Space S] (hψ : Continuous ψ) (hf : Continuous f)
    (hp : IsTangleParam I (I.boundary S) c a) (j : Fin m) (e : Bool) {w : ℝ} (hw : 0 < w)
    {y₀ z₀ : ℝ}
    (hend : ∀ s ∈ Icc (-1 : ℝ) 1, a j (fromEnd e 0, s) = halfChart ψ f ((0, y₀), z₀ + s / 4)) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y z s : ℝ, |x| ≤ η → |y - y₀| ≤ η → |z - z₀| ≤ η →
      s ∈ Icc (-1 : ℝ) 1 → halfChart ψ f ((x, y), z + s / 4) ∈ bandSystemSet c a →
      ∃ τ ∈ Ico (0 : ℝ) w, ∃ s' ∈ Icc (-1 : ℝ) 1,
        halfChart ψ f ((x, y), z + s / 4) = a j (fromEnd e τ, s') := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hK : IsCompact bandRect := isCompact_Icc.prod isCompact_Icc
  have hA : ∀ k, IsClosed (a k '' bandRect) := fun k =>
    (hK.image_of_continuousOn (hp.1.2.1 k).continuousOn).isClosed
  have hC : IsClosed (bandSet c) := by
    rw [bandSet_eq_iUnion]
    exact (isCompact_iUnion fun i => hp.1.1.isCompact_band i).isClosed
  -- the part of the rectangle `j` away from the end
  set R : Set (ℝ × ℝ) := bandRect ∩ {p | w ≤ fromEnd e p.1} with hR
  have hRc : IsCompact R :=
    hK.inter_right (isClosed_le continuous_const
      ((contDiff_fromEnd e).continuous.comp continuous_fst))
  have hAR : IsClosed (a j '' R) :=
    (hRc.image_of_continuousOn ((hp.1.2.1 j).continuousOn.mono inter_subset_left)).isClosed
  -- the rest of the tangle
  set K : Set (S × ℝ) :=
    (bandSet c ∪ ⋃ k : {k : Fin m // k ≠ j}, a k '' bandRect) ∪ a j '' R with hKdef
  have hKc : IsClosed K :=
    (hC.union (isClosed_iUnion_of_finite fun k : {k : Fin m // k ≠ j} => hA k.1)).union hAR
  -- the chart in the four variables
  set G : ℝ × ℝ × ℝ × ℝ → S × ℝ :=
    fun q => halfChart ψ f ((q.1, q.2.1), q.2.2.1 + q.2.2.2 / 4) with hG
  have hGc : Continuous G := by
    have h1 : Continuous fun q : ℝ × ℝ × ℝ × ℝ => halfPlanePt q.1 q.2.1 :=
      continuous_halfPlanePt.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun q : ℝ × ℝ × ℝ × ℝ => q.2.2.1 + q.2.2.2 / 4 := by fun_prop
    exact (hψ.comp h1).prodMk (hf.comp h2)
  -- the end segment does not meet the rest
  set C₀ : Set (ℝ × ℝ × ℝ × ℝ) := (fun s : ℝ => ((0 : ℝ), y₀, z₀, s)) '' Icc (-1 : ℝ) 1 with hC₀
  have hC₀c : IsCompact C₀ := isCompact_Icc.image (by fun_prop)
  have hsub : C₀ ⊆ G ⁻¹' Kᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    have hmem : ((fromEnd e 0, s) : ℝ × ℝ) ∈ bandRect := ⟨fromEnd_mem_Icc e h01, hs⟩
    have hval : G ((0 : ℝ), y₀, z₀, s) = a j (fromEnd e 0, s) := (hend s hs).symm
    show G ((0 : ℝ), y₀, z₀, s) ∉ K
    rw [hval]
    rintro ((hx | hx) | hx)
    · exact Set.disjoint_left.1 hp.1.2.2.2.2.2 hx (mem_iUnion.2 ⟨j, _, hmem, rfl⟩)
    · obtain ⟨⟨k, hkj⟩, p', hp', he⟩ := mem_iUnion.1 hx
      exact hkj (hp.1.2.2.2.1 k j p' hp' _ hmem he).1
    · obtain ⟨p', hp', he⟩ := hx
      have h2 := (hp.1.2.2.2.1 j j p' hp'.1 _ hmem he).2
      have h3 : w ≤ fromEnd e p'.1 := hp'.2
      rw [h2, fromEnd_fromEnd] at h3
      exact absurd h3 (not_le.2 hw)
  obtain ⟨δ, hδ, hδsub⟩ := hC₀c.exists_thickening_subset_open
    (hKc.isOpen_compl.preimage hGc) hsub
  refine ⟨δ / 2, by positivity, fun x y z s hx hy hz hs hmem => ?_⟩
  have hq : ((x, y, z, s) : ℝ × ℝ × ℝ × ℝ) ∈ Metric.thickening δ C₀ := by
    rw [Metric.mem_thickening_iff]
    refine ⟨((0 : ℝ), y₀, z₀, s), ⟨s, hs, rfl⟩, ?_⟩
    have hd : dist ((x, y, z, s) : ℝ × ℝ × ℝ × ℝ) ((0 : ℝ), y₀, z₀, s) ≤ δ / 2 := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero]
      exact max_le hx (max_le hy (max_le hz (by positivity)))
    linarith
  have hnK : G (x, y, z, s) ∉ K := hδsub hq
  have hGv : G (x, y, z, s) = halfChart ψ f ((x, y), z + s / 4) := rfl
  rw [hGv] at hnK
  rcases hmem with hb | hb
  · exact absurd (show halfChart ψ f ((x, y), z + s / 4) ∈ K from Or.inl (Or.inl hb)) hnK
  · obtain ⟨k, p, hpR, hpe⟩ := mem_iUnion.1 hb
    by_cases hkj : k = j
    · subst hkj
      by_cases hpw : w ≤ fromEnd e p.1
      · exact absurd (show halfChart ψ f ((x, y), z + s / 4) ∈ K from
          Or.inr ⟨p, ⟨hpR, hpw⟩, hpe⟩) hnK
      · refine ⟨fromEnd e p.1, ⟨(fromEnd_mem_Icc e hpR.1).1, not_le.1 hpw⟩, p.2, hpR.2, ?_⟩
        rw [fromEnd_fromEnd, ← hpe]
    · exact absurd (show halfChart ψ f ((x, y), z + s / 4) ∈ K from
        Or.inl (Or.inr (mem_iUnion.2 ⟨⟨k, hkj⟩, p, hpR, hpe⟩))) hnK

end Skein.KRel
