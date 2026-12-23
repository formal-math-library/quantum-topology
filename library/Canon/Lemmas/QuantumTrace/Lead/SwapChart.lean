/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.QuantumTrace.Lead.SwapChartFace
import Canon.Lemmas.QuantumTrace.Lead.SwapChartTrans
import Canon.Lemmas.QuantumTrace.Lead.SwapChartAux
import Canon.Lemmas.QuantumTrace.Lead.SwapChartRot
import Canon.Lemmas.QuantumTrace.Lead.SwapChartMem
import Canon.Lemmas.QuantumTrace.Lead.SwapChartPlane
import Canon.Lemmas.QuantumTrace.Lead.RuledMapDeriv
import Canon.Lemmas.QuantumTrace.Lead.SwapChartRuled
import Canon.Lemmas.QuantumTrace.CornerArcClass

/-!
# Swap charts of a smooth triangle

Two ends of a family of arcs of a smooth triangle which lie on one side and are transversal to
the boundary have a swap chart (`Skein.IsSwapChart`): a thin half-disc chart along the side in
which the two arcs are the lines `x₁ = -1` and `x₁ = 1`, and which no arc enters elsewhere,
except near an end on that side.

The triangulation is rotated so that the side is the side `0` of the face, the side `p 1 = 0` of
the plane triangle.  In the plane coordinates `pl` of the triangle the two arcs, read from their
ends, leave the side with positive speeds `a'` and `b'`
(`Skein.IsTransverseEnd.exists_hasDerivWithinAt_plane`).  The chart is the ruled map
`Skein.ruledMap` between the two arcs, read with the speeds `c / a'` and `c / b'` for a small
`c`, over a decreasing function `φ` of the side which joins the two ends
(`Skein.exists_contDiff_swapSide`), followed by the parametrisation of the face
(`Skein.exists_isOrientedHalfDisc_of_planeMap`).  For small `c` the ruled map is a chart of the
half-square (`Skein.exists_isRuledBound`), and so thin that an arc meets it only near an end on
the side (`Skein.exists_pos_forall_lt_imp_near_end`, `Skein.IsRuledBound.mem_imp`).

## Main statements

* `Skein.exists_isSwapChart`: two ends of pairwise disjoint arcs of a smooth triangle which lie
  on one boundary component and are transversal to the boundary have a swap chart.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

open KRel (fromEnd)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- Two ends of arcs of a smooth triangle which lie on the side `0` of the face and are
transversal to the boundary, the end `a` having the larger first plane coordinate, have a swap
chart with `a` at the point `(0, -1)` and `b` at the point `(0, 1)`. -/
theorem exists_isSwapChart_of_lt [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) {m : ℕ}
    {γ : Fin m → ℝ → S} (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1))
    {a b : Fin m × Bool}
    (ha : γ a.1 (endParam a.2) ∈ lam.edgeSet (lam.side f 0))
    (hb : γ b.1 (endParam b.2) ∈ lam.edgeSet (lam.side f 0))
    (hta : IsTransverseEnd (γ a.1) (endParam a.2))
    (htb : IsTransverseEnd (γ b.1) (endParam b.2))
    {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hpl : IsPlaneCoordinates openPlaneTriangle (planeToTriangle ⁻¹' idealTriangle) par pl)
    (hplx : ∀ x : idealTriangle, pl (lam.faceMap f x) = triangleToPlane x)
    (hside : ∀ (k : Fin 3) (s : S), s ∈ lam.edgeSet (lam.side f k) ↔ OnPlaneSide k (pl s))
    (hlt : pl (γ b.1 (endParam b.2)) 0 < pl (γ a.1 (endParam a.2)) 0) :
    ∃ (ψ : EuclideanHalfSpace 2 → S) (ca cb : ℝ), IsSwapChart o γ a b ψ ca cb := by
  -- the two ends in plane coordinates
  have hA := (hside 0 _).1 ha
  have hB := (hside 0 _).1 hb
  have hA1 : pl (γ a.1 (endParam a.2)) 1 = 0 := hA.2
  have hB1 : pl (γ b.1 (endParam b.2)) 1 = 0 := hB.2
  have hB0 : 0 < pl (γ b.1 (endParam b.2)) 0 := hB.pos (i := 1) (by decide)
  have hA0 : pl (γ a.1 (endParam a.2)) 0 < 1 := by
    have h0 : 0 < 1 - pl (γ a.1 (endParam a.2)) 0 - pl (γ a.1 (endParam a.2)) 1 :=
      hA.pos (i := 0) (by decide)
    linarith
  -- the two arcs in plane coordinates, read from their ends
  have hu₀ := contDiffOn_plane_fromEnd hpl.contMDiff_pl (hγ a.1) a.2 0
  have hu₁ := contDiffOn_plane_fromEnd hpl.contMDiff_pl (hγ a.1) a.2 1
  have hv₀ := contDiffOn_plane_fromEnd hpl.contMDiff_pl (hγ b.1) b.2 0
  have hv₁ := contDiffOn_plane_fromEnd hpl.contMDiff_pl (hγ b.1) b.2 1
  have hu0 : pl (γ a.1 (fromEnd a.2 0)) 1 = 0 := by rw [KRel.fromEnd_zero]; exact hA1
  have hv0 : pl (γ b.1 (fromEnd b.2 0)) 1 = 0 := by rw [KRel.fromEnd_zero]; exact hB1
  obtain ⟨a', ha', hda⟩ :=
    hta.exists_hasDerivWithinAt_plane hlam f hf hpl.contMDiff_pl hplx (hγ a.1) ha
  obtain ⟨b', hb', hdb⟩ :=
    htb.exists_hasDerivWithinAt_plane hlam f hf hpl.contMDiff_pl hplx (hγ b.1) hb
  -- the boundary values of the chart
  obtain ⟨φ, hφ, hφ', hφa, hφb, lo, hi, hlo, hhi, hφr⟩ := exists_contDiff_swapSide hB0 hlt hA0
  -- the estimates of the ruled map
  obtain ⟨s₀, hs₀, hs₀1, hsa, hsb, hsmall⟩ :=
    exists_isRuledBound hφ hφ' hu₀ hu₁ hv₀ hv₁ hu0 hv0 ha' hb' hda hdb
  -- an arc is near the side only near an end on the side
  have hdepth : ∀ z : S, 0 ≤ pl z 1 := fun z => idealTriangle_nonneg (hpl.pl_mem z) 2
  obtain ⟨μ, hμ, hμ'⟩ := exists_pos_forall_lt_imp_near_end (d := fun j t => pl (γ j t) 1)
    (fun j => (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp_continuousOn
        (hpl.contMDiff_pl.continuous.comp_continuousOn (hγ j).continuousOn))
    (fun j t ht => by
      have h1 : γ j t ∉ (𝓡∂ 2).boundary S := fun h =>
        ((hbd j t ⟨ht.1.le, ht.2.le⟩).1 h).elim (fun h => ht.1.ne' h) (fun h => ht.2.ne h)
      have h2 : pl (γ j t) ∈ openPlaneTriangle := by
        by_contra h3
        exact h1 ((hpl.mem_boundary_iff _).2 h3)
      exact h2 2)
    (fun j t _ => hdepth _) (δ := min (1 / 3) s₀) (lt_min (by norm_num) hs₀)
  -- the size of the chart
  obtain ⟨c₀, hc₀, hc₀'⟩ := hsmall (min lo (1 - hi) / 2)
    (div_pos (lt_min hlo (sub_pos.2 hhi)) two_pos)
  obtain ⟨c, hc, hcc₀, hcμ, hca9, hcb9, hchi⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ 4 * c ≤ μ ∧
      c ≤ a' / 9 ∧ c ≤ b' / 9 ∧ 20 * c ≤ 1 - hi := by
    have h1 := sub_pos.2 hhi
    refine ⟨min (min c₀ (μ / 4)) (min (min (a' / 9) (b' / 9)) ((1 - hi) / 20)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), ?_,
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
    · have h2 : min (min c₀ (μ / 4)) (min (min (a' / 9) (b' / 9)) ((1 - hi) / 20)) ≤ μ / 4 :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
    · have h2 : min (min c₀ (μ / 4)) (min (min (a' / 9) (b' / 9)) ((1 - hi) / 20)) ≤
          (1 - hi) / 20 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
  obtain ⟨hca4, hcb4, Λ, m', hΛ, hR⟩ := hc₀' c hc hcc₀
  have hca : 0 < c / a' := div_pos hc ha'
  have hcb : 0 < c / b' := div_pos hc hb'
  have hΛlo : 40 * Λ ≤ lo := by
    have := min_le_left lo (1 - hi)
    linarith
  have hΛhi : 40 * Λ ≤ 1 - hi := by
    have := min_le_right lo (1 - hi)
    linarith
  -- the chart
  have htri := fun x hx => hR.planeToTriangle_mem hlo hφr hΛlo hΛhi hchi (x := x) hx
  obtain ⟨ψ, hψ, hψf⟩ := exists_isOrientedHalfDisc_of_planeMap hlam f hf
    (contDiffOn_ruledMap hφ hu₀ hu₁ hv₀ hv₁ hca.le (hca4.trans hs₀1) hcb.le (hcb4.trans hs₀1))
    (fun x hx => by
      obtain ⟨D, hD, hdet⟩ := exists_hasFDerivWithinAt_ruledMap hφ hu₀ hu₁ hv₀ hv₁ hca.le
        (hca4.trans hs₀1) hcb.le (hcb4.trans hs₀1) hx
      exact ⟨D, hD, hdet ▸ hR.jacobian_pos hx⟩)
    hR.injOn (fun x hx => (htri x hx).1) (fun x hx => (htri x hx).2.1)
    (fun x hx => (htri x hx).2.2)
  -- in plane coordinates the chart is the ruled map
  have hplψ : ∀ x ∈ standardHalfDisc, pl (ψ x) =
      ruledMap φ (fun s => pl (γ a.1 (fromEnd a.2 s)) 0) (fun s => pl (γ a.1 (fromEnd a.2 s)) 1)
        (fun s => pl (γ b.1 (fromEnd b.2 s)) 0) (fun s => pl (γ b.1 (fromEnd b.2 s)) 1)
        (c / a') (c / b') x.1 := fun x hx => by
    obtain ⟨hx', e⟩ := hψf x hx
    rw [e, hplx]
    exact triangleToPlane_planeToTriangle _
  have hψeq : ∀ x ∈ standardHalfDisc, ∀ z : S, pl z =
      ruledMap φ (fun s => pl (γ a.1 (fromEnd a.2 s)) 0) (fun s => pl (γ a.1 (fromEnd a.2 s)) 1)
        (fun s => pl (γ b.1 (fromEnd b.2 s)) 0) (fun s => pl (γ b.1 (fromEnd b.2 s)) 1)
        (c / a') (c / b') x.1 → ψ x = z := fun x hx z hz => by
    rw [← hpl.par_pl z, ← hpl.par_pl (ψ x), hplψ x hx, hz]
  have hline : ∀ (x : ℝ) (y : ℝ), x ∈ Icc (0 : ℝ) 3 → |y| ≤ 3 →
      halfPlanePt x y ∈ standardHalfDisc := fun x y hx hy k => by
    fin_cases k
    · change |max x 0| ≤ 3
      rw [max_eq_left hx.1, abs_of_nonneg hx.1]
      exact hx.2
    · exact hy
  refine ⟨ψ, c / a', c / b', hψ, hca, hcb, ?_, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [div_le_iff₀ ha']
    linarith
  · rw [div_le_iff₀ hb']
    linarith
  · refine hψeq _ (hline x (-1) hx (by norm_num)) _ ?_
    rw [ruledMap_of_apply_one_eq_neg_one _ _ (by rw [KRel.fromEnd_zero]; exact hφa)
      (halfPlanePt_val_one x (-1)), halfPlanePt_val_zero, max_eq_left hx.1]
    ext i
    fin_cases i <;> rfl
  · refine hψeq _ (hline x 1 hx (by norm_num)) _ ?_
    rw [ruledMap_of_apply_one_eq_one _ _ (by rw [KRel.fromEnd_zero]; exact hφb)
      (halfPlanePt_val_one x 1), halfPlanePt_val_zero, max_eq_left hx.1]
    ext i
    fin_cases i <;> rfl
  · rintro j t ht ⟨x, hx, hxe⟩
    have key := hR.mem_imp (q := fun j t => pl (γ j t)) ha' hb' hφa hφb hsa hsb
      (min_le_right _ _) (min_le_left _ _) hcμ hμ' ht x.2 hx (by rw [← hplψ x hx, hxe])
    rcases key with h | h | ⟨e, he1, he2, he3, he4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨e, he1, he2, he3, ?_⟩)
      have hside0 : γ j (endParam e) ∈ lam.edgeSet (lam.side f 0) :=
        (hside 0 _).2 ⟨hpl.pl_mem _, he4⟩
      rw [Surface.IdealTriangulation.connectedComponentIn_boundary_eq
          (lam.isBoundaryEdge_side_of_injective f hf 0) hside0,
        Surface.IdealTriangulation.connectedComponentIn_boundary_eq
          (lam.isBoundaryEdge_side_of_injective f hf 0) ha]

/-- **Two ends of pairwise disjoint arcs of a smooth triangle which lie on one boundary
component and are transversal to the boundary have a swap chart**, one of them at the point
`(0, -1)` and the other at `(0, 1)`. -/
theorem exists_isSwapChart [Subsingleton F]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hlam : lam.IsSmooth (𝓡∂ 2) o) (f : F) (hf : Function.Injective (lam.side f)) {m : ℕ}
    {γ : Fin m → ℝ → S} (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hinj : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' → j = j' ∧ t = t')
    (hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t ∈ (𝓡∂ 2).boundary S ↔ t = 0 ∨ t = 1))
    {a b : Fin m × Bool} (hab : a ≠ b)
    (hcomp : connectedComponentIn ((𝓡∂ 2).boundary S) (γ a.1 (endParam a.2)) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (γ b.1 (endParam b.2)))
    (hta : IsTransverseEnd (γ a.1) (endParam a.2))
    (htb : IsTransverseEnd (γ b.1) (endParam b.2)) :
    ∃ (ψ : EuclideanHalfSpace 2 → S) (ca cb : ℝ),
      IsSwapChart o γ a b ψ ca cb ∨ IsSwapChart o γ b a ψ cb ca := by
  have hend : ∀ e : Bool, endParam e ∈ Icc (0 : ℝ) 1 := fun e => by
    cases e <;> simp [endParam]
  have hAb : γ a.1 (endParam a.2) ∈ (𝓡∂ 2).boundary S :=
    (hbd a.1 _ (hend a.2)).2 (endParam_mem a.2)
  -- both ends lie on the side `0` of a rotated triangulation
  obtain ⟨lam', hlam', hf', ha, hb⟩ := exists_isSmooth_mem_edgeSet_side_zero hlam f hf hAb hcomp
  obtain ⟨par, pl, hpl, hplx, hside⟩ := hlam'.exists_isPlaneChart f hf'
  -- the two ends are different points of the side
  have hne : pl (γ a.1 (endParam a.2)) 0 ≠ pl (γ b.1 (endParam b.2)) 0 := by
    intro h0
    have h1 : pl (γ a.1 (endParam a.2)) 1 = pl (γ b.1 (endParam b.2)) 1 :=
      (((hside 0 _).1 ha).2 : pl (γ a.1 (endParam a.2)) 1 = 0).trans
        (((hside 0 _).1 hb).2 : pl (γ b.1 (endParam b.2)) 1 = 0).symm
    have h2 : pl (γ a.1 (endParam a.2)) = pl (γ b.1 (endParam b.2)) := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have h3 : γ a.1 (endParam a.2) = γ b.1 (endParam b.2) := by
      rw [← hpl.par_pl (γ a.1 (endParam a.2)), h2, hpl.par_pl]
    obtain ⟨e1, e2⟩ := hinj _ _ _ (hend a.2) _ (hend b.2) h3
    exact hab (Prod.ext e1 (endParam_injective e2))
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨ψ, cb, ca, hψ⟩ :=
      exists_isSwapChart_of_lt hlam' f hf' hγ hbd hb ha htb hta hpl hplx hside h
    exact ⟨ψ, ca, cb, Or.inr hψ⟩
  · obtain ⟨ψ, ca, cb, hψ⟩ :=
      exists_isSwapChart_of_lt hlam' f hf' hγ hbd ha hb hta htb hpl hplx hside h
    exact ⟨ψ, ca, cb, Or.inl hψ⟩

end Skein
