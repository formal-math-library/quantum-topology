import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Knot.Diagram.Plane
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Edges
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# The edge at a side of a crossing

An edge of a drawing ends no later than at the first double point met along it, so it lies over a
set of the plane if a segment up to one double point does. It reaches at least as far as that
point, so it leaves a closed set if the segment does before any double point over the set.

## Main results

* `LinkDiagram.Drawing.edgeInside_sideSlot`;
* `LinkDiagram.Drawing.not_edgeInside_sideSlot`.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L)

/-- If the parameters strictly between a visit and a double point on its component are drawn in
`U`, so is the edge that leaves the visit towards that point. -/
theorem edgeInside_sideSlot (x : Fin D.numCrossings × Bool) {i : Fin L.numComponents} {s t : ℝ}
    (hs : SameParam (V.strand x) (i, s)) (hne : s ≠ t) (ht : L.IsDoublePoint (i, t))
    {U : Set (ℝ × ℝ)} (hU : ∀ u ∈ uIoo s t, L.shadow i u ∈ U) :
    V.EdgeInside (x.1, D.sideSlot x (decide (s < t))) U := by
  obtain ⟨rfl, m, hm⟩ := hs
  simp only at hm
  rintro ⟨j, u⟩ ⟨hj, δ, hδ, ⟨k, hk⟩, hgap⟩
  have hupper : ∀ o, (decide (D.sideSlot x o = 1 ∨ D.sideSlot x o = 3)) = x.2 := fun o => by
    unfold sideSlot inSlot outSlot
    cases o <;> cases x.2 <;> cases D.isPositive x.1 <;> decide
  have hdir : ∀ o, (D.sideSlot x o = D.outSlot x.1 x.2) ↔ o = true := fun o => by
    unfold sideSlot inSlot outSlot
    cases o <;> cases x.2 <;> cases D.isPositive x.1 <;> decide
  simp only at hj hk hgap
  rw [hupper, show ((x.1, x.2) : Fin D.numCrossings × Bool) = x from rfl] at hj hk hgap
  simp only [hdir, decide_eq_true_eq] at hk hgap
  subst hj
  simp only at hU ht ⊢
  set p := (V.strand x).2
  set d : ℝ := if s < t then 1 else -1
  have hd : d * d = 1 := by
    simp only [d]
    split_ifs <;> norm_num
  have hlen : 0 < d * (t - s) := by
    simp only [d]
    split_ifs with h
    · linarith
    · linarith [(not_lt.1 h).lt_of_ne hne.symm]
  -- the edge stops before the double point
  have hδlt : δ < d * (t - s) := lt_of_not_ge fun hle => by
    refine hgap (d * (t - s)) ⟨hlen, hle⟩ ?_
    rw [← mul_assoc, hd, one_mul]
    exact (L.isDoublePoint_iff_of_eq_add_int (V.strand x).1 (p + (t - s)) m).1
      (by rwa [show p + (t - s) + m = t by linarith])
  rw [show u = s + d * δ + ((k - m : ℤ) : ℝ) by push_cast; linarith, L.shadow_add_int]
  refine hU _ ?_
  simp only [d] at hδlt ⊢
  split_ifs at hδlt ⊢ with h
  · rw [uIoo_of_lt h]
    exact ⟨by linarith, by linarith⟩
  · rw [uIoo_of_gt ((not_lt.1 h).lt_of_ne hne.symm)]
    exact ⟨by linarith, by linarith⟩

/-- If some parameter beyond a visit is drawn outside a closed set and no double point strictly
between is drawn in the set, then the edge that leaves the visit that way is not inside the set. -/
theorem not_edgeInside_sideSlot (x : Fin D.numCrossings × Bool) {i : Fin L.numComponents}
    {s w : ℝ} (hs : SameParam (V.strand x) (i, s)) (hne : s ≠ w) {K : Set (ℝ × ℝ)}
    (hK : IsClosed K) (hw : L.shadow i w ∉ K)
    (hd : ∀ u ∈ uIoo s w, L.IsDoublePoint (i, u) → L.shadow i u ∉ K) :
    ¬ V.EdgeInside (x.1, D.sideSlot x (decide (s < w))) K := by
  intro hin
  obtain ⟨rfl, m, hm⟩ := hs
  simp only at hm
  set d : ℝ := if s < w then 1 else -1
  set ℓ : ℝ := d * (w - s)
  have hℓ : 0 < ℓ := by
    simp only [ℓ, d]
    split_ifs with h
    · linarith
    · linarith [(not_lt.1 h).lt_of_ne hne.symm]
  have hwℓ : s + d * ℓ = w := by
    simp only [ℓ, d]
    split_ifs <;> ring
  -- the part of the segment before the first double point is on the edge
  have hedge : ∀ e > 0, e ≤ ℓ → (∀ ε ∈ Ioc 0 e, ¬ L.IsDoublePoint ((V.strand x).1, s + d * ε)) →
      L.shadow (V.strand x).1 (s + d * e) ∈ K := by
    intro e he _ hgap
    refine hin ((V.strand x).1, s + d * e) ?_
    have hgap' : ∀ ε ∈ Ioc 0 e,
        ¬ L.IsDoublePoint ((V.strand x).1, (V.strand x).2 + d * ε) := fun ε hε h =>
      hgap ε hε ((L.isDoublePoint_iff_of_eq_add_int _ _ (-m)).1
        (by rwa [show s + d * ε + ((-m : ℤ) : ℝ) = (V.strand x).2 + d * ε by
          push_cast; linarith]))
    by_cases h : s < w
    · simp only [h, decide_true, sideSlot, if_true]
      exact V.liesOn_outSlot.2 ⟨rfl, e, he, ⟨m, by simp [d, h] at hm ⊢; linarith⟩,
        fun ε hε => by simpa [d, h] using hgap' ε hε⟩
    · simp only [h, decide_false, sideSlot, Bool.false_eq_true, if_false]
      exact V.liesOn_inSlot.2 ⟨rfl, e, he, ⟨m, by simp [d, h] at hm ⊢; linarith⟩,
        fun ε hε => by simpa [d, h, sub_eq_add_neg] using hgap' ε hε⟩
  set S : Set ℝ := {ε | ε ∈ Icc (0 : ℝ) ℓ ∧ 0 < ε ∧
    L.IsDoublePoint ((V.strand x).1, s + d * ε)}
  have hfin : S.Finite := by
    refine ((Set.finite_range V.strand).prod
      (Finset.Icc (⌊s - |ℓ|⌋ - 1) (⌊s + |ℓ|⌋ + 1)).finite_toSet).image
      (fun z : (Fin L.numComponents × ℝ) × ℤ => d * (z.1.2 + z.2 - s)) |>.subset ?_
    rintro ε ⟨hε, -, hε'⟩
    obtain ⟨y, -, k, hk⟩ := V.exists_sameParam_strand hε'
    simp only at hk
    have hdd : d * d = 1 := by simp only [d]; split_ifs <;> norm_num
    refine ⟨(V.strand y, k), ⟨⟨y, rfl⟩, ?_⟩, by simp only; linear_combination d * hk.symm + ε * hdd⟩
    have hb : |d * ε| ≤ |ℓ| := by
      rw [abs_mul, show |d| = 1 by simp only [d]; split_ifs <;> norm_num, one_mul,
        abs_of_nonneg hε.1]
      exact hε.2.trans (le_abs_self _)
    have hy := ((V.mem_range _).1 ⟨y, rfl⟩).1
    rw [abs_le] at hb
    simp only [Finset.coe_Icc, mem_Icc]
    constructor
    · have h1 : ((⌊s - |ℓ|⌋ - 1 : ℤ) : ℝ) ≤ (k : ℝ) := by
        push_cast
        linarith [Int.floor_le (s - |ℓ|), hy.2]
      exact_mod_cast h1
    · have h1 : (k : ℝ) < ((⌊s + |ℓ|⌋ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith [Int.lt_floor_add_one (s + |ℓ|), hy.1]
      exact (Int.cast_lt.1 h1).le
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine hw (hwℓ ▸ hedge ℓ hℓ le_rfl fun ε hε h => ?_)
    exact hS.subset (show ε ∈ S from ⟨Ioc_subset_Icc_self hε, hε.1, h⟩)
  -- the first double point
  obtain ⟨e, ⟨heℓ, he, hdbl⟩, hmin⟩ := Set.exists_min_image S id hfin hS
  have hout : L.shadow (V.strand x).1 (s + d * e) ∉ K := by
    rcases heℓ.2.eq_or_lt with h | h
    · rwa [h, hwℓ]
    refine hd _ ?_ hdbl
    have hmem : s + d * e ∈ uIoo s (s + d * ℓ) := by
      simp only [d]
      split_ifs
      · rw [uIoo_of_lt (by linarith)]
        constructor <;> linarith
      · rw [uIoo_of_gt (by linarith)]
        constructor <;> linarith
    rwa [hwℓ] at hmem
  have hlim : Continuous fun ε => L.shadow (V.strand x).1 (s + d * ε) :=
    (L.contDiff_shadow_infty _).continuous.comp (by fun_prop)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (hlim.continuousAt.eventually (hK.isOpen_compl.mem_nhds hout))
  set e' := e - min η e / 2
  have hm₁ : 0 < min η e := lt_min hη he
  have hm₂ : min η e ≤ e := min_le_right _ _
  refine hball (y := e') ?_ (hedge e' ?_ ?_ fun ε hε h => ?_)
  · rw [Real.dist_eq, abs_lt]
    constructor <;> simp only [e'] <;> linarith [min_le_left η e]
  · simp only [e']
    linarith
  · simp only [e']
    linarith [heℓ.2]
  · have hle : e ≤ ε := hmin ε ⟨⟨hε.1.le, hε.2.trans (by simp only [e']; linarith [heℓ.2])⟩, hε.1, h⟩
    simp only [e'] at hε
    linarith [hε.2]

end Canon.LinkDiagram.Drawing
