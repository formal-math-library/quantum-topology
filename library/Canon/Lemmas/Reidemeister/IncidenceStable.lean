/-
Pairs of projected edges without incidences are in stable position.
-/
import Canon.Lemmas.Reidemeister.EventGlobal
import Canon.Lemmas.Reidemeister.Incidence

/-!
# From incidences to stable pairs

The general position of a projected polygonal configuration is expressed in
`Canon.Lemmas.Reidemeister.Incidence` by the absence of incidences: no projected vertex lies on a
projected edge of which it is not an end point.  The event lemmas use the stability of the single
pairs of edges (`Reidemeister.PairStable`).  This file translates the first into the second, pair
by pair, so that the translation can be used at the times of a slide at which exactly one
incidence occurs.

* `Reidemeister.crosses_or_projDisjoint_of_not_mem_segment`: two projected edges none of whose
  four end points lies on the other edge cross or are disjoint.
* `Reidemeister.noFold_of_not_mem_segment`: two consecutive projected edges, neither of which
  contains the far end point of the other, do not fold back onto each other.
-/

open Set Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {next : ι → ι}

/-- The projection of an edge point is the edge point of the projected configuration. -/
theorem map_edgePoint_eq_edgePoint (v : ι → E) (a : ι) (s : ℝ) :
    π (edgePoint next v a s) = edgePoint next (fun i => π (v i)) a s := by
  simp [edgePoint]

/-- The projection of an edge point lies on the projected edge. -/
theorem map_edgePoint_mem_segment (v : ι → E) (a : ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    π (edgePoint next v a s) ∈ segment ℝ (π (v a)) (π (v (next a))) := by
  rw [map_edgePoint_eq_edgePoint]
  exact edgePoint_mem_segment next (fun i => π (v i)) a hs

/-- Every point of a projected edge is the projection of an edge point. -/
theorem exists_map_edgePoint_eq_of_mem_segment (v : ι → E) (a : ι)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ segment ℝ (π (v a)) (π (v (next a)))) :
    ∃ s ∈ Icc (0 : ℝ) 1, π (edgePoint next v a s) = y := by
  obtain ⟨s, hs, h⟩ := exists_edgePoint_of_mem_segment next (fun i => π (v i)) a hy
  exact ⟨s, hs, by rw [map_edgePoint_eq_edgePoint]; exact h⟩

/-- In an embedded configuration no component has only two edges. -/
theorem IsEmbedded.next_next_ne {v : ι → E} (hv : IsEmbedded next v) (a : ι) :
    next (next a) ≠ a := by
  intro e
  have h : edgePoint next v a (1 / 2) = edgePoint next v (next a) (1 / 2) := by
    have h2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    simp only [edgePoint, e, h2]
    exact add_comm _ _
  have := (hv a (next a) (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    h).1
  exact hv.ne_next a (congrArg v this)

/-- A plane vector whose determinant with a nonzero vector vanishes is a multiple of it. -/
theorem exists_smul_eq_of_planeDet_eq_zero {d w : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0)
    (h : planeDet d w = 0) : ∃ r : ℝ, w = r • d := by
  have hN : 0 < planeDot d d := by
    rcases (planeDot_self_nonneg d).eq_or_lt with h0 | h0
    · exact absurd (planeDot_self_eq_zero h0.symm) hd
    · exact h0
  have key : planeDot d d • w = planeDot w d • d := by
    unfold planeDet at h
    unfold planeDot
    ext i
    fin_cases i
    · simp
      linear_combination (-(d 1)) * h
    · simp
      linear_combination (d 0) * h
  refine ⟨planeDot w d / planeDot d d, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]

/-- Three points on a line: if `A + s • d` lies strictly between `A` and `A + d`, then any point
`A + r • d` of the line lies between `A` and `A + d`, or `A` lies between `A + s • d` and it, or
`A + d` lies between `A + s • d` and it. -/
theorem segment_trichotomy {V : Type*} [AddCommGroup V] [Module ℝ V] (A d : V) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    A + r • d ∈ segment ℝ A (A + d) ∨ A ∈ segment ℝ (A + s • d) (A + r • d) ∨
      A + d ∈ segment ℝ (A + s • d) (A + r • d) := by
  rcases lt_or_ge r 0 with hr | hr
  · right; left
    have hk : 0 < s - r := by linarith [hs.1]
    refine ⟨-r / (s - r), s / (s - r), div_nonneg (by linarith) hk.le,
      div_nonneg hs.1.le hk.le, by field_simp; ring, ?_⟩
    have e : (-r / (s - r)) • (A + s • d) + (s / (s - r)) • (A + r • d) =
        (-r / (s - r) + s / (s - r)) • A + (-r / (s - r) * s + s / (s - r) * r) • d := by
      simp only [smul_add, smul_smul, add_smul]
      abel
    have e1 : -r / (s - r) + s / (s - r) = 1 := by field_simp; ring
    have e2 : -r / (s - r) * s + s / (s - r) * r = 0 := by field_simp; ring
    rw [e, e1, e2, one_smul, zero_smul, add_zero]
  · rcases le_or_gt r 1 with hr1 | hr1
    · left
      refine ⟨1 - r, r, by linarith, hr, by ring, ?_⟩
      simp only [smul_add, sub_smul, one_smul]
      abel
    · right; right
      have hk : 0 < r - s := by linarith [hs.2]
      refine ⟨(r - 1) / (r - s), (1 - s) / (r - s), div_nonneg (by linarith) hk.le,
        div_nonneg (by linarith [hs.2]) hk.le, by field_simp; ring, ?_⟩
      have e : ((r - 1) / (r - s)) • (A + s • d) + ((1 - s) / (r - s)) • (A + r • d) =
          ((r - 1) / (r - s) + (1 - s) / (r - s)) • A +
            ((r - 1) / (r - s) * s + (1 - s) / (r - s) * r) • d := by
        simp only [smul_add, smul_smul, add_smul]
        abel
      have e1 : (r - 1) / (r - s) + (1 - s) / (r - s) = 1 := by field_simp; ring
      have e2 : (r - 1) / (r - s) * s + (1 - s) / (r - s) * r = 1 := by field_simp; ring
      rw [e, e1, e2, one_smul, one_smul]

/-- Two consecutive projected edges, neither of them vertical, do not fold back onto each other
when the end of the second edge does not lie on the first edge and the start of the first edge
does not lie on the second. -/
theorem noFold_of_not_mem_segment {v : ι → E} {a : ι} (hda : pdir π next v a ≠ 0)
    (hdb : pdir π next v (next a) ≠ 0)
    (h1 : π (v (next (next a))) ∉ segment ℝ (π (v a)) (π (v (next a))))
    (h2 : π (v a) ∉ segment ℝ (π (v (next a))) (π (v (next (next a))))) :
    NoFold π next v a := by
  by_contra hcon
  obtain ⟨hd, hp⟩ := not_or.mp hcon
  replace hd := not_not.mp hd
  replace hp := not_lt.mp hp
  obtain ⟨k, hk⟩ := exists_smul_eq_of_planeDet_eq_zero hda hd
  have hN : 0 < planeDot (pdir π next v a) (pdir π next v a) := by
    rcases (planeDot_self_nonneg (pdir π next v a)).eq_or_lt with h0 | h0
    · exact absurd (planeDot_self_eq_zero h0.symm) hda
    · exact h0
  have hk0 : k < 0 := by
    rw [hk, planeDot_smul_right] at hp
    have hk' : k ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hk
      exact hdb hk
    have : k ≤ 0 := by
      by_contra h
      have := mul_pos (not_le.mp h) hN
      linarith
    exact lt_of_le_of_ne this hk'
  have hv1 : π (v (next a)) = π (v a) + pdir π next v a := by
    rw [pdir]
    abel
  have hv2 : π (v (next (next a))) = π (v (next a)) + pdir π next v (next a) := by
    rw [pdir]
    abel
  rcases le_or_gt (-1) k with hk1 | hk1
  · apply h1
    have e : π (v (next (next a))) = π (edgePoint next v a (1 + k)) := by
      rw [map_edgePoint, hv2, hk, hv1, add_smul, one_smul, add_assoc]
    rw [e]
    exact map_edgePoint_mem_segment v a ⟨by linarith, by linarith⟩
  · apply h2
    have e : π (v a) = π (edgePoint next v (next a) (-1 / k)) := by
      have e1 : -1 / k * k = -1 := div_mul_cancel₀ _ hk0.ne
      rw [map_edgePoint, hk, smul_smul, e1, neg_one_smul, hv1]
      abel
    rw [e]
    refine map_edgePoint_mem_segment v (next a) ⟨div_nonneg_of_nonpos (by norm_num) hk0.le, ?_⟩
    rw [div_le_one_of_neg hk0]
    exact hk1.le

/-- Two projected edges such that none of the four end points lies on the other edge either
cross or are disjoint. -/
theorem crosses_or_projDisjoint_of_not_mem_segment {v : ι → E} {a b : ι}
    (h1 : π (v a) ∉ segment ℝ (π (v b)) (π (v (next b))))
    (h2 : π (v (next a)) ∉ segment ℝ (π (v b)) (π (v (next b))))
    (h3 : π (v b) ∉ segment ℝ (π (v a)) (π (v (next a))))
    (h4 : π (v (next b)) ∉ segment ℝ (π (v a)) (π (v (next a)))) :
    Crosses π next v a b ∨ ProjDisjoint π next v a b := by
  by_cases hD : ProjDisjoint π next v a b
  · exact Or.inr hD
  left
  unfold ProjDisjoint at hD
  push Not at hD
  obtain ⟨s, hs, t, ht, hst⟩ := hD
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [edgePoint_zero] at hst
    exact h1 (hst ▸ map_edgePoint_mem_segment v b ht)
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [edgePoint_one] at hst
    exact h2 (hst ▸ map_edgePoint_mem_segment v b ht)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [edgePoint_zero] at hst
    exact h3 (hst ▸ map_edgePoint_mem_segment v a hs)
  have ht1 : t ≠ 1 := by
    rintro rfl
    rw [edgePoint_one] at hst
    exact h4 (hst ▸ map_edgePoint_mem_segment v a hs)
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  by_cases hdet : planeDet (pdir π next v a) (pdir π next v b) = 0
  swap
  · exact crosses_iff.2 ⟨hdet, s, hs', t, ht', hst⟩
  exfalso
  -- the two edges lie on one line
  have hdb0 : pdir π next v b ≠ 0 := by
    intro h0
    apply h3
    have e : π (v b) = π (edgePoint next v a s) := by
      rw [hst, map_edgePoint, h0, smul_zero, add_zero]
    rw [e]
    exact map_edgePoint_mem_segment v a hs
  have hdet' : planeDet (pdir π next v b) (pdir π next v a) = 0 := by
    rw [planeDet_swap, hdet, neg_zero]
  obtain ⟨k, hk⟩ := exists_smul_eq_of_planeDet_eq_zero hdb0 hdet'
  rw [map_edgePoint, map_edgePoint, hk, smul_smul] at hst
  have ha : π (v a) = π (v b) + (t - s * k) • pdir π next v b := by
    rw [sub_smul, ← add_sub_assoc, ← hst, add_sub_cancel_right]
  have hna : π (v (next a)) = π (v b) + (t + (1 - s) * k) • pdir π next v b := by
    have e : π (v (next a)) = π (v a) + pdir π next v a := by
      rw [pdir]
      abel
    rw [e, hk, ha, add_assoc, ← add_smul]
    congr 2
    ring
  by_cases hα0 : t - s * k ∈ Icc (0 : ℝ) 1
  · apply h1
    rw [ha, ← map_edgePoint]
    exact map_edgePoint_mem_segment v b hα0
  by_cases hα1 : t + (1 - s) * k ∈ Icc (0 : ℝ) 1
  · apply h2
    rw [hna, ← map_edgePoint]
    exact map_edgePoint_mem_segment v b hα1
  -- otherwise the start of `b` lies on `a`
  apply h3
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hα0
    rw [mul_zero, sub_zero]
    exact ⟨ht'.1.le, ht'.2.le⟩
  have hb : π (v b) = π (edgePoint next v a ((s * k - t) / k)) := by
    have e : t - s * k + (s * k - t) / k * k = 0 := by
      field_simp
      ring
    rw [map_edgePoint, hk, smul_smul, ha, add_assoc, ← add_smul, e, zero_smul, add_zero]
  rw [hb]
  rcases lt_or_gt_of_ne hk0 with hkn | hkp
  · have hsk := mul_neg_of_pos_of_neg hs'.1 hkn
    have h1' : t + (1 - s) * k < 0 := by
      by_contra h
      have := mul_neg_of_pos_of_neg (sub_pos.mpr hs'.2) hkn
      exact hα1 ⟨not_lt.mp h, by linarith [ht'.2]⟩
    refine map_edgePoint_mem_segment v a ⟨div_nonneg_of_nonpos (by linarith [ht'.1]) hkn.le, ?_⟩
    rw [div_le_one_of_neg hkn]
    linarith
  · have hsk := mul_pos hs'.1 hkp
    have h0 : t - s * k < 0 := by
      by_contra h
      exact hα0 ⟨not_lt.mp h, by linarith [ht'.2]⟩
    refine map_edgePoint_mem_segment v a ⟨div_nonneg (by linarith) hkp.le, ?_⟩
    rw [div_le_one hkp]
    have := mul_pos (sub_pos.mpr hs'.2) hkp
    linarith [ht'.1]

/-- A pair of edges of an embedded configuration, neither of them vertical, is stable when no end
point of one of the two projected edges lies on the other projected edge without being one of its
end points. -/
theorem pairStable_of_not_vertexOnEdge {v : ι → E} (hnext : Function.Injective next)
    (hv : IsEmbedded next v) {a b : ι} (hda : pdir π next v a ≠ 0) (hdb : pdir π next v b ≠ 0)
    (h1 : ¬ VertexOnEdge next (fun i => π (v i)) a b)
    (h2 : ¬ VertexOnEdge next (fun i => π (v i)) (next a) b)
    (h3 : ¬ VertexOnEdge next (fun i => π (v i)) b a)
    (h4 : ¬ VertexOnEdge next (fun i => π (v i)) (next b) a) :
    PairStable π next v a b := by
  by_cases hab : a = b
  · exact Or.inr (Or.inr (Or.inl ⟨hab, hda⟩))
  by_cases e1 : next a = b
  · subst e1
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, noFold_of_not_mem_segment hda hdb
      (fun hmem => h4 ⟨hv.next_next_ne a, fun e => hab (hnext e).symm, hmem⟩)
      (fun hmem => h1 ⟨hab, (hv.next_next_ne a).symm, hmem⟩)⟩)))
  by_cases e2 : next b = a
  · subst e2
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, noFold_of_not_mem_segment hdb hda
      (fun hmem => h2 ⟨hv.next_next_ne b, fun e => hab (hnext e), hmem⟩)
      (fun hmem => h3 ⟨fun e => hab e.symm, (hv.next_next_ne b).symm, hmem⟩)⟩)))
  have k1 : π (v a) ∉ segment ℝ (π (v b)) (π (v (next b))) := fun hmem =>
    h1 ⟨hab, fun e => e2 e.symm, hmem⟩
  have k2 : π (v (next a)) ∉ segment ℝ (π (v b)) (π (v (next b))) := fun hmem =>
    h2 ⟨e1, fun e => hab (hnext e), hmem⟩
  have k3 : π (v b) ∉ segment ℝ (π (v a)) (π (v (next a))) := fun hmem =>
    h3 ⟨fun e => hab e.symm, fun e => e1 e.symm, hmem⟩
  have k4 : π (v (next b)) ∉ segment ℝ (π (v a)) (π (v (next a))) := fun hmem =>
    h4 ⟨e2, fun e => hab (hnext e).symm, hmem⟩
  rcases crosses_or_projDisjoint_of_not_mem_segment k1 k2 k3 k4 with hc | hd
  · exact Or.inl hc
  · exact Or.inr (Or.inl hd)

/-- Two crossings at the same place of an edge give three projected edges through one point. -/
theorem triplePoint_of_xParam_eq {v : ι → E} {a b c : ι} (hb : Crosses π next v a b)
    (hc : Crosses π next v a c) (hbc : b ≠ c)
    (heq : xParam π next v a b = xParam π next v a c) :
    TriplePoint next (fun i => π (v i)) a b c := by
  have e_b := hb.map_edgePoint_eq
  have e_c := hc.map_edgePoint_eq
  rw [← heq] at e_c
  have hab : a ≠ b := by
    rintro rfl
    exact not_crosses_self v a hb
  have hac : a ≠ c := by
    rintro rfl
    exact not_crosses_self v a hc
  exact ⟨hab, hac, hbc, π (edgePoint next v a (xParam π next v a b)),
    map_edgePoint_mem_segment v a ⟨hb.2.1.1.le, hb.2.1.2.le⟩,
    by rw [e_b]; exact map_edgePoint_mem_segment v b ⟨hb.2.2.1.le, hb.2.2.2.le⟩,
    by rw [e_c]; exact map_edgePoint_mem_segment v c ⟨hc.2.2.1.le, hc.2.2.2.le⟩⟩

/-- In a configuration in which no projected vertex lies on a projected edge of which it is not
an end point, a point common to three different projected edges is an interior point of the
first of them. -/
theorem exists_param_of_mem_three {v : ι → E} (hnext : Function.Injective next)
    (hno : ∀ c e, ¬ VertexOnEdge next (fun i => π (v i)) c e) {a b d : ι} (hab : a ≠ b)
    (had : a ≠ d) (hbd : b ≠ d) {y : EuclideanSpace ℝ (Fin 2)}
    (ha : y ∈ segment ℝ (π (v a)) (π (v (next a))))
    (hb : y ∈ segment ℝ (π (v b)) (π (v (next b))))
    (hd : y ∈ segment ℝ (π (v d)) (π (v (next d)))) :
    ∃ s ∈ Ioo (0 : ℝ) 1, π (edgePoint next v a s) = y := by
  obtain ⟨s, hs, hs'⟩ := exists_map_edgePoint_eq_of_mem_segment v a ha
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hs'⟩
  · rintro rfl
    rw [edgePoint_zero] at hs'
    by_cases e1 : a = next b
    · exact hno a d ⟨had, fun e => hbd (hnext (e1.symm.trans e)),
        by beta_reduce; rw [hs']; exact hd⟩
    · exact hno a b ⟨hab, e1, by beta_reduce; rw [hs']; exact hb⟩
  · rintro rfl
    rw [edgePoint_one] at hs'
    by_cases e1 : next a = b
    · exact hno (next a) d ⟨fun e => hbd (e1.symm.trans e), fun e => had (hnext e),
        by beta_reduce; rw [hs']; exact hd⟩
    · exact hno (next a) b ⟨e1, fun e => hab (hnext e), by beta_reduce; rw [hs']; exact hb⟩

/-- In a configuration all of whose pairs of edges are regular pairs and in which no projected
vertex lies on a projected edge of which it is not an end point, three different projected edges
with a common point cross pairwise, and the two crossings on the first edge lie at the same
place. -/
theorem TriplePoint.crosses {v : ι → E} (hnext : Function.Injective next)
    (hno : ∀ c e, ¬ VertexOnEdge next (fun i => π (v i)) c e)
    (hpair : ∀ a b, PairRegular π next v a b) {a b d : ι}
    (hT : TriplePoint next (fun i => π (v i)) a b d) :
    Crosses π next v a b ∧ Crosses π next v a d ∧ Crosses π next v b d ∧
      xParam π next v a b = xParam π next v a d := by
  obtain ⟨hab, had, hbd, y, ha, hb, hd⟩ := hT
  obtain ⟨s, hs, hs'⟩ := exists_param_of_mem_three hnext hno hab had hbd ha hb hd
  obtain ⟨t, ht, ht'⟩ := exists_param_of_mem_three hnext hno hab.symm hbd had hb ha hd
  obtain ⟨r, hr, hr'⟩ := exists_param_of_mem_three hnext hno had.symm hbd.symm hab hd ha hb
  have cab : Crosses π next v a b :=
    ((hpair a b) s ⟨hs.1.le, hs.2⟩ t ⟨ht.1.le, ht.2⟩ (hs'.trans ht'.symm)).resolve_left
      fun h => hab h.1
  have cad : Crosses π next v a d :=
    ((hpair a d) s ⟨hs.1.le, hs.2⟩ r ⟨hr.1.le, hr.2⟩ (hs'.trans hr'.symm)).resolve_left
      fun h => had h.1
  have cbd : Crosses π next v b d :=
    ((hpair b d) t ⟨ht.1.le, ht.2⟩ r ⟨hr.1.le, hr.2⟩ (ht'.trans hr'.symm)).resolve_left
      fun h => hbd h.1
  refine ⟨cab, cad, cbd, ?_⟩
  rw [← (xParam_of_map_edgePoint_eq cab.1 (hs'.trans ht'.symm)).1,
    ← (xParam_of_map_edgePoint_eq cad.1 (hs'.trans hr'.symm)).1]

end Reidemeister
