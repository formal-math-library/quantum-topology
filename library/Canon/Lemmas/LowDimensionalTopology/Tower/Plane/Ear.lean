/-
Ears of simple closed polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Triangle
import Mathlib.Data.Prod.Lex

/-!
# Ears of simple closed polygons

A polygon with at least four vertices has a diagonal inside: at an extreme vertex either the side
opposite to it in the triangle of its neighbours or the segment to the highest vertex in that
triangle is one.  A diagonal that cuts off the fewest vertices cuts off a triangle that the
polygon meets in two edges only.

## Main results

* `LowDimensionalTopology.Tower.Plane.IsSimple.exists_diagonal`, `exists_ear`.
-/

open Set Jordan Metric

noncomputable section

namespace LowDimensionalTopology.Tower.Plane

namespace IsSimple

variable {v : ℕ → ℂ} {m : ℕ} (hv : IsSimple m v)

include hv

/-- The triangle of three successive vertices, the middle one extreme. -/
theorem exists_extreme :
    ∃ (i : ℕ) (B : AffineBasis (Fin 3) ℝ ℂ), B 0 = v i ∧ B 1 = v (i + 1) ∧ B 2 = v (i + 2) ∧
      (∀ x ∈ chain v 0 m, x.re ≤ (B 1).re) ∧ (B 0).re ≤ (B 1).re ∧ (B 2).re ≤ (B 1).re := by
  have h3 := hv.three_le
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.range m)
    (fun l => toLex ((v l).re, (v l).im)) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hle : ∀ l, toLex ((v l).re, (v l).im) ≤ toLex ((v a).re, (v a).im) := fun l => by
    rw [← hv.apply_mod l]
    exact hmax _ (Finset.mem_range.2 (Nat.mod_lt _ (by omega)))
  have hre : ∀ l, (v l).re ≤ (v a).re := fun l => by
    rcases Prod.Lex.toLex_le_toLex.1 (hle l) with h | h
    exacts [h.le, h.1.le]
  set i := a + m - 1
  have hi : v (i + 1) = v a := by rw [show i + 1 = a + m by omega, hv.periodic]
  have hmod : ∀ c d, c < d → d < c + m → c % m ≠ d % m := fun c d hcd hd h => by
    have := (Nat.modEq_iff_dvd' hcd.le).1 (h : c ≡ d [MOD m])
    exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
  obtain ⟨B, h₀, h₁, h₂⟩ := exists_affineBasis (a := v i) (b := v (i + 1)) (c := v (i + 2))
    (fun h => (hv.eq_or_of_mem_edge (l := i) (a := i + 1) h).elim
      (hmod i (i + 1) (by omega) (by omega)) (hmod i (i + 2) (by omega) (by omega)))
    (fun h => by
      obtain ⟨s, t, hs, ht, hst, e⟩ := h
      rw [hi] at e
      have e₁ := congrArg Complex.re e
      have e₂ := congrArg Complex.im e
      simp only [Complex.add_re, Complex.smul_re, Complex.add_im, Complex.smul_im,
        smul_eq_mul] at e₁ e₂
      have key : ∀ l, v l ≠ v a → (v l).re < (v a).re ∨ (v l).re = (v a).re ∧ (v l).im < (v a).im :=
        fun l hl => by
          rcases Prod.Lex.toLex_le_toLex.1 (hle l) with h | ⟨h, h'⟩
          · exact .inl h
          · exact .inr ⟨h, h'.lt_of_ne fun e => hl (Complex.ext h e)⟩
      obtain rfl : t = 1 - s := by linarith
      rcases key i (hi ▸ hv.apply_ne_succ i) with h₁ | ⟨h₁, h₁'⟩ <;>
        rcases key (i + 2) (hi ▸ (hv.apply_ne_succ (i + 1)).symm) with h₂ | ⟨h₂, h₂'⟩ <;>
          rcases hs.eq_or_lt with rfl | hs' <;> rcases ht.eq_or_lt with ht' | ht' <;>
            first
            | nlinarith
            | (obtain rfl : s = 1 := by linarith
               simp only [sub_self, zero_mul, add_zero, one_mul] at e₁ e₂
               linarith))
    (fun h => (hv.eq_or_of_mem_edge (l := i + 2) (a := i) h).elim
      (fun e => hmod i (i + 2) (by omega) (by omega) e.symm)
      fun e => hmod (i + 1) (i + 2) (by omega) (by omega) e.symm)
  refine ⟨i, B, h₀, h₁, h₂, fun x hx => ?_, by rw [h₀, h₁, hi]; exact hre _,
    by rw [h₂, h₁, hi]; exact hre _⟩
  obtain ⟨l, -, -, hxl⟩ := mem_chain.1 hx
  rw [h₁, hi]
  exact (convex_halfSpace_re_le (r := (v a).re)).segment_subset (hre l) (hre (l + 1)) hxl

/-- **A diagonal inside.** -/
theorem exists_diagonal (hm : 4 ≤ m) :
    ∃ i k, 2 ≤ k ∧ k + 2 ≤ m ∧ openSegment ℝ (v i) (v (i + k)) ⊆ inside (chain v 0 m) := by
  classical
  obtain ⟨i, B, hB₀, hB₁, hB₂, hright, hB₀r, hB₂r⟩ := hv.exists_extreme
  -- number the vertices from `i`
  set w : ℕ → ℂ := fun l => v (i + l) with hw_def
  have hw : IsSimple m w := hv.shift i
  have hchain : chain w 0 m = chain v 0 m := by rw [chain_shift]; exact hv.chain_period i
  suffices H : ∃ j k, 2 ≤ k ∧ k + 2 ≤ m ∧ openSegment ℝ (w j) (w (j + k)) ⊆ inside (chain w 0 m) by
    obtain ⟨j, k, h₁, h₂, h⟩ := H
    exact ⟨i + j, k, h₁, h₂, by rwa [← hchain, add_assoc]⟩
  have h₀ : B 0 = w 0 := hB₀
  have h₁ : B 1 = w 1 := hB₁
  have h₂ : B 2 = w 2 := hB₂
  rw [← hchain] at hright
  set J := chain w 0 m with hJ
  have hJc := hw.isJordanCurve
  have hJ2 : chain w 0 2 ∪ chain w 2 m = J := chain_union (by omega) (by omega)
  have hcont : ∀ l, Continuous (B.coord l) := fun l => (B.coord l).continuous_of_finiteDimensional
  -- the edges at the vertex `1`
  have hside : ∀ x ∈ chain w 0 2, B.coord 0 x = 0 ∧ 0 ≤ B.coord 2 x ∨
      B.coord 2 x = 0 ∧ 0 ≤ B.coord 0 x := by
    intro x hx
    obtain ⟨l, -, hl, s, t, hs, ht, hst, rfl⟩ := mem_chain.1 hx
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · refine .inr ?_
      rw [← h₀, ← h₁, coord_combo B _ _ _ hst, coord_combo B _ _ _ hst]
      simp [hs]
    · refine .inl ?_
      rw [← h₁, ← h₂, coord_combo B _ _ _ hst, coord_combo B _ _ _ hst]
      simp [ht]
  -- the highest vertex in the triangle
  let Q := (Finset.Ico 3 m).filter fun j => ∀ l, 0 ≤ B.coord l (w j)
  obtain ⟨h, hh0, hh1, hQ, hq⟩ : ∃ h : ℝ, 0 ≤ h ∧ h < 1 ∧
      (∀ j, 3 ≤ j → j < m → (∀ l, 0 ≤ B.coord l (w j)) → B.coord 1 (w j) ≤ h) ∧
      (Q = ∅ ∧ h = 0 ∨ ∃ q ∈ Q, B.coord 1 (w q) = h) := by
    rcases Q.eq_empty_or_nonempty with hQ | hQ
    · refine ⟨0, le_rfl, zero_lt_one, fun j h₃ hj hT => ?_, .inl ⟨hQ, rfl⟩⟩
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h₃, hj⟩, hT⟩)
        (hQ ▸ Finset.notMem_empty j)
    · obtain ⟨q, hq, hmax⟩ := Q.exists_max_image (fun j => B.coord 1 (w j)) hQ
      obtain ⟨hqm, hqT⟩ := Finset.mem_filter.1 hq
      rw [Finset.mem_Ico] at hqm
      refine ⟨_, hqT 1, ?_, fun j h₃ hj hT => hmax j (Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨h₃, hj⟩, hT⟩), .inr ⟨q, hq, rfl⟩⟩
      by_contra hle
      push Not at hle
      have hsum := coord_sum B (w q)
      have e : w q = w 1 := by
        rw [← h₁, ← eq_sum_coord B (w q), show B.coord 0 (w q) = 0 by linarith [hqT 0, hqT 2],
          show B.coord 2 (w q) = 0 by linarith [hqT 0, hqT 2],
          show B.coord 1 (w q) = 1 by linarith [hqT 0, hqT 2]]
        simp
      have := hw.mod_eq_of_apply_eq e
      rw [Nat.mod_eq_of_lt hqm.2, Nat.mod_eq_of_lt (show 1 < m by omega)] at this
      omega
  have hcap : ∀ x, (∀ l, 0 ≤ B.coord l x) → 0 < B.coord 0 x → 0 < B.coord 2 x →
      (h < B.coord 1 x ∨ Q = ∅) → x ∉ J := by
    intro x hxT hx0 hx2 hx1 hxJ
    have hx02 : x ∉ chain w 0 2 := fun e => by
      rcases hside x e with ⟨e', -⟩ | ⟨e', -⟩
      exacts [hx0.ne' e', hx2.ne' e']
    obtain ⟨j, hj₃, hjm, hjT, hjx⟩ := hw.exists_vertex_of_mem hm B h₀ h₁ h₂ hxT
      ((hJ2.symm ▸ hxJ).resolve_left hx02) hx02
    rcases hx1 with hx1 | hx1
    · linarith [hQ j hj₃ hjm hjT]
    · exact Finset.notMem_empty j
        (hx1 ▸ Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hj₃, hjm⟩, hjT⟩)
  let U : Set ℂ := {x | 0 < B.coord 0 x ∧ 0 < B.coord 2 x ∧ h < B.coord 1 x}
  have hUconv : Convex ℝ U := by
    refine ((convex_Ioi (0 : ℝ)).affine_preimage (B.coord 0)).inter
      (((convex_Ioi (0 : ℝ)).affine_preimage (B.coord 2)).inter
        ((convex_Ioi h).affine_preimage (B.coord 1)))
  have hUJ : Disjoint U J := disjoint_left.2 fun x ⟨a, b, c⟩ hxJ =>
    hcap x (fun l => by fin_cases l; exacts [a.le, (hh0.trans c.le), b.le]) a b (.inl c) hxJ
  -- near the vertex `1` the inside is in `U`
  have hU : U ⊆ inside J := by
    have ha2 : B 1 ∉ chain w 2 m := fun e => by
      obtain ⟨l, hl, hlm, hel⟩ := mem_chain.1 e
      rw [h₁] at hel
      rcases hw.eq_or_of_mem_edge hel with e' | e' <;>
        rw [Nat.mod_eq_of_lt (show 1 < m by omega)] at e'
      · rw [Nat.mod_eq_of_lt hlm] at e'; omega
      · rcases Nat.lt_or_ge (l + 1) m with h | h
        · rw [Nat.mod_eq_of_lt h] at e'; omega
        · rw [show l + 1 = m by omega, Nat.mod_self] at e'; omega
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
      ((isCompact_chain (v := w) (i := 2) (j := m)).isClosed.isOpen_compl.mem_nhds ha2)
      ((isOpen_lt continuous_const (hcont 1)).mem_nhds
        (show h < B.coord 1 (B 1) by simpa using hh1)))
    obtain ⟨x, hxI, hxball⟩ : ∃ x ∈ inside J, x ∈ ball (B 1) δ := by
      have : B 1 ∈ closure (inside J) := by
        rw [hJc.closure_inside]
        exact .inr (h₁ ▸ hw.vertex_mem 1)
      obtain ⟨x, hx, hxd⟩ := Metric.mem_closure_iff.1 this δ hδ
      exact ⟨x, hx, by rwa [mem_ball, dist_comm]⟩
    by_cases hxU : 0 < B.coord 0 x ∧ 0 < B.coord 2 x
    · exact subset_inside_of_isPreconnected hUconv.isPreconnected hUJ
        (⟨hxU.1, hxU.2, (hball hxball).2⟩) hxI
    exfalso
    -- the sides of `U` near the vertex reach the half plane to the right
    let H : Fin 3 → Set ℂ := fun l => ball (B 1) δ ∩ {y | B.coord l y < 0}
    have hHconv : ∀ l, Convex ℝ (H l) := fun l =>
      (convex_ball _ _).inter ((convex_Iio (0 : ℝ)).affine_preimage (B.coord l))
    have hHJ : ∀ l, l = 0 ∨ l = 2 → Disjoint (H l) J := fun l hl =>
        disjoint_left.2 fun y hy hyJ => by
      rcases (hJ2.symm ▸ hyJ : y ∈ chain w 0 2 ∪ chain w 2 m) with e | e
      · have hy' : B.coord l y < 0 := hy.2
        rcases hside y e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rcases hl with rfl | rfl <;> linarith
      · exact (hball hy.1).1 e
    have hRconv : Convex ℝ {y : ℂ | (B 1).re < y.re} := convex_halfSpace_re_gt _
    have hR : {y : ℂ | (B 1).re < y.re} ⊆ outside J := by
      obtain ⟨r, hr⟩ := hJc.isCompact.isBounded.subset_closedBall (0 : ℂ)
      refine subset_outside_of_isPreconnected hRconv.isPreconnected
        (disjoint_left.2 fun y hy hyJ => absurd (hright y hyJ) (not_le.2 hy))
        (a := ((max r (B 1).re + 1 : ℝ) : ℂ))
        (by simp [(le_max_right r (B 1).re).trans_lt (lt_add_one _)])
        (compl_closedBall_subset_outside hr ?_)
      rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, not_le]
      exact ((le_max_left r _).trans_lt (lt_add_one _)).trans_le (le_abs_self _)
    set e : ℂ := (((δ / 2 : ℝ)) : ℂ)
    have hlin : ∀ l d, B.coord l (B 1 + d) = B.coord l (B 1) + (B.coord l).linear d := fun l d => by
      have := (B.coord l).map_vadd (B 1) d
      simp only [vadd_eq_add] at this
      rw [add_comm, this, add_comm]
    have heball : B 1 + e ∈ ball (B 1) δ := by
      simp [e, abs_of_pos hδ]; linarith
    obtain ⟨i₀, hi₀, hneg⟩ : ∃ i₀, (i₀ = 0 ∨ i₀ = 2) ∧ B.coord i₀ (B 1 + e) < 0 := by
      by_contra hno
      push Not at hno
      have hsum := coord_sum B (B 1 + e)
      have hre := congrArg Complex.re (eq_sum_coord B (B 1 + e))
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, e, Complex.ofReal_re] at hre
      rw [show B.coord 1 (B 1 + e) = 1 - B.coord 0 (B 1 + e) - B.coord 2 (B 1 + e) by linarith]
        at hre
      nlinarith [hno 0 (.inl rfl), hno 2 (.inr rfl),
        mul_le_mul_of_nonneg_left hB₀r (hno 0 (.inl rfl)),
        mul_le_mul_of_nonneg_left hB₂r (hno 2 (.inr rfl))]
    have hout₀ : H i₀ ⊆ outside J :=
      subset_outside_of_isPreconnected (hHconv i₀).isPreconnected (hHJ i₀ hi₀) ⟨heball, hneg⟩
        (hR (by simp [e, hδ]))
    obtain ⟨c, hc⟩ : ∃ c, c ∈ H 0 ∩ H 2 := by
      set d := (B 1 - B 0) + (B 1 - B 2)
      obtain ⟨t, ht, htd⟩ : ∃ t : ℝ, 0 < t ∧ ‖t • d‖ < δ := by
        refine ⟨δ / (2 * (‖d‖ + 1)), by positivity, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg d]
      have hd : ∀ l, l = 0 ∨ l = 2 → (B.coord l).linear d = -1 := fun l hl => by
        have hsub : ∀ p q : ℂ, (B.coord l).linear (p - q) = B.coord l p - B.coord l q :=
            fun p q => by
          simpa using (B.coord l).linearMap_vsub p q
        rw [map_add, hsub, hsub]
        rcases hl with rfl | rfl <;> simp [B.coord_apply]
      refine ⟨B 1 + t • d, ⟨by simpa using htd, ?_⟩, by simpa using htd, ?_⟩ <;>
        simp only [mem_ofPred_eq, hlin, map_smul, hd 0 (.inl rfl), hd 2 (.inr rfl)] <;>
          simp [B.coord_apply, ht]
    have hout : ∀ l, l = 0 ∨ l = 2 → H l ⊆ outside J := fun l hl => by
      have hcl : c ∈ H l := by rcases hl with rfl | rfl; exacts [hc.1, hc.2]
      have hci : c ∈ H i₀ := by rcases hi₀ with rfl | rfl; exacts [hc.1, hc.2]
      exact subset_outside_of_isPreconnected (hHconv l).isPreconnected (hHJ l hl) hcl (hout₀ hci)
    have hxout : x ∈ outside J := by
      by_cases h0 : B.coord 0 x < 0
      · exact hout 0 (.inl rfl) ⟨hxball, h0⟩
      by_cases h2 : B.coord 2 x < 0
      · exact hout 2 (.inr rfl) ⟨hxball, h2⟩
      exfalso
      push Not at h0 h2
      have hx1 : 0 ≤ B.coord 1 x := hh0.trans (hball hxball).2.le
      refine hxI.1 (hJ2 ▸ .inl (mem_chain.2 ?_))
      rcases not_and_or.1 hxU with h | h <;> push Not at h
      · exact ⟨1, by omega, by omega,
          h₁ ▸ h₂ ▸ mem_segment_of_coord_zero₀ B (le_antisymm h h0) hx1 h2⟩
      · exact ⟨0, by omega, by omega,
          h₀ ▸ h₁ ▸ mem_segment_of_coord_zero₂ B (le_antisymm h h2) h0 hx1⟩
    exact (disjoint_inside_outside J).le_bot ⟨hxI, hxout⟩
  rcases hq with ⟨hQe, hh⟩ | ⟨q, hqQ, hqh⟩
  · -- the side opposite to the extreme vertex
    refine ⟨0, 2, le_rfl, by omega, ?_⟩
    rw [zero_add, ← h₀, ← h₂]
    rintro x ⟨s, t, hs, ht, hst, rfl⟩
    have hc : B.coord 0 (s • B 0 + t • B 2) = s ∧ B.coord 1 (s • B 0 + t • B 2) = 0 ∧
        B.coord 2 (s • B 0 + t • B 2) = t := by
      simp only [coord_combo B _ _ _ hst]
      simp
    set x := s • B 0 + t • B 2
    have hxJ : x ∉ J := hcap x (fun l => by fin_cases l; exacts [hc.1 ▸ hs.le, hc.2.1.ge,
      hc.2.2 ▸ ht.le]) (hc.1 ▸ hs) (hc.2.2 ▸ ht) (.inr hQe)
    have hcl : x ∈ closure (inside J) := by
      refine closure_mono hU (Metric.mem_closure_iff.2 fun ε hε => ?_)
      obtain ⟨r, hr, hr1, hrd⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r * ‖B 1 - x‖ < ε := by
        refine ⟨min (1 / 2) (ε / (2 * (‖B 1 - x‖ + 1))), lt_min one_half_pos (by positivity),
          (min_le_left _ _).trans_lt one_half_lt_one, ?_⟩
        have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ)
          (ε / (2 * (‖B 1 - x‖ + 1)))) (norm_nonneg (B 1 - x))
        refine this.trans_lt ?_
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (B 1 - x)]
      refine ⟨(1 - r) • x + r • B 1, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [coord_combo B _ _ _ (sub_add_cancel 1 r), hc.1]; simp [B.coord_apply]; nlinarith
      · rw [coord_combo B _ _ _ (sub_add_cancel 1 r), hc.2.2]; simp [B.coord_apply]; nlinarith
      · rw [coord_combo B _ _ _ (sub_add_cancel 1 r), hc.2.1, hh]; simp [B.coord_apply, hr]
      · rw [dist_eq_norm, show x - ((1 - r) • x + r • B 1) = -(r • (B 1 - x)) by module, norm_neg,
          norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact hrd
    rw [hJc.closure_inside] at hcl
    exact hcl.resolve_right hxJ
  · -- the segment to the highest vertex
    obtain ⟨hqm, hqT⟩ := Finset.mem_filter.1 hqQ
    rw [Finset.mem_Ico] at hqm
    refine ⟨1, q - 1, by omega, by omega, ?_⟩
    rw [show 1 + (q - 1) = q by omega, ← h₁]
    have hnot : ∀ a, a ≤ 1 → w q ∉ segment ℝ (w a) (w (a + 1)) := fun a ha e => by
      rcases hw.eq_or_of_mem_edge e with e' | e' <;>
        rw [Nat.mod_eq_of_lt hqm.2, Nat.mod_eq_of_lt (by omega)] at e' <;> omega
    have hq0 : 0 < B.coord 0 (w q) := (hqT 0).lt_of_ne' fun e =>
      hnot 1 le_rfl (h₁ ▸ h₂ ▸ mem_segment_of_coord_zero₀ B e (hqT 1) (hqT 2))
    have hq2 : 0 < B.coord 2 (w q) := (hqT 2).lt_of_ne' fun e =>
      hnot 0 (by omega) (h₀ ▸ h₁ ▸ mem_segment_of_coord_zero₂ B e (hqT 0) (hqT 1))
    rintro x ⟨s, t, hs, ht, hst, rfl⟩
    refine hU ⟨?_, ?_, ?_⟩ <;> rw [coord_combo B _ _ _ hst]
    · simpa [B.coord_apply] using mul_pos ht hq0
    · simpa [B.coord_apply] using mul_pos ht hq2
    · rw [B.coord_apply_eq, hqh]; nlinarith

/-- **An ear**: three successive vertices whose triangle the polygon meets in two edges only. -/
theorem exists_ear (hm : 4 ≤ m) :
    ∃ (i : ℕ) (B : AffineBasis (Fin 3) ℝ ℂ), B 0 = v i ∧ B 1 = v (i + 1) ∧ B 2 = v (i + 2) ∧
      ∀ x ∈ chain v 0 m, (∀ l, 0 ≤ B.coord l x) → x ∈ chain v i (i + 2) := by
  classical
  have hex : ∃ k, ∃ i, 2 ≤ k ∧ k + 2 ≤ m ∧
      openSegment ℝ (v i) (v (i + k)) ⊆ inside (chain v 0 m) := by
    obtain ⟨i, k, h⟩ := hv.exists_diagonal hm
    exact ⟨k, i, h⟩
  obtain ⟨i, hk2, hkm, hd⟩ := Nat.find_spec hex
  have hmin : ∀ j k', 2 ≤ k' → k' + 2 ≤ m →
      openSegment ℝ (v j) (v (j + k')) ⊆ inside (chain v 0 m) → Nat.find hex ≤ k' :=
    fun j k' h₁ h₂ h => Nat.find_min' hex ⟨j, h₁, h₂, h⟩
  set k := Nat.find hex
  set w : ℕ → ℂ := fun l => v (i + l)
  have hw : IsSimple m w := hv.shift i
  have hchain : chain w 0 m = chain v 0 m := by rw [chain_shift]; exact hv.chain_period i
  have hdw : openSegment ℝ (w 0) (w k) ⊆ inside (chain w 0 m) := by rw [hchain]; exact hd
  have hcut : IsSimple (k + 1) (Plane.cutOff w k) :=
    hw.cutOff hk2 hkm (disjoint_left.2 fun x hx hxJ => (hdw hx).1 hxJ)
  have hins := hw.inside_cutOff_subset hk2 hkm hdw
  -- the fewest cut off are one
  obtain hk : k = 2 := by
    by_contra hne
    obtain ⟨j, k', h₁, h₂, h⟩ := hcut.exists_diagonal (show 4 ≤ k + 1 by omega)
    have hj : (j + k') % (k + 1) = (j % (k + 1) + k') % (k + 1) := (Nat.mod_add_mod j _ k').symm
    have hjlt := Nat.mod_lt j (show 0 < k + 1 by omega)
    replace h : openSegment ℝ (v (i + j % (k + 1))) (v (i + (j + k') % (k + 1))) ⊆
        inside (chain v 0 m) := hchain ▸ h.trans hins
    rw [hj] at h
    rcases Nat.lt_or_ge (j % (k + 1) + k') (k + 1) with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, ← add_assoc] at h
      have := hmin _ k' h₁ (by omega) h
      omega
    · rw [Nat.mod_eq_sub_mod hge,
        Nat.mod_eq_of_lt (show j % (k + 1) + k' - (k + 1) < k + 1 by omega), openSegment_symm,
        show i + j % (k + 1) =
          i + (j % (k + 1) + k' - (k + 1)) + (k + 1 - k') by omega] at h
      have := hmin _ (k + 1 - k') (by omega) (by omega) h
      omega
  rw [hk] at hcut hins hdw
  have hedge := fun l a (e : Plane.cutOff w 2 l ∈
      segment ℝ (Plane.cutOff w 2 a) (Plane.cutOff w 2 (a + 1))) => hcut.eq_or_of_mem_edge e
  obtain ⟨B, hB₀, hB₁, hB₂⟩ := exists_affineBasis (a := w 0) (b := w 1) (c := w 2)
    (fun h => by simpa using hedge 0 1 h)
    (fun h => by simpa using hedge 1 2 (segment_symm ℝ (w 0) (w 2) ▸ h))
    (fun h => by simpa using hedge 2 0 h)
  have hw2 : chain w 0 2 = segment ℝ (w 0) (w 1) ∪ segment ℝ (w 1) (w 2) := by
    rw [chain_succ (by omega), chain_succ le_rfl]
    simp [chain]
  refine ⟨i, B, hB₀, hB₁, hB₂, fun x hx hT => ?_⟩
  rw [show chain v i (i + 2) = chain w 0 2 by rw [chain_shift]; rfl]
  rw [← hchain] at hx
  by_contra hx02
  have hedges : ∀ y, y ∈ segment ℝ (w 0) (w 1) ∨ y ∈ segment ℝ (w 1) (w 2) → y ∈ chain w 0 2 :=
    fun y hy => hw2 ▸ hy
  have h0 : 0 < B.coord 0 x := (hT 0).lt_of_ne' fun e => hx02 (hedges x (.inr
    (hB₁ ▸ hB₂ ▸ mem_segment_of_coord_zero₀ B e (hT 1) (hT 2))))
  have h2 : 0 < B.coord 2 x := (hT 2).lt_of_ne' fun e => hx02 (hedges x (.inl
    (hB₀ ▸ hB₁ ▸ mem_segment_of_coord_zero₂ B e (hT 0) (hT 1))))
  rcases (hT 1).eq_or_lt with h1 | h1
  · refine (hdw ?_).1 hx
    rw [← hB₀, ← hB₂]
    exact ⟨_, _, h0, h2, by linarith [coord_sum B x], by simpa [← h1] using eq_sum_coord B x⟩
  · refine (hins ?_).1 hx
    rw [chain_cutOff, hw2, ← hB₀, ← hB₁, ← hB₂]
    exact mem_inside_triangle B fun l => by fin_cases l; exacts [h0, h1, h2]

end IsSimple

end LowDimensionalTopology.Tower.Plane
