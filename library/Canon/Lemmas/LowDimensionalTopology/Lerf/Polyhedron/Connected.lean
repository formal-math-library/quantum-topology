/-
Tilings of connected sets are connected through their edges.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Tiling
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Wedge
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Adjacency in cone tilings

Cones of two families that share no edge can meet only in rays of single vectors, and a small ball
without such a ray is connected.  Hence the triangles of a tiling of a connected set of directions
are connected through their edges.

## Main results

* `LowDimensionalTopology.Polyhedron.isPreconnected_ball_diff_line`
* `LowDimensionalTopology.Polyhedron.IsConeTiling.eq_of_forall_adjacent`
-/

open Set Topology Metric

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- A ball of Euclidean 3-space without a line through the origin is connected. -/
theorem isPreconnected_ball_diff_line (u e : E3) (r : ℝ) :
    IsPreconnected (ball u r \ (Submodule.span ℝ {e} : Set E3)) := by
  classical
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  set L := Submodule.span ℝ ({e} : Set E3)
  set P : E3 → Submodule ℝ E3 := fun x => Submodule.span ℝ ({e, x} : Set E3)
  have hP : ∀ x, interior (P x : Set E3) = ∅ := fun x => by
    by_contra hne
    have htop : P x = ⊤ :=
      Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 hne)
    have h2 : Module.finrank ℝ (P x) ≤ 2 := by
      have h := finrank_span_finset_le_card (R := ℝ) ({e, x} : Finset E3)
      simp only [Finset.coe_insert, Finset.coe_singleton] at h
      exact h.trans Finset.card_le_two
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h2
    omega
  obtain ⟨z, hz, hzn⟩ : ∃ z ∈ ball u r, z ∉ (P x : Set E3) ∪ (P y : Set E3) := by
    by_contra hno
    push Not at hno
    have hint := interior_union_isClosed_of_interior_empty
      (s := (P x : Set E3)) (Submodule.closed_of_finiteDimensional _) (hP y)
    rw [hP x] at hint
    exact notMem_empty x (hint ▸ interior_maximal hno isOpen_ball hx.1)
  have hsub : ∀ p ∈ ball u r, p ∉ (L : Set E3) → z ∉ (P p : Set E3) →
      segment ℝ p z ⊆ ball u r \ (L : Set E3) := by
    intro p hp hpL hpz q hq
    refine ⟨(convex_ball u r).segment_subset hp hz hq, fun hqL => hpz ?_⟩
    obtain ⟨a, b, -, -, hab, rfl⟩ := hq
    have hLP : L ≤ P p := Submodule.span_mono (by simp)
    have hb : b ≠ 0 := by
      rintro rfl
      rw [add_zero] at hab
      rw [hab, one_smul, zero_smul, add_zero] at hqL
      exact hpL hqL
    have h1 := (P p).sub_mem (hLP hqL)
      ((P p).smul_mem a (Submodule.subset_span (by simp : p ∈ ({e, p} : Set E3))))
    rw [add_sub_cancel_left] at h1
    simpa [hb] using (P p).smul_mem b⁻¹ h1
  rw [mem_union, not_or] at hzn
  exact ⟨segment ℝ x z ∪ segment ℝ y z, union_subset (hsub x hx.1 hx.2 hzn.1)
    (hsub y hy.1 hy.2 hzn.2), Or.inl (left_mem_segment ℝ x z), Or.inr (left_mem_segment ℝ y z),
    (convex_segment x z).isPreconnected.union z (right_mem_segment ℝ x z)
      (right_mem_segment ℝ y z) (convex_segment y z).isPreconnected⟩

namespace IsConeTiling

variable {α : Type*} {v : α → E3} {Ω : Set E3} {T : Set (Finset α)}

/-- A connected set of tiled vectors in which cones of `S` and of the other triangles do not meet
does not meet both families. -/
theorem false_of_separated (h : IsConeTiling v Ω T) {S : Set (Finset α)} {W : Set E3}
    (hW : IsPreconnected W) (hWΩ : W ⊆ Ω)
    (hsep : ∀ p ∈ W, ∀ t ∈ S, t ∈ T → ∀ t' ∈ T, t' ∉ S → p ∈ coneHull v t → p ∉ coneHull v t')
    {p q : E3} (hp : p ∈ W) (hq : q ∈ W) {t t' : Finset α} (ht : t ∈ S) (htT : t ∈ T)
    (ht' : t' ∈ T) (ht'S : t' ∉ S) (hpt : p ∈ coneHull v t) (hqt : q ∈ coneHull v t') : False := by
  set O : (Finset α → Prop) → Set E3 := fun C =>
    {x | x ∈ Ω ∧ ∀ t ∈ T, x ∈ coneHull v t → C t}
  have hO : ∀ C, IsOpen (O C) := fun C => isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨U, hU, -, hUx⟩ := h.exists_nhds_coneHull hx.1
    filter_upwards [hU, h.isOpen.mem_nhds hx.1] with y hy hyΩ
    exact ⟨hyΩ, fun t ht hyt => hx.2 t ht (hUx t ht ⟨y, hyt, hy⟩)⟩
  obtain ⟨x, -, hx1, hx2⟩ := hW (O (· ∈ S)) (O (· ∉ S)) (hO _) (hO _) (fun x hx => by
      obtain ⟨t₀, ht₀, hxt⟩ := h.exists_mem_coneHull x (hWΩ hx)
      by_cases hS : t₀ ∈ S
      · refine Or.inl ⟨hWΩ hx, fun t₁ ht₁ hx₁ => ?_⟩
        by_contra hn
        exact hsep x hx t₀ hS ht₀ t₁ ht₁ hn hxt hx₁
      · refine Or.inr ⟨hWΩ hx, fun t₁ ht₁ hx₁ hn => ?_⟩
        exact hsep x hx t₁ hn ht₁ t₀ ht₀ hS hx₁ hxt)
    ⟨p, hp, hWΩ hp, fun t₁ ht₁ hp₁ => by
      by_contra hn
      exact hsep p hp t ht htT t₁ ht₁ hn hpt hp₁⟩
    ⟨q, hq, hWΩ hq, fun t₁ ht₁ hq₁ hn => hsep q hq t₁ hn ht₁ t' ht' ht'S hq₁ hqt⟩
  obtain ⟨t₀, ht₀, hxt⟩ := h.exists_mem_coneHull x hx1.1
  exact hx2.2 t₀ ht₀ hxt (hx1.2 t₀ ht₀ hxt)

/-- A nonzero vector common to the cones of two triangles with at most one common point lies on the
ray of that point. -/
theorem exists_eq_smul_of_mem_coneHull [DecidableEq α] (h : IsConeTiling v Ω T) {t t' : Finset α}
    (ht : t ∈ T) (ht' : t' ∈ T) (hcard : (t ∩ t').card < 2) {p : E3} (hp0 : p ≠ 0)
    (hp : p ∈ coneHull v t) (hp' : p ∈ coneHull v t') :
    ∃ a ∈ t ∩ t', ∃ c : ℝ, 0 < c ∧ p = c • v a := by
  obtain ⟨w, hw, rfl⟩ := hp
  obtain ⟨w', hw', he⟩ := hp'
  obtain ⟨a, ha, hwa⟩ : ∃ a ∈ t, 0 < w a := by
    by_contra hno
    push Not at hno
    exact hp0 (Finset.sum_eq_zero fun a ha => by
      rw [le_antisymm (hno a ha) (hw a ha), zero_smul])
  have hmem : ∀ b ∈ t, 0 < w b → b ∈ t ∩ t' := fun b hb hwb =>
    Finset.mem_inter.2 ⟨hb, (h.coord_eq t ht t' ht' w w' hw hw' he b hb hwb).1⟩
  refine ⟨a, hmem a ha hwa, w a, hwa, Finset.sum_eq_single_of_mem a ha fun b hb hba => ?_⟩
  rcases (hw b hb).eq_or_lt with h0 | h0
  · rw [← h0, zero_smul]
  · exact absurd (Finset.card_le_one.1 (by omega) b (hmem b hb h0) a (hmem a ha hwa)) hba

/-- **Connection through edges.**  In a tiling of a connected set a nonempty family of triangles
that contains each triangle with an edge in common with one of its members is everything. -/
theorem eq_of_forall_adjacent [DecidableEq α] (h : IsConeTiling v Ω T) (hΩ : IsPreconnected Ω)
    {S : Set (Finset α)} (hST : S ⊆ T) (hne : S.Nonempty)
    (hadj : ∀ t ∈ S, ∀ t' ∈ T, 2 ≤ (t ∩ t').card → t' ∈ S) : S = T := by
  refine hST.antisymm fun t₁ ht₁ => by_contra fun ht₁S => ?_
  have hcard : ∀ t ∈ S, ∀ t' ∈ T, t' ∉ S → (t ∩ t').card < 2 := fun t ht t' ht' hn =>
    not_le.1 fun hle => hn (hadj t ht t' ht' hle)
  have h0 : ∀ {p}, p ∈ Ω → p ≠ (0 : E3) := fun hp he => h.zero_notMem (he ▸ hp)
  have hpoint : ∀ u ∈ Ω, ∀ t ∈ S, t ∈ T → ∀ t' ∈ T, t' ∉ S →
      u ∈ coneHull v t → u ∉ coneHull v t' := by
    intro u hu t ht htT t' ht' ht'S hut hut'
    obtain ⟨a, ha, c, hc, rfl⟩ :=
      h.exists_eq_smul_of_mem_coneHull htT ht' (hcard t ht t' ht' ht'S) (h0 hu) hut hut'
    obtain ⟨U, hU, -, hUu⟩ := h.exists_nhds_coneHull hu
    obtain ⟨r, hr, hball⟩ :=
      Metric.mem_nhds_iff.1 (Filter.inter_mem hU (h.isOpen.mem_nhds hu))
    have hcommon : ∀ s ∈ T, c • v a ∈ coneHull v s → a ∈ s := fun s hs hus => by
      obtain ⟨w, hw, he⟩ := hus
      refine (h.coord_eq t htT s hs (fun x => if x = a then c else 0) w
        (fun x _ => ite_nonneg hc.le le_rfl) hw ?_ a (Finset.mem_inter.1 ha).1 (by simp [hc])).1
      rw [← he]
      simp [ite_smul, (Finset.mem_inter.1 ha).1]
    have hex : ∀ s ∈ T, a ∈ s → ∃ p ∈ ball (c • v a) r \ (Submodule.span ℝ {v a} : Set E3),
        p ∈ coneHull v s := by
      intro s hs has
      obtain ⟨b, hb⟩ : ∃ b, b ∈ s.erase a := (Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem has, h.card_eq s hs]; omega))
      obtain ⟨hba, hbs⟩ := Finset.mem_erase.1 hb
      have hb0 : 0 < ‖v b‖ := norm_pos_iff.2 (h.vec_ne_zero hs hbs)
      set ε := r / (2 * ‖v b‖)
      have hε : 0 < ε := by positivity
      have hsum : c • v a + ε • v b =
          ∑ x ∈ s, ((if x = a then c else 0) + (if x = b then ε else 0)) • v x := by
        simp [add_smul, Finset.sum_add_distrib, ite_smul, has, hbs]
      refine ⟨c • v a + ε • v b, ⟨?_, fun hmem => ?_⟩, _, fun x _ => ?_, hsum⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
        calc ε * ‖v b‖ = r / 2 := by simp only [ε]; field_simp
          _ < r := half_lt_self hr
      · obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hmem
        have hz : ∑ x ∈ s, (((if x = a then c else 0) + (if x = b then ε else 0)) -
            if x = a then k else 0) • v x = 0 := by
          rw [Finset.sum_congr rfl fun x _ => sub_smul _ _ (v x), Finset.sum_sub_distrib, ← hsum,
            ← hk]
          simp [ite_smul, has]
        have := linearIndepOn_finset_iff.1 (h.linearIndepOn s hs) _ hz b hbs
        simp [hba, hε.ne'] at this
      · exact add_nonneg (ite_nonneg hc.le le_rfl) (ite_nonneg hε.le le_rfl)
    obtain ⟨p, hp, hpt⟩ := hex t htT (Finset.mem_inter.1 ha).1
    obtain ⟨q, hq, hqt⟩ := hex t' ht' (Finset.mem_inter.1 ha).2
    refine h.false_of_separated (S := S) (isPreconnected_ball_diff_line _ (v a) r)
      (fun x hx => (hball hx.1).2) (fun x hx s hs hsT s' hs' hs'S hxs hxs' => ?_)
      hp hq ht htT ht' ht'S hpt hqt
    obtain ⟨b, hb, k, -, rfl⟩ := h.exists_eq_smul_of_mem_coneHull hsT hs'
      (hcard s hs s' hs' hs'S) (h0 (hball hx.1).2) hxs hxs'
    have hab : b = a := Finset.card_le_one.1 (by
        have := hcard s hs s' hs' hs'S
        omega) b hb a (Finset.mem_inter.2
      ⟨hcommon s hsT (hUu s hsT ⟨_, hxs, (hball hx.1).1⟩),
        hcommon s' hs' (hUu s' hs' ⟨_, hxs', (hball hx.1).1⟩)⟩)
    exact hx.2 (Submodule.mem_span_singleton.2 ⟨k, by rw [hab]⟩)
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨a₀, ha₀⟩ : t₀.Nonempty := Finset.card_pos.1 (by rw [h.card_eq t₀ (hST ht₀)]; omega)
  obtain ⟨a₁, ha₁⟩ : t₁.Nonempty := Finset.card_pos.1 (by rw [h.card_eq t₁ ht₁]; omega)
  exact h.false_of_separated hΩ Subset.rfl (fun u hu => hpoint u hu)
    (h.mem_of_mem_coneHull (hST ht₀) (vec_mem_coneHull v ha₀) (h.vec_ne_zero (hST ht₀) ha₀))
    (h.mem_of_mem_coneHull ht₁ (vec_mem_coneHull v ha₁) (h.vec_ne_zero ht₁ ha₁))
    ht₀ (hST ht₀) ht₁ ht₁S (vec_mem_coneHull v ha₀) (vec_mem_coneHull v ha₁)

end IsConeTiling

end LowDimensionalTopology.Polyhedron
