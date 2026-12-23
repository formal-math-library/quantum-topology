import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.SplitEdge
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights

/-!
# Splitting an edge of embedded triangles

A new vertex placed inside an edge of embedded triangles splits the triangles at that edge into
embedded triangles, of a connected acyclic surface again.

## Main results

* `Canon.PLDisc.IsEmbedded.splitEdge`
* `Canon.PLDisc.IsEmbedded.edgePoint_ne`
* `Canon.PLDisc.exists_mem_splitEdge`
-/

namespace Canon.PLDisc

open Finset TriangleSurface

variable {α E : Type*} [DecidableEq α] [AddCommGroup E] [Module ℝ E] {T : Finset (Finset α)}
  {x : α → E} {a b w : α} {θ : ℝ}

/-- A point inside an edge is the place of no vertex. -/
theorem IsEmbedded.edgePoint_ne (h : IsEmbedded T x) (he : ({a, b} : Finset α) ∈ edges T)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {v : α} (hv : v ∈ vertices T) :
    x v ≠ (1 - θ) • x a + θ • x b := fun e => by
  obtain ⟨h2, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  obtain ⟨s, hs, hvs⟩ := TriangleSurface.mem_vertices.1 hv
  have hab : a ≠ b := fun h => by simp [h] at h2
  obtain ⟨hW, hWx⟩ := IsWeight.mono (x := x) (u := t) (w := Pi.single a (1 - θ) + Pi.single b θ)
    (t := {a, b}) ⟨fun u => by
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith [hθ.1, hθ.2], fun u hu => by
      simp only [mem_insert, mem_singleton, not_or] at hu
      simp [hu.1, hu.2], by simp [sum_pair hab, hab, hab.symm]⟩ het
  have := congrFun (h.weight_eq hs ht (IsWeight.single hvs) hW (by
    rw [hWx, sum_eq_single_of_mem v hvs fun u _ hu => by
      rw [Pi.single_eq_of_ne hu, zero_smul], sum_pair hab]
    simp [hab, hab.symm, e])) a
  rcases eq_or_ne a v with rfl | hav <;> simp [*] at this <;> linarith [hθ.1, hθ.2]

/-- A split embedded set of triangles is embedded. -/
theorem IsEmbedded.splitEdge (h : IsEmbedded T x) (hs : IsSplittable T a b w)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hx : x w = (1 - θ) • x a + θ • x b) :
    IsEmbedded (TriangleSurface.splitEdge T a b w) x := by
  obtain ⟨hwa, hwb⟩ := hs.ne_ends
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  let old : (α → ℝ) → α → ℝ := fun W => fun v =>
    (if v = w then 0 else W v) + W w * ((if v = a then 1 - θ else 0) + if v = b then θ else 0)
  have key : ∀ s ∈ TriangleSurface.splitEdge T a b w, ∀ W, IsWeight s W →
      ∃ t ∈ T, IsWeight t (old W) ∧ ∑ v ∈ t, old W v • x v = ∑ v ∈ s, W v • x v ∧
        W w = min (old W a / (1 - θ)) (old W b / θ) := by
    intro s hs' W hW
    obtain ⟨t, ht, hst⟩ := mem_splitEdge.1 hs'
    have hwt : w ∉ t := hs.notMem_of_mem ht
    obtain ⟨hsub, hends⟩ : s ⊆ insert w t ∧
        (W w = 0 ∧ (a ∉ t ∨ b ∉ t) ∨ a ∈ t ∧ b ∈ t ∧ (W a = 0 ∨ W b = 0)) := by
      rcases hst with ⟨hn, rfl⟩ | ⟨ha, hb, rfl | rfl⟩
      · exact ⟨subset_insert _ _, .inl ⟨hW.eq_zero w hwt, not_and_or.1 hn⟩⟩
      · exact ⟨insert_subset_insert _ (erase_subset _ _),
          .inr ⟨ha, hb, .inl (hW.eq_zero a (by simp [hwa.symm]))⟩⟩
      · exact ⟨insert_subset_insert _ (erase_subset _ _),
          .inr ⟨ha, hb, .inr (hW.eq_zero b (by simp [hwb.symm]))⟩⟩
    obtain ⟨hWu, hWx⟩ := hW.mono (x := x) hsub
    rw [sum_insert hwt] at hWx
    have hsum : W w + ∑ v ∈ t, W v = 1 := by rw [← sum_insert hwt]; exact hWu.sum_eq
    have hofft : ∀ v, v ∉ t → v ≠ w → W v = 0 := fun v hv hvw =>
      hWu.eq_zero v (by simp [hv, hvw])
    have hoff : W w ≠ 0 → a ∈ t ∧ b ∈ t := fun hw => by
      rcases hends with ⟨h0, -⟩ | ⟨ha, hb, -⟩
      exacts [absurd h0 hw, ⟨ha, hb⟩]
    refine ⟨t, ht, ⟨fun v => ?_, fun v hv => ?_, ?_⟩, ?_, ?_⟩
    · refine add_nonneg ?_ (mul_nonneg (hW.nonneg w) ?_)
      · split_ifs <;> simp [hW.nonneg]
      · split_ifs <;> linarith [hθ.1, hθ.2]
    · rcases eq_or_ne (W w) 0 with h0 | h0
      · by_cases hvw : v = w <;> simp [old, h0, hvw, hofft v hv]
      · obtain ⟨ha, hb⟩ := hoff h0
        have hva : v ≠ a := fun e => hv (e ▸ ha)
        have hvb : v ≠ b := fun e => hv (e ▸ hb)
        by_cases hvw : v = w <;> simp [old, hvw, hva, hvb, hwa, hwb, hofft v hv]
    · simp only [old, sum_add_distrib, ← mul_sum]
      rw [sum_congr rfl fun v hv => if_neg fun e : v = w => hwt (e ▸ hv)]
      rcases eq_or_ne (W w) 0 with h0 | h0
      · simpa [h0] using hsum
      · simp only [hoff h0, sum_ite_eq', if_true]; linear_combination hsum
    · rw [← hWx]
      have hcongr : ∀ v ∈ t, old W v • x v = W v • x v + ((if v = a then W w * (1 - θ) else 0) •
          x v + (if v = b then W w * θ else 0) • x v) := fun v hv => by
        rw [← add_smul, ← add_smul]
        simp [old, show v ≠ w from fun e => hwt (e ▸ hv), mul_add]
      rw [sum_congr rfl hcongr]
      simp only [sum_add_distrib, ite_smul, zero_smul, sum_ite_eq']
      rcases eq_or_ne (W w) 0 with h0 | h0
      · simp [h0]
      · simp only [hoff h0, if_true, hx, smul_add, smul_smul]
        abel
    · have ea : old W a = W a + W w * (1 - θ) := by simp [old, hwa.symm, hs.ne]
      have eb : old W b = W b + W w * θ := by simp [old, hwb.symm, hs.ne.symm]
      rcases hends with ⟨h0, h⟩ | ⟨-, -, h⟩
      · have := div_nonneg (hW.nonneg a) h1θ.le
        have := div_nonneg (hW.nonneg b) hθ.1.le
        rcases h with h | h
        · simp [hofft a h hwa.symm, *]
        · simp [hofft b h hwb.symm, *]
      · have ea' : old W a / (1 - θ) = W a / (1 - θ) + W w := by rw [ea]; field_simp
        have eb' : old W b / θ = W b / θ + W w := by
          rw [eb, add_div, mul_div_assoc, div_self hθ.1.ne', mul_one]
        have := div_nonneg (hW.nonneg a) h1θ.le
        have := div_nonneg (hW.nonneg b) hθ.1.le
        rw [ea', eb', min_add_add_right]
        rcases h with h | h <;> simp [*]
  refine .of_weight_eq hs.card_eq_three fun s hs' s' hs'' W W' hW hW' e => ?_
  obtain ⟨t, ht, hV, hVx, hVw⟩ := key s hs' W hW
  obtain ⟨t', ht', hV', hVx', hVw'⟩ := key s' hs'' W' hW'
  have heq := h.weight_eq ht ht' hV hV' (by rw [hVx, hVx', e])
  have hw : W w = W' w := by rw [hVw, hVw', heq]
  funext v
  rcases eq_or_ne v w with rfl | hvw
  · exact hw
  · simpa [old, hvw, hw] using congrFun heq v

/-- The split triangles cover what the triangle covered. -/
theorem exists_mem_splitEdge (hs : IsSplittable T a b w) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x w = (1 - θ) • x a + θ • x b) {t : Finset α} (ht : t ∈ T) {z : E}
    (hz : z ∈ convexHull ℝ (x '' (t : Set α))) :
    ∃ s ∈ TriangleSurface.splitEdge T a b w, z ∈ convexHull ℝ (x '' (s : Set α)) := by
  by_cases hab : a ∈ t ∧ b ∈ t
  swap
  · exact ⟨t, mem_splitEdge.2 ⟨t, ht, .inl ⟨hab, rfl⟩⟩, hz⟩
  obtain ⟨W, hW, rfl⟩ := exists_weight_of_mem_convexHull hz
  -- towards the end with the larger scaled mass
  have key : ∀ {a b : α} {θ : ℝ}, IsSplittable T a b w → θ ∈ Set.Ioo (0 : ℝ) 1 →
      x w = (1 - θ) • x a + θ • x b → a ∈ t ∧ b ∈ t → W a / (1 - θ) ≤ W b / θ →
      ∃ s ∈ TriangleSurface.splitEdge T a b w,
        ∑ v ∈ t, W v • x v ∈ convexHull ℝ (x '' (s : Set α)) := by
    intro a b θ hs hθ hx hab hle
    set μ := W a / (1 - θ)
    have hμ : 0 ≤ μ := div_nonneg (hW.nonneg a) (sub_nonneg.2 hθ.2.le)
    have hμa : μ * (1 - θ) = W a := div_mul_cancel₀ _ (sub_pos.2 hθ.2).ne'
    have hwt : w ∉ t := hs.notMem_of_mem ht
    have hb : b ∈ t.erase a := mem_erase.2 ⟨hs.ne.symm, hab.2⟩
    let W' : α → ℝ := fun v => if v = w then μ else if v = b then W b - θ * μ else
      if v = a then 0 else W v
    have hrest : ∀ v ∈ (t.erase a).erase b, W' v = W v := fun v hv => by
      simp only [mem_erase] at hv
      simp [W', hv.1, hv.2.1, show v ≠ w from fun e => hwt (e ▸ hv.2.2)]
    have hW'w : W' w = μ := if_pos rfl
    have hW'b : W' b = W b - θ * μ := by simp [W', hs.ne_ends.2.symm]
    have hsum : ∑ v ∈ insert w (t.erase a), W' v = 1 := by
      rw [sum_insert fun h => hwt (mem_of_mem_erase h), ← add_sum_erase _ _ hb,
        sum_congr rfl hrest, hW'w, hW'b, ← hW.sum_eq, ← add_sum_erase _ _ hab.1,
        ← add_sum_erase _ _ hb]
      linarith
    have hpt : ∑ v ∈ insert w (t.erase a), W' v • x v = ∑ v ∈ t, W v • x v := by
      rw [sum_insert fun h => hwt (mem_of_mem_erase h), ← add_sum_erase _ _ hb,
        sum_congr rfl fun v hv => by rw [hrest v hv], hW'w, hW'b, ← add_sum_erase _ _ hab.1,
        ← add_sum_erase _ _ hb, hx, ← hμa]
      module
    refine ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inl rfl⟩⟩, hpt ▸ ?_⟩
    refine (convex_convexHull ℝ _).sum_mem (fun v hv => ?_) hsum
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    simp only [W']
    split_ifs
    · exact hμ
    · rw [le_div_iff₀ hθ.1] at hle
      linarith
    · exact le_rfl
    · exact hW.nonneg v
  rcases le_total (W a / (1 - θ)) (W b / θ) with hle | hle
  · exact key hs hθ hx hab hle
  · obtain ⟨s, hs', hzs⟩ := key hs.symm (θ := 1 - θ) ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩
      (by rw [hx, sub_sub_cancel, add_comm]) hab.symm (by rwa [sub_sub_cancel])
    exact ⟨s, (splitEdge_comm (T := T) (a := a) (b := b) (w := w)) ▸ hs', hzs⟩

end Canon.PLDisc
