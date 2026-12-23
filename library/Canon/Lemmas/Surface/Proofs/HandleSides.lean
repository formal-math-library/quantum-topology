import Canon.Lemmas.Surface.DualCurveComplement
import Canon.Lemmas.Surface.Proofs.ChainSides
import Canon.Surface.HandleCurves

/-!
# Where the meridians of handle curves cross the loops

The first meridian, the loops and the joining curves of handle curves form a chain. Each pair of
pants lies on one side of its joining curve, and all those of one row lie on the same side: so the
meridians of the first row cross every later loop in one of the two gaps between its neighbours in
the chain, and those of the second row in the other. With suitable parameters they cross it at the
first and at the third quarter.

## Main definitions

* `Surface.handleChain`: the chain.

## Main results

* `Surface.IsHandleCurves.isCurveChain`
* `Surface.IsHandleCurves.exists_quarters`
-/

open Set Topology
open scoped Manifold ContDiff

namespace Surface

variable {X : Type*} {n : ℕ}

/-- The chain of handle curves: the first meridian, then the loops and joining curves in turn. -/
def handleChain (a b : Fin (n + 1) → Set X) (c : Fin n → Set X) (i : ℕ) : Set X :=
  if i = 1 then a 0 else if i % 2 = 0 then b (Fin.ofNat (n + 1) (i / 2 - 1))
    else ⋃ h : (i - 3) / 2 < n, c ⟨(i - 3) / 2, h⟩

variable {a b e : Fin (n + 1) → Set X} {c : Fin n → Set X}

/-- The first member of the chain. -/
theorem handleChain_one : handleChain a b c 1 = a 0 := rfl

/-- The members with an even number. -/
theorem handleChain_loop (j : Fin (n + 1)) : handleChain a b c (2 * j + 2) = b j := by
  rw [handleChain, if_neg (by omega), if_pos (by omega),
    show (2 * (j : ℕ) + 2) / 2 - 1 = j by omega]
  exact congrArg b (Fin.ext (Nat.mod_eq_of_lt j.2))

/-- The later members with an odd number. -/
theorem handleChain_joint (j : Fin n) : handleChain a b c (2 * j + 3) = c j := by
  rw [handleChain, if_neg (by omega), if_neg (by omega)]
  simp

/-- The three kinds of members of the chain. -/
theorem handleChain_cases {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ 2 * (n + 1)) :
    i = 1 ∨ (∃ j : Fin (n + 1), i = 2 * j + 2) ∨ ∃ j : Fin n, i = 2 * j + 3 := by
  rcases hi.eq_or_lt with h | h
  · exact Or.inl h.symm
  rcases Nat.even_or_odd' i with ⟨k, hk | hk⟩
  · exact Or.inr (Or.inl ⟨⟨k - 1, by omega⟩, by simp only; omega⟩)
  · exact Or.inr (Or.inr ⟨⟨k - 1, by omega⟩, by simp only; omega⟩)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {a b e : Fin (n + 1) → Set S}
  {c : Fin n → Set S} {d : ℕ → Set S}

/-- Handle curves contain a chain of curves. -/
theorem IsHandleCurves.isCurveChain {X : Type*} [TopologicalSpace X]
    {a b e : Fin (n + 1) → Set X} {c : Fin n → Set X} (h : IsHandleCurves a b c e) :
    IsCurveChain fun i : Fin (2 * (n + 1)) => handleChain a b c (i + 1) where
  isSimpleClosedCurve i := by
    rcases handleChain_cases (n := n) (i := i + 1) (by omega) (by omega) with h1 | ⟨j, h1⟩ | ⟨j, h1⟩
    · simp only [h1]
      exact (h.isSimpleClosedCurve_ab 0).1
    · simp only [h1, handleChain_loop]
      exact (h.isSimpleClosedCurve_ab j).2
    · simp only [h1, handleChain_joint]
      exact h.isSimpleClosedCurve_c j
  crossOnce i k hik := by
    rcases handleChain_cases (n := n) (i := i + 1) (by omega) (by omega) with h1 | ⟨j, h1⟩ | ⟨j, h1⟩
    · have h2 := handleChain_loop (a := a) (b := b) (c := c) 0
      simp only [hik, h1]
      exact h2 ▸ h.crossOnce_ab 0
    · have h2 := handleChain_joint (a := a) (b := b) (c := c) ⟨j, by omega⟩
      simp only [hik, h1, handleChain_loop, h2]
      exact (h.crossOnce_cb ⟨j, _⟩).1.symm
    · have h2 := handleChain_loop (a := a) (b := b) (c := c) j.succ
      simp only [Fin.val_succ] at h2
      simp only [hik, h1, handleChain_joint, show 2 * (j : ℕ) + 3 + 1 = 2 * (j + 1) + 2 by ring, h2]
      exact (h.crossOnce_cb j).2
  disjoint i k hik := by
    rcases handleChain_cases (n := n) (i := k + 1) (by omega) (by omega) with h2 | ⟨l, h2⟩ | ⟨l, h2⟩
    · omega
    all_goals
      rcases handleChain_cases (n := n) (i := i + 1) (by omega) (by omega) with
        h1 | ⟨j, h1⟩ | ⟨j, h1⟩
      all_goals simp only [h1, h2, handleChain_loop, handleChain_joint, handleChain_one]
    · exact (h.disjoint_handles 0 l (by rintro rfl; simp at h2; omega)).2.1
    · exact (h.disjoint_handles j l (by rintro rfl; omega)).2.2.1
    · exact (h.disjoint_c j).2 l (by rintro rfl; simp at h2; omega)
        (by rintro rfl; simp at h2; omega)
    · exact ((h.disjoint_c l).1 0).1.symm
    · exact ((h.disjoint_c l).2 j (by rintro rfl; simp at h1; omega)
        (by rintro rfl; simp at h1; omega)).symm
    · exact h.disjoint_cc j l (by rintro rfl; omega)

/-- Where the meridians cross the loops when their pair of pants lies on the upper side of the
joining curve. -/
theorem IsHandleCurves.lt_of_side (h : IsHandleCurves a b c e)
    (hdb : ∀ j : Fin (n + 1), d (2 * j + 2) = b j) (hdc : ∀ j : Fin n, d (2 * j + 3) = c j)
    (P : ChainPlumbing o d (2 * (n + 1))) {s t : Fin (n + 1) → ℝ}
    (hs : ∀ j ≠ 0, s j ∈ Ioo (0 : ℝ) 1 ∧ a j ∩ b j = {P.strip (2 * j + 2) (s j)})
    (ht : ∀ j ≠ 0, t j ∈ Ioo (0 : ℝ) 1 ∧ e j ∩ b j = {P.strip (2 * j + 2) (t j)})
    (j : Fin n) {x : S}
    (hx : Disjoint (connectedComponentIn (a j.castSucc ∪ a j.succ ∪ c j)ᶜ x)
      ((⋃ i, a i ∪ e i) ∪ ⋃ i, c i))
    (hU : ∃ ε > 0, ∀ z : ℂ, 0 < z.im → z.im < ε →
      P.strip (2 * j + 3) z ∈ connectedComponentIn (a j.castSucc ∪ a j.succ ∪ c j)ᶜ x) :
    s j.succ < t j.succ ∧ ((j : ℕ) + 1 < n → s j.succ < 1 / 2) ∧
      ((j : ℕ) ≠ 0 → s j.castSucc < 1 / 2) := by
  set C := connectedComponentIn (a j.castSucc ∪ a j.succ ∪ c j)ᶜ x
  have hC : ∀ y ∈ C, (∀ i, y ∉ e i) ∧ ∀ i, y ∉ c i := fun y hy =>
    ⟨fun i h1 => disjoint_left.1 hx hy (Or.inl (mem_iUnion.2 ⟨i, Or.inr h1⟩)),
      fun i h1 => disjoint_left.1 hx hy (Or.inr (mem_iUnion.2 ⟨i, h1⟩))⟩
  have hint : ∀ k : ℤ, (0 : ℝ) < k → (k : ℝ) < 1 → False := fun k h1 h2 => by
    have h3 : (0 : ℤ) < k := by exact_mod_cast h1
    have h4 : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hjn := j.2
  have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
  have hcore : ∀ (i : Fin (n + 1)) (u : ℝ), P.strip (2 * i + 2) u ∈ b i := fun i u => by
    rw [← hdb i, ← P.range_core (2 * i + 2) (by omega) (by omega)]
    exact mem_range_self u
  -- along the next loop
  obtain ⟨⟨hs0, hs1⟩, hsa⟩ := hs _ hne
  obtain ⟨⟨ht0, ht1⟩, hte⟩ := ht _ hne
  have hnext : ∀ u ∈ Ioo 0 (s j.succ), P.strip (2 * j + 3 + 1) u ∈ C := by
    refine P.strip_succ_mem (by omega) (by omega) hU fun u hu => ?_
    rintro ((hy | hy) | hy)
    · exact disjoint_left.1 (h.disjoint_handles j.castSucc j.succ
        (Fin.castSucc_lt_succ (i := j)).ne).2.1 hy (hcore j.succ u)
    · rw [← hdb j.succ] at hsa
      obtain ⟨k, hk⟩ := (P.strip_mem_iff_of_inter (by omega) (by omega) hsa).1 hy
      exact hint (-k) (by push_cast; linarith [hu.2]) (by push_cast; linarith [hu.1])
    · rw [← hdc j] at hy
      obtain ⟨k, rfl⟩ := (P.strip_succ_mem_iff (by omega) (by omega)).1 hy
      exact hint k hu.1 (hu.2.trans hs1)
  have hsm : P.strip (2 * j.succ + 2) (s j.succ) ∈ a j.succ :=
    (hsa.symm ▸ mem_singleton _ : _ ∈ a j.succ ∩ b j.succ).1
  have htm : P.strip (2 * j.succ + 2) (t j.succ) ∈ e j.succ :=
    (hte.symm ▸ mem_singleton _ : _ ∈ e j.succ ∩ b j.succ).1
  refine ⟨lt_of_not_ge fun hle => ?_, fun hj => lt_of_not_ge fun hle => ?_,
    fun hj => lt_of_not_ge fun hle => ?_⟩
  · rcases hle.lt_or_eq with hlt | heq
    · exact (hC _ (hnext _ ⟨ht0, hlt⟩)).1 _ htm
    · exact disjoint_left.1 (h.disjoint_ae _ hne) hsm (heq ▸ htm)
  · have h1 : P.strip (2 * j.succ + 2) (1 / 2 : ℝ) ∈ c ⟨j + 1, hj⟩ := by
      rw [← hdc ⟨j + 1, hj⟩]
      exact (P.strip_mem_succ_iff (i := 2 * j.succ + 2) (by omega) (by simp; omega)).2 ⟨0, by simp⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact (hC _ (hnext _ ⟨by norm_num, hlt⟩)).2 _ h1
    · exact disjoint_left.1 ((h.disjoint_c _).1 _).1 h1 (heq ▸ hsm)
  · -- along the previous loop
    have hne' : j.castSucc ≠ 0 := fun h1 => hj (by simpa using congrArg Fin.val h1)
    obtain ⟨⟨hs0', hs1'⟩, hsa'⟩ := hs _ hne'
    have hsm' : P.strip (2 * j.castSucc + 2) (s j.castSucc) ∈ a j.castSucc :=
      (hsa'.symm ▸ mem_singleton _ : _ ∈ a j.castSucc ∩ b j.castSucc).1
    rcases hle.lt_or_eq with hlt | heq
    · have h1 := P.strip_pred_mem (i := 2 * j + 2) (by omega) (by omega) hU
        (v := s j.castSucc - 1) (fun u hu => ?_) 0 ⟨by linarith, by norm_num⟩
      · refine (hC _ h1).2 ⟨j - 1, by omega⟩ ?_
        rw [← hdc ⟨j - 1, by omega⟩]
        have h2 : 2 * (j : ℕ) + 2 = 2 * (j - 1) + 3 + 1 := by omega
        rw [h2]
        exact (P.strip_succ_mem_iff (by omega) (by omega)).2 ⟨0, by simp⟩
      · rintro ((hy | hy) | hy)
        · rw [← hdb j.castSucc] at hsa'
          obtain ⟨k, hk⟩ := (P.strip_mem_iff_of_inter (by simp) (by simp; omega) hsa').1 hy
          exact hint (k + 1) (by push_cast; linarith [hu.1]) (by push_cast; linarith [hu.2])
        · exact disjoint_left.1 (h.disjoint_handles j.succ j.castSucc
            (Fin.castSucc_lt_succ (i := j)).ne').2.1 hy (hcore j.castSucc u)
        · rw [← hdc j] at hy
          obtain ⟨k, rfl⟩ := (P.strip_mem_succ_iff (by omega) (by omega)).1 hy
          exact hint (k + 1) (by push_cast; linarith [hu.1]) (by push_cast; linarith [hu.2])
    · refine disjoint_left.1 ((h.disjoint_c j).1 j.castSucc).1 ?_ (heq ▸ hsm')
      rw [← hdc j]
      exact (P.strip_mem_succ_iff (i := 2 * j + 2) (by omega) (by omega)).2 ⟨0, by simp⟩

/-- The parameter of a crossing on the strips run backwards. -/
theorem ChainPlumbing.flip_crossing {m : ℕ} (P : ChainPlumbing o d m) {i : ℕ} {A B : Set S}
    {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1 ∧ A ∩ B = {P.strip i s}) :
    1 - s ∈ Ioo (0 : ℝ) 1 ∧ A ∩ B = {P.flip.strip i (1 - s : ℝ)} := by
  refine ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, ?_⟩
  rw [h.2, ChainPlumbing.flip_strip, ← P.periodic i s (-1)]
  congr 2
  push_cast
  ring

/-- Where the meridians cross the loops, as their pair of pants lies on one or the other side of the
joining curve. -/
theorem IsHandleCurves.lt_or_lt [T2Space S] [ConnectedSpace S] (hX : Canon.HasPlaneCharts S)
    (h : IsHandleCurves a b c e)
    (hdb : ∀ j : Fin (n + 1), d (2 * j + 2) = b j) (hdc : ∀ j : Fin n, d (2 * j + 3) = c j)
    (P : ChainPlumbing o d (2 * (n + 1))) {s t : Fin (n + 1) → ℝ}
    (hs : ∀ j ≠ 0, s j ∈ Ioo (0 : ℝ) 1 ∧ a j ∩ b j = {P.strip (2 * j + 2) (s j)})
    (ht : ∀ j ≠ 0, t j ∈ Ioo (0 : ℝ) 1 ∧ e j ∩ b j = {P.strip (2 * j + 2) (t j)})
    (j : Fin n) :
    (s j.succ < t j.succ ∧ ((j : ℕ) + 1 < n → s j.succ < 1 / 2) ∧
      ((j : ℕ) ≠ 0 → s j.castSucc < 1 / 2)) ∨
    (t j.succ < s j.succ ∧ ((j : ℕ) + 1 < n → 1 / 2 < s j.succ) ∧
      ((j : ℕ) ≠ 0 → 1 / 2 < s j.castSucc)) := by
  obtain ⟨x, hx, hxd⟩ := h.pants_a j
  rw [union_right_comm] at hx hxd
  have hcl : ∀ i, IsClosed (a i) := fun i => by
    obtain ⟨γ, hγ, h1⟩ := (h.isSimpleClosedCurve_ab i).1
    exact h1 ▸ (isCompact_range hγ.continuous).isClosed
  have hne := (Fin.castSucc_lt_succ (i := j)).ne
  have hM : IsPreconnected (a j.castSucc ∪ a j.succ)ᶜ :=
    isPreconnected_compl_union_of_crossOnce hX (hcl _) (isPreconnected_compl_of_crossOnce hX
      (h.isSimpleClosedCurve_ab _).1 (h.isSimpleClosedCurve_ab _).2 (h.crossOnce_ab _))
      (h.isSimpleClosedCurve_ab _).1 (h.isSimpleClosedCurve_ab _).2
      (h.disjoint_handles _ _ hne).1 (h.disjoint_handles _ _ hne).2.1.symm (h.crossOnce_ab _)
  have hj := hdc j
  have hside := P.exists_side hX (i := 2 * j + 3) (by omega) (by omega)
    ((hcl j.castSucc).union (hcl j.succ)) hM (by
      rw [hj]
      exact (((h.disjoint_c j).1 _).1).union_right ((h.disjoint_c j).1 _).1) (x := x) (by rwa [hj])
  rw [hj] at hside
  rcases hside with hU | hU
  · exact Or.inl (h.lt_of_side hdb hdc P hs ht j hxd hU)
  · obtain ⟨h1, h2, h3⟩ := h.lt_of_side hdb hdc P.flip (fun i hi => P.flip_crossing (hs i hi))
      (fun i hi => P.flip_crossing (ht i hi)) j hxd hU
    exact Or.inr ⟨by linarith, fun h4 => by linarith [h2 h4], fun h4 => by linarith [h3 h4]⟩

/-- The two sides of the handles may be exchanged. -/
theorem IsHandleCurves.swap {X : Type*} [TopologicalSpace X] {a b e : Fin (n + 1) → Set X}
    {c : Fin n → Set X} (h : IsHandleCurves a b c e) : IsHandleCurves e b c a where
  isOfType := h.isOfType
  isSimpleClosedCurve_ab j := ⟨h.isSimpleClosedCurve_e j, (h.isSimpleClosedCurve_ab j).2⟩
  isSimpleClosedCurve_c := h.isSimpleClosedCurve_c
  isSimpleClosedCurve_e j := (h.isSimpleClosedCurve_ab j).1
  e_zero := h.e_zero.symm
  crossOnce_ab := h.crossOnce_eb
  crossOnce_eb := h.crossOnce_ab
  crossOnce_cb := h.crossOnce_cb
  disjoint_handles j j' hj := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.disjoint_handles j j' hj
    exact ⟨h6, h5, h3, (h.disjoint_handles j' j hj.symm).2.2.2.1.symm, h2, h1⟩
  disjoint_ae j hj := (h.disjoint_ae j hj).symm
  disjoint_c j := ⟨fun j' => ((h.disjoint_c j).1 j').symm, (h.disjoint_c j).2⟩
  disjoint_cc := h.disjoint_cc
  pants_a := by simpa only [union_comm (e _) (a _)] using h.pants_e
  pants_e := by simpa only [union_comm (e _) (a _)] using h.pants_a

/-- A meridian of a later handle crosses its loop off the joining curve before it. -/
theorem IsHandleCurves.exists_crossing (h : IsHandleCurves a b c e)
    (hdb : ∀ j : Fin (n + 1), d (2 * j + 2) = b j) (hdc : ∀ j : Fin n, d (2 * j + 3) = c j)
    (P : ChainPlumbing o d (2 * (n + 1))) (j : Fin (n + 1)) (hj : j ≠ 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, a j ∩ b j = {P.strip (2 * j + 2) s} := by
  obtain ⟨p, hp⟩ := encard_eq_one.1 (h.crossOnce_ab j).encard_inter
  have hpab : p ∈ a j ∩ b j := hp.symm ▸ mem_singleton p
  obtain ⟨u, hu⟩ : p ∈ range fun x : ℝ => P.strip (2 * j + 2) x := by
    rw [P.range_core _ (by omega) (by omega), hdb]
    exact hpab.2
  have hu' : P.strip (2 * j + 2) (Int.fract u : ℝ) = p := by
    rw [← hu, ← P.periodic _ _ ⌊u⌋]
    congr 1
    exact_mod_cast Int.fract_add_floor u
  refine ⟨Int.fract u, ⟨(Int.fract_nonneg u).lt_of_ne fun h0 => ?_, Int.fract_lt_one u⟩, by
    rw [hu', hp]⟩
  have hj0 : (j : ℕ) ≠ 0 := fun h1 => hj (Fin.ext h1)
  refine disjoint_left.1 ((h.disjoint_c ⟨j - 1, by omega⟩).1 j).1 ?_ hpab.1
  rw [← hdc, ← hu', ← h0, show 2 * (j : ℕ) + 2 = 2 * (j - 1) + 3 + 1 by omega]
  exact (P.strip_succ_mem_iff (by omega) (by simp; omega)).2 ⟨0, by simp⟩

/-- On suitable strips the meridians of the first side cross the loops before those of the second
side, and the joining curves in between. -/
theorem IsHandleCurves.exists_sides [T2Space S] [ConnectedSpace S] (hX : Canon.HasPlaneCharts S)
    (h : IsHandleCurves a b c e) (hdb : ∀ j : Fin (n + 1), d (2 * j + 2) = b j)
    (hdc : ∀ j : Fin n, d (2 * j + 3) = c j) (P : ChainPlumbing o d (2 * (n + 1))) :
    ∃ (P : ChainPlumbing o d (2 * (n + 1))) (s t : Fin (n + 1) → ℝ), ∀ j ≠ 0,
      0 < s j ∧ s j < t j ∧ t j < 1 ∧ ((j : ℕ) < n → s j < 1 / 2 ∧ 1 / 2 < t j) ∧
      a j ∩ b j = {P.strip (2 * j + 2) (s j)} ∧ e j ∩ b j = {P.strip (2 * j + 2) (t j)} := by
  choose! s hs using h.exists_crossing hdb hdc P
  choose! t ht using h.swap.exists_crossing hdb hdc P
  have key : ∀ j : Fin n,
      (s j.succ < t j.succ ∧ ((j : ℕ) + 1 < n → s j.succ < 1 / 2 ∧ 1 / 2 < t j.succ) ∧
        ((j : ℕ) ≠ 0 → s j.castSucc < 1 / 2)) ∨
      (t j.succ < s j.succ ∧ ((j : ℕ) + 1 < n → t j.succ < 1 / 2 ∧ 1 / 2 < s j.succ) ∧
        ((j : ℕ) ≠ 0 → 1 / 2 < s j.castSucc)) := fun j => by
    rcases h.lt_or_lt hX hdb hdc P hs ht j with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases h.swap.lt_or_lt hX hdb hdc P ht hs j with ⟨h4, h5, -⟩ | ⟨h4, h5, -⟩
    · exact absurd h1 h4.not_gt
    · exact Or.inl ⟨h1, fun hj => ⟨h2 hj, h5 hj⟩, h3⟩
    · exact Or.inr ⟨h1, fun hj => ⟨h5 hj, h2 hj⟩, h3⟩
    · exact absurd h1 h4.not_gt
  have hstep : ∀ m (hm : m + 1 < n), s (Fin.succ ⟨m, by omega⟩) < t (Fin.succ ⟨m, by omega⟩) ↔
      s (Fin.succ ⟨m + 1, hm⟩) < t (Fin.succ ⟨m + 1, hm⟩) := fun m hm => by
    rcases key ⟨m, by omega⟩ with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
      rcases key ⟨m + 1, hm⟩ with ⟨h3, -, h4⟩ | ⟨h3, -, h4⟩
    · exact ⟨fun _ => h3, fun _ => h1⟩
    · exact absurd (h4 (Nat.succ_ne_zero m)) (h2 hm).1.not_gt
    · exact absurd (h4 (Nat.succ_ne_zero m)) (h2 hm).2.not_gt
    · exact ⟨fun h => absurd h h1.not_gt, fun h => absurd h h3.not_gt⟩
  have hall : ∀ m (hm : m < n), s (Fin.succ ⟨m, hm⟩) < t (Fin.succ ⟨m, hm⟩) ↔
      s (Fin.succ ⟨0, by omega⟩) < t (Fin.succ ⟨0, by omega⟩) := fun m => by
    induction m with
    | zero => exact fun _ => Iff.rfl
    | succ m ih => exact fun hm => (hstep m hm).symm.trans (ih (by omega))
  by_cases hQ : ∀ j : Fin n, s j.succ < t j.succ
  · refine ⟨P, s, t, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    refine ⟨(hs _ hj).1.1, hQ k, (ht _ hj).1.2, fun hk => ?_, (hs _ hj).2, (ht _ hj).2⟩
    rcases key k with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
    · exact h2 (by simpa using hk)
    · exact absurd (hQ k) h1.not_gt
  · push Not at hQ
    obtain ⟨l, hl⟩ := hQ
    refine ⟨P.flip, fun j => 1 - s j, fun j => 1 - t j, fun j hj => ?_⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hj
    have h1 := P.flip_crossing (hs _ hj)
    have h2 := P.flip_crossing (ht _ hj)
    have h3 : ¬ s k.succ < t k.succ := fun h3 =>
      hl.not_gt ((hall l l.2).2 ((hall k k.2).1 h3))
    rcases key k with ⟨h4, -, -⟩ | ⟨h4, h5, -⟩
    · exact absurd h4 h3
    · exact ⟨h1.1.1, by linarith, h2.1.2, fun hk => by
        obtain ⟨h6, h7⟩ := h5 (by simpa using hk)
        exact ⟨by linarith, by linarith⟩, h1.2, h2.2⟩

/-- On suitable strips the meridians cross the later loops at the first and the third quarter. -/
theorem IsHandleCurves.exists_quarters [T2Space S] [ConnectedSpace S]
    (hX : Canon.HasPlaneCharts S) (h : IsHandleCurves a b c e)
    (hdb : ∀ j : Fin (n + 1), d (2 * j + 2) = b j) (hdc : ∀ j : Fin n, d (2 * j + 3) = c j)
    (P : ChainPlumbing o d (2 * (n + 1))) :
    ∃ P : ChainPlumbing o d (2 * (n + 1)), ∀ j ≠ 0,
      a j ∩ b j = {P.strip (2 * j + 2) (1 / 4 : ℝ)} ∧
      e j ∩ b j = {P.strip (2 * j + 2) (3 / 4 : ℝ)} := by
  obtain ⟨P, s, t, hst⟩ := h.exists_sides hX hdb hdc P
  have hex : ∀ j : Fin (n + 1), ∃ ψ : ℝ → ℝ, Continuous ψ ∧ StrictMono ψ ∧
      (∀ x, ψ (x + 1) = ψ x + 1) ∧ (j ≠ 0 → ψ (1 / 4) = s j ∧ ψ (3 / 4) = t j) ∧
      ∃ δ > 0, (∀ x, |x| < δ → ψ x = x) ∧
        ((j : ℕ) < n → ∀ x, |x - 1 / 2| < δ → ψ x = x) := fun j => by
    by_cases hj : j = 0
    · exact ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun h => absurd hj h, 1, one_pos,
        fun _ _ => rfl, fun _ _ _ => rfl⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := hst j hj
      obtain ⟨ψ, h5, h6, h7, h8, h9, δ, hδ, h10, h11⟩ := exists_periodic_quarters h1 h2 h3
      exact ⟨ψ, h5, h6, h7, fun _ => ⟨h8, h9⟩, δ, hδ, h10, fun hn => h11 (h4 hn).1 (h4 hn).2⟩
  choose ψ hψ hm hp hq δ hδ h0 h1 using hex
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min δ
  let f : Fin (n + 1) → ℕ := fun j => 2 * j + 2
  have hf : Function.Injective f := fun i j hij => Fin.ext (by simp only [f] at hij; omega)
  have hΨ : ∀ {p : ℕ → (ℝ → ℝ) → Prop}, (∀ j, p (f j) (ψ j)) → (∀ i, p i id) →
      ∀ i, p i (Function.extend f ψ (fun _ => id) i) := fun h2 h3 i => by
    by_cases hi : ∃ j, f j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hf.extend_apply]
      exact h2 j
    · rw [Function.extend_apply' _ _ _ hi]
      exact h3 i
  obtain ⟨P', hP'⟩ := P.exists_reparam (ψ := Function.extend f ψ fun _ => id)
    (hΨ (p := fun _ φ => Continuous φ) hψ fun _ => continuous_id)
    (hΨ (p := fun _ φ => StrictMono φ) hm fun _ => strictMono_id)
    (hΨ (p := fun _ φ => ∀ x, φ (x + 1) = φ x + 1) hp fun _ _ => rfl) (hδ j₀)
    (hΨ (p := fun _ φ => ∀ x, |x| < δ j₀ → φ x = x)
      (fun j x hx => h0 j x (hx.trans_le (hj₀ j))) fun _ _ _ => rfl)
    (hΨ (p := fun i φ => i + 1 ≤ 2 * (n + 1) → ∀ x, |x - 1 / 2| < δ j₀ → φ x = x)
      (fun j hj x hx => h1 j (by simp only [f] at hj; omega) x (hx.trans_le (hj₀ j)))
      fun _ _ _ _ => rfl)
  refine ⟨P', fun j hj => ?_⟩
  obtain ⟨-, -, -, -, h2, h3⟩ := hst j hj
  rw [hP', hP', show Function.extend f ψ (fun _ => id) (2 * j + 2) = ψ j from
    hf.extend_apply _ _ j, (hq j hj).1, (hq j hj).2]
  exact ⟨h2, h3⟩

end Surface
