/-
Bits on the members of glued lists, carried along runs.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Patchwork

/-!
# Bits along runs

If the bits at the ends of a side differ as they do on every side with the same images, the bits
at a member and at the corner it goes to differ as they do at any member and corner over them.

## Main results

* `LowDimensionalTopology.Tower.Bundle.IsGluedLists.exists_xor_eq`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {W G N : Type*} {π : W → G} {l : N → List W} {P : Set G} {β : N → W → Bool}

/-- Along two paths with the same images the bits differ alike. -/
theorem xor_eq_of_paths {t t' : N}
    (hβ : ∀ a b a' b', s(a, b) ∈ cyclicSides (l t) → s(a', b') ∈ cyclicSides (l t') →
      π a = π a' → π b = π b' → xor (β t a) (β t b) = xor (β t' a') (β t' b')) :
    ∀ {A B : List W}, IsPath (l t) A → IsPath (l t') B → A.map π = B.map π →
      ∀ (i : ℕ) (hi : i < A.length) (hi' : i < B.length),
        xor (β t (A[0]'(by omega))) (β t A[i]) = xor (β t' (B[0]'(by omega))) (β t' B[i])
  | [], _, _, _, _, i, hi, _ => absurd hi (by simp)
  | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | a :: A, b :: B, hA, hB, he, 0, _, _ => by simp
  | [a], b :: B, _, _, _, i + 1, hi, _ => absurd hi (by simp)
  | a :: a₁ :: A, [b], _, _, he, _, _, _ => by simp at he
  | a :: a₁ :: A, b :: b₁ :: B, hA, hB, he, i + 1, hi, hi' => by
    simp only [List.map_cons, List.cons.injEq] at he
    have ih := xor_eq_of_paths hβ (A := a₁ :: A) (B := b₁ :: B)
      (hA.of_infix ⟨[a], [], by simp⟩) (hB.of_infix ⟨[b], [], by simp⟩) (by simp [he.2.1, he.2.2]) i
      (by simpa using hi) (by simpa using hi')
    have h1 := hβ a a₁ b b₁ (IsPath.side (A := []) hA) (IsPath.side (A := []) hB) he.1 he.2.1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at ih ⊢
    revert h1 ih
    cases β t a <;> cases β t a₁ <;> cases β t' b <;> cases β t' b₁ <;> simp

/-- A member off the near points is inside a run. -/
theorem IsGluedLists.exists_run_through (h : IsGluedLists π l P) {t : N} {w : W} (hw : w ∈ l t)
    (hQ : π w ∉ nearSet π l P) : ∃ a m b, IsRun π l P t a m b ∧ w ∈ m := by
  obtain ⟨u, v, huv⟩ := h.exists_path_through hw fun hP => hQ (.inl hP)
  obtain ⟨⟨c, d⟩, he, hwe⟩ := huv.side (A := []) (B := [v])
  obtain ⟨a, m, b, hr, hem⟩ := exists_run (π := π) (P := P) he (h.head_mem t)
  obtain ⟨hc, hd⟩ := fst_mem_of_mem_sidesFrom hem
  have hwL : w ∈ a :: (m ++ [b]) := by
    rcases Sym2.eq_iff.1 hwe with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [hd, hc]
  refine ⟨a, m, b, hr, ?_⟩
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwL
  rcases hwL with rfl | h' | rfl
  exacts [absurd hr.left_mem hQ, h', absurd hr.right_mem hQ]

/-- Places are weights. -/
theorem IsGluedLists.place_nonneg [DecidableEq W] [DecidableEq G] {pos : G → G → ℝ}
    {place : N → W → W → ℝ} (h : IsGluedLists π l P) (hp : IsPlacing π l P pos place) {t : N}
    {w : W} (hw : w ∈ l t) (u : W) : 0 ≤ place t w u := by
  by_cases hQ : π w ∈ nearSet π l P
  · rw [hp.place_near t w hQ, Pi.single_apply]; split_ifs <;> norm_num
  obtain ⟨a, m, b, hr, hwm⟩ := h.exists_run_through hw hQ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show w ∈ a :: (m ++ [b]) by simp [hwm])
  rw [hp.place_run t a m b hr i hi]
  simp only [endsWeight, Pi.add_apply, Pi.single_apply]
  have h1 : (i : ℝ) / (m.length + 1 : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (by simp at hi; omega : i ≤ m.length + 1)
  have h0 : (0 : ℝ) ≤ (i : ℝ) / (m.length + 1 : ℕ) := by positivity
  refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith

variable [Fintype W] [DecidableEq W] [Fintype G] [DecidableEq G] {pos : G → G → ℝ}
  {place : N → W → W → ℝ}

/-- **A member and a corner it goes to differ as the others over them.** -/
theorem IsGluedLists.exists_xor_eq (h : IsGluedLists π l P) (hp : IsPlacing π l P pos place)
    (hβ : ∀ t t' a b a' b', s(a, b) ∈ cyclicSides (l t) → s(a', b') ∈ cyclicSides (l t') →
      π a = π a' → π b = π b' → xor (β t a) (β t b) = xor (β t' a') (β t' b'))
    {t t' : N} {x x' : W → ℝ} (hx : x ∈ trianglesSpace (closedEdges (l t)))
    (hx' : x' ∈ trianglesSpace (closedEdges (l t')))
    (hxx' : pushWeights π x = pushWeights π x') {b b' : W}
    (hb : Fintype.linearCombination ℝ (place t) x b ≠ 0)
    (hb' : Fintype.linearCombination ℝ (place t') x' b' ≠ 0) (hbb' : π b = π b') :
    ∃ w w', x w ≠ 0 ∧ x' w' ≠ 0 ∧ π w = π w' ∧
      xor (β t w) (β t b) = xor (β t' w') (β t' b') := by
  have hmem : ∀ {t x}, x ∈ trianglesSpace (closedEdges (l t)) → ∀ {w : W}, x w ≠ 0 → w ∈ l t :=
    fun {t x} hx {w} hw => mem_list_of_edges hx hw
  have hmaps : ∀ {t x}, x ∈ trianglesSpace (closedEdges (l t)) →
      Fintype.linearCombination ℝ (place t) x ∈
        trianglesSpace (closedEdges (corners π l P t)) := fun {t x} hx =>
    (h.bijOn_place hp t).mapsTo hx
  have hcorner : ∀ {t x}, x ∈ trianglesSpace (closedEdges (l t)) → ∀ {c : W},
      Fintype.linearCombination ℝ (place t) x c ≠ 0 → c ∈ corners π l P t :=
      fun {t x} hx {c} hc => by
    obtain ⟨e, he, hxe⟩ := mem_trianglesSpace_closedEdges.1 (hmaps hx)
    obtain ⟨h1, h2⟩ := mem_of_mem_closedSides he
    by_contra hcl
    refine hc (hxe.2.2 c ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e' => hcl (e' ▸ h1), fun e' => hcl (e' ▸ h2)⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ w, x w * place t w b ≠ 0 by
      simpa [Fintype.linearCombination_apply] using hb)
  obtain ⟨hxw, hwb⟩ := mul_ne_zero_iff.1 hw
  have hnn : ∀ u, 0 ≤ x u := by
    obtain ⟨e, -, hxe⟩ := mem_trianglesSpace_closedEdges.1 hx
    exact hxe.1
  have hnn' : ∀ u, 0 ≤ x' u := by
    obtain ⟨e, -, hxe⟩ := mem_trianglesSpace_closedEdges.1 hx'
    exact hxe.1
  obtain ⟨w', hw', hxw'⟩ := exists_of_pushWeights_ne_zero π
    (hxx' ▸ pushWeights_ne_zero π hnn hxw)
  refine ⟨w, w', hxw, hxw', hw'.symm, ?_⟩
  have hwl := hmem hx hxw
  have hwl' := hmem hx' hxw'
  by_cases hQ : π w ∈ nearSet π l P
  · -- a corner goes to itself
    rw [hp.place_near t w hQ] at hwb
    obtain rfl : b = w := by by_contra hne; exact hwb (by simp [hne])
    suffices hwb' : b' = w' by subst hwb'; simp
    have hbc := hcorner hx' hb'
    have hwc : Fintype.linearCombination ℝ (place t') x' w' ≠ 0 := by
      rw [Fintype.linearCombination_apply, Finset.sum_apply]
      refine (Finset.sum_pos' (fun u _ => ?_) ⟨w', Finset.mem_univ _, ?_⟩).ne'
      · by_cases hu : x' u = 0
        · simp [hu]
        · exact mul_nonneg (hnn' u) (h.place_nonneg hp (hmem hx' hu) w')
      · rw [hp.place_near t' w' (by rw [hw']; exact hQ)]
        simpa using lt_of_le_of_ne (hnn' w') (Ne.symm hxw')
    obtain ⟨e, he, hxe⟩ := mem_trianglesSpace_closedEdges.1 (hmaps hx')
    have hside : ∀ c, Fintype.linearCombination ℝ (place t') x' c ≠ 0 → c = e.1 ∨ c = e.2 :=
      fun c hc => by
        by_contra hne
        exact hc (hxe.2.2 c (by simpa using hne))
    have hne := h.corners_ne (t := t') ⟨e, he, rfl⟩
    have heq : π b' = π w' := hbb'.symm.trans hw'.symm
    rcases hside b' hb' with rfl | rfl <;> rcases hside w' hwc with rfl | rfl
    exacts [rfl, absurd heq hne, absurd heq.symm hne, rfl]
  · -- inside a run
    have hQ' : π w' ∉ nearSet π l P := by rwa [hw']
    obtain ⟨a, m, c, hr, hwm⟩ := h.exists_run_through hwl hQ
    obtain ⟨a', m', c', hr', hwm'⟩ := h.exists_run_through hwl' hQ'
    have hbend : b = a ∨ b = c := by
      obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem
        (show w ∈ a :: (m ++ [c]) by simp [hwm])
      have hpl := hp.place_run t a m c hr i hi
      rw [hiw] at hpl
      rw [hpl] at hwb
      by_contra hne
      push Not at hne
      exact hwb (by simp [endsWeight, hne.1, hne.2])
    have hm : m ≠ [] := List.ne_nil_of_mem hwm
    obtain ⟨hPa, hPc⟩ := hr.notMem_ends hm
    have hbl' : b' ∈ l t' := (List.mem_filter.1 (hcorner hx' hb')).1
    -- turn the second run
    obtain ⟨a', m', c', hr', hwm', hsame⟩ : ∃ a' m' c', IsRun π l P t' a' m' c' ∧ w' ∈ m' ∧
        (a' :: (m' ++ [c'])).map π = (a :: (m ++ [c])).map π := by
      rcases h.mapRun_eq hr hr' hwm hwm' hw'.symm with e | e
      · exact ⟨a', m', c', hr', hwm', e⟩
      · refine ⟨c', m'.reverse, a', hr'.reverse, List.mem_reverse.2 hwm', ?_⟩
        rw [show c' :: (m'.reverse ++ [a']) = (a' :: (m' ++ [c'])).reverse by simp,
          List.map_reverse, e, List.reverse_reverse]
    have hlen : (a' :: (m' ++ [c'])).length = (a :: (m ++ [c])).length := by
      simpa using congrArg List.length hsame
    have hpaths := xor_eq_of_paths (β := β) (hβ t t') hr.path hr'.path hsame.symm
    have hends : ∀ (j : ℕ) (hj : j < (a :: (m ++ [c])).length),
        π (a :: (m ++ [c]))[j] = π b → π (a :: (m ++ [c]))[j] ∉ P →
          b = (a :: (m ++ [c]))[j] → b' = (a' :: (m' ++ [c']))[j]'(by omega) := by
      intro j hj _ hP hbj
      refine h.unique t' b' hbl' _ (hr'.path.mem (List.getElem_mem _)) ?_
        (by rw [← hbb', hbj]; exact hP)
      have := List.getElem_of_eq hsame (i := j) (by simp only [List.length_map]; omega)
      simp only [List.getElem_map] at this
      rw [this, ← hbb', hbj]
    obtain ⟨j, hj, hbj⟩ : ∃ (j : ℕ) (hj : j < (a :: (m ++ [c])).length),
        b = (a :: (m ++ [c]))[j] ∧ π (a :: (m ++ [c]))[j] ∉ P := by
      rcases hbend with rfl | rfl
      · exact ⟨0, by simp, rfl, hPa⟩
      · exact ⟨m.length + 1, by simp, by simp, by simpa using hPc⟩
    have hbj' := hends j hj (by rw [← hbj.1]) hbj.2 hbj.1
    obtain ⟨i, hi, hiw⟩ := List.getElem_of_mem (show w ∈ a :: (m ++ [c]) by simp [hwm])
    have hiw' : (a' :: (m' ++ [c']))[i]'(by omega) = w' := by
      refine (h.unique t' w' hwl' _ (hr'.path.mem (List.getElem_mem _)) ?_
        (fun hP => hQ' (.inl hP))).symm
      have := List.getElem_of_eq hsame (i := i) (by simp only [List.length_map]; omega)
      simp only [List.getElem_map] at this
      rw [this, hiw, hw']
    have e1 := hpaths i hi (by omega)
    have e2 := hpaths j hj (by omega)
    rw [hiw, hiw'] at e1
    rw [← hbj.1, ← hbj'] at e2
    have key : ∀ p q r s u v : Bool, xor p q = xor r s → xor p u = xor r v →
        xor q u = xor s v := by decide
    exact key _ _ _ _ _ _ e1 e2

end LowDimensionalTopology.Tower.Bundle
