import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moving finitely many points of an interval

A smooth function with positive derivative, the identity outside an interval, carries one point of
the interval to another, and so any finite set of points to any other of the same size.
-/

noncomputable section

open Set Function Real Filter
open scoped ContDiff Topology

namespace Canon

/-- A point of an interval moves to another by a smooth increasing function that is the identity
outside it. -/
theorem exists_move_point {p q x y : ℝ} (hx : x ∈ Ioo p q) (hy : y ∈ Ioo p q) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, t ∉ Ioo p q → ψ t = t) ∧
      ψ x = y := by
  have hm : p < min x y := lt_min hx.1 hy.1
  have hM : max x y < q := max_lt hx.2 hy.2
  set β : ℝ → ℝ := fun t =>
    smoothTransition ((t - p) / (min x y - p)) * smoothTransition ((q - t) / (q - max x y))
  have hβ : ContDiff ℝ ∞ β :=
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hzero : ∀ t, t ∉ Ioo p q → β t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h <;> push Not at h
    · exact mul_eq_zero_of_left (smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _
    · exact mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hone : ∀ t ∈ Icc (min x y) (max x y), β t = 1 := fun t ht => by
    show _ * _ = _
    rw [smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [ht.1])),
      smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [ht.2])), one_mul]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn
    (hβ.continuous_deriv (n := ∞) (by simp)).continuousOn
  obtain ⟨k, hk⟩ := exists_nat_gt (|y - x| * |K|)
  have hk0 : 0 < k := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h, Nat.cast_zero] at hk
    exact absurd hk (not_lt.2 (by positivity))
  have hk0' : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  set f : ℝ → ℝ := fun t => t + (y - x) / k * β t
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.mul hβ)
  have hfd : ∀ t, 0 < deriv f t := fun t => by
    rw [show deriv f t = _ from ((hasDerivAt_id t).add
      (((hβ.differentiable (by simp)) t).hasDerivAt.const_mul _)).deriv]
    by_cases ht : t ∈ Icc p q
    · have h1 : |(y - x) / k * deriv β t| ≤ |y - x| / k * |K| := by
        rw [abs_mul, abs_div, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left ((hK t ht).trans (le_abs_self K)) (by positivity)
      have h2 : |y - x| / k * |K| < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one hk0']; exact hk
      linarith [(abs_le.1 h1).1]
    · have he : β =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with u hu
        exact hzero u fun h => hu (Ioo_subset_Icc_self h)
      rw [he.deriv_eq]
      simp
  suffices h : ∀ j ≤ k, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, t ∉ Ioo p q → ψ t = t) ∧ ψ x = x + j * ((y - x) / k) by
    obtain ⟨ψ, h1, h2, h3, h4⟩ := h k le_rfl
    exact ⟨ψ, h1, h2, h3, by rw [h4, mul_div_cancel₀ _ hk0'.ne', add_sub_cancel]⟩
  intro j
  induction j with
  | zero => exact fun _ => ⟨id, contDiff_id, fun t => by simp, fun t _ => rfl, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨ψ, h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨f ∘ ψ, hf.comp h1, fun t => ?_, fun t ht => ?_, ?_⟩
    · rw [((hf.differentiable (by simp) _).hasDerivAt.comp t
        (h1.differentiable (by simp) t).hasDerivAt).deriv]
      exact mul_pos (hfd _) (h2 t)
    · simp [f, h3 t ht, hzero t ht]
    · have hmem : x + j * ((y - x) / k) ∈ Icc (min x y) (max x y) := by
        have h01 : (j : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hk0').2 (Nat.cast_le.2 (Nat.le_of_succ_le hj))⟩
        rw [show x + j * ((y - x) / k) = x + (j / k : ℝ) • (y - x) by rw [smul_eq_mul]; ring,
          ← segment_eq_Icc min_le_max]
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_right h, segment_eq_image']
          exact ⟨_, h01, rfl⟩
        · rw [min_eq_right h, max_eq_left h, segment_symm, segment_eq_image']
          exact ⟨_, h01, rfl⟩
      show f (ψ x) = _
      rw [h4]
      simp only [f, hone _ hmem]
      push_cast
      ring

/-- A finite set of points of an interval moves onto another of the same size by a smooth
increasing function that is the identity outside the interval. -/
theorem exists_move_finset : ∀ (n : ℕ) {p q : ℝ} {T T' : Finset ℝ}, T.card = n →
    T'.card = n → (∀ t ∈ T, t ∈ Ioo p q) → (∀ t ∈ T', t ∈ Ioo p q) →
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, t ∉ Ioo p q → ψ t = t) ∧
      T.image ψ = T'
  | 0, p, q, T, T', hT, hT', _, _ => ⟨id, contDiff_id, fun t => by simp, fun t _ => rfl, by
      rw [Finset.card_eq_zero.1 hT, Finset.card_eq_zero.1 hT']; rfl⟩
  | n + 1, p, q, T, T', hT, hT', hpq, hpq' => by
    have ne : T.Nonempty := Finset.card_pos.1 (by omega)
    have ne' : T'.Nonempty := Finset.card_pos.1 (by omega)
    set x := T.max' ne
    set y := T'.max' ne'
    have hx : x ∈ T := T.max'_mem ne
    have hy : y ∈ T' := T'.max'_mem ne'
    have below : ∀ {S : Finset ℝ} (h : S.Nonempty), ∀ t ∈ S.erase (S.max' h), t < S.max' h :=
      fun h t ht => lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase ht))
        (Finset.ne_of_mem_erase ht)
    have aux : ∀ {S : Finset ℝ}, (∀ t ∈ S, t ∈ Ioo p q) →
        ∀ z ∈ Ioo p q, ∀ z' ∈ Ioo p q, (∀ t ∈ S, t < z ∧ t < z') →
        ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧ (∀ t, t ∉ Ioo p q → ψ t = t) ∧
          ψ z = z' ∧ ∀ t ∈ S, ψ t = t := by
      intro S hS z hz z' hz' hlt
      by_cases hne : S.Nonempty
      · have hm := hS _ (S.max'_mem hne)
        obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_move_point (p := S.max' hne) (q := q)
          ⟨(hlt _ (S.max'_mem hne)).1, hz.2⟩ ⟨(hlt _ (S.max'_mem hne)).2, hz'.2⟩
        exact ⟨ψ, h1, h2, fun t ht => h3 t fun h => ht ⟨hm.1.trans h.1, h.2⟩, h4,
          fun t ht => h3 t fun h => (S.le_max' t ht).not_gt h.1⟩
      · obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_move_point hz hz'
        exact ⟨ψ, h1, h2, h3, h4, fun t ht => absurd ⟨t, ht⟩ hne⟩
    have comp : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → (∀ t, 0 < deriv f t) →
        (∀ t, 0 < deriv g t) → ∀ t, 0 < deriv (f ∘ g) t := fun hf hg hf' hg' t => by
      rw [((hf.differentiable (by simp) _).hasDerivAt.comp t
        (hg.differentiable (by simp) t).hasDerivAt).deriv]
      exact mul_pos (hf' _) (hg' t)
    have hTe : (T.erase x).card = n := by rw [Finset.card_erase_of_mem hx, hT]; rfl
    have hTe' : (T'.erase y).card = n := by rw [Finset.card_erase_of_mem hy, hT']; rfl
    have himage : ∀ f : ℝ → ℝ, f x = y → (T.erase x).image f = T'.erase y → T.image f = T' :=
      fun f he hi => by
        rw [← Finset.insert_erase hx, Finset.image_insert, hi, he, Finset.insert_erase hy]
    rcases le_total x y with hxy | hxy
    · obtain ⟨ψ₂, b1, b2, b3, b4, b5⟩ := aux (S := T.erase x)
        (fun t ht => hpq t (Finset.mem_of_mem_erase ht)) x (hpq x hx) y (hpq' y hy)
        fun t ht => ⟨below ne t ht, (below ne t ht).trans_le hxy⟩
      obtain ⟨ψ₁, a1, a2, a3, a4⟩ := exists_move_finset n hTe hTe'
        (fun t ht => ⟨(hpq t (Finset.mem_of_mem_erase ht)).1, (below ne t ht).trans_le hxy⟩)
        fun t ht => ⟨(hpq' t (Finset.mem_of_mem_erase ht)).1, below ne' t ht⟩
      refine ⟨ψ₁ ∘ ψ₂, a1.comp b1, comp a1 b1 a2 b2, fun t ht => ?_, himage _ ?_ ?_⟩
      · rw [comp_apply, b3 t ht, a3 t fun h => ht ⟨h.1, h.2.trans (hpq' y hy).2⟩]
      · rw [comp_apply, b4, a3 y fun h => h.2.false]
      · rw [← Finset.image_image, Finset.image_congr (g := id) fun t ht => b5 t ht,
          Finset.image_id, a4]
    · obtain ⟨ψ₁, a1, a2, a3, a4⟩ := exists_move_finset n hTe hTe'
        (fun t ht => ⟨(hpq t (Finset.mem_of_mem_erase ht)).1, below ne t ht⟩)
        fun t ht => ⟨(hpq' t (Finset.mem_of_mem_erase ht)).1, (below ne' t ht).trans_le hxy⟩
      obtain ⟨ψ₂, b1, b2, b3, b4, b5⟩ := aux (S := T'.erase y)
        (fun t ht => hpq' t (Finset.mem_of_mem_erase ht)) x (hpq x hx) y (hpq' y hy)
        fun t ht => ⟨(below ne' t ht).trans_le hxy, below ne' t ht⟩
      refine ⟨ψ₂ ∘ ψ₁, b1.comp a1, comp b1 a1 b2 a2, fun t ht => ?_, himage _ ?_ ?_⟩
      · rw [comp_apply, a3 t fun h => ht ⟨h.1, h.2.trans (hpq x hx).2⟩, b3 t ht]
      · rw [comp_apply, a3 x fun h => h.2.false, b4]
      · rw [← Finset.image_image, a4, Finset.image_congr (g := id) fun t ht => b5 t ht,
          Finset.image_id]

/-- An increasing tuple of points of an interval moves onto another, point by point, by a smooth
increasing function that is the identity outside the interval. -/
theorem exists_move_tuple {n : ℕ} {p q : ℝ} {t w : Fin n → ℝ} (ht : StrictMono t)
    (hw : StrictMono w) (htm : ∀ i, t i ∈ Ioo p q) (hwm : ∀ i, w i ∈ Ioo p q) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, 0 < deriv ψ s) ∧ (∀ s, s ∉ Ioo p q → ψ s = s) ∧
      ∀ i, ψ (t i) = w i := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_move_finset n (p := p) (q := q)
    (T := Finset.univ.image t) (T' := Finset.univ.image w)
    (by simp [Finset.card_image_of_injective _ ht.injective])
    (by simp [Finset.card_image_of_injective _ hw.injective])
    (by simpa using htm) (by simpa using hwm)
  refine ⟨ψ, h1, h2, h3, fun i => ?_⟩
  have he : range (ψ ∘ t) = range w := by
    simpa [Finset.coe_image, ← range_comp] using congrArg (fun S : Finset ℝ => (S : Set ℝ)) h4
  exact congrFun ((((strictMono_of_deriv_pos h2).comp ht).range_inj hw).1 he) i

end Canon

end
