import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.IdealArc

/-!
# Homotopy of arcs with ends fixed among arcs free of marked points

Two paths between marked points are arc homotopic when a homotopy with fixed ends joins them
through paths whose interiors avoid the marked points. Parametrisations of one ideal arc, in
either direction, are arc homotopic to it.

## Main declarations

* `Canon.MarkedSurface.IsArcHomotopic`
* `Canon.IdealArc.exists_isArcHomotopic`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

namespace MarkedSurface

variable {S : MarkedSurface}

/-- A homotopy with fixed ends through paths whose interiors avoid the marked points. -/
def IsArcHomotopic (γ γ' : ℝ → S.carrier) : Prop :=
  ∃ H : ℝ × ℝ → S.carrier, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ' t) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = γ 0 ∧ H (s, 1) = γ 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∉ S.marked

namespace IsArcHomotopic

variable {γ γ' γ'' : ℝ → S.carrier}

protected lemma refl (hc : ContinuousOn γ (Icc 0 1)) (hm : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ S.marked) :
    IsArcHomotopic γ γ :=
  ⟨fun q => γ q.2, hc.comp continuous_snd.continuousOn fun _ hq => hq.2, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ t ht => hm t ht⟩

/-- Arc homotopic paths have the same ends. -/
lemma apply_zero_one (h : IsArcHomotopic γ γ') : γ' 0 = γ 0 ∧ γ' 1 = γ 1 := by
  obtain ⟨H, -, -, h₁, he, -⟩ := h
  obtain ⟨a, b⟩ := he 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨(h₁ 0 (left_mem_Icc.2 zero_le_one)).symm.trans a,
    (h₁ 1 (right_mem_Icc.2 zero_le_one)).symm.trans b⟩

protected lemma symm (h : IsArcHomotopic γ γ') : IsArcHomotopic γ' γ := by
  obtain ⟨e₀, e₁⟩ := h.apply_zero_one
  obtain ⟨H, hc, h₀, h₁, he, hm⟩ := h
  have hf : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 - s ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
  refine ⟨fun q => H (1 - q.1, q.2), hc.comp (by fun_prop) fun q hq => ⟨hf hq.1, hq.2⟩,
    fun t ht => ?_, fun t ht => ?_, fun s hs => ?_, fun s hs => hm _ (hf hs)⟩
  · simpa using h₁ t ht
  · simpa using h₀ t ht
  · simp only [e₀, e₁]
    exact he _ (hf hs)

protected lemma trans (h : IsArcHomotopic γ γ') (h' : IsArcHomotopic γ' γ'') :
    IsArcHomotopic γ γ'' := by
  obtain ⟨e₀, e₁⟩ := h.apply_zero_one
  obtain ⟨H, hc, h₀, h₁, he, hm⟩ := h
  obtain ⟨H', hc', h₀', h₁', he', hm'⟩ := h'
  set K : ℝ × ℝ → S.carrier := fun q =>
    if q.1 ≤ 1 / 2 then H (2 * q.1, q.2) else H' (2 * q.1 - 1, q.2) with hK
  have hl : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun hs hs' =>
    ⟨by linarith [hs.1], by linarith⟩
  have hr : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 :=
    fun hs hs' => ⟨by linarith, by linarith [hs.2]⟩
  have hKr : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 1 / 2 ≤ q.1 →
      K q = H' (2 * q.1 - 1, q.2) := fun q hq h2 => by
    rcases h2.eq_or_lt with e | e
    · rw [show K q = H (2 * q.1, q.2) from if_pos e.ge, ← e]
      norm_num
      rw [h₁ _ hq.2, h₀' _ hq.2]
    · exact if_neg e.not_ge
  refine ⟨K, ?_, fun t ht => ?_, fun t ht => ?_, fun s hs => ?_, fun s hs t ht => ?_⟩
  · rw [show Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 from
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm, union_prod,
      Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · exact (hc.comp (by fun_prop) fun q hq =>
        ⟨hl ⟨hq.1.1, hq.1.2.trans (by norm_num)⟩ hq.1.2, hq.2⟩).congr fun q hq => if_pos hq.1.2
    · exact (hc'.comp (by fun_prop) fun q hq =>
        ⟨hr ⟨le_trans (by norm_num) hq.1.1, hq.1.2⟩ hq.1.1, hq.2⟩).congr fun q hq =>
          hKr q ⟨⟨le_trans (by norm_num) hq.1.1, hq.1.2⟩, hq.2⟩ hq.1.1
  · rw [show K (0, t) = H (2 * 0, t) from if_pos (by norm_num), mul_zero]
    exact h₀ t ht
  · rw [hKr (1, t) ⟨right_mem_Icc.2 zero_le_one, ht⟩ (by norm_num)]
    norm_num
    exact h₁' t ht
  · simp only [hK]
    split_ifs with h2
    · exact he _ (hl hs h2)
    · obtain ⟨a, b⟩ := he' _ (hr hs (not_le.1 h2).le)
      exact ⟨a.trans e₀, b.trans e₁⟩
  · simp only [hK]
    split_ifs with h2
    · exact hm _ (hl hs h2) t ht
    · exact hm' _ (hr hs (not_le.1 h2).le) t ht

/-- Arc homotopic paths stay so when both are run backwards. -/
lemma reverse (h : IsArcHomotopic γ γ') :
    IsArcHomotopic (fun t => γ (1 - t)) fun t => γ' (1 - t) := by
  obtain ⟨H, hc, h₀, h₁, he, hm⟩ := h
  have hf : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  refine ⟨fun q => H (q.1, 1 - q.2), hc.comp (by fun_prop) fun q hq => ⟨hq.1, hf hq.2⟩,
    fun t ht => h₀ _ (hf ht), fun t ht => h₁ _ (hf ht), fun s hs => ?_,
    fun s hs t ht => hm s hs _ ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩⟩
  simpa using And.comm.1 (he s hs)

/-- Paths that agree on the unit interval may be exchanged. -/
lemma congr_left (h : IsArcHomotopic γ γ') (e : EqOn γ'' γ (Icc 0 1)) :
    IsArcHomotopic γ'' γ' := by
  obtain ⟨H, hc, h₀, h₁, he, hm⟩ := h
  refine ⟨H, hc, fun t ht => (h₀ t ht).trans (e ht).symm, h₁, fun s hs => ?_, hm⟩
  rw [e (left_mem_Icc.2 zero_le_one), e (right_mem_Icc.2 zero_le_one)]
  exact he s hs

/-- Paths that agree on the unit interval may be exchanged. -/
lemma congr_right (h : IsArcHomotopic γ γ') (e : EqOn γ'' γ' (Icc 0 1)) :
    IsArcHomotopic γ γ'' := (h.symm.congr_left e).symm

end IsArcHomotopic

end MarkedSurface

open MarkedSurface in
/-- A parametrisation of the open arc between marked points is arc homotopic to the arc in one of
its two directions. -/
theorem IdealArc.exists_isArcHomotopic {S : MarkedSurface} (a : IdealArc S) {σ : ℝ → S.carrier}
    (hσc : ContinuousOn σ (Icc 0 1)) (hσi : InjOn σ (Ioo 0 1))
    (he : σ '' Ioo 0 1 = a.inner) :
    ∃ b : Bool, IsArcHomotopic σ fun t => a.toFun (bif b then 1 - t else t) := by
  obtain ⟨g, hgc, hgm, hgI, -, hge, hgσ⟩ :=
    IdealArc.exists_reparam (M := (S.marked : Set S.carrier)) a.continuousOn a.injOn a.zero_mem
      a.one_mem hσc hσi (fun u hu => a.notMem_marked u hu) he.symm
  let b : Bool := decide (g 0 = 1)
  set m : ℝ → ℝ := fun t => bif b then 1 - t else t with hm
  have hg01 : g 0 = m 0 ∧ g 1 = m 1 := by
    rcases hge with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [m, b, e, e']
  have hmc : Continuous m := by cases hbv : b <;> simp [m, hbv] <;> fun_prop
  have hmI : MapsTo m (Icc 0 1) (Icc 0 1) ∧ MapsTo m (Ioo 0 1) (Ioo 0 1) := by
    constructor <;> intro t ht <;> cases hbv : b <;> simp [m, hbv, ht.1, ht.2]
  refine ⟨b, fun q => a.toFun ((1 - q.1) * g q.2 + q.1 * m q.2), ?_, fun t ht => ?_,
    fun t _ => ?_, fun s _ => ⟨?_, ?_⟩, fun s hs t ht => a.notMem_marked _ ?_⟩
  · refine a.continuousOn.comp ?_ fun q hq => (convex_Icc (0 : ℝ) 1) (hgm hq.2) (hmI.1 hq.2)
      (sub_nonneg.2 hq.1.2) hq.1.1 (sub_add_cancel 1 q.1)
    exact (ContinuousOn.mul (by fun_prop)
      (hgc.comp continuous_snd.continuousOn fun q hq => hq.2)).add (by fun_prop)
  · simpa using hgσ t ht
  · simp [hm]
  · show a.toFun ((1 - s) * g 0 + s * m 0) = σ 0
    rw [show (1 - s) * g 0 + s * m 0 = g 0 by rw [← hg01.1]; ring]
    exact hgσ 0 (left_mem_Icc.2 zero_le_one)
  · show a.toFun ((1 - s) * g 1 + s * m 1) = σ 1
    rw [show (1 - s) * g 1 + s * m 1 = g 1 by rw [← hg01.2]; ring]
    exact hgσ 1 (right_mem_Icc.2 zero_le_one)
  · exact (convex_Ioo (0 : ℝ) 1) (hgI ▸ mem_image_of_mem g ht) (hmI.2 ht)
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)

end Canon
