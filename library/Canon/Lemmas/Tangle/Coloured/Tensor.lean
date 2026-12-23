import Canon.Lemmas.Tangle.Coloured.Product

/-!
# Colourings of tensor products of tangles, and closed components of factors

* `TangleB.IsTensor.ptWord_eq`: the coloured word of a face of a tensor product is the coloured
  word of the left factor followed by that of the right factor.
* `TangleB.IsTensor.admits_iff`: the colours admitted by a tensor product are the
  concatenations of those admitted by its factors.
* `TangleB.IsProduct.circles_eq_zero`, `TangleB.IsTensor.circles_eq_zero`: the factors of a
  product, and of a tensor product, without closed components have no closed components.
-/

open Set

namespace TangleB

variable {a c : ℕ} {S : Type*}

/-- The first coordinate of a point of a tangle lies strictly between `0` and the width. -/
theorem fst_mem_Ioo_of_mem_carrier (T : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    p.1 ∈ Ioo (0 : ℝ) T.width := by
  obtain ⟨v, hv⟩ := T.mem_carrier_iff_exists.1 hp
  exact T.fst_mem_Ioo_of_mem_orientedCarrier hv

section Tensor

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- The coloured word of a face of a tensor product is the coloured word of the left factor
followed by that of the right factor, for the function moved to the left by the width of the
left factor. -/
theorem IsTensor.ptWord_eq (h : IsTensor T₁ T₂ T) (κ : ℝ × ℝ × ℝ → S) (top : Bool) :
    T.ptWord κ top =
      T₁.ptWord κ top ++ T₂.ptWord (fun p => κ (p + (T₁.width, 0, 0))) top := by
  obtain ⟨L₁, hs₁, hm₁, -⟩ := T₁.exists_list_faceWord_eq_map_snd top
  obtain ⟨L₂, hs₂, hm₂, -⟩ := T₂.exists_list_faceWord_eq_map_snd top
  have hz : (if top = true then T.height else 0) = 0 ∨
      (if top = true then T.height else 0) = T.height := by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hm : ∀ x s, (x, s) ∈ L₁ ++ L₂.map (fun p => (p.1 + T₁.width, p.2)) ↔
      ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0) := by
    intro x s
    rw [h.exists_arc_iff x hz (ite_zero_one_eq _), List.mem_append, hm₁, ← h.height_left]
    refine or_congr Iff.rfl ?_
    rw [h.height_right, ← hm₂]
    simp only [List.mem_map, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨x', s', hmem, rfl, rfl⟩
      simpa using hmem
    · intro hmem
      exact ⟨x - T₁.width, s, hmem, by ring, rfl⟩
  have hs : (L₁ ++ L₂.map (fun p => (p.1 + T₁.width, p.2))).Pairwise
      fun p q => p.1 < q.1 := by
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨hs₁, hs₂.imp fun hpq => by simpa using hpq, ?_⟩
    rintro ⟨x, s⟩ hp q hq
    obtain ⟨⟨x', s'⟩, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨i, e⟩ := (hm₁ x s).1 hp
    obtain ⟨i', e'⟩ := (hm₂ x' s').1 hq'
    have h1 := (T₁.arc_fst_mem_Ioo i (t := if s = top then 0 else 1) (by split_ifs <;> simp)).2
    have h2 := (T₂.arc_fst_mem_Ioo i' (t := if s' = top then 0 else 1)
      (by split_ifs <;> simp)).1
    rw [e] at h1
    rw [e'] at h2
    simp only at h1 h2 ⊢
    linarith
  rw [T.ptWord_eq_map κ top hs hm, T₁.ptWord_eq_map κ top hs₁ hm₁,
    T₂.ptWord_eq_map _ top hs₂ hm₂, List.map_append, List.map_map]
  congr 1
  · rw [h.height_left]
  · refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Prod.mk_add_mk, add_zero, h.height_right]

/-- A colouring of a tensor product restricts to a colouring of its left factor. -/
theorem IsTensor.isColouring_left (h : IsTensor T₁ T₂ T) {κ : ℝ × ℝ × ℝ → S}
    (hκ : T.IsColouring κ) : T₁.IsColouring κ := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  refine isColouring_of_continuousOn (hκ.continuousOn.mono ?_)
  rw [h.carrier_eq]
  exact subset_union_left

/-- A colouring of a tensor product, moved to the left by the width of the left factor, is a
colouring of its right factor. -/
theorem IsTensor.isColouring_right (h : IsTensor T₁ T₂ T) {κ : ℝ × ℝ × ℝ → S}
    (hκ : T.IsColouring κ) : T₂.IsColouring fun p => κ (p + (T₁.width, 0, 0)) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  refine isColouring_of_continuousOn
    (hκ.continuousOn.comp (continuous_add_const _).continuousOn fun p hp => ?_)
  rw [h.carrier_eq]
  exact Or.inr ⟨p, hp, rfl⟩

/-- Colourings of the two factors of a tensor product glue to a colouring of the product. -/
theorem IsTensor.exists_isColouring (h : IsTensor T₁ T₂ T) {κ₁ κ₂ : ℝ × ℝ × ℝ → S}
    (h₁ : T₁.IsColouring κ₁) (h₂ : T₂.IsColouring κ₂) :
    ∃ κ : ℝ × ℝ × ℝ → S, T.IsColouring κ ∧ (∀ p ∈ T₁.carrier, κ p = κ₁ p) ∧
      ∀ p ∈ T₂.carrier, κ (p + (T₁.width, 0, 0)) = κ₂ p := by
  classical
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ × ℝ × ℝ → S, κ = fun p =>
      if p ∈ T₁.carrier then κ₁ p else κ₂ (p - (T₁.width, 0, 0)) := ⟨_, rfl⟩
  have hk1 : ∀ p ∈ T₁.carrier, κ p = κ₁ p := by
    intro p hp
    rw [hκ]
    exact if_pos hp
  have hk2 : ∀ p ∈ T₂.carrier, κ (p + (T₁.width, 0, 0)) = κ₂ p := by
    intro p hp
    have hq : p + (T₁.width, 0, 0) ∉ T₁.carrier := by
      intro hq
      have h1 := (T₁.fst_mem_Ioo_of_mem_carrier hq).2
      have h2 := (T₂.fst_mem_Ioo_of_mem_carrier hp).1
      simp only [Prod.fst_add] at h1
      linarith
    rw [hκ]
    simp only [if_neg hq, add_sub_cancel_right]
  refine ⟨κ, isColouring_of_continuousOn ?_, hk1, hk2⟩
  rw [h.carrier_eq]
  refine ContinuousOn.union_of_isClosed (h₁.continuousOn.congr hk1) ?_
    T₁.isCompact_carrier.isClosed (T₂.isCompact_carrier.image (continuous_add_const _)).isClosed
  have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => κ₂ (q - (T₁.width, 0, 0)))
      ((fun p : ℝ × ℝ × ℝ => p + (T₁.width, 0, 0)) '' T₂.carrier) := by
    refine h₂.continuousOn.comp (continuous_sub_right _).continuousOn ?_
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp
  refine hc.congr ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [add_sub_cancel_right]
  exact hk2 p hp

/-- The colours admitted by a tensor product are the concatenations of those admitted by its
factors. -/
theorem IsTensor.admits_iff (h : IsTensor T₁ T₂ T) {α β : List S} :
    T.Admits α β ↔ ∃ α₁ α₂ β₁ β₂, α = α₁ ++ α₂ ∧ β = β₁ ++ β₂ ∧ T₁.Admits α₁ β₁ ∧
      T₂.Admits α₂ β₂ := by
  constructor
  · rintro ⟨κ, hκ, rfl, rfl⟩
    refine ⟨_, _, _, _, ?_, ?_, ⟨κ, h.isColouring_left hκ, rfl, rfl⟩,
      ⟨_, h.isColouring_right hκ, rfl, rfl⟩⟩
    · rw [h.ptWord_eq, List.map_append]
    · rw [h.ptWord_eq, List.map_append]
  · rintro ⟨α₁, α₂, β₁, β₂, rfl, rfl, ⟨κ₁, h₁, rfl, rfl⟩, ⟨κ₂, h₂, rfl, rfl⟩⟩
    obtain ⟨κ, hκ, hk1, hk2⟩ := h.exists_isColouring h₁ h₂
    refine ⟨κ, hκ, ?_, ?_⟩
    · rw [h.ptWord_eq, List.map_append, T₁.ptWord_congr hk1, T₂.ptWord_congr hk2]
    · rw [h.ptWord_eq, List.map_append, T₁.ptWord_congr hk1, T₂.ptWord_congr hk2]

end Tensor

/-! ### Closed components of the factors of a product -/

open Classical in
/-- The function that is `true` on one closed curve of a tangle and `false` elsewhere is a
colouring. -/
theorem isColouring_decide_mem_range_circle (T : TangleB a c) (j : Fin c) :
    T.IsColouring fun p => decide (p ∈ range (T.circle j)) := by
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∉ range (T.circle j) := by
    rintro i t ht ⟨t', e⟩
    exact T.arc_ne_circle i j t ht t' e.symm
  refine ⟨fun i t ht => ?_, fun j' t => ?_⟩
  · show decide (T.arc i t ∈ range (T.circle j)) = decide (T.arc i 0 ∈ range (T.circle j))
    rw [decide_eq_false (harc i t ht), decide_eq_false (harc i 0 (left_mem_Icc.2 zero_le_one))]
  · show decide (T.circle j' t ∈ range (T.circle j)) = decide (T.circle j' 0 ∈ range (T.circle j))
    by_cases hj : j' = j
    · subst hj
      rw [decide_eq_true (mem_range_self t), decide_eq_true (mem_range_self 0)]
    · have hne : ∀ s, T.circle j' s ∉ range (T.circle j) := by
        rintro s ⟨s', e⟩
        rw [← T.circle_fract j s', ← T.circle_fract j' s] at e
        exact hj (T.circle_injective j j' _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ e).1.symm
      rw [decide_eq_false (hne t), decide_eq_false (hne 0)]

section Circles

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}

/-- A colouring of a tangle without closed components whose colour at the initial point of every
arc is `false` is `false` on the tangle. -/
theorem IsColouring.eq_false_of_arc_zero {T : TangleB a 0} {κ : ℝ × ℝ × ℝ → Bool}
    (h : T.IsColouring κ) (h0 : ∀ i, κ (T.arc i 0) = false) : ∀ p ∈ T.carrier, κ p = false := by
  intro p hp
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rw [h.1 i t ht]
    exact h0 i
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- The factors of a product without closed components have no closed components. -/
theorem IsProduct.circles_eq_zero {T : TangleB a 0} (h : IsProduct T₁ T₂ T) :
    c₁ = 0 ∧ c₂ = 0 := by
  classical
  constructor
  · by_contra hc
    obtain ⟨j⟩ : Nonempty (Fin c₁) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
    have h₁ := T₁.isColouring_decide_mem_range_circle j
    have h₂ : T₂.IsColouring fun _ => false := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    have hend : ∀ q ∈ T₁.carrier, (q.2.2 = 0 ∨ q.2.2 = T₁.height) →
        decide (q ∈ range (T₁.circle j)) = false := by
      intro q hq hz
      refine decide_eq_false ?_
      rintro ⟨t, rfl⟩
      obtain ⟨i, e | e⟩ := T₁.exists_arc_eq_of_mem_carrier hq hz
      · exact T₁.arc_ne_circle i j 0 (left_mem_Icc.2 zero_le_one) t e
      · exact T₁.arc_ne_circle i j 1 (right_mem_Icc.2 zero_le_one) t e
    have hmid : (T₁.ptWord (fun p => decide (p ∈ range (T₁.circle j))) false).map Prod.fst =
        (T₂.ptWord (fun _ => false) true).map Prod.fst := by
      rw [← h.ptWord_mid (fun _ => false)]
      unfold ptWord
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      have hz := (T₁.endPoint_mem_endLines e).2.2.2
      exact hend _ (T₁.endPoint_mem_carrier' e) hz
    obtain ⟨κ, hκ, hk2, hk1⟩ := h.exists_isColouring h₁ h₂ hmid
    have h0 : ∀ i, κ (T.arc i 0) = false := by
      intro i
      have hmem := T.arc_mem_carrier i (left_mem_Icc.2 zero_le_one)
      rw [h.carrier_eq] at hmem
      rcases hmem with hmem | ⟨q, hq, e⟩
      · exact hk2 _ hmem
      · rw [← e, hk1 q hq]
        have hz := (T.arc_zero_mem i).2.2.2
        rw [← e] at hz
        simp only [Prod.snd_add, h.height_eq] at hz
        have hq0 := (T₁.snd_snd_mem_Icc_of_mem_carrier hq).1
        have hp2 := T₂.height_pos
        refine hend q hq (Or.inr ?_)
        rcases hz with hz | hz
        · linarith
        · linarith
    have hp : T₁.circle j 0 + (0, 0, T₂.height) ∈ T.carrier := by
      rw [h.carrier_eq]
      exact Or.inr ⟨_, T₁.circle_mem_carrier j 0, rfl⟩
    have e1 := hκ.eq_false_of_arc_zero h0 _ hp
    rw [hk1 _ (T₁.circle_mem_carrier j 0), decide_eq_true (mem_range_self 0)] at e1
    exact Bool.noConfusion e1
  · by_contra hc
    obtain ⟨j⟩ : Nonempty (Fin c₂) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
    have h₂ := T₂.isColouring_decide_mem_range_circle j
    have h₁ : T₁.IsColouring fun _ => false := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    have hend : ∀ q ∈ T₂.carrier, (q.2.2 = 0 ∨ q.2.2 = T₂.height) →
        decide (q ∈ range (T₂.circle j)) = false := by
      intro q hq hz
      refine decide_eq_false ?_
      rintro ⟨t, rfl⟩
      obtain ⟨i, e | e⟩ := T₂.exists_arc_eq_of_mem_carrier hq hz
      · exact T₂.arc_ne_circle i j 0 (left_mem_Icc.2 zero_le_one) t e
      · exact T₂.arc_ne_circle i j 1 (right_mem_Icc.2 zero_le_one) t e
    have hmid : (T₁.ptWord (fun _ => false) false).map Prod.fst =
        (T₂.ptWord (fun p => decide (p ∈ range (T₂.circle j))) true).map Prod.fst := by
      have e := h.ptWord_mid (fun _ : ℝ × ℝ × ℝ => false)
      rw [e]
      unfold ptWord
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      have hz := (T₂.endPoint_mem_endLines e).2.2.2
      exact (hend _ (T₂.endPoint_mem_carrier' e) hz).symm
    obtain ⟨κ, hκ, hk2, hk1⟩ := h.exists_isColouring h₁ h₂ hmid
    have h0 : ∀ i, κ (T.arc i 0) = false := by
      intro i
      have hmem := T.arc_mem_carrier i (left_mem_Icc.2 zero_le_one)
      rw [h.carrier_eq] at hmem
      rcases hmem with hmem | ⟨q, hq, e⟩
      · rw [hk2 _ hmem]
        have hz := (T.arc_zero_mem i).2.2.2
        have hq2 := (T₂.snd_snd_mem_Icc_of_mem_carrier hmem).2
        have hp1 := T₁.height_pos
        refine hend _ hmem (Or.inl ?_)
        rcases hz with hz | hz
        · exact hz
        · rw [h.height_eq] at hz
          linarith
      · rw [← e, hk1 q hq]
    have hp : T₂.circle j 0 ∈ T.carrier := by
      rw [h.carrier_eq]
      exact Or.inl (T₂.circle_mem_carrier j 0)
    have e1 := hκ.eq_false_of_arc_zero h0 _ hp
    rw [hk2 _ (T₂.circle_mem_carrier j 0), decide_eq_true (mem_range_self 0)] at e1
    exact Bool.noConfusion e1

/-- A closed curve of a tangle does not meet the top and the bottom faces. -/
theorem notMem_range_circle (T : TangleB a c) (j : Fin c) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ T.carrier) (hz : q.2.2 = 0 ∨ q.2.2 = T.height) : q ∉ range (T.circle j) := by
  rintro ⟨t, rfl⟩
  obtain ⟨i, e | e⟩ := T.exists_arc_eq_of_mem_carrier hq hz
  · exact T.arc_ne_circle i j 0 (left_mem_Icc.2 zero_le_one) t e
  · exact T.arc_ne_circle i j 1 (right_mem_Icc.2 zero_le_one) t e

/-- The factors of a tensor product without closed components have no closed components. -/
theorem IsTensor.circles_eq_zero {T : TangleB a 0} (h : IsTensor T₁ T₂ T) :
    c₁ = 0 ∧ c₂ = 0 := by
  classical
  constructor
  · by_contra hc
    obtain ⟨j⟩ : Nonempty (Fin c₁) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
    have h₁ := T₁.isColouring_decide_mem_range_circle j
    have h₂ : T₂.IsColouring fun _ => false := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨κ, hκ, hk1, hk2⟩ := h.exists_isColouring h₁ h₂
    have h0 : ∀ i, κ (T.arc i 0) = false := by
      intro i
      have hmem := T.arc_mem_carrier i (left_mem_Icc.2 zero_le_one)
      have hz := (T.arc_zero_mem i).2.2.2
      rw [h.carrier_eq] at hmem
      rcases hmem with hmem | ⟨q, hq, e⟩
      · rw [hk1 _ hmem]
        exact decide_eq_false (T₁.notMem_range_circle j hmem (h.height_left ▸ hz))
      · rw [← e, hk2 q hq]
    have hp : T₁.circle j 0 ∈ T.carrier := by
      rw [h.carrier_eq]
      exact Or.inl (T₁.circle_mem_carrier j 0)
    have e1 := hκ.eq_false_of_arc_zero h0 _ hp
    rw [hk1 _ (T₁.circle_mem_carrier j 0), decide_eq_true (mem_range_self 0)] at e1
    exact Bool.noConfusion e1
  · by_contra hc
    obtain ⟨j⟩ : Nonempty (Fin c₂) := ⟨⟨0, Nat.pos_of_ne_zero hc⟩⟩
    have h₂ := T₂.isColouring_decide_mem_range_circle j
    have h₁ : T₁.IsColouring fun _ => false := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
    obtain ⟨κ, hκ, hk1, hk2⟩ := h.exists_isColouring h₁ h₂
    have h0 : ∀ i, κ (T.arc i 0) = false := by
      intro i
      have hmem := T.arc_mem_carrier i (left_mem_Icc.2 zero_le_one)
      have hz := (T.arc_zero_mem i).2.2.2
      rw [h.carrier_eq] at hmem
      rcases hmem with hmem | ⟨q, hq, e⟩
      · rw [hk1 _ hmem]
      · rw [← e] at hz
        simp only [Prod.snd_add, add_zero] at hz
        rw [← e, hk2 q hq]
        exact decide_eq_false (T₂.notMem_range_circle j hq (h.height_right ▸ hz))
    have hp : T₂.circle j 0 + (T₁.width, 0, 0) ∈ T.carrier := by
      rw [h.carrier_eq]
      exact Or.inr ⟨_, T₂.circle_mem_carrier j 0, rfl⟩
    have e1 := hκ.eq_false_of_arc_zero h0 _ hp
    rw [hk2 _ (T₂.circle_mem_carrier j 0), decide_eq_true (mem_range_self 0)] at e1
    exact Bool.noConfusion e1

end Circles

end TangleB
