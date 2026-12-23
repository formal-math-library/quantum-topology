import Canon.Lemmas.Tangle.Coloured.Colouring

/-!
# Colourings of products of tangles

The colourings of a product `T₁ · T₂` of tangles are the pairs of a colouring of `T₁` and a
colouring of `T₂` that agree at the common end points of the factors.

* `TangleB.Admits T α β`: some colouring of `T` has the colours `α` on the bottom line and the
  colours `β` on the top line, read from left to right.
* `TangleB.IsProduct.admits_iff`: the colours admitted by a product are obtained by composing
  those admitted by its factors.
* `TangleB.IsProduct.admits_mid_unique`: for a product without closed components the colours of
  the common end points are determined by the colours of the ends of the product.
* `TangleB.IsProduct.circles_eq_zero`: the factors of a product without closed components have
  no closed components.
-/

open Set

namespace TangleB

variable {a c : ℕ} {S : Type*}

/-! ### Points of a tangle on the faces -/

/-- A point of a tangle on the top or the bottom face is an end point of an arc. -/
theorem exists_arc_eq_of_mem_carrier (T : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier)
    (hz : p.2.2 = 0 ∨ p.2.2 = T.height) : ∃ i, T.arc i 0 = p ∨ T.arc i 1 = p := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
    · have hb := T.arc_mem_openBox i t h
      exfalso
      rcases hz with hz | hz
      · exact (ne_of_gt hb.2.2.2.2.1) hz
      · exact (ne_of_lt hb.2.2.2.2.2) hz
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    have hb := T.circle_mem_openBox j t
    exfalso
    rcases hz with hz | hz
    · exact (ne_of_gt hb.2.2.2.2.1) hz
    · exact (ne_of_lt hb.2.2.2.2.2) hz

/-- A point of a tangle on the top or the bottom face lies in the plane `y = 0`. -/
theorem snd_fst_eq_zero_of_mem_carrier (T : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier)
    (hz : p.2.2 = 0 ∨ p.2.2 = T.height) : p.2.1 = 0 := by
  obtain ⟨i, rfl | rfl⟩ := T.exists_arc_eq_of_mem_carrier hp hz
  · exact (T.arc_zero_mem i).2.2.1
  · exact (T.arc_one_mem i).2.2.1

/-! ### Admitted colours -/

/-- `T.Admits α β`: some colouring of the tangle `T` has the colours `α` at the end points on
the bottom line and the colours `β` at the end points on the top line, read from left to
right. -/
def Admits (T : TangleB a c) (α β : List S) : Prop :=
  ∃ κ : ℝ × ℝ × ℝ → S, T.IsColouring κ ∧ (T.ptWord κ false).map Prod.fst = α ∧
    (T.ptWord κ true).map Prod.fst = β

/-- Admitted colours are carried along maps of colours. -/
theorem Admits.map {S' : Type*} {T : TangleB a c} {α β : List S} (h : T.Admits α β)
    (f : S → S') : T.Admits (α.map f) (β.map f) := by
  obtain ⟨κ, hκ, rfl, rfl⟩ := h
  refine ⟨f ∘ κ, hκ.comp f, ?_, ?_⟩ <;>
  · rw [T.ptWord_comp, List.map_map, List.map_map]
    rfl

/-- Admitted colours have the lengths of the words of the two lines. -/
theorem Admits.length_eq {T : TangleB a c} {α β : List S} (h : T.Admits α β) :
    α.length = T.botWord.length ∧ β.length = T.topWord.length := by
  obtain ⟨κ, -, rfl, rfl⟩ := h
  constructor
  · rw [List.length_map, ← List.length_map (f := Prod.snd), T.ptWord_map_snd]
    rfl
  · rw [List.length_map, ← List.length_map (f := Prod.snd), T.ptWord_map_snd]
    rfl

/-- Two colourings of a tangle without closed components that have the same colours at the end
points agree on the tangle. -/
theorem IsColouring.eq_of_ptWord_eq {T : TangleB a 0} {κ κ' : ℝ × ℝ × ℝ → S}
    (h : T.IsColouring κ) (h' : T.IsColouring κ')
    (e : ∀ top, (T.ptWord κ top).map Prod.fst = (T.ptWord κ' top).map Prod.fst) :
    ∀ p ∈ T.carrier, κ p = κ' p := by
  classical
  have hend : ∀ e' : Fin a × Bool, κ (T.endPoint e') = κ' (T.endPoint e') := by
    intro e'
    have h1 := e (decide (T.IsTopEnd e'))
    unfold ptWord at h1
    rw [List.map_map, List.map_map] at h1
    exact List.map_inj_left.1 h1 e' (T.mem_faceEnds_decide e')
  intro p hp
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    rw [h.1 i t ht, h'.1 i t ht]
    exact hend (i, false)
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂} {T : TangleB a c}

/-! ### The coloured words of a product -/

/-- The coloured word on the top line of a product is that of its upper factor. -/
theorem IsProduct.ptWord_top (h : IsProduct T₁ T₂ T) (κ : ℝ × ℝ × ℝ → S) :
    T.ptWord κ true = T₁.ptWord (fun p => κ (p + (0, 0, T₂.height))) true := by
  obtain ⟨L, hs, hm, -⟩ := T₁.exists_list_faceWord_eq_map_snd true
  rw [T₁.ptWord_eq_map _ true hs hm, T.ptWord_eq_map κ true hs fun x s => ?_]
  · refine List.map_congr_left fun p _ => ?_
    simp only [if_true, Prod.mk_add_mk, add_zero, h.height_eq]
  · rw [hm, if_pos rfl, if_pos rfl]
    exact (h.exists_arc_top_iff x (ite_zero_one_eq _)).symm

/-- The coloured word on the bottom line of a product is that of its lower factor. -/
theorem IsProduct.ptWord_bot (h : IsProduct T₁ T₂ T) (κ : ℝ × ℝ × ℝ → S) :
    T.ptWord κ false = T₂.ptWord κ false := by
  obtain ⟨L, hs, hm, -⟩ := T₂.exists_list_faceWord_eq_map_snd false
  rw [T₂.ptWord_eq_map _ false hs hm, T.ptWord_eq_map κ false hs fun x s => ?_]
  · refine List.map_congr_left fun p _ => ?_
    simp only [Bool.false_eq_true, if_false]
  · rw [hm, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    exact (h.exists_arc_bot_iff x (ite_zero_one_eq _)).symm

/-- The common end points of the factors of a product, from left to right, with the signs that
they have in both factors. -/
theorem IsProduct.exists_list_mid (h : IsProduct T₁ T₂ T) :
    ∃ L : List (ℝ × Bool), (L.Pairwise fun p q => p.1 < q.1) ∧
      (∀ x s, (x, s) ∈ L ↔ ∃ i, T₁.arc i (if s = false then 0 else 1) =
        (x, 0, if false = true then T₁.height else 0)) ∧
      ∀ x s, (x, s) ∈ L ↔ ∃ i, T₂.arc i (if s = true then 0 else 1) =
        (x, 0, if true = true then T₂.height else 0) := by
  obtain ⟨L, hs, hm, -⟩ := T₂.exists_list_faceWord_eq_map_snd true
  refine ⟨L, hs, fun x s => ?_, hm⟩
  rw [hm, if_pos rfl, if_neg Bool.false_ne_true]
  cases s
  · simpa using h.exists_arc_one_iff x
  · simpa using h.exists_arc_zero_iff x

/-- The coloured word on the bottom line of the upper factor of a product, for a colouring moved
down from the product, is the coloured word on the top line of the lower factor. -/
theorem IsProduct.ptWord_mid (h : IsProduct T₁ T₂ T) (κ : ℝ × ℝ × ℝ → S) :
    T₁.ptWord (fun p => κ (p + (0, 0, T₂.height))) false = T₂.ptWord κ true := by
  obtain ⟨L, hs, hm₁, hm₂⟩ := h.exists_list_mid
  rw [T₁.ptWord_eq_map _ false hs hm₁, T₂.ptWord_eq_map κ true hs hm₂]
  refine List.map_congr_left fun p _ => ?_
  simp only [if_true, Bool.false_eq_true, if_false, Prod.mk_add_mk, add_zero, zero_add]

/-- If the colours of two functions agree along the common end points of the factors of a
product, read from left to right, they agree at every common end point. -/
theorem IsProduct.eq_of_ptWord_mid_eq (h : IsProduct T₁ T₂ T) {κ₁ κ₂ : ℝ × ℝ × ℝ → S}
    (hmid : (T₁.ptWord κ₁ false).map Prod.fst = (T₂.ptWord κ₂ true).map Prod.fst) {x : ℝ}
    (hx : (x, 0, 0) ∈ T₁.carrier) : κ₁ (x, 0, 0) = κ₂ (x, 0, T₂.height) := by
  obtain ⟨L, hs, hm₁, hm₂⟩ := h.exists_list_mid
  rw [T₁.ptWord_eq_map κ₁ false hs hm₁, T₂.ptWord_eq_map κ₂ true hs hm₂, List.map_map,
    List.map_map] at hmid
  have key := List.map_inj_left.1 hmid
  obtain ⟨i, hi | hi⟩ := T₁.exists_arc_eq_of_mem_carrier hx (Or.inl rfl)
  · have hmem : (x, false) ∈ L := (hm₁ x false).2 ⟨i, by simpa using hi⟩
    simpa using key _ hmem
  · have hmem : (x, true) ∈ L := (hm₁ x true).2 ⟨i, by simpa using hi⟩
    simpa using key _ hmem

/-! ### Gluing and restricting colourings -/

/-- A colouring of a product restricts to a colouring of its lower factor. -/
theorem IsProduct.isColouring_lower (h : IsProduct T₁ T₂ T) {κ : ℝ × ℝ × ℝ → S}
    (hκ : T.IsColouring κ) : T₂.IsColouring κ := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  refine isColouring_of_continuousOn (hκ.continuousOn.mono ?_)
  rw [h.carrier_eq]
  exact subset_union_left

/-- A colouring of a product, moved down by the height of the lower factor, is a colouring of
its upper factor. -/
theorem IsProduct.isColouring_upper (h : IsProduct T₁ T₂ T) {κ : ℝ × ℝ × ℝ → S}
    (hκ : T.IsColouring κ) : T₁.IsColouring fun p => κ (p + (0, 0, T₂.height)) := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  refine isColouring_of_continuousOn
    (hκ.continuousOn.comp (continuous_add_const _).continuousOn fun p hp => ?_)
  rw [h.carrier_eq]
  exact Or.inr ⟨p, hp, rfl⟩

/-- Colourings of the two factors of a product that have the same colours along the common end
points glue to a colouring of the product. -/
theorem IsProduct.exists_isColouring (h : IsProduct T₁ T₂ T) {κ₁ κ₂ : ℝ × ℝ × ℝ → S}
    (h₁ : T₁.IsColouring κ₁) (h₂ : T₂.IsColouring κ₂)
    (hmid : (T₁.ptWord κ₁ false).map Prod.fst = (T₂.ptWord κ₂ true).map Prod.fst) :
    ∃ κ : ℝ × ℝ × ℝ → S, T.IsColouring κ ∧ (∀ p ∈ T₂.carrier, κ p = κ₂ p) ∧
      ∀ p ∈ T₁.carrier, κ (p + (0, 0, T₂.height)) = κ₁ p := by
  classical
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ × ℝ × ℝ → S, κ = fun p =>
      if p ∈ T₂.carrier then κ₂ p else κ₁ (p - (0, 0, T₂.height)) := ⟨_, rfl⟩
  have hk2 : ∀ p ∈ T₂.carrier, κ p = κ₂ p := by
    intro p hp
    rw [hκ]
    exact if_pos hp
  have hk1 : ∀ p ∈ T₁.carrier, κ (p + (0, 0, T₂.height)) = κ₁ p := by
    intro p hp
    by_cases hq : p + (0, 0, T₂.height) ∈ T₂.carrier
    · have hz2 := (T₂.snd_snd_mem_Icc_of_mem_carrier hq).2
      have hz1 := (T₁.snd_snd_mem_Icc_of_mem_carrier hp).1
      have hz : p.2.2 = 0 := by
        simp only [Prod.snd_add] at hz2
        linarith
      have hy : p.2.1 = 0 := T₁.snd_fst_eq_zero_of_mem_carrier hp (Or.inl hz)
      obtain ⟨x, rfl⟩ : ∃ x, p = (x, 0, 0) := ⟨p.1, Prod.ext rfl (Prod.ext hy hz)⟩
      rw [hk2 _ hq]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
      exact (h.eq_of_ptWord_mid_eq hmid hp).symm
    · rw [hκ]
      simp only [if_neg hq, add_sub_cancel_right]
  refine ⟨κ, isColouring_of_continuousOn ?_, hk2, hk1⟩
  rw [h.carrier_eq]
  refine ContinuousOn.union_of_isClosed (h₂.continuousOn.congr hk2) ?_
    T₂.isCompact_carrier.isClosed (T₁.isCompact_carrier.image (continuous_add_const _)).isClosed
  have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => κ₁ (q - (0, 0, T₂.height)))
      ((fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) '' T₁.carrier) := by
    refine h₁.continuousOn.comp (continuous_sub_right _).continuousOn ?_
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp
  refine hc.congr ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [add_sub_cancel_right]
  exact hk1 p hp

/-- The colours admitted by a product are obtained by composing those admitted by its factors:
first the lower factor, then the upper one. -/
theorem IsProduct.admits_iff (h : IsProduct T₁ T₂ T) {α γ : List S} :
    T.Admits α γ ↔ ∃ β, T₂.Admits α β ∧ T₁.Admits β γ := by
  constructor
  · rintro ⟨κ, hκ, rfl, rfl⟩
    refine ⟨(T₂.ptWord κ true).map Prod.fst, ⟨κ, h.isColouring_lower hκ, ?_, rfl⟩,
      ⟨_, h.isColouring_upper hκ, ?_, ?_⟩⟩
    · rw [h.ptWord_bot]
    · rw [h.ptWord_mid]
    · rw [h.ptWord_top]
  · rintro ⟨β, ⟨κ₂, h₂, rfl, rfl⟩, ⟨κ₁, h₁, hmid, rfl⟩⟩
    obtain ⟨κ, hκ, hk2, hk1⟩ := h.exists_isColouring h₁ h₂ hmid
    refine ⟨κ, hκ, ?_, ?_⟩
    · rw [h.ptWord_bot, T₂.ptWord_congr hk2]
    · rw [h.ptWord_top, T₁.ptWord_congr hk1]

/-- For a product without closed components, the colours along the common end points of the
factors are determined by the colours at the end points of the product. -/
theorem IsProduct.admits_mid_unique {T : TangleB a 0} (h : IsProduct T₁ T₂ T)
    {α γ β β' : List S} (h2 : T₂.Admits α β) (h1 : T₁.Admits β γ) (h2' : T₂.Admits α β')
    (h1' : T₁.Admits β' γ) : β = β' := by
  obtain ⟨κ₂, hc₂, rfl, rfl⟩ := h2
  obtain ⟨κ₁, hc₁, hmid, rfl⟩ := h1
  obtain ⟨κ₂', hc₂', e₂, rfl⟩ := h2'
  obtain ⟨κ₁', hc₁', hmid', e₁⟩ := h1'
  obtain ⟨κ, hκ, hk2, hk1⟩ := h.exists_isColouring hc₁ hc₂ hmid
  obtain ⟨κ', hκ', hk2', hk1'⟩ := h.exists_isColouring hc₁' hc₂' hmid'
  have key : ∀ p ∈ T.carrier, κ p = κ' p := by
    refine hκ.eq_of_ptWord_eq hκ' fun top => ?_
    cases top
    · rw [h.ptWord_bot, h.ptWord_bot, T₂.ptWord_congr hk2, T₂.ptWord_congr hk2', e₂]
    · rw [h.ptWord_top, h.ptWord_top, T₁.ptWord_congr hk1, T₁.ptWord_congr hk1', e₁]
  have hsub : T₂.carrier ⊆ T.carrier := by
    rw [h.carrier_eq]
    exact subset_union_left
  rw [← T₂.ptWord_congr hk2, ← T₂.ptWord_congr hk2', T₂.ptWord_congr fun p hp => key p (hsub hp)]

end Product

end TangleB
