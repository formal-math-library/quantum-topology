import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.Gluing

/-!
# Gluing framed tangles

Two framed tangles with straight ends, of the same width, whose ends match and whose framings are
the blackboard framing near the end points of their arcs, have a product
(`FramedTangleB.exists_isProduct`).  The curves of the product are those of
`TangleB.exists_isProduct_of_hasStraightEnds`.  Its framing is the restriction to these curves of a
field on space: the sum of the constant field `(0, -1, 0)` and of two fields, each supported in
the interior of the box of one factor, that restrict on that factor to the difference between
its framing and `(0, -1, 0)` (`FramedTangleB.HasBlackboardEnds.exists_field`).
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- The framing of a framed tangle whose framing is `(0, -1, 0)` near the end points of its arcs
is the restriction of `(0, -1, 0) + V` for a smooth field `V` on space that vanishes outside a
smaller box, at a positive distance from the faces of the box of the tangle. -/
theorem HasBlackboardEnds.exists_field {T : FramedTangleB a c} (h : T.HasBlackboardEnds) :
    ∃ (ρ : ℝ) (V : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), 0 < ρ ∧ ContDiff ℝ ∞ V ∧
      (∀ x, x ∉ Ioo ρ (T.width - ρ) ×ˢ (Ioo (-1 + ρ) (1 - ρ) ×ˢ Ioo ρ (T.height - ρ)) →
        V x = 0) ∧
      ∀ q ∈ T.framing, q.2 = (0, -1, 0) + V q.1 := by
  obtain ⟨ε, hε, hc⟩ := h.exists_forall
  obtain ⟨ρ, V, hρ, hV, hoff, hVa, hVc⟩ := T.toTangleB.exists_field_of_displacement hε
    (fun i s t => s • (T.arcFrame i t - (0, -1, 0)))
    (fun j s t => s • (T.circleFrame j t - (0, -1, 0)))
    (fun i => contDiff_fst.smul (((T.arcFrame_contDiff i).comp contDiff_snd).sub contDiff_const))
    (fun j => contDiff_fst.smul
      (((T.circleFrame_contDiff j).comp contDiff_snd).sub contDiff_const))
    (fun j s t => by
      show s • (T.circleFrame j (t + 1) - (0, -1, 0)) = s • (T.circleFrame j t - (0, -1, 0))
      rw [T.circleFrame_periodic j t])
    (fun i t _ => zero_smul _ _) (fun j t => zero_smul _ _)
    (fun i s t ht hd => by
      have e : T.arcFrame i t = (0, -1, 0) :=
        hc i t (hd.imp (fun h => ⟨ht.1, h⟩) fun h => ⟨h, ht.2⟩)
      show s • (T.arcFrame i t - (0, -1, 0)) = 0
      rw [e, sub_self, smul_zero])
  refine ⟨ρ, fun x => V (1, x), hρ, hV.comp (contDiff_const.prodMk contDiff_id),
    fun x hx => hoff 1 x hx, ?_⟩
  rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
  · show T.arcFrame i t = (0, -1, 0) + V (1, T.arc i t)
    rw [hVa 1 i t ht, one_smul, add_sub_cancel]
  · show T.circleFrame j t = (0, -1, 0) + V (1, T.circle j t)
    rw [hVc 1 j t, one_smul, add_sub_cancel]

/-- The framing of a framed tangle that is the restriction of a field on space, moved by a
vector `u`: the pairs of a point of the tangle and the value of the field at the moved point. -/
theorem framing_eq_image_of_forall {T : FramedTangleB a c} {W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {u : ℝ × ℝ × ℝ} (h : ∀ q ∈ T.framing, W (q.1 + u) = q.2) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + u, q.2)) '' T.framing =
      (fun p : ℝ × ℝ × ℝ => (p, W p)) '' ((fun p : ℝ × ℝ × ℝ => p + u) '' T.carrier) := by
  rw [image_image]
  ext q
  constructor
  · rintro ⟨q', hq', rfl⟩
    have hc : q'.1 ∈ T.carrier := by
      rcases hq' with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
      · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩)
    exact ⟨q'.1, hc, congrArg (Prod.mk (q'.1 + u)) (h q' hq')⟩
  · rintro ⟨p, hp | hp, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, T.mem_framing_arc i ht,
        congrArg (Prod.mk (T.arc i t + u)) (h _ (T.mem_framing_arc i ht)).symm⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, T.mem_framing_circle j t,
        congrArg (Prod.mk (T.circle j t + u)) (h _ (T.mem_framing_circle j t)).symm⟩

/-- **Gluing framed tangles.**  Two framed tangles with straight ends, of the same width, such
that the end points of the first on its bottom line are the end points of the second on its top
line, with the same directions, and whose framings are `(0, -1, 0)` near the end points of
their arcs, have a product; the product can be taken with straight ends and with the framing
`(0, -1, 0)` near the end points of its arcs. -/
theorem exists_isProduct {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    (hw : T₁.width = T₂.width)
    (hends : ∀ x v, ((x, 0, 0), v) ∈ T₁.toTangleB.orientedCarrier ↔
      ((x, 0, T₂.height), v) ∈ T₂.toTangleB.orientedCarrier)
    (h₁ : T₁.toTangleB.HasStraightEnds) (h₂ : T₂.toTangleB.HasStraightEnds)
    (hb₁ : T₁.HasBlackboardEnds) (hb₂ : T₂.HasBlackboardEnds) :
    ∃ (m n : ℕ) (T : FramedTangleB m n), T.toTangleB.HasStraightEnds ∧ T.HasBlackboardEnds ∧
      T₁.IsProduct T₂ T := by
  obtain ⟨m, n, U, hU, hP⟩ := TangleB.exists_isProduct_of_hasStraightEnds hw hends h₁ h₂
  obtain ⟨ρ₁, V₁, hρ₁, hV₁, hoff₁, hon₁⟩ := hb₁.exists_field
  obtain ⟨ρ₂, V₂, hρ₂, hV₂, hoff₂, hon₂⟩ := hb₂.exists_field
  have hh₁ := T₁.height_pos
  have hh₂ := T₂.height_pos
  -- the field on space
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      W = fun x => (0, -1, 0) + V₂ x + V₁ (x - (0, 0, T₂.height)) := ⟨_, rfl⟩
  have hW : ContDiff ℝ ∞ W := by
    rw [hWdef]
    exact (contDiff_const.add hV₂).add (hV₁.comp (contDiff_id.sub contDiff_const))
  -- the field below the lower factor's inner box and above the upper factor's inner box
  have hWbot : ∀ x : ℝ × ℝ × ℝ, x.2.2 < min ρ₂ T₂.height → W x = (0, -1, 0) := by
    intro x hx
    have e₂ : V₂ x = 0 := hoff₂ x fun hm => by
      have := hm.2.2.1
      linarith [min_le_left ρ₂ T₂.height]
    have e₁ : V₁ (x - (0, 0, T₂.height)) = 0 := hoff₁ _ fun hm => by
      have := hm.2.2.1
      simp only [Prod.snd_sub] at this
      linarith [min_le_right ρ₂ T₂.height]
    rw [hWdef]
    simp only [e₁, e₂, add_zero]
  have hWtop : ∀ x : ℝ × ℝ × ℝ, T₂.height + max (T₁.height - ρ₁) 0 < x.2.2 →
      W x = (0, -1, 0) := by
    intro x hx
    have e₂ : V₂ x = 0 := hoff₂ x fun hm => by
      have := hm.2.2.2
      linarith [le_max_right (T₁.height - ρ₁) 0]
    have e₁ : V₁ (x - (0, 0, T₂.height)) = 0 := hoff₁ _ fun hm => by
      have := hm.2.2.2
      simp only [Prod.snd_sub] at this
      linarith [le_max_left (T₁.height - ρ₁) 0]
    rw [hWdef]
    simp only [e₁, e₂, add_zero]
  -- the field on the two factors
  have hW₂ : ∀ q ∈ T₂.framing, W (q.1 + 0) = q.2 := by
    intro q hq
    have hz := (T₂.snd_snd_mem_Icc_of_mem_framing hq).2
    have e₁ : V₁ (q.1 - (0, 0, T₂.height)) = 0 := hoff₁ _ fun hm => by
      have := hm.2.2.1
      simp only [Prod.snd_sub] at this
      linarith
    rw [add_zero, hWdef]
    simp only [e₁, add_zero]
    exact (hon₂ q hq).symm
  have hW₁ : ∀ q ∈ T₁.framing, W (q.1 + (0, 0, T₂.height)) = q.2 := by
    intro q hq
    have hz := (T₁.snd_snd_mem_Icc_of_mem_framing hq).1
    have e₂ : V₂ (q.1 + (0, 0, T₂.height)) = 0 := hoff₂ _ fun hm => by
      have := hm.2.2.2
      simp only [Prod.snd_add] at this
      linarith
    rw [hWdef]
    simp only [e₂, add_zero, add_sub_cancel_right]
    exact (hon₁ q hq).symm
  -- the field is nowhere tangent to the product
  have hnt : ∀ p v, (p, v) ∈ U.orientedCarrier → ∀ k : ℝ, W p ≠ k • v := by
    intro p v hpv k
    rcases hP.mem_orientedCarrier_iff.1 hpv with h | h
    · rcases h with ⟨i, t, ht, l, hl, e⟩ | ⟨j, t, l, hl, e⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have := hW₂ _ (T₂.mem_framing_arc i ht)
        rw [add_zero] at this
        rw [this, smul_smul]
        exact T₂.arcFrame_not_tangent i t ht _
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        have := hW₂ _ (T₂.mem_framing_circle j t)
        rw [add_zero] at this
        rw [this, smul_smul]
        exact T₂.circleFrame_not_tangent j t _
    · have hp : p = p - (0, 0, T₂.height) + (0, 0, T₂.height) := (sub_add_cancel _ _).symm
      rcases h with ⟨i, t, ht, l, hl, e⟩ | ⟨j, t, l, hl, e⟩
      · obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
        have := hW₁ _ (T₁.mem_framing_arc i ht)
        rw [hp, e₁, this, smul_smul]
        exact T₁.arcFrame_not_tangent i t ht _
      · obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
        have := hW₁ _ (T₁.mem_framing_circle j t)
        rw [hp, e₁, this, smul_smul]
        exact T₁.circleFrame_not_tangent j t _
  -- the field at the faces of the box of the product
  have hface : ∀ p ∈ TangleB.endLines U.width U.height, W p = (0, -1, 0) := by
    rintro p ⟨-, -, -, hz | hz⟩
    · exact hWbot p (by rw [hz]; exact lt_min hρ₂ hh₂)
    · refine hWtop p ?_
      rw [hz, hP.height_eq, add_comm]
      have : max (T₁.height - ρ₁) 0 < T₁.height := max_lt (by linarith) hh₁
      linarith
  -- the framed product
  let T : FramedTangleB m n :=
    { toTangleB := U
      arcFrame := fun i t => W (U.arc i t)
      circleFrame := fun j t => W (U.circle j t)
      arcFrame_not_tangent := fun i t ht k => by
        have := hnt _ _ (U.mem_orientedCarrier_arc i ht one_pos) k
        rwa [one_smul] at this
      arcFrame_zero := fun i => hface _ (U.arc_zero_mem i)
      arcFrame_one := fun i => hface _ (U.arc_one_mem i)
      arcFrame_contDiff := fun i => hW.comp (U.arc_contDiff i)
      circleFrame_not_tangent := fun j t k => by
        have := hnt _ _ (U.mem_orientedCarrier_circle j t one_pos) k
        rwa [one_smul] at this
      circleFrame_periodic := fun j t => by
        show W (U.circle j (t + 1)) = W (U.circle j t)
        rw [U.circle_periodic j t]
      circleFrame_contDiff := fun j => hW.comp (U.circle_contDiff j) }
  have hT : ∀ q ∈ T.framing, W (q.1 + 0) = q.2 := by
    rintro q (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · show W (U.arc i t + 0) = W (U.arc i t)
      rw [add_zero]
    · show W (U.circle j t + 0) = W (U.circle j t)
      rw [add_zero]
  have hid : ∀ S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)),
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + 0, q.2)) '' S = S := fun S => by
    simp
  have hid' : ∀ S : Set (ℝ × ℝ × ℝ), (fun p : ℝ × ℝ × ℝ => p + 0) '' S = S := fun S => by
    simp
  refine ⟨m, n, T, hU, ?_, hP, ?_⟩
  · -- the blackboard framing near the end points
    refine hasBlackboardEnds_of_forall_mem_framing
      (ρ := min (min ρ₂ T₂.height) (min ρ₁ T₁.height))
      (lt_min (lt_min hρ₂ hh₂) (lt_min hρ₁ hh₁)) fun q hq hz => ?_
    rw [← hT q hq, add_zero]
    rcases hz with hz | hz
    · exact hWbot _ (hz.trans_le (min_le_left _ _))
    · refine hWtop _ ?_
      have e : T.height = T₁.height + T₂.height := hP.height_eq
      rw [e] at hz
      have h3 : min (min ρ₂ T₂.height) (min ρ₁ T₁.height) ≤ ρ₁ :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h4 : min (min ρ₂ T₂.height) (min ρ₁ T₁.height) ≤ T₁.height :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h5 : max (T₁.height - ρ₁) 0 ≤
          T₁.height - min (min ρ₂ T₂.height) (min ρ₁ T₁.height) :=
        max_le (by linarith) (by linarith)
      linarith
  · -- the framing of the product
    have e₀ := framing_eq_image_of_forall hT
    have e₂ := framing_eq_image_of_forall hW₂
    have e₁ := framing_eq_image_of_forall hW₁
    rw [hid, hid'] at e₀ e₂
    have hc : T.carrier =
        T₂.carrier ∪ (fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) '' T₁.carrier :=
      hP.carrier_eq
    rw [e₀, e₂, e₁, hc, image_union]

end FramedTangleB
