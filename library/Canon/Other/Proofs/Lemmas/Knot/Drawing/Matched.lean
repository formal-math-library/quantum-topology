import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Knot.Diagram.MorseMove
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents

/-!
# Matching two drawings on one link

Two drawings on one link differ by exactly one relabelling of their codes.
-/

noncomputable section

namespace Canon.LinkDiagram.Drawing

variable {D D' : LinkDiagram} {L : Link} (V : D.Drawing L) (V' : D'.Drawing L)

/-- Every strand of one drawing is a strand of the other on the same side of its crossing. -/
lemma exists_sameStrand (c : Fin D.numCrossings) :
    ∃ c', ∀ b, V'.strand (c', b) = V.strand (c, b) := by
  obtain ⟨⟨c', o⟩, ho⟩ := (V'.mem_range _).2 ((V.mem_range _).1 ⟨(c, true), rfl⟩)
  obtain ⟨⟨c'', o'⟩, ho'⟩ := (V'.mem_range _).2 ((V.mem_range _).1 ⟨(c, false), rfl⟩)
  have hne : V.strand (c, true) ≠ V.strand (c, false) := fun h => by
    simpa using V.injective h
  have hI : ∀ x, (V'.strand x).2 ∈ Set.Ico (0 : ℝ) 1 := fun x => ((V'.mem_range _).1 ⟨x, rfl⟩).1
  have hsh : L.shadow (V'.strand (c', !o)).1 (V'.strand (c', !o)).2 =
      L.shadow (V'.strand (c', o)).1 (V'.strand (c', o)).2 := by
    cases o <;> simp [V'.meets c']
  have hsh' : L.shadow (V'.strand (c', o)).1 (V'.strand (c', o)).2 =
      L.shadow (V'.strand (c'', o')).1 (V'.strand (c'', o')).2 := by
    rw [ho, ho']; exact V.meets c
  have e : (c', !o) = (c'', o') := by
    rcases V'.generic.double (V'.strand (c', o)) (V'.strand (c', !o)) (V'.strand (c'', o'))
      (hI _) (hI _) (hI _) hsh.symm hsh' with e | e | e
    · simpa using V'.injective e
    · exact absurd (ho.symm.trans (e.trans ho')) hne
    · exact V'.injective e
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  have h₁ := V'.higher c'
  have h₂ := V.higher c
  cases o
  · simp only [Bool.not_false] at ho'
    rw [ho, ho'] at h₁
    exact absurd h₂ (not_lt.2 h₁.le)
  · refine ⟨c', fun b => ?_⟩
    cases b
    · exact ho'
    · exact ho

/-- Two drawings on one link are matched by a relabelling of their codes. -/
theorem exists_isMatched : ∃ M : D.Relabelling D', V.IsMatched V' M.crossing M.circle := by
  choose f hf using V.exists_sameStrand V'
  choose g hg using V'.exists_sameStrand V
  have hgf : ∀ c, g (f c) = c := fun c =>
    (Prod.mk.injEq _ _ _ _ ▸ V.injective ((hg (f c) true).trans (hf c true))).1
  have hfg : ∀ c, f (g c) = c := fun c =>
    (Prod.mk.injEq _ _ _ _ ▸ V'.injective ((hf (g c) true).trans (hg c true))).1
  have hsign : ∀ c, D'.isPositive (f c) = D.isPositive c := fun c =>
    Bool.eq_iff_iff.2 (by rw [V'.positive, V.positive, hf, hf])
  have hout : ∀ c b, D'.outSlot (f c) b = D.outSlot c b := fun c b => by
    simp [outSlot, hsign]
  have hin : ∀ c b, D'.inSlot (f c) b = D.inSlot c b := fun c b => by
    simp [inSlot, hsign]
  have hedge : ∀ c b, Prod.map f id (D.edge (c, D.outSlot c b)) =
      D'.edge (f c, D.outSlot c b) := fun c b => by
    obtain ⟨c₁, b₁, he, hc₁, δ, hδ, hδ1, ⟨k, hk⟩, hno⟩ := V.next c b
    obtain ⟨c₂, b₂, he', hc₂, δ', hδ', hδ1', ⟨k', hk'⟩, hno'⟩ := V'.next (f c) b
    rw [hout] at he'
    rw [hf] at hc₂ hk' hno'
    have hd : ∀ {x : Fin L.numComponents × ℝ}
        {i : Fin L.numComponents} {t : ℝ} {k : ℤ}, x.2 ∈ Set.Ico (0 : ℝ) 1 →
        L.IsDoublePoint x → x.1 = i → t = x.2 + k → L.IsDoublePoint (i, t) := by
      rintro ⟨j, s⟩ i t k - h rfl rfl
      exact (L.isDoublePoint_iff_of_eq_add_int _ _ _).2 h
    have hδδ : δ = δ' := by
      rcases lt_trichotomy δ δ' with h | h | h
      · exact absurd (hd ((V.mem_range _).1 ⟨_, rfl⟩).1
          ((V.mem_range _).1 ⟨_, rfl⟩).2 hc₁ hk) (hno' _ ⟨by linarith, by linarith⟩)
      · exact h
      · exact absurd (hd ((V'.mem_range _).1 ⟨_, rfl⟩).1
          ((V'.mem_range _).1 ⟨_, rfl⟩).2 hc₂ hk') (hno _ ⟨by linarith, by linarith⟩)
    subst hδδ
    have e : V'.strand (f c₁, b₁) = V'.strand (c₂, b₂) := by
      rw [hf]
      have h₀ := Link.sub_eq_zero_of_mem_Ico (k := k - k') ((V.mem_range _).1 ⟨_, rfl⟩).1
        ((V'.mem_range _).1 ⟨_, rfl⟩).1 (by push_cast; linarith)
      exact Prod.ext (hc₁.trans hc₂.symm) (by
        have : (k : ℝ) = k' := by exact_mod_cast sub_eq_zero.1 h₀
        linarith)
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ V'.injective e
    rw [he, he', Prod.map_apply, hin, id]
  have hfree : ∀ i, (∀ x, (V.strand x).1 ≠ i) ↔ ∀ x, (V'.strand x).1 ≠ i := fun i =>
    ⟨fun h x => by
      have := h (g x.1, x.2); rwa [hg] at this,
    fun h x => by
      have := h (f x.1, x.2); rwa [hf] at this⟩
  refine ⟨⟨⟨f, g, hgf, hfg⟩, (V.freeCircle.trans (Equiv.subtypeEquivRight hfree)).trans
    V'.freeCircle.symm, hsign, fun x => ?_⟩, fun c b => hf c b, fun k => by simp⟩
  show Prod.map f id (D.edge x) = D'.edge (Prod.map f id x)
  by_cases h : D.isOutgoing x = true
  · rw [eq_outSlot_of_isOutgoing h]
    exact hedge _ _
  · have hx : D.isOutgoing (D.edge x) = true := by
      have := D.edge_outgoing x
      change D.isOutgoing (D.edge x) = !D.isOutgoing x at this
      simp [this, h]
    have := hedge (D.edge x).1 (isUpper (D.edge x))
    rw [← eq_outSlot_of_isOutgoing hx, D.edge_edge] at this
    have e : D'.edge (Prod.map f id x) = ((f (D.edge x).1, D.outSlot (D.edge x).1
        (isUpper (D.edge x))) : Fin D'.numCrossings × Fin 4) := by
      rw [this, D'.edge_edge]
    rw [e]
    exact congrArg (Prod.map f id) (eq_outSlot_of_isOutgoing hx)

end Canon.LinkDiagram.Drawing
