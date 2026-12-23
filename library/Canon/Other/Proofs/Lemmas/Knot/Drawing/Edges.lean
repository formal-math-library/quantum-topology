import Canon.Other.Proofs.Lemmas.Knot.Drawing.Components
import Canon.Other.Proofs.Knot.Diagram.Plane

/-!
# Points of the edges of a drawing

The edge at a slot runs forwards from the visit of that slot if the strand leaves there and
backwards if it enters, up to the next double point. In particular the edge of a loop stays
between the two visits that it joins, and the edge beyond the loop covers the rest of a component
that meets no other crossing.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram

variable {D : LinkDiagram} {L : Link}

/-- A slot by which no strand leaves is the one by which its strand enters. -/
lemma eq_inSlot_of_not_isOutgoing {x : Fin D.numCrossings × Fin 4}
    (h : D.isOutgoing x = false) : x = (x.1, D.inSlot x.1 (isUpper x)) := by
  obtain ⟨c, s⟩ := x
  unfold isOutgoing at h
  unfold isUpper inSlot
  fin_cases s <;> rcases hb : D.isPositive c <;> simp_all

namespace Drawing

variable (V : D.Drawing L)

/-- The edge at the slot by which a visit leaves follows the strand forwards. -/
theorem liesOn_outSlot {c : Fin D.numCrossings} {b : Bool} {p : Fin L.numComponents × ℝ} :
    V.LiesOn (.inl (c, D.outSlot c b)) p ↔ p.1 = (V.strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ (∃ k : ℤ, p.2 = (V.strand (c, b)).2 + δ + k) ∧
        ∀ ε ∈ Ioc 0 δ, ¬ L.IsDoublePoint (p.1, (V.strand (c, b)).2 + ε) := by
  unfold LiesOn
  cases b <;> cases hp : D.isPositive c <;> simp [outSlot, hp]

/-- The edge at the slot by which a visit enters follows the strand backwards. -/
theorem liesOn_inSlot {c : Fin D.numCrossings} {b : Bool} {p : Fin L.numComponents × ℝ} :
    V.LiesOn (.inl (c, D.inSlot c b)) p ↔ p.1 = (V.strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ (∃ k : ℤ, p.2 = (V.strand (c, b)).2 - δ + k) ∧
        ∀ ε ∈ Ioc 0 δ, ¬ L.IsDoublePoint (p.1, (V.strand (c, b)).2 - ε) := by
  unfold LiesOn
  cases b <;> cases hp : D.isPositive c <;> simp [inSlot, outSlot, hp, sub_eq_add_neg]

/-- A point of an edge lies on it at both of its slots. -/
theorem liesOn_edge {x : Fin D.numCrossings × Fin 4} {p : Fin L.numComponents × ℝ}
    (h : V.LiesOn (.inl x) p) : V.LiesOn (.inl (D.edge x)) p := by
  obtain ⟨c, j⟩ := x
  cases hflag : D.isOutgoing (c, j)
  · -- the strand enters: the edge comes from the crossing before
    have hy : D.isOutgoing (D.edge (c, j)) = true := by rw [D.isOutgoing_edge, hflag]; rfl
    obtain ⟨a, b, ha⟩ : ∃ a b, D.edge (c, j) = (a, D.outSlot a b) :=
      ⟨_, _, eq_outSlot_of_isOutgoing hy⟩
    obtain ⟨c', b', hnext, hcomp, δ, hδ, -, ⟨m, hm⟩, hgap⟩ := V.next a b
    rw [← ha, D.edge_edge] at hnext
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hnext
    obtain ⟨hp, d, hd, ⟨n, hn⟩, hno⟩ := V.liesOn_inSlot.1 h
    have hlt : d < δ := by
      refine lt_of_not_ge fun hge => hno δ ⟨hδ, hge⟩ ?_
      rw [hp, hcomp, show (V.strand (c, b')).2 - δ = (V.strand (a, b)).2 + ((-m : ℤ) : ℝ) by
        push_cast; linarith]
      exact V.toVisits.isDoublePoint_add_int (a, b) (-m)
    rw [ha]
    refine V.liesOn_outSlot.2 ⟨hp.trans hcomp, δ - d, sub_pos.2 hlt, ⟨n - m, ?_⟩,
      fun ε hε => ?_⟩
    · push_cast; linarith
    · rw [hp, hcomp]
      exact hgap _ ⟨by linarith [hε.1], by linarith [hε.2]⟩
  · -- the strand sets off: the edge goes on to the next crossing
    obtain ⟨b, rfl⟩ : ∃ b, j = D.outSlot c b :=
      ⟨_, congrArg Prod.snd (eq_outSlot_of_isOutgoing (x := (c, j)) hflag)⟩
    obtain ⟨c', b', hnext, hcomp, δ, hδ, -, ⟨m, hm⟩, hgap⟩ := V.next c b
    obtain ⟨hp, d, hd, ⟨n, hn⟩, hno⟩ := V.liesOn_outSlot.1 h
    have hlt : d < δ := by
      refine lt_of_not_ge fun hge => hno δ ⟨hδ, hge⟩ ?_
      rw [hp, ← hcomp, hm]
      exact V.toVisits.isDoublePoint_add_int (c', b') m
    rw [hnext]
    refine V.liesOn_inSlot.2 ⟨hp.trans hcomp.symm, δ - d, sub_pos.2 hlt, ⟨n + m, ?_⟩,
      fun ε hε => ?_⟩
    · push_cast; linarith
    · rw [hp]
      intro hdbl
      refine hgap ((V.strand (c, b)).2 + δ - ε)
        ⟨by linarith [hε.2], by linarith [hε.1]⟩ ?_
      rw [show (V.strand (c, b)).2 + δ - ε = (V.strand (c', b')).2 - ε + m by linarith]
      exact (L.isDoublePoint_iff_of_eq_add_int _ _ m).2 hdbl

/-- A double point is a visit of a crossing. -/
theorem exists_sameParam_strand {i : Fin L.numComponents} {t : ℝ} (h : L.IsDoublePoint (i, t)) :
    ∃ x, SameParam (V.strand x) (i, t) := by
  obtain ⟨x, hx⟩ := (V.mem_range (i, Int.fract t)).2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    (L.isDoublePoint_iff_of_eq_add_int _ _ ⌊t⌋).1 (by rwa [Int.fract_add_floor])⟩
  exact ⟨x, hx ▸ ⟨rfl, ⌊t⌋, (Int.fract_add_floor t).symm⟩⟩

/-- A parameter that is the same as a visit is a double point. -/
lemma isDoublePoint_of_sameParam {x : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {u : ℝ}
    (h : SameParam (V.strand x) (i, u)) : L.IsDoublePoint (i, u) := by
  obtain ⟨h₁, k, hk⟩ := h
  simp only at h₁ hk
  subst h₁ hk
  exact V.toVisits.isDoublePoint_add_int x k

variable {a : Fin D.numCrossings} {b : Bool} {i : Fin L.numComponents} {u v : ℝ}

/-- A crossing whose second visit is the first double point after its first carries a loop, and
the edge of the loop is drawn between the two: it is the edge from the first visit to the
second. -/
theorem exists_isKink_of_loop (hu : SameParam (V.strand (a, b)) (i, u))
    (hv : SameParam (V.strand (a, !b)) (i, v)) (huv : u < v)
    (hfree : ∀ t ∈ Ioo u v, ¬ L.IsDoublePoint (i, t)) :
    ∃ s, D.IsKink a s ∧
      ((D.opposite (a, s) = (a, D.inSlot a b)) ∨ D.opposite (a, s) = (a, D.outSlot a (!b))) ∧
      (∀ p, V.LiesOn (.inl (a, s)) p → p.1 = i ∧ ∃ k : ℤ, p.2 + k ∈ Icc u v) ∧
      (s = D.outSlot a b ∨ s = D.inSlot a (!b)) ∧
      D.edge (a, D.outSlot a b) = (a, D.inSlot a (!b)) := by
  obtain ⟨hu₁, m, hm⟩ := hu
  obtain ⟨hv₁, n, hn⟩ := hv
  simp only at hu₁ hm hv₁ hn
  subst hu₁
  have hnext : D.nextVisit (a, b) = (a, !b) := by
    obtain ⟨hc, δ, hδ, hδ1, ⟨k, hk⟩, hgap⟩ := V.toVisits.nextVisit_spec (a, b)
    have hδv : δ = v - u := by
      rcases lt_trichotomy δ (v - u) with h | h | h
      · exact absurd (V.isDoublePoint_of_sameParam (x := D.nextVisit (a, b))
          (i := (V.strand (a, b)).1) (u := u + δ) ⟨hc, k + m, by
            show u + δ = _
            push_cast
            linarith⟩) (hfree _ ⟨by linarith, by linarith⟩)
      · exact h
      · exact absurd (⟨by push_cast; linarith, by push_cast; linarith⟩ :
          (V.strand (a, !b)).2 + ((n - m : ℤ) : ℝ) ∈ Ioo (V.strand (a, b)).2
            ((V.strand (a, b)).2 + δ)) (hgap (a, !b) (n - m) hv₁)
    refine V.injective (Prod.ext (hc.trans hv₁.symm) ?_)
    have hz : (V.strand (D.nextVisit (a, b))).2 - (V.strand (a, !b)).2 =
        ((n - m - k : ℤ) : ℝ) := by
      push_cast
      linarith
    have hI : ∀ x, (V.strand x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((V.mem_range _).1 ⟨x, rfl⟩).1
    have hlt : |((n - m - k : ℤ) : ℝ)| < 1 := by
      rw [← hz, abs_lt]
      constructor <;> linarith [(hI (D.nextVisit (a, b))).1, (hI (D.nextVisit (a, b))).2,
        (hI (a, !b)).1, (hI (a, !b)).2]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast hlt : |n - m - k| < 1)] at hz
    push_cast at hz
    linarith
  have he : D.edge (a, D.outSlot a b) = (a, D.inSlot a (!b)) := by
    obtain ⟨c', b', he, -⟩ := V.next a b
    have h' : D.nextVisit (a, b) = (c', b') := by
      show D.visitOfSlot (D.edge (a, D.outSlot a b)) = _
      rw [he, D.visitOfSlot_inSlot]
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ (h'.symm.trans hnext)
    exact he
  have hins : ∀ p, (V.LiesOn (.inl (a, D.outSlot a b)) p ∨
      V.LiesOn (.inl (a, D.inSlot a (!b))) p) →
      p.1 = (V.strand (a, b)).1 ∧ ∃ k : ℤ, p.2 + k ∈ Icc u v := by
    rintro p (h | h)
    · obtain ⟨hp, δ, hδ, ⟨k, hk⟩, hnot⟩ := V.liesOn_outSlot.1 h
      have hlt : δ < v - u := by
        by_contra hle
        exact hnot (v - u) ⟨by linarith, by linarith⟩ (V.isDoublePoint_of_sameParam (x := (a, !b))
          ⟨hp ▸ hv₁, n - m, by
            show _ = _
            push_cast
            linarith⟩)
      exact ⟨hp, m - k, by push_cast; linarith, by push_cast; linarith⟩
    · obtain ⟨hp, δ, hδ, ⟨k, hk⟩, hnot⟩ := V.liesOn_inSlot.1 h
      have hlt : δ < v - u := by
        by_contra hle
        exact hnot (v - u) ⟨by linarith, by linarith⟩ (V.isDoublePoint_of_sameParam (x := (a, b))
          ⟨(hp.trans hv₁).symm, m - n, by
            show _ = _
            push_cast
            linarith⟩)
      exact ⟨hp.trans hv₁, n - k, by push_cast; linarith, by push_cast; linarith⟩
  have hslot : (D.outSlot a b + 1 = D.inSlot a (!b) ∧ D.outSlot a b + 2 = D.inSlot a b) ∨
      (D.inSlot a (!b) + 1 = D.outSlot a b ∧ D.inSlot a (!b) + 2 = D.outSlot a (!b)) := by
    unfold outSlot inSlot
    cases b <;> cases D.isPositive a <;> decide
  rcases hslot with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨D.outSlot a b, by unfold UnorientedDiagram.IsKink; rw [he, h₁],
      .inl (Prod.ext rfl h₂), fun p hp => hins p (.inl hp), .inl rfl, he⟩
  · refine ⟨D.inSlot a (!b), ?_, .inr (Prod.ext rfl h₂), fun p hp => hins p (.inr hp),
      .inr rfl, he⟩
    unfold UnorientedDiagram.IsKink
    rw [h₁, ← he, D.edge_edge]

/-- If a component meets a crossing at two parameters only, the edge beyond them covers the rest
of the component. -/
theorem liesOn_beyond (hu : SameParam (V.strand (a, b)) (i, u))
    (hv : SameParam (V.strand (a, !b)) (i, v))
    (honly : ∀ t, L.IsDoublePoint (i, t) → ∃ k : ℤ, t = u + k ∨ t = v + k)
    {t : ℝ} (ht : ∀ k : ℤ, t + k ∉ Icc u v) (huv : u ≤ v) :
    V.LiesOn (.inl (a, D.inSlot a b)) (i, t) ∧
      V.LiesOn (.inl (a, D.outSlot a (!b))) (i, t) := by
  obtain ⟨hu₁, m, hm⟩ := hu
  obtain ⟨hv₁, n, hn⟩ := hv
  simp only at hu₁ hm hv₁ hn
  -- the translate of `t` between `v` and `u + 1`
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : ℤ, v < t + j ∧ t + j < u + 1 := by
    obtain ⟨j, hj₁, hj₂⟩ : ∃ j : ℤ, u ≤ t + j ∧ t + j < u + 1 :=
      ⟨-⌊t - u⌋, by push_cast; linarith [Int.floor_le (t - u)],
        by push_cast; linarith [Int.lt_floor_add_one (t - u)]⟩
    exact ⟨j, not_le.1 fun h => ht j ⟨hj₁, h⟩, hj₂⟩
  have hno : ∀ s ∈ Ioo v (u + 1), ∀ k : ℤ, ¬ L.IsDoublePoint (i, s + k) := fun s hs k hd => by
    obtain ⟨l, hl | hl⟩ := honly _ hd
    · have h₁ : ((0 : ℤ) : ℝ) < ((l - k : ℤ) : ℝ) := by push_cast; linarith [hs.1]
      have h₂ : ((l - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.2]
      rw [Int.cast_lt] at h₁ h₂
      omega
    · have h₁ : ((0 : ℤ) : ℝ) < ((l - k : ℤ) : ℝ) := by push_cast; linarith [hs.1]
      have h₂ : ((l - k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.2]
      rw [Int.cast_lt] at h₁ h₂
      omega
  refine ⟨V.liesOn_inSlot.2 ⟨hu₁.symm, u + 1 - (t + j), by linarith, ⟨m + 1 - j, ?_⟩,
    fun ε hε => ?_⟩, V.liesOn_outSlot.2 ⟨hv₁.symm, t + j - v, by linarith, ⟨n - j, ?_⟩,
    fun ε hε => ?_⟩⟩
  · show t = _
    push_cast
    linarith
  · have := hno (u + 1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩ (-1 - m)
    show ¬ L.IsDoublePoint (i, _)
    rwa [show (V.strand (a, b)).2 - ε = u + 1 - ε + ((-1 - m : ℤ) : ℝ) by push_cast; linarith]
  · show t = _
    push_cast
    linarith
  · have := hno (v + ε) ⟨by linarith [hε.1], by linarith [hε.2]⟩ (-n)
    show ¬ L.IsDoublePoint (i, _)
    rwa [show (V.strand (a, !b)).2 + ε = v + ε + ((-n : ℤ) : ℝ) by push_cast; linarith]

end Drawing

end Canon.LinkDiagram
