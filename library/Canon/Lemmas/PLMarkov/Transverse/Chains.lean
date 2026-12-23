/-
The transverse Markov theorem for polygonal links: chains of transverse teeth on one edge.
-/
import Canon.Lemmas.PLMarkov.Transverse.Families

/-!
# Chains of transverse teeth

A transverse sawtooth on an edge is the same as a chain of good teeth: each tooth has transverse
counterclockwise upper edges and meets the link in its base only.  That two teeth of a chain
meet only in their bases is automatic, since the contact plane at a base point separates the
teeth before it from the teeth after it.

* `PolyLink.GoodTooth`, `PolyLink.ChainTo`, `PolyLink.chainVerts`: the chains.
* `PolyLink.GoodTooth.mem_segment_of_mem_triangle`: teeth over different cells meet in bases.
* `PolyLink.ChainTo.exists_isTransSawtooth`, `PolyLink.IsTransSawtooth.chainTo`: chains are
  transverse sawteeth.
* `PolyLink.ChainTo.tStep`: a chain gives a step.
-/

open Set Knot

namespace PolyLink

variable {n : ℕ} {Q : PolyLink n} {A B : R3}

/-- A tooth with apex `D` over the cell with parameters `s < t` of the segment `A B`: its upper
edges are counterclockwise and transverse, and it meets the link only in its base. -/
structure GoodTooth (Q : PolyLink n) (A B : R3) (s t : ℝ) (D : R3) : Prop where
  /-- The cell starts in the segment. -/
  nonneg : 0 ≤ s
  /-- The cell is not degenerate. -/
  lt : s < t
  /-- The cell ends in the segment. -/
  le_one : t ≤ 1
  /-- The first upper edge runs counterclockwise. -/
  pos_left : 0 < cross2 (AffineMap.lineMap A B s) D
  /-- The second upper edge runs counterclockwise. -/
  pos_right : 0 < cross2 D (AffineMap.lineMap A B t)
  /-- The first upper edge is transverse. -/
  trans_left : 0 < contactIncrement (AffineMap.lineMap A B s) D
  /-- The second upper edge is transverse. -/
  trans_right : 0 < contactIncrement D (AffineMap.lineMap A B t)
  /-- The tooth meets the link only in its base. -/
  free : ∀ x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D, x ∈ Q.carrier →
    x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t)

/-- The vertices after `A` of a chain of teeth on the segment `A B`, given by the apexes and the
parameters at which the teeth end. -/
noncomputable def chainVerts (A B : R3) (c : List (R3 × ℝ)) : List R3 :=
  c.flatMap fun a => [a.1, AffineMap.lineMap A B a.2]

/-- The list `c` is a chain of good teeth from the parameter `s` to the parameter `t`. -/
def ChainTo (Q : PolyLink n) (A B : R3) : ℝ → ℝ → List (R3 × ℝ) → Prop
  | s, t, [] => s = t
  | s, t, a :: c => GoodTooth Q A B s a.2 a.1 ∧ ChainTo Q A B a.2 t c

@[simp] theorem chainTo_nil {s t : ℝ} : ChainTo Q A B s t [] ↔ s = t := Iff.rfl

@[simp] theorem chainTo_cons {s t : ℝ} {a : R3 × ℝ} {c : List (R3 × ℝ)} :
    ChainTo Q A B s t (a :: c) ↔ GoodTooth Q A B s a.2 a.1 ∧ ChainTo Q A B a.2 t c := Iff.rfl

/-- A chain in two parts. -/
theorem chainTo_append {s t : ℝ} {c c' : List (R3 × ℝ)} :
    ChainTo Q A B s t (c ++ c') ↔ ∃ u, ChainTo Q A B s u c ∧ ChainTo Q A B u t c' := by
  induction c generalizing s with
  | nil => simp
  | cons a c ih =>
    simp only [List.cons_append, chainTo_cons, ih]
    tauto

/-- The parameters increase along a chain. -/
theorem ChainTo.le {s t : ℝ} {c : List (R3 × ℝ)} (h : ChainTo Q A B s t c) : s ≤ t := by
  induction c generalizing s with
  | nil => exact le_of_eq h
  | cons a c ih => exact h.1.lt.le.trans (ih h.2)

/-- The parameters of a chain lie between its ends. -/
theorem ChainTo.mem_Ioc {s t : ℝ} {c : List (R3 × ℝ)} (h : ChainTo Q A B s t c) {a : R3 × ℝ}
    (ha : a ∈ c) : a.2 ∈ Ioc s t := by
  induction c generalizing s with
  | nil => simp at ha
  | cons b c ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h.1.lt, ChainTo.le h.2⟩
    · exact ⟨h.1.lt.trans (ih h.2 ha).1, (ih h.2 ha).2⟩

/-! ### Separation -/

/-- A triangle does not depend on the order of the ends of its base. -/
theorem mem_triangle_swap {X Y D x : R3} (hx : x ∈ triangle X Y D) : x ∈ triangle Y X D := by
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hx
  exact ⟨b, a, c, hb, ha, hc, by linarith, by abel⟩

/-- A good tooth is not in front of the contact plane at its end. -/
theorem GoodTooth.contactIncrement_end {s t : ℝ} {D : R3} (h : GoodTooth Q A B s t D)
    (hI : 0 < contactIncrement A B) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) :
    contactIncrement (AffineMap.lineMap A B t) x ≤ 0 ∧
      (contactIncrement (AffineMap.lineMap A B t) x = 0 → x = AffineMap.lineMap A B t) := by
  have h1 : 0 < contactIncrement (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) := by
    rw [contactIncrement_lineMap_lineMap]
    exact mul_pos (sub_pos.2 h.lt) hI
  have hx' := mem_triangle_swap hx
  refine ⟨?_, fun h0 =>
    eq_of_mem_triangle_of_contactIncrement_nonneg h1 h.trans_right hx' h0.ge⟩
  by_contra hlt
  rw [eq_of_mem_triangle_of_contactIncrement_nonneg h1 h.trans_right hx' (not_le.1 hlt).le,
    contactIncrement_self] at hlt
  exact hlt le_rfl

/-- A good tooth is not behind the contact plane at its start. -/
theorem GoodTooth.contactIncrement_start {s t : ℝ} {D : R3} (h : GoodTooth Q A B s t D)
    (hI : 0 < contactIncrement A B) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) :
    0 ≤ contactIncrement (AffineMap.lineMap A B s) x ∧
      (contactIncrement (AffineMap.lineMap A B s) x = 0 → x = AffineMap.lineMap A B s) := by
  have h1 : 0 < contactIncrement (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) := by
    rw [contactIncrement_lineMap_lineMap]
    exact mul_pos (sub_pos.2 h.lt) hI
  refine ⟨?_, fun h0 => eq_of_mem_triangle_of_contactIncrement_nonpos h1 h.trans_left hx h0.le⟩
  by_contra hlt
  rw [eq_of_mem_triangle_of_contactIncrement_nonpos h1 h.trans_left hx (not_le.1 hlt).le,
    contactIncrement_self] at hlt
  exact hlt le_rfl

/-- A good tooth over a cell is behind the contact planes at the later points of the edge. -/
theorem GoodTooth.contactIncrement_after {s t τ : ℝ} {D : R3} (h : GoodTooth Q A B s t D)
    (hI : 0 < contactIncrement A B) (hτ : t < τ) {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D) :
    contactIncrement (AffineMap.lineMap A B τ) x < 0 := by
  obtain ⟨h1, h2⟩ := h.contactIncrement_start hI hx
  obtain ⟨h3, h4⟩ := h.contactIncrement_end hI hx
  have key : (t - s) * contactIncrement (AffineMap.lineMap A B τ) x =
      (τ - s) * contactIncrement (AffineMap.lineMap A B t) x -
        (τ - t) * contactIncrement (AffineMap.lineMap A B s) x := by
    simp only [contactIncrement_lineMap_left]
    ring
  by_contra hge
  have e1 := mul_nonneg (sub_nonneg.2 h.lt.le) (not_lt.1 hge)
  have e2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (h.lt.trans hτ).le) h3
  have e3 := mul_nonneg (sub_nonneg.2 hτ.le) h1
  have e4 : (τ - s) * contactIncrement (AffineMap.lineMap A B t) x = 0 := by linarith
  have e5 := h4 ((mul_eq_zero.1 e4).resolve_left (sub_pos.2 (h.lt.trans hτ)).ne')
  have e6 : (τ - t) * contactIncrement (AffineMap.lineMap A B s) x = 0 := by linarith
  rw [h2 ((mul_eq_zero.1 e6).resolve_left (sub_pos.2 hτ).ne')] at e5
  have e7 := contactIncrement_lineMap_lineMap A B s t
  rw [← e5, contactIncrement_self] at e7
  exact (mul_pos (sub_pos.2 h.lt) hI).ne e7

/-- **Good teeth over different cells of a transverse edge meet only in their bases.** -/
theorem GoodTooth.mem_segment_of_mem_triangle {s t s' t' : ℝ} {D D' : R3}
    (h : GoodTooth Q A B s t D) (h' : GoodTooth Q A B s' t' D') (hI : 0 < contactIncrement A B)
    (hts : t ≤ s') {x : R3}
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) D)
    (hx' : x ∈ triangle (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') D') :
    x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) ∧
      x ∈ segment ℝ (AffineMap.lineMap A B s') (AffineMap.lineMap A B t') := by
  obtain ⟨h1, h2⟩ := h'.contactIncrement_start hI hx'
  rcases hts.eq_or_lt with rfl | hlt
  · have := (h.contactIncrement_end hI hx).2 (le_antisymm (h.contactIncrement_end hI hx).1 h1)
    subst this
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · exact absurd (h.contactIncrement_after hI hlt hx) (not_lt.2 h1)

/-! ### Chains are sawteeth -/

/-- The vertices of a chain of at least one tooth are those of a sawtooth and the last base
point. -/
theorem chainVerts_append_singleton (ts : List (R3 × ℝ)) (D : R3) :
    chainVerts A B (ts ++ [(D, 1)]) = sawInner A B ts D ++ [B] := by
  induction ts with
  | nil => simp [chainVerts, sawInner]
  | cons a ts ih =>
    have := ih
    simp only [chainVerts, List.cons_append, List.flatMap_cons, List.nil_append] at this ⊢
    rw [this, sawInner]
    simp

/-- The parameters of a chain increase, and its teeth are good and meet only in their bases. -/
theorem ChainTo.forall_sawTeeth {ts : List (R3 × ℝ)} {D : R3} {s : ℝ}
    (hs : ChainTo Q A B s 1 (ts ++ [(D, 1)])) (hI : 0 < contactIncrement A B) :
    (ts.map Prod.snd).Pairwise (· < ·) ∧ (∀ a ∈ ts, a.2 < 1) ∧
      (∀ T ∈ sawTeeth A B (AffineMap.lineMap A B s) ts D, ∃ u v : ℝ, s ≤ u ∧
        GoodTooth Q A B u v T.2.1 ∧ T.1 = AffineMap.lineMap A B u ∧
        T.2.2 = AffineMap.lineMap A B v) ∧
      (sawTeeth A B (AffineMap.lineMap A B s) ts D).Pairwise fun T T' =>
        ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle T'.1 T'.2.2 T'.2.1 →
          x ∈ segment ℝ T.1 T.2.2 ∧ x ∈ segment ℝ T'.1 T'.2.2 := by
  induction ts generalizing s with
  | nil =>
    refine ⟨by simp, by simp, fun T hT => ?_, by simp [sawTeeth]⟩
    simp only [sawTeeth, List.mem_singleton] at hT
    subst hT
    exact ⟨s, 1, le_rfl, hs.1, rfl, by simp⟩
  | cons a ts ih =>
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨i1, i2, i3, i4⟩ := ih h2
    have hlast : a.2 < 1 := by
      rcases ts with - | ⟨b, ts⟩
      · exact h2.1.lt
      · exact h2.1.lt.trans (i2 b List.mem_cons_self)
    refine ⟨?_, ?_, fun T hT => ?_, ?_⟩
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun u hu => ?_, i1⟩
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
      exact (ChainTo.mem_Ioc h2 (List.mem_append_left _ hb)).1
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hlast
      · exact i2 b hb
    · simp only [sawTeeth, List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact ⟨s, a.2, le_rfl, h1, rfl, rfl⟩
      · obtain ⟨u, v, hu, hg, e1, e2⟩ := i3 T hT
        exact ⟨u, v, h1.lt.le.trans hu, hg, e1, e2⟩
    · simp only [sawTeeth, List.pairwise_cons]
      refine ⟨fun T hT x hx hx' => ?_, i4⟩
      obtain ⟨u, v, hu, hg, e1, e2⟩ := i3 T hT
      rw [e1, e2] at hx' ⊢
      exact h1.mem_segment_of_mem_triangle hg hI hu hx hx'

/-- **A chain over the whole edge is a transverse sawtooth.** -/
theorem ChainTo.exists_isTransSawtooth {c : List (R3 × ℝ)} (hc : ChainTo Q A B 0 1 c)
    (hI : 0 < contactIncrement A B) :
    ∃ ts D, c = ts ++ [(D, 1)] ∧ IsTransSawtooth Q A B ts D := by
  have hne : c ≠ [] := by
    rintro rfl
    exact zero_ne_one hc
  obtain ⟨ts, ⟨D, u⟩, rfl⟩ : ∃ ts a, c = ts ++ [a] :=
    ⟨c.dropLast, c.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  obtain ⟨v, -, hv⟩ := chainTo_append.1 hc
  obtain rfl : u = 1 := hv.2
  obtain ⟨h1, h2, h3, h4⟩ := ChainTo.forall_sawTeeth hc hI
  simp only [AffineMap.lineMap_apply_zero] at h3 h4
  refine ⟨ts, D, rfl, ⟨h1, fun a ha => ⟨(hc.mem_Ioc (List.mem_append_left _ ha)).1, h2 a ha⟩,
    fun T hT => ?_, fun T hT => ?_, h4⟩, fun T hT => ?_⟩ <;>
    obtain ⟨u, v, -, hg, e1, e2⟩ := h3 T hT <;> rw [e1, e2]
  exacts [⟨hg.pos_left, hg.pos_right⟩, hg.free, ⟨hg.trans_left, hg.trans_right⟩]

/-- **A transverse sawtooth is a chain over the whole edge.** -/
theorem IsTransSawtooth.chainTo {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsTransSawtooth Q A B ts D) : ChainTo Q A B 0 1 (ts ++ [(D, 1)]) := by
  suffices H : ∀ (ts : List (R3 × ℝ)) (s : ℝ), 0 ≤ s → s < 1 →
      (∀ a ∈ ts, s < a.2 ∧ a.2 < 1) → (ts.map Prod.snd).Pairwise (· < ·) →
      (∀ T ∈ sawTeeth A B (AffineMap.lineMap A B s) ts D,
        (0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2) ∧
        (0 < contactIncrement T.1 T.2.1 ∧ 0 < contactIncrement T.2.1 T.2.2) ∧
        ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ Q.carrier → x ∈ segment ℝ T.1 T.2.2) →
      ChainTo Q A B s 1 (ts ++ [(D, 1)]) by
    refine H ts 0 le_rfl one_pos (fun a ha => hs.isSawtooth.mem_Ioo a ha) hs.isSawtooth.sorted
      fun T hT => ?_
    rw [AffineMap.lineMap_apply_zero] at hT
    exact ⟨hs.isSawtooth.pos T hT, hs.transverse T hT, hs.isSawtooth.free T hT⟩
  intro ts
  induction ts with
  | nil =>
    intro s h0 h1 _ _ h
    obtain ⟨⟨p1, p2⟩, ⟨t1, t2⟩, hf⟩ :=
      h (AffineMap.lineMap A B s, D, B) (by simp [sawTeeth])
    refine ⟨⟨h0, h1, le_rfl, p1, ?_, t1, ?_, ?_⟩, rfl⟩ <;> rw [AffineMap.lineMap_apply_one]
    exacts [p2, t2, hf]
  | cons a ts ih =>
    intro s h0 h1 hb hsort h
    obtain ⟨⟨p1, p2⟩, ⟨t1, t2⟩, hf⟩ :=
      h (AffineMap.lineMap A B s, a.1, AffineMap.lineMap A B a.2) (by simp [sawTeeth])
    have ha := hb a List.mem_cons_self
    rw [List.map_cons, List.pairwise_cons] at hsort
    exact ⟨⟨h0, ha.1, ha.2.le, p1, p2, t1, t2, hf⟩, ih a.2 (h0.trans ha.1.le) ha.2
      (fun b hb' => ⟨hsort.1 b.2 (List.mem_map_of_mem hb'), (hb b (List.mem_cons_of_mem _ hb')).2⟩)
      hsort.2 fun T hT => h T (by simp only [sawTeeth, List.mem_cons]; exact Or.inr hT)⟩

/-- The link with a chain in place of the edge `A B`. -/
noncomputable def chainLink (Q : PolyLink n) (i : Fin n) (A B : R3) (l : List R3)
    (c : List (R3 × ℝ)) : PolyLink n :=
  Function.update Q i (A :: (chainVerts A B c ++ l))

/-- A sawtooth gives the link of its chain. -/
theorem chainLink_append_singleton (i : Fin n) (l : List R3) (ts : List (R3 × ℝ)) (D : R3) :
    chainLink Q i A B l (ts ++ [(D, 1)]) =
      Function.update Q i (A :: (sawInner A B ts D ++ B :: l)) := by
  simp [chainLink, chainVerts_append_singleton]

/-- **A chain over an unshaded negative edge gives a step.** -/
theorem ChainTo.tStep {c : List (R3 × ℝ)} (hc : ChainTo Q A B 0 1 c) (hT : Q.Transverse)
    {i : Fin n} {l : List R3} (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0)
    (hun : Q.Unshaded (A, B)) : Q.TStep (chainLink Q i A B l c) := by
  obtain ⟨ts, D, rfl, hs⟩ := hc.exists_isTransSawtooth (hT _ (mem_edges_of_isRotated hrot))
  rw [chainLink_append_singleton]
  exact ⟨i, A, B, l, ts, D, hrot, hAB, hs, hun, rfl⟩

end PolyLink
