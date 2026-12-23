import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Circle

/-!
# The normal coordinates of a reduced pattern

A curve of a reduced pattern on a tetrahedron cuts off a part of its vertices and meets exactly
the edges that leave this part, each once. Counting the curves by the part cut off gives normal
coordinates: the edge counts are linear in them, so they satisfy the matching equations, no two
kinds of quadrilateral share a tetrahedron, and the edge counts determine them.

## Main definitions

* `Canon.TetraComplex.discParts`, `Canon.TetraComplex.crossing`, `Canon.TetraComplex.arcCount`:
  the seven parts of a tetrahedron, the points and the arcs which coordinates leave on it.
* `Canon.TetraComplex.IsAdmissible`: the matching equations with the quadrilateral condition.
* `Canon.TetraComplex.Pattern.coord`: the normal coordinates of a pattern.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- The parts that an elementary disc can cut off from a tetrahedron: one vertex, or two of which
one is the least. -/
def discParts (s : Finset V) : Finset (Finset V) :=
  {U ∈ s.powerset | U.card = 1 ∨ (U.card = 2 ∧ ∃ a ∈ U, ∀ b ∈ s, a ≤ b)}

/-- The points that discs counted by `v` leave on an edge of the tetrahedron `s`. -/
def crossing (v : Finset V → Finset V → ℕ) (s e : Finset V) : ℕ :=
  ∑ U ∈ discParts s with (U ∩ e).card = 1, v s U

/-- The arcs that discs counted by `v` in the tetrahedron `s` leave on its face `F` round the
corner `a`. -/
def arcCount (v : Finset V → Finset V → ℕ) (s F : Finset V) (a : V) : ℕ :=
  ∑ U ∈ discParts s with (U ∩ F = {a} ∨ U ∩ F = F.erase a), v s U

variable (K) in
/-- Coordinates satisfy the matching equations and the quadrilateral condition. -/
structure IsAdmissible (v : Finset V → Finset V → ℕ) : Prop where
  quad : ∀ s ∈ K.tets, ∀ U ∈ discParts s, ∀ W ∈ discParts s, U.card = 2 → W.card = 2 →
    v s U ≠ 0 → v s W ≠ 0 → U = W
  matching : ∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset V, F.card = 3 → F ⊆ s → F ⊆ t →
    ∀ a ∈ F, arcCount v s F a = arcCount v t F a

/-- A part meets a pair in one vertex when it separates it. -/
theorem card_inter_pair_eq_one {p q : V} (hpq : p ≠ q) (U : Finset V) :
    (U ∩ {p, q}).card = 1 ↔ ¬ (p ∈ U ↔ q ∈ U) := by
  by_cases hp : p ∈ U <;> by_cases hq : q ∈ U <;> simp [hp, hq, hpq]

/-- A part leaves an arc round the corner `a` of a face when it puts it apart from the other
corners. -/
theorem inter_three_iff {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (U : Finset V) :
    (U ∩ {a, b, c} = {a} ∨ U ∩ {a, b, c} = ({a, b, c} : Finset V).erase a) ↔
      ((a ∈ U ↔ b ∉ U) ∧ (b ∈ U ↔ c ∈ U)) := by
  simp only [Finset.ext_iff, Finset.mem_inter, Finset.mem_erase, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro (h | h) <;> have := h a <;> have := h b <;> have := h c <;>
      simp_all [hab.symm, hac.symm, hbc.symm]
  · rintro ⟨h₁, h₂⟩
    by_cases ha : a ∈ U
    · refine Or.inl fun x => ?_
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp_all
    · refine Or.inr fun x => ?_
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp_all

/-- On a face the edges at a corner carry the points of the opposite side and twice the arcs round
that corner. -/
theorem crossing_add_crossing (v : Finset V → Finset V → ℕ) (s : Finset V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    crossing v s {a, b} + crossing v s {a, c} =
      crossing v s {b, c} + 2 * arcCount v s {a, b, c} a := by
  simp only [crossing, arcCount, Finset.sum_filter, two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp only [card_inter_pair_eq_one hab, card_inter_pair_eq_one hac, card_inter_pair_eq_one hbc,
    inter_three_iff hab hac hbc]
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> by_cases hc : c ∈ U <;> simp [ha, hb, hc]

/-- Four vertices in increasing order. -/
theorem exists_four {s : Finset V} (hs : s.card = 4) :
    ∃ a b c d : V, a < b ∧ b < c ∧ c < d ∧ s = {a, b, c, d} := by
  refine ⟨s.orderEmbOfFin hs 0, s.orderEmbOfFin hs 1, s.orderEmbOfFin hs 2, s.orderEmbOfFin hs 3,
    (s.orderEmbOfFin hs).strictMono (by decide), (s.orderEmbOfFin hs).strictMono (by decide),
    (s.orderEmbOfFin hs).strictMono (by decide), Finset.ext fun x => ?_⟩
  have hx : x ∈ s ↔ ∃ i, s.orderEmbOfFin hs i = x := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin, Finset.mem_coe]
  simp [hx, Fin.exists_fin_succ, eq_comm]

/-- The seven parts of a tetrahedron. -/
theorem discParts_four {a b c d : V} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    discParts {a, b, c, d} =
      ({{a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}} : Finset (Finset V)) := by
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hbd := hbc.trans hcd
  ext U
  simp only [discParts, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, h | ⟨h, m, hm, hmin⟩⟩
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
      simp only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with rfl | rfl | rfl | rfl <;> simp
    · have hma : m = a := by
        have h1 := hmin a (by simp)
        have h2 := hsub hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · rfl
        all_goals exact absurd h1 (not_le.2 ‹_›)
      subst hma
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at hsub hm
      rcases hm with rfl | rfl
      · rcases hsub.2 with rfl | rfl | rfl | rfl <;> simp at hxy ⊢
      · rcases hsub.1 with rfl | rfl | rfl | rfl <;> simp [Finset.pair_comm] at hxy ⊢
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [Finset.insert_subset_iff, hab.le, hac.le, had.le, hab.ne, hac.ne, had.ne]

/-- Under the quadrilateral condition the points on the six edges determine the coordinates. -/
theorem eq_of_crossing_eq {v w : Finset V → Finset V → ℕ} {s : Finset V} (hs : s.card = 4)
    (hv : ∀ U ∈ discParts s, ∀ W ∈ discParts s, U.card = 2 → W.card = 2 →
      v s U ≠ 0 → v s W ≠ 0 → U = W)
    (hw : ∀ U ∈ discParts s, ∀ W ∈ discParts s, U.card = 2 → W.card = 2 →
      w s U ≠ 0 → w s W ≠ 0 → U = W)
    (h : ∀ e ⊆ s, e.card = 2 → crossing v s e = crossing w s e) :
    ∀ U ∈ discParts s, v s U = w s U := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := exists_four hs
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hbd := hbc.trans hcd
  have hne : ({a, b} : Finset V) ≠ {a, c} ∧ ({a, b} : Finset V) ≠ {a, d} ∧
      ({a, c} : Finset V) ≠ {a, d} := by
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have : b ∈ ({a, c} : Finset V) := e ▸ by simp
      simp [hab.ne', hbc.ne] at this
    · have : b ∈ ({a, d} : Finset V) := e ▸ by simp
      simp [hab.ne', hbd.ne] at this
    · have : c ∈ ({a, d} : Finset V) := e ▸ by simp
      simp [hac.ne', hcd.ne] at this
  have expand : ∀ (u : Finset V → Finset V → ℕ) (p q : V), p ≠ q →
      crossing u {a, b, c, d} {p, q} =
        (if ¬(p = a ↔ q = a) then u {a, b, c, d} {a} else 0) +
        ((if ¬(p = b ↔ q = b) then u {a, b, c, d} {b} else 0) +
        ((if ¬(p = c ↔ q = c) then u {a, b, c, d} {c} else 0) +
        ((if ¬(p = d ↔ q = d) then u {a, b, c, d} {d} else 0) +
        ((if ¬(p = a ∨ p = b ↔ q = a ∨ q = b) then u {a, b, c, d} {a, b} else 0) +
        ((if ¬(p = a ∨ p = c ↔ q = a ∨ q = c) then u {a, b, c, d} {a, c} else 0) +
        (if ¬(p = a ∨ p = d ↔ q = a ∨ q = d) then u {a, b, c, d} {a, d} else 0)))))) := by
    intro u p q hpq
    have hsing : ∀ x y z : V, y ≠ z → ({x} : Finset V) ≠ {y, z} := fun x y z hyz e => hyz <| by
      have hy : y ∈ ({x} : Finset V) := e ▸ by simp
      have hz : z ∈ ({x} : Finset V) := e ▸ by simp
      simp at hy hz
      rw [hy, hz]
    rw [crossing, Finset.sum_filter, discParts_four hab hbc hcd]
    simp only [card_inter_pair_eq_one hpq]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] <;>
      simp [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne, hsing, hne.1, hne.2.1, hne.2.2]
  have key : ∀ p q : V, p ∈ ({a, b, c, d} : Finset V) → q ∈ ({a, b, c, d} : Finset V) → p ≠ q →
      crossing v {a, b, c, d} {p, q} = crossing w {a, b, c, d} {p, q} := fun p q hp hq hpq =>
    h _ (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq)) (Finset.card_pair hpq)
  have k₁ := key a b (by simp) (by simp) hab.ne
  have k₂ := key a c (by simp) (by simp) hac.ne
  have k₃ := key a d (by simp) (by simp) had.ne
  have k₄ := key b c (by simp) (by simp) hbc.ne
  have k₅ := key b d (by simp) (by simp) hbd.ne
  have k₆ := key c d (by simp) (by simp) hcd.ne
  rw [expand v a b hab.ne, expand w a b hab.ne] at k₁
  rw [expand v a c hac.ne, expand w a c hac.ne] at k₂
  rw [expand v a d had.ne, expand w a d had.ne] at k₃
  rw [expand v b c hbc.ne, expand w b c hbc.ne] at k₄
  rw [expand v b d hbd.ne, expand w b d hbd.ne] at k₅
  rw [expand v c d hcd.ne, expand w c d hcd.ne] at k₆
  simp [hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd.ne, hab.ne', hac.ne', had.ne', hbc.ne',
    hbd.ne', hcd.ne'] at k₁ k₂ k₃ k₄ k₅ k₆
  rw [discParts_four hab hbc hcd] at hv hw ⊢
  have zero : ∀ u : Finset V → Finset V → ℕ,
      (∀ U ∈ ({{a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}} : Finset (Finset V)),
        ∀ W ∈ ({{a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}} : Finset (Finset V)),
        U.card = 2 → W.card = 2 → u {a, b, c, d} U ≠ 0 → u {a, b, c, d} W ≠ 0 → U = W) →
      (u {a, b, c, d} {a, b} = 0 ∨ u {a, b, c, d} {a, c} = 0) ∧
      (u {a, b, c, d} {a, b} = 0 ∨ u {a, b, c, d} {a, d} = 0) ∧
      (u {a, b, c, d} {a, c} = 0 ∨ u {a, b, c, d} {a, d} = 0) := fun u hu => by
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hh <;> rw [not_or] at hh
    · exact hne.1 (hu _ (by simp) _ (by simp) (Finset.card_pair hab.ne) (Finset.card_pair hac.ne)
        hh.1 hh.2)
    · exact hne.2.1 (hu _ (by simp) _ (by simp) (Finset.card_pair hab.ne)
        (Finset.card_pair had.ne) hh.1 hh.2)
    · exact hne.2.2 (hu _ (by simp) _ (by simp) (Finset.card_pair hac.ne)
        (Finset.card_pair had.ne) hh.1 hh.2)
  obtain ⟨v₁, v₂, v₃⟩ := zero v hv
  obtain ⟨w₁, w₂, w₃⟩ := zero w hw
  intro U hU
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

namespace Pattern

variable {P : K.Pattern} {s : Finset V}

/-- A point lies on its curve. -/
theorem self_mem_curve (hs : s ∈ K.tets) (x : P.ptsIn s) :
    (x : Finset V × ℤ) ∈ P.curve hs x :=
  mem_curve.2 ⟨x.2, Equiv.Perm.SameCycle.refl _ _⟩

/-- The curve through a point of a curve is that curve. -/
theorem curve_eq_of_mem (hs : s ∈ K.tets) {x : P.ptsIn s} {y : Finset V × ℤ}
    (hy : y ∈ P.curve hs x) : ∃ h : y ∈ P.ptsIn s, P.curve hs ⟨y, h⟩ = P.curve hs x := by
  obtain ⟨h, hxy⟩ := mem_curve.1 hy
  refine ⟨h, Finset.ext fun z => ?_⟩
  simp only [mem_curve]
  exact exists_congr fun _ => ⟨fun hz => Equiv.Perm.SameCycle.trans hxy hz,
    fun hz => Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm hxy) hz⟩

/-- A set closed under the arcs of a tetrahedron contains the curves of its points. -/
theorem IsClosedIn.curve_subset {C : Finset (Finset V × ℤ)} (hC : P.IsClosedIn s C)
    (hs : s ∈ K.tets) {x : P.ptsIn s} (hx : (x : Finset V × ℤ) ∈ C) : P.curve hs x ⊆ C := by
  intro y hy
  obtain ⟨h, hxy⟩ := mem_curve.1 hy
  obtain ⟨i, hi⟩ := (hxy : (P.nextPoint hs).SameCycle x ⟨y, h⟩).exists_nat_pow_eq
  have key : ∀ n, (((P.nextPoint hs ^ n) x : P.ptsIn s) : Finset V × ℤ) ∈ C := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hF := exitFace_spec hs 1 ((P.nextPoint hs ^ n) x)
      exact hC.partner_mem _ ih _ hF.1 hF.2.1
  simpa [hi] using key i

open Classical in
/-- The curves of a pattern on the boundary of a tetrahedron. -/
noncomputable def curvesIn (P : K.Pattern) (s : Finset V) : Finset (Finset (Finset V × ℤ)) :=
  if hs : s ∈ K.tets then (P.ptsIn s).attach.image (P.curve hs) else ∅

/-- Membership in the curves of a tetrahedron. -/
theorem mem_curvesIn (hs : s ∈ K.tets) {C : Finset (Finset V × ℤ)} :
    C ∈ P.curvesIn s ↔ ∃ x, P.curve hs x = C := by
  simp [curvesIn, hs]

/-- The part that a closed curve cuts off: its colour class of the least vertex, or the vertex
alone on the other side. -/
def curvePart (s : Finset V) (C : Finset (Finset V × ℤ)) : Finset V :=
  if {u ∈ s | vertexColour s C u = 0}.card = 3 then s \ {u ∈ s | vertexColour s C u = 0}
  else {u ∈ s | vertexColour s C u = 0}

/-- The normal coordinates of a pattern: the curves on each tetrahedron, by the part cut off. -/
noncomputable def coord (P : K.Pattern) (s U : Finset V) : ℕ :=
  {C ∈ P.curvesIn s | curvePart s C = U}.card

/-- The least vertex has colour zero. -/
theorem vertexColour_min' (hP : ∀ c ∈ P.pts, c.1.card = 2) {C : Finset (Finset V × ℤ)}
    (hC : ∀ c ∈ C, c ∈ P.pts) (hne : s.Nonempty) : vertexColour s C (s.min' hne) = 0 := by
  rw [vertexColour, dif_pos hne, Finset.filter_eq_empty_iff.2 fun c hc h => ?_]
  · simp
  · have := hP c (hC c hc)
    simp [h] at this

/-- A curve of a reduced pattern meets an edge of its tetrahedron exactly when it separates its
ends. -/
theorem IsReduced.exists_mem_curve_iff (hR : P.IsReduced) (hs : s ∈ K.tets) (x : P.ptsIn s)
    {p q : V} (hp : p ∈ s) (hq : q ∈ s) (hpq : p ≠ q) :
    (∃ y ∈ P.curve hs x, y.1 = {p, q}) ↔
      vertexColour s (P.curve hs x) p ≠ vertexColour s (P.curve hs x) q := by
  wlog hlt : p < q generalizing p q
  · rw [ne_comm, Finset.pair_comm]
    exact this hq hp hpq.symm ((not_lt.1 hlt).lt_of_ne hpq.symm)
  have hle : {c ∈ P.curve hs x | c.1 = {p, q}}.card ≤ 1 :=
    Finset.card_le_one.2 fun y hy z hz => by
      obtain ⟨hy, hye⟩ := Finset.mem_filter.1 hy
      obtain ⟨hz, hze⟩ := Finset.mem_filter.1 hz
      obtain ⟨hy', hxy⟩ := mem_curve.1 hy
      obtain ⟨hz', hxz⟩ := mem_curve.1 hz
      exact congrArg Subtype.val (hR s hs ⟨y, hy'⟩ ⟨z, hz'⟩
        (Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm hxy) hxz) (hye.trans hze.symm))
  have h := (isClosedIn_curve hs x).vertexColour_add hs hp hq hlt
  rw [← h, ne_eq, left_eq_add]
  constructor
  · rintro ⟨y, hy, hye⟩
    have : {c ∈ P.curve hs x | c.1 = {p, q}}.card = 1 :=
      le_antisymm hle (Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hye⟩⟩)
    simp [this]
  · intro hne
    obtain ⟨y, hy⟩ : {c ∈ P.curve hs x | c.1 = {p, q}}.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun e => hne (by simp [e])
    exact ⟨y, Finset.mem_filter.1 hy⟩

/-- A curve of a reduced pattern cuts off one of the seven parts. -/
theorem IsReduced.curvePart_mem (hR : P.IsReduced) (hs : s ∈ K.tets) (x : P.ptsIn s) :
    curvePart s (P.curve hs x) ∈ discParts s := by
  have h4 := K.card_of_mem s hs
  have hne : s.Nonempty := Finset.card_pos.1 (by omega)
  set C := P.curve hs x
  set Z := {u ∈ s | vertexColour s C u = 0}
  have hmin : s.min' hne ∈ Z := Finset.mem_filter.2 ⟨s.min'_mem hne,
    vertexColour_min' (fun c hc => P.card_fst hc) (isClosedIn_curve hs x).mem_pts hne⟩
  obtain ⟨p, q, hpq, hxe⟩ := Finset.card_eq_two.1 (P.card_fst (Finset.mem_filter.1 x.2).1)
  have hps : p ∈ s := (Finset.mem_filter.1 x.2).2 (by simp [hxe])
  have hqs : q ∈ s := (Finset.mem_filter.1 x.2).2 (by simp [hxe])
  have hdiff := (hR.exists_mem_curve_iff hs x hps hqs hpq).1 ⟨x, self_mem_curve hs x, hxe⟩
  have hlt : Z.card < 4 := h4 ▸ Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hdiff
    ((Finset.mem_filter.1 (h hps)).2.trans (Finset.mem_filter.1 (h hqs)).2.symm)⟩
  have hpos : 0 < Z.card := Finset.card_pos.2 ⟨_, hmin⟩
  have hZs : Z ⊆ s := Finset.filter_subset _ _
  simp only [discParts, Finset.mem_filter, Finset.mem_powerset, curvePart]
  change (if Z.card = 3 then s \ Z else Z) ⊆ s ∧ _
  split_ifs with h3
  · exact ⟨Finset.sdiff_subset, Or.inl (by rw [Finset.card_sdiff_of_subset hZs]; omega)⟩
  · refine ⟨hZs, ?_⟩
    rcases (by omega : Z.card = 1 ∨ Z.card = 2) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, _, hmin, fun b hb => s.min'_le b hb⟩

omit [LinearOrder V] in
/-- The value of a colour is decided by whether it vanishes. -/
theorem eq_iff_zero_iff (u w : ZMod 2) : u = w ↔ (u = 0 ↔ w = 0) := by
  revert u w
  decide

/-- A curve meets exactly the edges that its part separates. -/
theorem separates_curvePart_iff (C : Finset (Finset V × ℤ)) {p q : V} (hp : p ∈ s) (hq : q ∈ s)
    (hpq : p ≠ q) :
    (curvePart s C ∩ {p, q}).card = 1 ↔ vertexColour s C p ≠ vertexColour s C q := by
  rw [card_inter_pair_eq_one hpq, ne_eq, eq_iff_zero_iff]
  unfold curvePart
  split_ifs <;> simp [hp, hq, not_iff_not]

/-- The points of a reduced pattern on an edge with a property of their curves are counted by the
parts that separate the edge. -/
theorem IsReduced.card_on_edge (hR : P.IsReduced) (hs : s ∈ K.tets) {e : Finset V}
    (hes : e ⊆ s) (he : e.card = 2) {R : Finset V × ℤ → Prop}
    {R' : Finset (Finset V × ℤ) → Prop} [DecidablePred R] [DecidablePred R']
    (h : ∀ x : P.ptsIn s, x.1.1 = e → (R x ↔ R' (P.curve hs x))) :
    {x ∈ P.pts | x.1 = e ∧ R x}.card = ∑ U ∈ discParts s with (U ∩ e).card = 1,
      {C ∈ P.curvesIn s | curvePart s C = U ∧ R' C}.card := by
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 he
  have hps : p ∈ s := hes (by simp)
  have hqs : q ∈ s := hes (by simp)
  have key : {x ∈ P.pts | x.1 = {p, q} ∧ R x}.card =
      {C ∈ P.curvesIn s | (curvePart s C ∩ {p, q}).card = 1 ∧ R' C}.card := by
    refine Finset.card_bij (fun y hy => P.curve hs ⟨y, ?_⟩) ?_ ?_ ?_
    · obtain ⟨hy, hye, -⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_filter.2 ⟨hy, hye ▸ hes⟩
    · intro y hy
      exact Finset.mem_filter.2 ⟨(mem_curvesIn hs).2 ⟨_, rfl⟩,
        (separates_curvePart_iff _ hps hqs hpq).2 ((hR.exists_mem_curve_iff hs _ hps hqs hpq).1
          ⟨y, self_mem_curve hs _, (Finset.mem_filter.1 hy).2.1⟩),
        (h _ (Finset.mem_filter.1 hy).2.1).1 (Finset.mem_filter.1 hy).2.2⟩
    · intro y hy z hz h'
      have hz' : z ∈ P.ptsIn s := Finset.mem_filter.2
        ⟨(Finset.mem_filter.1 hz).1, (Finset.mem_filter.1 hz).2.1 ▸ hes⟩
      obtain ⟨_, hyz⟩ := mem_curve.1 (h'.symm.subset (self_mem_curve hs ⟨z, hz'⟩))
      exact congrArg Subtype.val
        (hR s hs _ _ hyz ((Finset.mem_filter.1 hy).2.1.trans (Finset.mem_filter.1 hz).2.1.symm))
    · intro C hC
      obtain ⟨hC, hsep, hR'⟩ := Finset.mem_filter.1 hC
      obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
      obtain ⟨y, hy, hye⟩ := (hR.exists_mem_curve_iff hs x hps hqs hpq).2
        ((separates_curvePart_iff _ hps hqs hpq).1 hsep)
      obtain ⟨h', hcur⟩ := curve_eq_of_mem hs hy
      exact ⟨y, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h').1, hye,
        (h ⟨y, h'⟩ hye).2 (hcur.symm ▸ hR')⟩, hcur⟩
  rw [key, Finset.card_eq_sum_card_fiberwise (f := curvePart s)
    (t := {U ∈ discParts s | (U ∩ {p, q}).card = 1})]
  · refine Finset.sum_congr rfl fun U hU => ?_
    rw [Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun C _ => ?_)
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1 ▸ (Finset.mem_filter.1 hU).2, h.2⟩, h.1⟩⟩
  · intro C hC
    obtain ⟨hC, hsep, -⟩ := Finset.mem_filter.1 hC
    obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
    exact Finset.mem_filter.2 ⟨hR.curvePart_mem hs x, hsep⟩

/-- The points of a reduced pattern on an edge are given by its normal coordinates in any
tetrahedron at that edge. -/
theorem IsReduced.count_eq_crossing (hR : P.IsReduced) (hs : s ∈ K.tets) {e : Finset V}
    (hes : e ⊆ s) (he : e.card = 2) : P.count e = crossing P.coord s e := by
  classical
  simpa [count, crossing, coord] using
    hR.card_on_edge hs hes he (R := fun _ => True) (R' := fun _ => True) fun _ _ => Iff.rfl

/-- In a reduced pattern two curves of one tetrahedron do not cut off different pairs. -/
theorem IsReduced.coord_quad (hR : P.IsReduced) (hs : s ∈ K.tets) {U W : Finset V}
    (hU : U ∈ discParts s) (hW : W ∈ discParts s) (hU2 : U.card = 2) (hW2 : W.card = 2)
    (hPU : P.coord s U ≠ 0) (hPW : P.coord s W ≠ 0) : U = W := by
  classical
  obtain ⟨C, hC'⟩ := Finset.card_ne_zero.1 hPU
  obtain ⟨D, hD'⟩ := Finset.card_ne_zero.1 hPW
  obtain ⟨hC, hCU⟩ := Finset.mem_filter.1 hC'
  obtain ⟨hD, hDW⟩ := Finset.mem_filter.1 hD'
  subst hCU hDW
  obtain ⟨x, rfl⟩ := (mem_curvesIn hs).1 hC
  obtain ⟨y, rfl⟩ := (mem_curvesIn hs).1 hD
  by_contra hne
  set C := P.curve hs x
  set D := P.curve hs y
  have hdisj : ∀ z ∈ D, z ∉ C := fun z hzD hzC => hne <| by
    obtain ⟨_, h₁⟩ := curve_eq_of_mem hs hzC
    obtain ⟨_, h₂⟩ := curve_eq_of_mem hs hzD
    rw [show C = D from h₁.symm.trans h₂]
  -- the colour of the first curve is constant along the second
  have hconst : ∀ z ∈ D, pointColour s C z = pointColour s C y := by
    have hcl : P.IsClosedIn s {z ∈ D | pointColour s C z = pointColour s C y} := by
      refine ⟨fun z hz => (isClosedIn_curve hs y).mem_pts z (Finset.mem_filter.1 hz).1,
        fun z hz => (isClosedIn_curve hs y).subset z (Finset.mem_filter.1 hz).1,
        fun z hz F hF hFs => ?_⟩
      obtain ⟨hz, he⟩ := Finset.mem_filter.1 hz
      exact Finset.mem_filter.2 ⟨(isClosedIn_curve hs y).partner_mem z hz F hF hFs,
        ((isClosedIn_curve hs x).pointColour_partner hs
          (isIncidence_of_mem_trianglesAt ((isClosedIn_curve hs y).mem_pts z hz) hF) hFs
          (hdisj z hz)).trans he⟩
    intro z hz
    exact (Finset.mem_filter.1 (hcl.curve_subset hs
      (Finset.mem_filter.2 ⟨self_mem_curve hs y, rfl⟩) hz)).2
  -- on an edge that the first curve misses, this colour is that of the ends
  have hcol : ∀ p q : V, p ∈ s → q ∈ s → p ≠ q →
      vertexColour s C p = vertexColour s C q → vertexColour s D p ≠ vertexColour s D q →
      vertexColour s C p = pointColour s C y := by
    intro p q hp hq hpq hCe hDe
    obtain ⟨z, hz, hze⟩ := (hR.exists_mem_curve_iff hs y hp hq hpq).2 hDe
    have hnoC : {c ∈ C | c.1 = z.1 ∧ c.2 < z.2} = ∅ :=
      Finset.filter_eq_empty_iff.2 fun c hc h =>
        ((hR.exists_mem_curve_iff hs x hp hq hpq).1 ⟨c, hc, h.1.trans hze⟩) hCe
    rw [← hconst z hz, pointColour, hnoC, dif_pos (by simp [hze]), Finset.card_empty,
      Nat.cast_zero, add_zero]
    have hm : z.1.min' (by simp [hze]) ∈ z.1 := Finset.min'_mem _ _
    generalize z.1.min' (by simp [hze]) = m at hm
    simp only [hze, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    exacts [rfl, hCe]
  have part : ∀ E : Finset (Finset V × ℤ), (curvePart s E).card = 2 →
      curvePart s E = {u ∈ s | vertexColour s E u = 0} ∧
        {u ∈ s | vertexColour s E u = 0}.card = 2 := by
    intro E hE
    have h4 := K.card_of_mem s hs
    unfold curvePart at hE ⊢
    split_ifs at hE ⊢ with h3
    · rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hE
      omega
    · exact ⟨rfl, hE⟩
  obtain ⟨eC, cC⟩ := part C hU2
  obtain ⟨eD, cD⟩ := part D hW2
  rw [eC, eD] at hne
  set Z := {u ∈ s | vertexColour s C u = 0}
  set W := {u ∈ s | vertexColour s D u = 0}
  have hsne : s.Nonempty := Finset.card_pos.1 (by rw [K.card_of_mem s hs]; norm_num)
  obtain ⟨m, hm⟩ : ∃ m, m = s.min' hsne := ⟨_, rfl⟩
  have hmC : m ∈ Z := Finset.mem_filter.2 ⟨hm ▸ s.min'_mem hsne,
    hm ▸ vertexColour_min' (fun c hc => P.card_fst hc) (isClosedIn_curve hs x).mem_pts hsne⟩
  have hmD : m ∈ W := Finset.mem_filter.2 ⟨hm ▸ s.min'_mem hsne,
    hm ▸ vertexColour_min' (fun c hc => P.card_fst hc) (isClosedIn_curve hs y).mem_pts hsne⟩
  -- an edge on each side of the first curve which the second one crosses
  have hin : Z ∩ W = {m} := by
    refine (Finset.eq_of_subset_of_card_le (by simp [hmC, hmD]) ?_).symm
    rw [Finset.card_singleton]
    by_contra h
    refine hne (Finset.eq_of_subset_of_card_le (fun u hu => ?_) (by omega))
    have : Z ∩ W = Z := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact (Finset.mem_inter.1 (this ▸ hu)).2
  obtain ⟨b, hb, hbm⟩ := Finset.exists_mem_ne (by omega : 1 < Z.card) m
  have hbW : b ∉ W := fun h => hbm (by simpa [hin] using Finset.mem_inter.2 ⟨hb, h⟩)
  obtain ⟨c, hc, hcm⟩ := Finset.exists_mem_ne (by omega : 1 < W.card) m
  have hcZ : c ∉ Z := fun h => hcm (by simpa [hin] using Finset.mem_inter.2 ⟨h, hc⟩)
  obtain ⟨d, hd, hdZW⟩ : ∃ d ∈ s, d ∉ Z ∧ d ∉ W := by
    by_contra h
    push Not at h
    have h4 := K.card_of_mem s hs
    have : s ⊆ Z ∪ W := fun u hu => Finset.mem_union.2
      ((em (u ∈ Z)).imp_right fun hz => h u hu hz)
    have := Finset.card_le_card this
    have hui := Finset.card_union_add_card_inter Z W
    rw [hin, Finset.card_singleton] at hui
    omega
  have hs' : ∀ {u}, u ∈ Z → u ∈ s := fun h => Finset.mem_of_mem_filter _ h
  have hsW : ∀ {u}, u ∈ W → u ∈ s := fun h => Finset.mem_of_mem_filter _ h
  simp only [Z, W, Finset.mem_filter, not_and] at hb hbW hc hcZ hdZW hmC hmD
  have h0 := hcol m b hmC.1 hb.1 (Ne.symm hbm) (by rw [hmC.2, hb.2])
    (by rw [hmD.2]; exact fun e => hbW hb.1 e.symm)
  have h1 := hcol c d hc.1 hd (fun e => hdZW.2 hd (e ▸ hc.2))
    ((by decide : ∀ u w : ZMod 2, u ≠ 0 → w ≠ 0 → u = w) _ _ (hcZ hc.1) (hdZW.1 hd))
    (by rw [hc.2]; exact fun e => hdZW.2 hd e.symm)
  exact hcZ hc.1 (h1.trans (h0.symm.trans hmC.2))

/-- The coordinates of a reduced pattern are admissible. -/
theorem IsReduced.isAdmissible_coord (hR : P.IsReduced) : K.IsAdmissible P.coord where
  quad _ hs _ hU _ hW := hR.coord_quad hs hU hW
  matching s hs t ht F hF hFs hFt a ha := by
    obtain ⟨b, c, hbc, hbc'⟩ := Finset.card_eq_two.1
      (show (F.erase a).card = 2 by rw [Finset.card_erase_of_mem ha, hF])
    have hb : b ∈ F.erase a := by simp [hbc']
    have hc : c ∈ F.erase a := by simp [hbc']
    rw [Finset.mem_erase] at hb hc
    obtain rfl : F = {a, b, c} := by rw [← Finset.insert_erase ha, hbc']
    have count : ∀ u ∈ K.tets, ({a, b, c} : Finset V) ⊆ u →
        P.count {a, b} + P.count {a, c} =
          P.count {b, c} + 2 * arcCount P.coord u {a, b, c} a := by
      intro u hu hsub
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
      rw [hR.count_eq_crossing hu (by simp [Finset.insert_subset_iff, hsub])
          (Finset.card_pair hb.1.symm),
        hR.count_eq_crossing hu (by simp [Finset.insert_subset_iff, hsub])
          (Finset.card_pair hc.1.symm),
        hR.count_eq_crossing hu (by simp [Finset.insert_subset_iff, hsub]) (Finset.card_pair hbc)]
      exact crossing_add_crossing _ _ hb.1.symm hc.1.symm hbc
    have := count s hs hFs
    have := count t ht hFt
    omega

end Pattern

end Canon.TetraComplex
