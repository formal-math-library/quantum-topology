/-
Coordinates on lists of tetrahedra read on a complex of tetrahedra.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscList
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector

/-!
# Coordinates on listed tetrahedra

When the members of a list are the tetrahedra of a complex, a list of seven numbers for each member
is a vector of normal coordinates, and the tests of admissibility on lists say that this vector is
admissible.

## Main definitions and results

* `NormalSurfaces.Haken.IsMemberList`, `NormalSurfaces.Haken.vectorOfList`,
  `NormalSurfaces.Haken.listOfVector`.
* `NormalSurfaces.Haken.IsMemberList.isAdmissibleList_iff`.
-/

open Canon Canon.TetraComplex NormalSurface TetrahedralGluing Finset

namespace NormalSurfaces.Haken

variable {N : ℕ} {ts : List (List ℕ)} {K : TetraComplex (Fin N)} {l : List ℕ}

variable (N) in
/-- The labels of the member `i`. -/
def memberSet (ts : List (List ℕ)) (i : ℕ) : Finset (Fin N) := {v | hasLabel ts i v = true}

variable (N) in
/-- The labels cut off by the part `j` of the member `i`. -/
def memberPart (ts : List (List ℕ)) (i j : ℕ) : Finset (Fin N) := {v | inPart ts i j v = true}

/-- The members are increasing lists of four labels below `N`, listed once, and they are the
tetrahedra of the complex. -/
structure IsMemberList (ts : List (List ℕ)) (K : TetraComplex (Fin N)) : Prop where
  /-- Each member has four labels. -/
  length_eq : ∀ m ∈ ts, m.length = 4
  /-- The labels increase. -/
  increasing : ∀ m ∈ ts, m.Pairwise (· < ·)
  /-- The labels are below `N`. -/
  lt : ∀ m ∈ ts, ∀ v ∈ m, v < N
  /-- No member is listed twice. -/
  nodup : ts.Nodup
  /-- The tetrahedra are the members. -/
  tets_eq : ∀ q, q ∈ K.tets ↔ ∃ m ∈ ts, q = Finset.univ.filter fun v : Fin N => (v : ℕ) ∈ m

variable (N) in
/-- The vector of a list of coordinates. -/
def vectorOfList (ts : List (List ℕ)) (l : List ℕ) (s U : Finset (Fin N)) : ℕ :=
  ∑ i ∈ range ts.length, ∑ j ∈ range 7,
    if memberSet N ts i = s ∧ memberPart N ts i j = U then discEntry l i j else 0

/-- The list of a vector of coordinates. -/
def listOfVector (ts : List (List ℕ)) (v : Finset (Fin N) → Finset (Fin N) → ℕ) : List ℕ :=
  (List.range (7 * ts.length)).map fun k =>
    v (memberSet N ts (k / 7)) (memberPart N ts (k / 7) (k % 7))

/-- Sums over seven entries for each member. -/
theorem sum_range_seven_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ T, ∑ k ∈ range (7 * T), f k = ∑ i ∈ range T, ∑ j ∈ range 7, f (7 * i + j)
  | 0 => rfl
  | T + 1 => by
      rw [Nat.mul_succ, sum_range_add, sum_range_seven_mul f T]
      exact (sum_range_succ _ T).symm

/-- A part of admissibility read on the parts only. -/
theorem arcCount_congr {v v' : Finset (Fin N) → Finset (Fin N) → ℕ} {s : Finset (Fin N)}
    (h : ∀ U ∈ discParts s, v s U = v' s U) (F : Finset (Fin N)) (a : Fin N) :
    arcCount v s F a = arcCount v' s F a :=
  sum_congr rfl fun U hU => h U (mem_filter.1 hU).1

/-- Admissibility depends on the values at the parts of the tetrahedra only. -/
theorem isAdmissible_congr {v v' : Finset (Fin N) → Finset (Fin N) → ℕ}
    (hv : K.IsAdmissible v) (h : ∀ s ∈ K.tets, ∀ U ∈ discParts s, v s U = v' s U) :
    K.IsAdmissible v' where
  quad s hs U hU W hW hU2 hW2 a b :=
    hv.quad s hs U hU W hW hU2 hW2 (h s hs U hU ▸ a) (h s hs W hW ▸ b)
  matching s hs t ht F hF hFs hFt a ha := by
    rw [← arcCount_congr (h s hs), ← arcCount_congr (h t ht)]
    exact hv.matching s hs t ht F hF hFs hFt a ha

namespace IsMemberList

variable (h : IsMemberList ts K)
include h

/-- The four labels of a member in order. -/
theorem exists_corners {i : ℕ} (hi : i < ts.length) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧ ts.getD i [] = [(a : ℕ), b, c, d] := by
  have hm : ts.getD i [] ∈ ts := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, ts.getD i [] = [a, b, c, d] := by
    have h4 := h.length_eq _ hm
    generalize ts.getD i [] = m at h4
    match m, h4 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have hp := h.increasing _ hm
  have hlt := h.lt _ hm
  rw [e] at hp hlt
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hp hlt
  exact ⟨⟨a, hlt.1⟩, ⟨b, hlt.2.1⟩, ⟨c, hlt.2.2.1⟩, ⟨d, hlt.2.2.2⟩, Fin.mk_lt_mk.2 hp.1.1,
    Fin.mk_lt_mk.2 hp.2.1.1, Fin.mk_lt_mk.2 hp.2.2.1, e⟩

omit h in
/-- The corners read from the list. -/
theorem cornerLabel_of_getD {i p : ℕ} {m : List ℕ} (e : ts.getD i [] = m) :
    cornerLabel ts i p = m.getD p 0 := by
  rw [cornerLabel, e]

/-- A member and its seven parts. -/
theorem exists_parts {i : ℕ} (hi : i < ts.length) :
    ∃ a b c d : Fin N, a < b ∧ b < c ∧ c < d ∧ memberSet N ts i = {a, b, c, d} ∧
      (∀ p < 4, cornerLabel ts i p = ([a, b, c, d].getD p a : ℕ)) ∧
      ∀ j < 7, memberPart N ts i j =
        [{a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}].getD j (∅ : Finset (Fin N)) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, e⟩ := h.exists_corners hi
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_, fun p hp => ?_, fun j hj => ?_⟩
  · ext v
    rw [memberSet, Finset.mem_filter, hasLabel, decide_eq_true_eq, List.idxOf_lt_length_iff, e]
    simp [Fin.val_inj]
  · rw [cornerLabel_of_getD e]
    interval_cases p <;> rfl
  · ext v
    have hv : ∀ x : Fin N, ((x : ℕ) = (v : ℕ)) ↔ v = x := fun x => by rw [Fin.val_inj, eq_comm]
    interval_cases j <;>
      simp [memberPart, inPart, partCorners, cornerLabel_of_getD e, hv]

/-- Membership in the tetrahedra. -/
theorem mem_tets {q : Finset (Fin N)} : q ∈ K.tets ↔ ∃ i < ts.length, memberSet N ts i = q := by
  have hset : ∀ i, i < ts.length → memberSet N ts i =
      Finset.univ.filter fun v : Fin N => (v : ℕ) ∈ ts.getD i [] := fun i _ => by
    ext v
    simp [memberSet, hasLabel, List.idxOf_lt_length_iff]
  rw [h.tets_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
    exact ⟨i, hi, by rw [hset i hi, List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, List.getElem_mem hi, by rw [hset i hi, List.getD_eq_getElem _ _ hi]⟩

/-- A member is a tetrahedron. -/
theorem memberSet_mem {i : ℕ} (hi : i < ts.length) : memberSet N ts i ∈ K.tets :=
  h.mem_tets.2 ⟨i, hi, rfl⟩

/-- Different members have different labels. -/
theorem memberSet_inj {i k : ℕ} (hi : i < ts.length) (hk : k < ts.length)
    (e : memberSet N ts i = memberSet N ts k) : i = k := by
  have hmem : ∀ {i : ℕ}, i < ts.length → ts.getD i [] ∈ ts := fun {i} hi => by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have hiff : ∀ x, x ∈ ts.getD i [] ↔ x ∈ ts.getD k [] := fun x => by
    by_cases hx : x < N
    · simpa [memberSet, hasLabel, List.idxOf_lt_length_iff] using Finset.ext_iff.1 e ⟨x, hx⟩
    · exact iff_of_false (fun hm => hx (h.lt _ (hmem hi) x hm))
        fun hm => hx (h.lt _ (hmem hk) x hm)
  have hnd : ∀ {m : List ℕ}, m ∈ ts → m.Nodup := fun hm => (h.increasing _ hm).imp fun hlt => hlt.ne
  have := ((List.perm_ext_iff_of_nodup (hnd (hmem hi)) (hnd (hmem hk))).2 hiff).eq_of_pairwise'
    (h.increasing _ (hmem hi)) (h.increasing _ (hmem hk))
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at this
  exact h.nodup.getElem_inj_iff.1 this

/-- The parts are those that elementary discs cut off. -/
theorem discParts_memberSet {i : ℕ} (hi : i < ts.length) :
    discParts (memberSet N ts i) = (range 7).image (memberPart N ts i) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, e, -, hp⟩ := h.exists_parts hi
  rw [e, discParts_four hab hbc hcd]
  ext U
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by norm_num, hp 0 (by norm_num)⟩, ⟨1, by norm_num, hp 1 (by norm_num)⟩,
      ⟨2, by norm_num, hp 2 (by norm_num)⟩, ⟨3, by norm_num, hp 3 (by norm_num)⟩,
      ⟨4, by norm_num, hp 4 (by norm_num)⟩, ⟨5, by norm_num, hp 5 (by norm_num)⟩,
      ⟨6, by norm_num, hp 6 (by norm_num)⟩]
  · rintro ⟨j, hj, rfl⟩
    rw [hp j hj]
    interval_cases j <;> simp

/-- A part is one of the parts of its member. -/
theorem memberPart_mem {i j : ℕ} (hi : i < ts.length) (hj : j < 7) :
    memberPart N ts i j ∈ discParts (memberSet N ts i) :=
  h.discParts_memberSet hi ▸ mem_image_of_mem _ (Finset.mem_range.2 hj)

/-- Different parts cut off different labels. -/
theorem memberPart_inj {i j k : ℕ} (hi : i < ts.length) (hj : j < 7) (hk : k < 7)
    (e : memberPart N ts i j = memberPart N ts i k) : j = k := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, -, -, hp⟩ := h.exists_parts hi
  have := hab.ne
  have := hbc.ne
  have := hcd.ne
  have := (hab.trans hbc).ne
  have := (hbc.trans hcd).ne
  have := (hab.trans (hbc.trans hcd)).ne
  rw [hp j hj, hp k hk] at e
  have ea := Finset.ext_iff.1 e a
  have eb := Finset.ext_iff.1 e b
  have ec := Finset.ext_iff.1 e c
  have ed := Finset.ext_iff.1 e d
  clear e
  interval_cases j <;> interval_cases k <;> simp_all [eq_comm]

/-- The vector of a list at a part. -/
theorem vectorOfList_apply {i j : ℕ} (hi : i < ts.length) (hj : j < 7) :
    vectorOfList N ts l (memberSet N ts i) (memberPart N ts i j) = discEntry l i j := by
  rw [vectorOfList, sum_eq_single i]
  · rw [sum_eq_single j]
    · rw [if_pos ⟨rfl, rfl⟩]
    · intro k hk hne
      rw [if_neg fun e => hne (h.memberPart_inj hi (Finset.mem_range.1 hk) hj e.2)]
    · exact fun hn => absurd (Finset.mem_range.2 hj) hn
  · intro k hk hne
    exact sum_eq_zero fun m _ => if_neg fun e =>
      hne (h.memberSet_inj (Finset.mem_range.1 hk) hi e.1)
  · exact fun hn => absurd (Finset.mem_range.2 hi) hn

/-- The list of a vector gives it back. -/
theorem vectorOfList_listOfVector (v : Finset (Fin N) → Finset (Fin N) → ℕ) :
    ∀ s ∈ K.tets, ∀ U ∈ discParts s, vectorOfList N ts (listOfVector ts v) s U = v s U := by
  intro s hs U hU
  obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 hs
  rw [h.discParts_memberSet hi] at hU
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hU
  rw [Finset.mem_range] at hj
  rw [h.vectorOfList_apply hi hj, discEntry, listOfVector,
    List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range, show (7 * i + j) / 7 = i by omega,
    show (7 * i + j) % 7 = j by omega]

/-- A sum over the parts of a member. -/
theorem sum_discParts {M : Type*} [AddCommMonoid M] {i : ℕ} (hi : i < ts.length)
    (p : Finset (Fin N) → Prop) [DecidablePred p] (g : Finset (Fin N) → M) :
    ∑ U ∈ discParts (memberSet N ts i) with p U, g U =
      ∑ j ∈ range 7, if p (memberPart N ts i j) then g (memberPart N ts i j) else 0 := by
  rw [Finset.sum_filter, h.discParts_memberSet hi, Finset.sum_image fun j hj k hk e =>
    h.memberPart_inj hi (Finset.mem_range.1 hj) (Finset.mem_range.1 hk) e]

/-- The discs between two labels are those of the vector. -/
theorem crossCount_eq {i : ℕ} (hi : i < ts.length) {u v : Fin N} (huv : u ≠ v) :
    crossCount ts l i u v = crossing (vectorOfList N ts l) (memberSet N ts i) {u, v} := by
  rw [crossing, h.sum_discParts hi, crossCount, sumBelow_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [h.vectorOfList_apply hi (Finset.mem_range.1 hj)]
  simp only [card_inter_pair_eq_one huv, memberPart, Finset.mem_filter, Finset.mem_univ, true_and]
  cases inPart ts i j u <;> cases inPart ts i j v <;> simp

/-- The arcs round a label are those of the vector. -/
theorem cornerCount_eq {i : ℕ} (hi : i < ts.length) {a b d : Fin N} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) :
    cornerCount ts l i a b d = arcCount (vectorOfList N ts l) (memberSet N ts i) {a, b, d} a := by
  rw [arcCount, h.sum_discParts hi, cornerCount, sumBelow_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [h.vectorOfList_apply hi (Finset.mem_range.1 hj)]
  simp only [inter_three_iff hab had hbd, memberPart, Finset.mem_filter, Finset.mem_univ, true_and]
  cases inPart ts i j a <;> cases inPart ts i j b <;> cases inPart ts i j d <;> simp

/-- A corner of a member is a label of it. -/
theorem exists_corner {i p : ℕ} (hi : i < ts.length) (hp : p < 4) :
    ∃ a : Fin N, cornerLabel ts i p = a ∧ a ∈ memberSet N ts i := by
  obtain ⟨a, b, c, d, -, -, -, e, hc, -⟩ := h.exists_parts hi
  refine ⟨[a, b, c, d].getD p a, hc p hp, ?_⟩
  rw [e]
  interval_cases p <;> simp

/-- A label of a member is one of its corners. -/
theorem exists_of_mem_memberSet {i : ℕ} (hi : i < ts.length) {v : Fin N}
    (hv : v ∈ memberSet N ts i) : ∃ p < 4, cornerLabel ts i p = v := by
  obtain ⟨a, b, c, d, -, -, -, e, hc, -⟩ := h.exists_parts hi
  rw [e] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [⟨0, by norm_num, hc 0 (by norm_num)⟩, ⟨1, by norm_num, hc 1 (by norm_num)⟩,
    ⟨2, by norm_num, hc 2 (by norm_num)⟩, ⟨3, by norm_num, hc 3 (by norm_num)⟩]

/-- The corners of a member have different labels. -/
theorem cornerLabel_inj {i p q : ℕ} (hi : i < ts.length) (hp : p < 4) (hq : q < 4)
    (e : cornerLabel ts i p = cornerLabel ts i q) : p = q := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, -, hc, -⟩ := h.exists_parts hi
  rw [hc p hp, hc q hq, Fin.val_inj] at e
  have := hab.ne
  have := hbc.ne
  have := hcd.ne
  have := (hab.trans hbc).ne
  have := (hbc.trans hcd).ne
  have := (hab.trans (hbc.trans hcd)).ne
  interval_cases p <;> interval_cases q <;> simp_all

/-- The matching test says that the arcs agree. -/
theorem isMatchedList_iff : isMatchedList ts l = true ↔
    ∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ F : Finset (Fin N), F.card = 3 → F ⊆ s → F ⊆ t → ∀ a ∈ F,
      arcCount (vectorOfList N ts l) s F a = arcCount (vectorOfList N ts l) t F a := by
  simp only [isMatchedList, allBelow_iff, isMatchedAt, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · intro H s hs t ht F hF hFs hFt a ha
    obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 hs
    obtain ⟨k, hk, rfl⟩ := h.mem_tets.1 ht
    obtain ⟨b, d, hbd, e⟩ := Finset.card_eq_two.1
      (show (F.erase a).card = 2 by rw [Finset.card_erase_of_mem ha, hF])
    have hb : b ∈ F ∧ b ≠ a := by
      have : b ∈ F.erase a := by simp [e]
      exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
    have hd : d ∈ F ∧ d ≠ a := by
      have : d ∈ F.erase a := by simp [e]
      exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
    obtain rfl : F = {a, b, d} := by rw [← Finset.insert_erase ha, e]
    obtain ⟨p, hp, ep⟩ := h.exists_of_mem_memberSet hi (hFs ha)
    obtain ⟨q, hq, eq'⟩ := h.exists_of_mem_memberSet hi (hFs hb.1)
    obtain ⟨r, hr, er⟩ := h.exists_of_mem_memberSet hi (hFs hd.1)
    have lab : ∀ {x : Fin N}, x ∈ ({a, b, d} : Finset (Fin N)) → hasLabel ts k x = true :=
      fun hx => (Finset.mem_filter.1 (hFt hx)).2
    rcases H i hi k hk p hp q hq r hr with (e' | e' | e') | e' | e'
    · exact absurd (Fin.ext (by rw [← ep, ← eq', e'])) hb.2.symm
    · exact absurd (Fin.ext (by rw [← ep, ← er, e'])) hd.2.symm
    · exact absurd (Fin.ext (by rw [← eq', ← er, e'])) hbd
    · rw [ep, eq', er] at e'
      simp [lab ha, lab hb.1, lab hd.1] at e'
    · rw [ep, eq', er] at e'
      rw [← h.cornerCount_eq hi hb.2.symm hd.2.symm hbd,
        ← h.cornerCount_eq hk hb.2.symm hd.2.symm hbd]
      exact e'
  · intro H i hi k hk p hp q hq r hr
    by_cases hpq : p = q
    · exact Or.inl (Or.inl hpq)
    by_cases hpr : p = r
    · exact Or.inl (Or.inr (Or.inl hpr))
    by_cases hqr : q = r
    · exact Or.inl (Or.inr (Or.inr hqr))
    obtain ⟨a, ea, ha⟩ := h.exists_corner hi hp
    obtain ⟨b, eb, hb⟩ := h.exists_corner hi hq
    obtain ⟨d, ed, hd⟩ := h.exists_corner hi hr
    rw [ea, eb, ed]
    by_cases hlab : hasLabel ts k a = true ∧ hasLabel ts k b = true ∧ hasLabel ts k d = true
    swap
    · refine Or.inr (Or.inl ?_)
      simpa [Bool.and_eq_true] using hlab
    refine Or.inr (Or.inr ?_)
    have hab : a ≠ b := fun e => hpq (h.cornerLabel_inj hi hp hq (by rw [ea, eb, e]))
    have had : a ≠ d := fun e => hpr (h.cornerLabel_inj hi hp hr (by rw [ea, ed, e]))
    have hbd : b ≠ d := fun e => hqr (h.cornerLabel_inj hi hq hr (by rw [eb, ed, e]))
    rw [h.cornerCount_eq hi hab had hbd, h.cornerCount_eq hk hab had hbd]
    exact H _ (h.memberSet_mem hi) _ (h.memberSet_mem hk) _
      (Finset.card_eq_three.2 ⟨a, b, d, hab, had, hbd, rfl⟩)
      (by simp [Finset.insert_subset_iff, ha, hb, hd])
      (by simp [Finset.insert_subset_iff, memberSet, hlab.1, hlab.2.1, hlab.2.2]) a (by simp)

/-- The parts with two labels are the last three. -/
theorem card_memberPart_eq_two_iff {i j : ℕ} (hi : i < ts.length) (hj : j < 7) :
    (memberPart N ts i j).card = 2 ↔ 4 ≤ j := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, -, -, hp⟩ := h.exists_parts hi
  have := hab.ne
  have := (hab.trans hbc).ne
  have := (hab.trans (hbc.trans hcd)).ne
  rw [hp j hj]
  interval_cases j <;> simp [*]

/-- The quadrilateral test says that each member has one kind. -/
theorem isQuadList_iff : isQuadList ts l = true ↔
    ∀ s ∈ K.tets, ∀ U ∈ discParts s, ∀ W ∈ discParts s, U.card = 2 → W.card = 2 →
      vectorOfList N ts l s U ≠ 0 → vectorOfList N ts l s W ≠ 0 → U = W := by
  simp only [isQuadList, allBelow_iff, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro H s hs U hU W hW hU2 hW2 hU0 hW0
    obtain ⟨i, hi, rfl⟩ := h.mem_tets.1 hs
    rw [h.discParts_memberSet hi, Finset.mem_image] at hU hW
    obtain ⟨j, hj, rfl⟩ := hU
    obtain ⟨k, hk, rfl⟩ := hW
    rw [Finset.mem_range] at hj hk
    rw [h.card_memberPart_eq_two_iff hi hj] at hU2
    rw [h.card_memberPart_eq_two_iff hi hk] at hW2
    rw [h.vectorOfList_apply hi hj] at hU0
    rw [h.vectorOfList_apply hi hk] at hW0
    rcases H i hi (j - 4) (by omega) (k - 4) (by omega) with e | e | e
    · rw [show j = k by omega]
    · exact absurd (by rwa [show 4 + (j - 4) = j by omega] at e) hU0
    · exact absurd (by rwa [show 4 + (k - 4) = k by omega] at e) hW0
  · intro H i hi j hj k hk
    by_cases hU0 : discEntry l i (4 + j) = 0
    · exact Or.inr (Or.inl hU0)
    by_cases hW0 : discEntry l i (4 + k) = 0
    · exact Or.inr (Or.inr hW0)
    refine Or.inl ?_
    have e := h.memberPart_inj hi (j := 4 + j) (k := 4 + k) (by omega) (by omega)
      (H _ (h.memberSet_mem hi) _ (h.memberPart_mem hi (by omega)) _
        (h.memberPart_mem hi (by omega)) ((h.card_memberPart_eq_two_iff hi (by omega)).2 (by omega))
        ((h.card_memberPart_eq_two_iff hi (by omega)).2 (by omega))
        (by rwa [h.vectorOfList_apply hi (by omega)]) (by rwa [h.vectorOfList_apply hi (by omega)]))
    omega

/-- **The test of admissibility.** -/
theorem isAdmissibleList_iff :
    isAdmissibleList ts l = true ↔ K.IsAdmissible (vectorOfList N ts l) := by
  rw [isAdmissibleList, Bool.and_eq_true, h.isMatchedList_iff, h.isQuadList_iff]
  exact ⟨fun hl => ⟨hl.2, hl.1⟩, fun hv => ⟨hv.matching, hv.quad⟩⟩

end IsMemberList

end NormalSurfaces.Haken
