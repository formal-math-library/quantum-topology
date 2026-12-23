/-
The tetrahedra, sides and signs of the pieces of a banded list.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscCode
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.SideCounts

/-!
# The combinatorics of a banded list

No tetrahedron of the list meets two end triangles, so a triangle of the list that lies in a band
is an end triangle.  Off the end triangles the pieces have the tetrahedra, sides and coefficients
of the banded list.  So each piece is signed, and each of its sides has one colour: an end
triangle is joined to the other by sides of its band.

## Main results

* `LowDimensionalTopology.DiscDatum.mem_tetraList_bandedList`.
* `LowDimensionalTopology.DiscDatum.mem_endTriangles_of_subset`.
* `LowDimensionalTopology.DiscDatum.membersOver_piece`, `faceCoeff_piece`.
* `LowDimensionalTopology.DiscDatum.boundsTest_piece`, `side_coeff_piece`, `colours_side`.
-/

open LowDimensionalTopology.ListedGroup
open Manifold3 (IsTetrahedronList)
open NormalSurfaces (tetraList sortLabels mem_tetraList mem_sortLabels)
open NormalSurfaces.Haken (componentList sharesLabel sharesLabel_iff mem_componentList_iff
  mem_of_mem_componentList isTetrahedronList_componentList)

namespace LowDimensionalTopology

/-- Sorted members keep their labels. -/
theorem mem_sortLabels_of_mem {c : ℕ × List (List ℕ)} (hc : IsTetrahedronList c) {k : List ℕ}
    (hk : k ∈ c.2) {v : ℕ} : v ∈ sortLabels c.1 k ↔ v ∈ k :=
  mem_sortLabels.trans (and_iff_right_of_imp fun h => ((hc k hk).2.2 v h).2)

/-- The sorted tetrahedra of a list make a list of tetrahedra. -/
theorem isTetrahedronList_tetraList {c : ℕ × List (List ℕ)} (hc : IsTetrahedronList c) :
    IsTetrahedronList (c.1, tetraList c) := by
  intro l hl
  obtain ⟨k, hk, hmem, hinc, h4⟩ := exists_member_of_mem_tetraList hc hl
  exact ⟨h4, hinc.imp fun h => h.ne, fun v hv => (hc k hk).2.2 v ((hmem v).1 hv)⟩

/-- The first place of two predicates alike on the list. -/
theorem findIdx_eq_of_forall_mem {α : Type*} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.findIdx p = l.findIdx q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findIdx_cons, List.findIdx_cons, h a List.mem_cons_self,
      findIdx_eq_of_forall_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- A first member of a component is a member. -/
theorem mem_of_mem_componentStarts {d : ℕ × List (List ℕ)} {r : List ℕ}
    (h : r ∈ componentStarts d) : r ∈ d.2 :=
  (List.mem_filter.1 h).1

namespace DiscDatum

variable {D : DiscDatum}

/-- A band is six labels. -/
theorem exists_eq_of_mem_bands (hB : isBands D.1 D.2.1 = true) {q : List ℕ} (hq : q ∈ D.2.1) :
    ∃ a b e a' b' e', q = [a, b, e, a', b', e'] ∧ q.Nodup := by
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hB
  have hnd : D.2.1.flatten.Nodup := List.nodup_iff_injective_getElem.2 fun i j e => Fin.ext <| by
    have hi := hB.1.1.2 i i.2
    have hj := hB.1.1.2 j j.2
    rw [List.getD_eq_getElem _ _ i.2] at hi
    rw [List.getD_eq_getElem _ _ j.2] at hj
    rw [← hi, ← hj]
    exact congrArg (D.2.1.flatten.idxOf ·) e
  have hqn : q.Nodup := (List.nodup_flatten.1 hnd).1 q hq
  match q, hB.1.1.1 q hq with
  | [a, b, e, a', b', e'], _ => exact ⟨a, b, e, a', b', e', rfl, hqn⟩

/-- Two bands with a common label are equal. -/
theorem eq_of_mem_bands (hB : isBands D.1 D.2.1 = true) {q q' : List ℕ} (hq : q ∈ D.2.1)
    (hq' : q' ∈ D.2.1) {x : ℕ} (hx : x ∈ q) (hx' : x ∈ q') : q = q' := by
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hB
  have hnd : D.2.1.flatten.Nodup := List.nodup_iff_injective_getElem.2 fun i j e => Fin.ext <| by
    have hi := hB.1.1.2 i i.2
    have hj := hB.1.1.2 j j.2
    rw [List.getD_eq_getElem _ _ i.2] at hi
    rw [List.getD_eq_getElem _ _ j.2] at hj
    rw [← hi, ← hj]
    exact congrArg (D.2.1.flatten.idxOf ·) e
  by_contra hne
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq'
  have hpair := List.pairwise_iff_getElem.1 (List.nodup_flatten.1 hnd).2
  rcases lt_trichotomy i j with h | rfl | h
  exacts [hpair i j hi hj h hx hx', hne rfl, hpair j i hj hi h hx' hx]

/-- An end triangle has the labels of a side of the list. -/
theorem exists_side_of_mem_endTriangles (hP : IsTetrahedronList D.1)
    (hB : isBands D.1 D.2.1 = true) {t : List ℕ} (ht : t ∈ endTriangles D.2.1) :
    ∃ u ∈ sideList D.1, ∀ x, x ∈ u ↔ x ∈ t := by
  have hB' := hB
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at hB'
  obtain ⟨u, hu, htu⟩ := hB'.1.2 t ht
  obtain ⟨q, hq, htq⟩ := List.mem_flatMap.1 ht
  obtain ⟨a, b, e, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  obtain ⟨hinc, h3, -, -⟩ := (mem_sideList_iff hP).1 hu
  have htnd : t.Nodup ∧ t.length = 3 := by
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
      or_false] at htq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases htq with rfl | rfl <;> simp [hnd]
  have hsub : t ⊆ u := fun x hx => by
    obtain ⟨v, hv, rfl⟩ := htu x hx
    exact hv
  have hperm : t.Perm u := (htnd.1.subperm hsub).perm_of_length_le (by rw [h3, htnd.2])
  exact ⟨u, hu, fun x => hperm.mem_iff.symm⟩

/-- The banded list is one of tetrahedra. -/
theorem isTetrahedronList_bandedList (hP : IsTetrahedronList D.1)
    (hB : isBands D.1 D.2.1 = true) : IsTetrahedronList (bandedList D) := by
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · exact hP l hl
  obtain ⟨q, hq, hlq⟩ := List.mem_flatMap.1 hl
  obtain ⟨a, b, e, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  have hlab : ∀ t ∈ endTriangles D.2.1, ∀ x ∈ t, 1 ≤ x ∧ x ≤ D.1.1 := by
    intro t ht x hx
    obtain ⟨u, hu, he⟩ := exists_side_of_mem_endTriangles hP hB ht
    obtain ⟨M, hM, huM⟩ := exists_superset_of_mem_sideList hu
    exact (hP M hM).2.2 x (huM ((he x).2 hx))
  have h1 : ∀ x ∈ [a, b, e], 1 ≤ x ∧ x ≤ D.1.1 := hlab _
    (List.mem_flatMap.2 ⟨_, hq, by simp⟩)
  have h2 : ∀ x ∈ [a', b', e'], 1 ≤ x ∧ x ≤ D.1.1 := hlab _
    (List.mem_flatMap.2 ⟨_, hq, by simp⟩)
  simp only [List.forall_mem_cons] at h1 h2
  simp only [prism, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false] at hlq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hlq with rfl | rfl | rfl <;>
    simp [hnd, h1.1, h1.2.1, h1.2.2.1, h2.1, h2.2.1, h2.2.2.1, banded]

/-- The tetrahedra of the banded list are those of the list and those of the prisms. -/
theorem mem_tetraList_bandedList {l : List ℕ} :
    l ∈ tetraList (bandedList D) ↔ l ∈ tetraList D.1 ∨
      ∃ q ∈ D.2.1, ∃ t ∈ prism q, sortLabels D.1.1 t = l := by
  simp only [mem_tetraList, banded, List.mem_append, List.mem_flatMap]
  constructor
  · rintro ⟨k, hk | ⟨q, hq, hkq⟩, h⟩
    exacts [.inl ⟨k, hk, h⟩, .inr ⟨q, hq, k, hkq, h⟩]
  · rintro (⟨k, hk, h⟩ | ⟨q, hq, k, hkq, h⟩)
    exacts [⟨k, .inl hk, h⟩, ⟨k, .inr ⟨q, hq, hkq⟩, h⟩]

/-- The labels of a tetrahedron of a prism are labels of the band. -/
theorem subset_of_mem_prism (hB : isBands D.1 D.2.1 = true) {q t : List ℕ} (hq : q ∈ D.2.1)
    (ht : t ∈ prism q) : t ⊆ q := by
  obtain ⟨a, b, e, a', b', e', rfl, -⟩ := exists_eq_of_mem_bands hB hq
  simp only [prism, List.getD_cons_zero, List.getD_cons_succ, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl <;> simp

/-- A tetrahedron of the list has labels of one end of a band at most. -/
theorem false_of_two_ends (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    {q : List ℕ} (hq : q ∈ D.2.1) {l : List ℕ} (hl : l ∈ tetraList D.1) {x y : ℕ} (hxl : x ∈ l)
    (hyl : y ∈ l) (hx : x ∈ q.take 3) (hy : y ∈ q.drop 3) : False := by
  obtain ⟨a, b, e, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  have hmi : [a, b, e] ∈ endTriangles D.2.1 := List.mem_flatMap.2 ⟨_, hq, by simp⟩
  have hmj : [a', b', e'] ∈ endTriangles D.2.1 := List.mem_flatMap.2 ⟨_, hq, by simp⟩
  obtain ⟨i, hi, hti⟩ := List.mem_iff_getElem.1 hmi
  obtain ⟨j, hj, htj⟩ := List.mem_iff_getElem.1 hmj
  obtain ⟨k, hk, hmem, -, -⟩ := exists_member_of_mem_tetraList hP hl
  simp only [isBands, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hB
  have h := hB.2 k hk i hi j hj
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj, hti, htj,
    sharesLabel_iff.2 ⟨x, (hmem x).1 hxl, by simpa using hx⟩,
    sharesLabel_iff.2 ⟨y, (hmem y).1 hyl, by simpa using hy⟩] at h
  have hij : i = j := by simpa using h
  subst hij
  rw [hti] at htj
  simp at htj
  simp [htj] at hnd

/-- **A triangle of the list in a band is an end triangle.** -/
theorem mem_endTriangles_of_subset (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    {u : List ℕ} (hu : u.Pairwise (· < ·)) (h3 : u.length = 3) {q : List ℕ} (hq : q ∈ D.2.1)
    (huq : u ⊆ q) {l : List ℕ} (hl : l ∈ tetraList D.1) (hul : u ⊆ l) :
    u ∈ sideList D.1 ∧ ∃ t ∈ endTriangles D.2.1, ∀ x, x ∈ u ↔ x ∈ t := by
  obtain ⟨a, b, e, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  obtain ⟨t, ht, hut⟩ : ∃ t ∈ endTriangles D.2.1, u ⊆ t ∧ t.length = 3 := by
    have hin : ∀ x ∈ u, x ∈ [a, b, e] ∨ x ∈ [a', b', e'] := fun x hx => by
      have := huq hx
      simp at this ⊢
      tauto
    by_cases h : ∀ x ∈ u, x ∈ [a, b, e]
    · exact ⟨[a, b, e], List.mem_flatMap.2 ⟨_, hq, by simp⟩, h, rfl⟩
    · push Not at h
      obtain ⟨y, hy, hy'⟩ := h
      refine ⟨[a', b', e'], List.mem_flatMap.2 ⟨_, hq, by simp⟩, fun x hx => ?_, rfl⟩
      refine (hin x hx).resolve_left fun hx' => false_of_two_ends hP hB hq hl (hul hx) (hul hy)
        (by simpa using hx') (by simpa using (hin y hy).resolve_left hy')
  obtain ⟨hut, ht3⟩ := hut
  have hperm : u.Perm t :=
    (List.Nodup.subperm (hu.imp fun {x y} (h : x < y) => h.ne) hut).perm_of_length_le
      (by rw [h3, ht3])
  obtain ⟨u', hu', he⟩ := exists_side_of_mem_endTriangles hP hB ht
  refine ⟨?_, t, ht, fun x => hperm.mem_iff⟩
  rwa [eq_of_pairwise_lt hu ((mem_sideList_iff hP).1 hu').1
    fun x => hperm.mem_iff.trans (he x).symm]

/-- The tetrahedra of a component are its members. -/
theorem mem_tetraList_componentList (hP : IsTetrahedronList D.1) {r : List ℕ}
    (hr : r ∈ tetraList D.1) {m : List ℕ} :
    m ∈ tetraList (componentList (D.1.1, tetraList D.1) r) ↔
      m ∈ (componentList (D.1.1, tetraList D.1) r).2 := by
  rw [mem_tetraList]
  have hself : ∀ k ∈ (componentList (D.1.1, tetraList D.1) r).2, sortLabels D.1.1 k = k :=
    fun k hk => by
      have hk' := mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hk
      obtain ⟨-, -, -, hinc, -⟩ := exists_member_of_mem_tetraList hP hk'
      exact eq_of_pairwise_lt (pairwise_sortLabels _ _) hinc fun v =>
        mem_sortLabels_of_mem (c := (D.1.1, tetraList D.1)) (isTetrahedronList_tetraList hP) hk'
  exact ⟨fun ⟨k, hk, h⟩ => h ▸ (hself k hk).symm ▸ hk, fun h => ⟨m, h, hself m h⟩⟩

/-- The tetrahedra of a component are those of the list that share a label with one of them. -/
theorem membersOver_piece (hP : IsTetrahedronList D.1) {r : List ℕ} (hr : r ∈ tetraList D.1)
    {u : List ℕ} {l : List ℕ} (hl : l ∈ (componentList (D.1.1, tetraList D.1) r).2) (hul : u ⊆ l)
    (hne : u ≠ []) :
    membersOver (componentList (D.1.1, tetraList D.1) r) u = membersOver D.1 u := by
  have hT := @mem_tetraList_componentList D hP r hr
  ext m
  simp only [mem_membersOver, hT]
  refine ⟨fun ⟨hm, hum⟩ => ⟨mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hm, hum⟩,
    fun ⟨hm, hum⟩ => ⟨?_, hum⟩⟩
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  exact (mem_componentList_iff (d := (D.1.1, tetraList D.1)) hr).2
    (((mem_componentList_iff (d := (D.1.1, tetraList D.1)) hr).1 hl).tail
      ⟨hm, sharesLabel_iff.2 ⟨x, hul hx, hum hx⟩⟩)

/-- Off the bands the banded list has the tetrahedra of the list. -/
theorem membersOver_bandedList (hB : isBands D.1 D.2.1 = true)
    {u : List ℕ} (hout : ∀ q ∈ D.2.1, ¬ u ⊆ q) :
    membersOver (bandedList D) u = membersOver D.1 u := by
  ext m
  simp only [mem_membersOver, mem_tetraList_bandedList]
  refine ⟨fun ⟨h, hum⟩ => ⟨h.resolve_right ?_, hum⟩, fun ⟨h, hum⟩ => ⟨.inl h, hum⟩⟩
  rintro ⟨q, hq, t, ht, rfl⟩
  exact hout q hq fun x hx => subset_of_mem_prism hB hq ht (mem_sortLabels.1 (hum hx)).2

/-- The signs on a component. -/
theorem getD_signsOn {e : ℕ × List (List ℕ)} {l : List ℕ} (hl : l ∈ tetraList e) :
    (signsOn D e).getD ((tetraList e).idxOf l) false =
      D.2.2.1.getD ((tetraList (bandedList D)).idxOf l) false := by
  have hi := List.idxOf_lt_length_iff.2 hl
  rw [signsOn, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_idxOf]

variable {r : List ℕ}

/-- **Off the bands the coefficients of a piece are those of the banded list.** -/
theorem faceCoeff_piece (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hr : r ∈ tetraList D.1) {u : List ℕ} (hu : u.Pairwise (· < ·)) (h3 : u.length = 3)
    {l : List ℕ} (hl : l ∈ (componentList (D.1.1, tetraList D.1) r).2) (hul : u ⊆ l)
    (hout : ∀ q ∈ D.2.1, ¬ u ⊆ q) :
    faceCoeff (signedFaces (tetraList (componentList (D.1.1, tetraList D.1) r))
        (signsOn D (componentList (D.1.1, tetraList D.1) r))) u =
      faceCoeff (signedFaces (tetraList (bandedList D)) D.2.2.1) u := by
  rw [faceCoeff_eq_sum (isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr) hu h3,
    faceCoeff_eq_sum (isTetrahedronList_bandedList hP hB) hu h3, membersOver_bandedList hB hout,
    ← membersOver_piece hP hr hl hul (by rintro rfl; simp at h3)]
  exact Finset.sum_congr rfl fun m hm => by rw [getD_signsOn (mem_membersOver.1 hm).1]

/-- **Every side of a piece is taken once.** -/
theorem side_coeff_piece {e : ℕ × List (List ℕ)} (he : IsTetrahedronList e) (s : List Bool)
    {u : List ℕ} (hu : u ∈ sideList e) :
    faceCoeff (signedFaces (tetraList e) s) u = 1 ∨
      faceCoeff (signedFaces (tetraList e) s) u = -1 := by
  obtain ⟨hinc, h3, -, h1⟩ := (mem_sideList_iff he).1 hu
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 h1
  obtain ⟨hlT, hul⟩ := mem_membersOver.1 (hl ▸ Finset.mem_singleton_self l)
  obtain ⟨-, -, -, hlinc, h4⟩ := exists_member_of_mem_tetraList he hlT
  rw [faceCoeff_eq_sum he hinc h3, hl, Finset.sum_singleton]
  exact faceCoeff_tetraFaces_eq_or hlinc h4 hinc h3 hul _

/-- **The signs of the banded list sign each component.** -/
theorem boundsTest_piece (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hs : isSigned (bandedList D) D.2.2.1 = true) (hr : r ∈ tetraList D.1) :
    boundsTest (tetraList (componentList (D.1.1, tetraList D.1) r))
      (signsOn D (componentList (D.1.1, tetraList D.1) r))
      (sideList (componentList (D.1.1, tetraList D.1) r)) = true := by
  set e := componentList (D.1.1, tetraList D.1) r
  have he : IsTetrahedronList e :=
    isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr
  refine List.all_eq_true.2 fun p hp => ?_
  obtain ⟨i, hi, j, hj⟩ := mem_signedFaces hp
  have hlT : (tetraList e).getD i [] ∈ tetraList e := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  obtain ⟨k, hk, hmem, hlinc, h4⟩ := exists_member_of_mem_tetraList he hlT
  set l := (tetraList e).getD i []
  obtain ⟨hu, h3⟩ : p.1.Pairwise (· < ·) ∧ p.1.length = 3 := by
    rw [hj]
    obtain ⟨x, y, z, w, hl⟩ : ∃ x y z w, l = [x, y, z, w] := by
      match l, h4 with
      | [x, y, z, w], _ => exact ⟨x, y, z, w, rfl⟩
    rw [hl] at hlinc ⊢
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hlinc
    fin_cases j <;> simp [faceWithout, hlinc]
  have hul : p.1 ⊆ l := (exists_faceWithout_iff hlinc h4 hu h3).1 ⟨j, hj.symm⟩
  have huk : p.1 ⊆ k := fun x hx => (hmem x).1 (hul hx)
  have hkP := mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hk
  have hpos : 0 < (membersOver e p.1).card :=
    Finset.card_pos.2 ⟨l, mem_membersOver.2 ⟨hlT, hul⟩⟩
  by_cases h1 : (membersOver e p.1).card = 1
  · refine Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨p.1, ?_, decide_eq_true rfl⟩))
    exact (mem_sideList_iff he).2 ⟨hu, h3, fun a ha => ((he k hk).2.2 a (huk ha)).2, h1⟩
  have hne : p.1 ≠ [] := by intro h; simp [h] at h3
  have hout : ∀ q ∈ D.2.1, ¬ p.1 ⊆ q := fun q hq hsub => h1 (by
    rw [membersOver_piece hP hr hk huk hne]
    exact ((mem_sideList_iff hP).1
      (mem_endTriangles_of_subset hP hB hu h3 hq hsub hkP huk).1).2.2.2)
  refine Bool.or_eq_true_iff.2 (.inr (decide_eq_true ?_))
  have hR := isTetrahedronList_bandedList hP hB
  rw [faceCoeff_piece hP hB hr hu h3 hk huk hout]
  -- the triangle is a face of the banded list, and no side of it
  have hkR : k ∈ tetraList (bandedList D) := mem_tetraList_bandedList.2 (.inl hkP)
  obtain ⟨-, -, -, hkinc, hk4⟩ := exists_member_of_mem_tetraList hR hkR
  obtain ⟨j', hj'⟩ := (exists_faceWithout_iff hkinc hk4 hu h3).2 huk
  obtain ⟨n, hn, hnk⟩ := List.mem_iff_getElem.1 hkR
  have hb := (Bool.and_eq_true _ _).mp hs |>.1
  obtain ⟨x, hx, hxu⟩ : ∃ x ∈ signedFaces (tetraList (bandedList D)) D.2.2.1, x.1 = p.1 := by
    refine ⟨(p.1, paritySign ((if D.2.2.1.getD n false then 0 else 1) + ((j' : ℕ) : ZMod 2))),
      List.mem_flatMap.2 ⟨n, List.mem_range.2 hn, ?_⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hn, hnk, tetraFaces_eq]
    exact List.mem_map.2 ⟨j', List.mem_finRange _, by rw [hj']⟩
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 hb x hx) with h | h
  · obtain ⟨v, hv, hvu⟩ := List.any_eq_true.1 h
    have := ((mem_sideList_iff hR).1 hv).2.2.2
    rw [of_decide_eq_true hvu, hxu, membersOver_bandedList hB hout,
      ← membersOver_piece hP hr hk huk hne] at this
    exact absurd this h1
  · rw [← hxu]
    exact of_decide_eq_true h

/-- Labels in one side of the banded list have one colour. -/
theorem colours_eq_of_side (hR : IsTetrahedronList (bandedList D)) {u : List ℕ}
    (hu : u ∈ sideList (bandedList D)) {a b : ℕ} (ha : a ∈ u) (hb : b ∈ u) :
    (colours D).getD a 0 = (colours D).getD b 0 := by
  have hle := ((mem_sideList_iff hR).1 hu).2.2.1
  have haN : a < D.1.1 + 1 := Nat.lt_succ_of_le (hle a ha)
  have hbN : b < D.1.1 + 1 := Nat.lt_succ_of_le (hle b hb)
  simp only [colours]
  rw [List.getD_eq_getElem _ _ (by simpa using haN),
    List.getD_eq_getElem _ _ (by simpa using hbN), List.getElem_map, List.getElem_map,
    List.getElem_range, List.getElem_range]
  have key : ∀ {a b}, a ∈ u → b ∈ u → ∀ K ∈ colourComponents D,
      hasLabel K.2 a = true → hasLabel K.2 b = true := by
    intro a b ha hb K hK h
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hK
    have hs' := mem_of_mem_componentStarts hs
    simp only [hasLabel, List.any_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨v, hv, x, hx, rfl⟩ := h
    exact ⟨u, (mem_componentList_iff hs').2 (((mem_componentList_iff hs').1 hv).tail
      ⟨hu, sharesLabel_iff.2 ⟨x, hx, ha⟩⟩), b, hb, rfl⟩
  refine findIdx_eq_of_forall_mem fun K hK => ?_
  exact Bool.eq_iff_iff.2 ⟨key ha hb K hK, key hb ha K hK⟩

/-- A triangle between the two ends in exactly one tetrahedron of a band is a side. -/
theorem sortLabels_mem_sideList (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    {q : List ℕ} (hq : q ∈ D.2.1) {w t : List ℕ} (hnd : w.Nodup) (h3 : w.length = 3)
    (ht : t ∈ prism q) (hw : w ⊆ t) (honly : ∀ t' ∈ prism q, w ⊆ t' → t' = t)
    (h1 : ∃ x ∈ w, x ∈ q.take 3) (h2 : ∃ y ∈ w, y ∈ q.drop 3) :
    sortLabels D.1.1 w ∈ sideList (bandedList D) := by
  have hR := isTetrahedronList_bandedList hP hB
  have hmem : ∀ x, x ∈ sortLabels D.1.1 w ↔ x ∈ w := fun x => by
    rw [mem_sortLabels]
    refine and_iff_right_of_imp fun hx => ?_
    exact ((hR t (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, ht⟩))).2.2 x (hw hx)).2
  have hlen : (sortLabels D.1.1 w).length = 3 := h3 ▸
    ((List.perm_ext_iff_of_nodup (NormalSurfaces.nodup_sortLabels _ _) hnd).2 hmem).length_eq
  refine (mem_sideList_iff hR).2 ⟨pairwise_sortLabels _ _, hlen,
    fun x hx => (mem_sortLabels.1 hx).1, Finset.card_eq_one.2 ⟨sortLabels D.1.1 t, ?_⟩⟩
  ext m
  rw [mem_membersOver, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hwm⟩
    rcases mem_tetraList_bandedList.1 hm with hm | ⟨q', hq', t', ht', rfl⟩
    · obtain ⟨x, hx, hx'⟩ := h1
      obtain ⟨y, hy, hy'⟩ := h2
      exact (false_of_two_ends hP hB hq hm (hwm ((hmem x).2 hx)) (hwm ((hmem y).2 hy)) hx'
        hy').elim
    · have hwt : w ⊆ t' := fun x hx => (mem_sortLabels.1 (hwm ((hmem x).2 hx))).2
      obtain ⟨x, hx, hx'⟩ := h1
      obtain rfl := eq_of_mem_bands hB hq hq' (List.mem_of_mem_take hx')
        (subset_of_mem_prism hB hq' ht' (hwt hx))
      rw [honly t' ht' hwt]
  · rintro rfl
    exact ⟨mem_tetraList_bandedList.2 (.inr ⟨q, hq, t, ht, rfl⟩),
      fun x hx => mem_sortLabels.2 ⟨(mem_sortLabels.1 hx).1, hw ((hmem x).1 hx)⟩⟩

/-- Every label of a band is a label of a side of the banded list. -/
theorem exists_side_of_mem_band (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    {q : List ℕ} (hq : q ∈ D.2.1) {x : ℕ} (hx : x ∈ q) :
    ∃ u ∈ sideList (bandedList D), x ∈ u := by
  have hR := isTetrahedronList_bandedList hP hB
  obtain ⟨a, b, e, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have side : ∀ (w t : List ℕ), w.Nodup → w.length = 3 → t ∈ prism [a, b, e, a', b', e'] →
      w ⊆ t → (∀ t' ∈ prism [a, b, e, a', b', e'], w ⊆ t' → t' = t) →
      (∃ z ∈ w, z ∈ [a, b, e]) → (∃ y ∈ w, y ∈ [a', b', e']) → x ∈ w →
      ∃ u ∈ sideList (bandedList D), x ∈ u := fun w t hw h3 ht hwt honly h1 h2 hxw =>
    ⟨_, sortLabels_mem_sideList hP hB hq hw h3 ht hwt honly (by simpa using h1)
      (by simpa using h2), mem_sortLabels.2
        ⟨((hR t (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hq, ht⟩))).2.2 x (hwt hxw)).2,
          hxw⟩⟩
  have hx' : x ∈ [a, b, b'] ∨ x ∈ [b, e, e'] ∨ x ∈ [a, a', b'] := by
    simp at hx ⊢
    tauto
  rcases hx' with h | h | h
  · exact side [a, b, b'] [a, b, b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h
  · exact side [b, e, e'] [a, b, e, e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h
  · exact side [a, a', b'] [a, a', b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
      (by simp [prism, hnd, eq_comm]) (by simp) (by simp) h

/-- **The six labels of a band have one colour.** -/
theorem colours_band (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true) {q : List ℕ}
    (hq : q ∈ D.2.1) {x y : ℕ} (hx : x ∈ q) (hy : y ∈ q) :
    (colours D).getD x 0 = (colours D).getD y 0 := by
  have hR := isTetrahedronList_bandedList hP hB
  obtain ⟨a, b, e, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have side : ∀ (w t : List ℕ), w.Nodup → w.length = 3 → t ∈ prism [a, b, e, a', b', e'] →
      w ⊆ t → (∀ t' ∈ prism [a, b, e, a', b', e'], w ⊆ t' → t' = t) →
      (∃ x ∈ w, x ∈ [a, b, e]) → (∃ y ∈ w, y ∈ [a', b', e']) →
      ∀ x ∈ w, ∀ y ∈ w, (colours D).getD x 0 = (colours D).getD y 0 := by
    intro w t hw h3 ht hwt honly h1 h2 x hx y hy
    have hs := sortLabels_mem_sideList hP hB hq hw h3 ht hwt honly (by simpa using h1)
      (by simpa using h2)
    have hm : ∀ z ∈ w, z ∈ sortLabels D.1.1 w := fun z hz => mem_sortLabels.2
      ⟨((hR t (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hq, ht⟩))).2.2 z (hwt hz)).2, hz⟩
    exact colours_eq_of_side hR hs (hm x hx) (hm y hy)
  have s1 := side [a, b, b'] [a, b, b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
    (by simp [prism, hnd, eq_comm]) (by simp) (by simp)
  have s2 := side [b, e, e'] [a, b, e, e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
    (by simp [prism, hnd, eq_comm]) (by simp) (by simp)
  have s3 := side [a, a', b'] [a, a', b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
    (by simp [prism, hnd, eq_comm]) (by simp) (by simp)
  have s4 := side [b, b', e'] [a, b, b', e'] (by simp [hnd]) rfl (by simp [prism]) (by simp)
    (by simp [prism, hnd, eq_comm]) (by simp) (by simp)
  have key : ∀ z ∈ [a, b, e, a', b', e'], (colours D).getD z 0 = (colours D).getD a 0 := by
    have hb : (colours D).getD b 0 = (colours D).getD a 0 := s1 b (by simp) a (by simp)
    simp only [List.forall_mem_cons, true_and]
    exact ⟨hb, (s2 e (by simp) b (by simp)).trans hb, s3 a' (by simp) a (by simp),
      s1 b' (by simp) a (by simp), (s4 e' (by simp) b (by simp)).trans hb, by simp⟩
  exact (key x hx).trans (key y hy).symm

/-- **A side of a piece has one colour.** -/
theorem colours_side (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hr : r ∈ tetraList D.1) {u : List ℕ}
    (hu : u ∈ sideList (componentList (D.1.1, tetraList D.1) r)) {a b : ℕ} (ha : a ∈ u)
    (hb : b ∈ u) : (colours D).getD a 0 = (colours D).getD b 0 := by
  have hR := isTetrahedronList_bandedList hP hB
  obtain ⟨hinc, h3, hle, h1⟩ := (mem_sideList_iff
    (isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr)).1 hu
  obtain ⟨k, hk, huk⟩ := exists_superset_of_mem_sideList hu
  by_cases h : ∃ q ∈ D.2.1, u ⊆ q
  · obtain ⟨q, hq, huq⟩ := h
    exact colours_band hP hB hq (huq ha) (huq hb)
  push Not at h
  refine colours_eq_of_side hR ((mem_sideList_iff hR).2 ⟨hinc, h3, hle, ?_⟩) ha hb
  rw [membersOver_bandedList hB h,
    ← membersOver_piece hP hr hk huk (by rintro rfl; simp at h3)]
  exact h1

end DiscDatum

end LowDimensionalTopology
