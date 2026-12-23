import Canon.Other.Proofs.Lemmas.Knot.Cable.Band

/-!
# The regions in the middle of a band of a cable

The middle of a band consists of the squares on it inside the grids and of one segment from each
visit to the next. Values on the shaded ones give potentials that vanish off the middle.
-/

noncomputable section

open Finset

namespace Canon.LinkDiagram

variable {D : LinkDiagram}

variable (D) in
/-- The names of the regions of a cable: squares, segments of bands and faces of the diagram. -/
abbrev Region : Type :=
  (Fin D.numCrossings × ℕ × ℕ) ⊕ (((Fin D.numCrossings × Bool) × ℕ) ⊕ Quotient D.faceSetoid)

variable (j : D.Component → ℕ) (i : D.Component)

/-- A point of a region. -/
def regionPoint : D.Region → Fin D.numCrossings × ℕ × ℕ
  | .inl z => z
  | .inr (.inl (v, g)) => D.framePoint j v g (D.crossedCopies j v)
  | .inr (.inr q) => (q.out.1, 0, 0)

open Classical in
/-- The squares in the middle of the band in the grid of a crossing. -/
def middleSquares (c : Fin D.numCrossings) : Finset (ℕ × ℕ) :=
  (Ioo 0 (D.strandCopies j (c, false)) ×ˢ Ioo 0 (D.strandCopies j (c, true))).filter
    fun p => IsMiddle j i (c, p)

open Classical in
/-- The regions in the middle of the band. -/
def middleRegions : Finset D.Region :=
  (univ.biUnion fun c => ({c} : Finset _) ×ˢ middleSquares j i c).disjSum
    (((univ.filter fun v => D.componentAt v = i) ×ˢ ({1} : Finset ℕ)).disjSum ∅)

/-- The middle point where the band crosses itself. -/
def bandCentre (c : Fin D.numCrossings) : Fin D.numCrossings × ℕ × ℕ := (c, 1, upperLevel j c 1)

/-- The crossings of the band with itself. -/
def selfCrossings : Finset (Fin D.numCrossings) :=
  univ.filter fun c => D.componentAt (c, false) = i ∧ D.componentAt (c, true) = i

variable {j i}

theorem mem_middleSquares {c : Fin D.numCrossings} {X Y : ℕ} :
    (X, Y) ∈ middleSquares j i c ↔ (0 < X ∧ X < D.strandCopies j (c, false)) ∧
      (0 < Y ∧ Y < D.strandCopies j (c, true)) ∧ IsMiddle j i (c, X, Y) := by
  simp [middleSquares, and_assoc]

theorem regionPoint_mem (hi : 3 ≤ j i) {R : D.Region} (hR : R ∈ middleRegions j i) :
    ((regionPoint j R).2.1 ≤ D.strandCopies j ((regionPoint j R).1, false) ∧
      (regionPoint j R).2.2 ≤ D.strandCopies j ((regionPoint j R).1, true)) ∧
      IsMiddle j i (regionPoint j R) ∧
      ∀ _hj : ∀ x, 0 < j x, D.regionLabel j (regionPoint j R) = R := by
  rcases mem_disjSum.1 hR with ⟨⟨c, X, Y⟩, hc, rfl⟩ | ⟨r, hr, rfl⟩
  · simp only [mem_biUnion, mem_univ, true_and, mem_product, mem_singleton] at hc
    obtain ⟨c, rfl, hc⟩ := hc
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := mem_middleSquares.1 hc
    exact ⟨⟨h2.le, h4.le⟩, h5, fun _ => by simp [regionPoint, regionLabel, h1, h2, h3.ne', h4.ne]⟩
  · rcases mem_disjSum.1 hr with ⟨⟨v, g⟩, hv, rfl⟩ | ⟨q, hq, -⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and, mem_singleton] at hv
      obtain ⟨hv, rfl⟩ := hv
      have hS : 1 < D.strandCopies j v := by rw [strandCopies_eq_apply hv]; omega
      exact ⟨framePoint_le v hS.le le_rfl,
        (isMiddle_framePoint hi v hS.le (Or.inr rfl)).2 ⟨hv, rfl⟩, fun hj => by
          change D.regionLabel j (D.framePoint j v 1 (D.crossedCopies j v)) = _
          rw [(regionLabel_framePoint hj v hS.le).2, if_neg one_ne_zero, if_neg hS.ne]⟩
    · simp at hq

theorem band_mem_middleRegions_iff {v : Fin D.numCrossings × Bool} {g : ℕ} :
    (Sum.inr (Sum.inl (v, g)) : D.Region) ∈ middleRegions j i ↔ D.componentAt v = i ∧ g = 1 := by
  rw [middleRegions, inr_mem_disjSum, inl_mem_disjSum, mem_product, mem_filter, mem_singleton]
  simp

theorem square_mem_middleRegions_iff {c : Fin D.numCrossings} {X Y : ℕ} :
    (Sum.inl (c, X, Y) : D.Region) ∈ middleRegions j i ↔ (X, Y) ∈ middleSquares j i c := by
  simp [middleRegions]

theorem face_notMem_middleRegions {q : Quotient D.faceSetoid} :
    (Sum.inr (Sum.inr q) : D.Region) ∉ middleRegions j i := by
  simp [middleRegions]

theorem componentAt_nextVisit_symm (v : Fin D.numCrossings × Bool) :
    D.componentAt (D.nextVisit.symm v) = D.componentAt v := by
  conv_rhs => rw [← D.nextVisit.apply_symm_apply v, componentAt_nextVisit]

theorem regionLabel_mem_middleRegions_iff (hi : 3 ≤ j i) (c : Fin D.numCrossings) {X Y : ℕ}
    (hY : Y ≤ D.strandCopies j (c, true)) :
    D.regionLabel j (c, X, Y) ∈ middleRegions j i ↔ IsMiddle j i (c, X, Y) := by
  have hl := fun h : D.componentAt (c, false) = i => strandCopies_eq_apply (j := j) h
  have hu := fun h : D.componentAt (c, true) = i => strandCopies_eq_apply (j := j) h
  have hM : IsMiddle j i (c, X, Y) ↔ (D.componentAt (c, false) = i ∧ X = 1) ∨
      (D.componentAt (c, true) = i ∧ Y = upperLevel j c 1) := Iff.rfl
  have hL : D.componentAt (c, true) = i →
      upperLevel j c 1 = if D.isPositive c then j i - 1 else 1 := fun h => by
    rw [upperLevel, hu h]
  simp only [regionLabel]
  split_ifs with h1 h2 h3 h4 hp h6 h7 <;>
    simp only [band_mem_middleRegions_iff, componentAt_nextVisit_symm,
      square_mem_middleRegions_iff, mem_middleSquares, face_notMem_middleRegions, hM,
      false_iff, not_or, not_and] <;>
    by_cases ha : D.componentAt (c, false) = i <;>
    by_cases hb : D.componentAt (c, true) = i <;> simp_all <;>
    (try cases hp' : D.isPositive c) <;> (try simp_all) <;> omega

theorem eq_of_regionLabel_eq_square {P z : Fin D.numCrossings × ℕ × ℕ}
    (h : D.regionLabel j P = .inl z) : P = z := by
  obtain ⟨c, X, Y⟩ := P
  simp only [regionLabel] at h
  split_ifs at h
  all_goals simp at h
  exact h

/-- A segment of a band has its two ends at consecutive visits. -/
theorem eq_of_regionLabel_eq_band (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true))
    {v : Fin D.numCrossings × Bool} {g : ℕ}
    (h : D.regionLabel j (c, X, Y) = .inr (.inl (v, g))) :
    (c, X, Y) = D.framePoint j v g (D.crossedCopies j v) ∨
      (c, X, Y) = D.framePoint j (D.nextVisit v) g 0 := by
  simp only [regionLabel] at h
  split_ifs at h with h1 h2 h3 h4 hp h6 h7 <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
    Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact Or.inr (by simp [framePoint, h2])
  · exact Or.inl (by simp [framePoint, crossedCopies, h3])
  · exact Or.inr (by simp [framePoint, hp, h6, Nat.sub_sub_self hY])
  · refine Or.inl ?_
    simp [framePoint, hp, crossedCopies, Nat.sub_sub_self hY]
    omega
  · refine Or.inl ?_
    simp [framePoint, hp, crossedCopies, h7]
  · refine Or.inr ?_
    simp [framePoint, hp, crossedCopies]
    omega

variable {hj : ∀ x, 0 < j x} {s : (D.cable j).Shading}

theorem pointShaded_eq_of_regionLabel_eq (hD : D.IsPlanar) {c c' : Fin D.numCrossings}
    {X Y X' Y' : ℕ} (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true))
    (hX' : X' ≤ D.strandCopies j (c', false)) (hY' : Y' ≤ D.strandCopies j (c', true))
    (h : D.regionLabel j (c, X, Y) = D.regionLabel j (c', X', Y')) :
    pointShaded hj s (c, X, Y) = pointShaded hj s (c', X', Y') :=
  shaded_eq_of_regionLabel_eq hD hj <| by
    rw [cornerPoint_cornerSlot hj c hX hY, cornerPoint_cornerSlot hj c' hX' hY', h]

variable (hj s) in
/-- The shaded regions in the middle of the band. -/
def shadedMiddle (i : D.Component) : Finset D.Region :=
  (middleRegions j i).filter fun R => pointShaded hj s (regionPoint j R) = true

variable (hj s) in
/-- The crossings of the band with itself whose centre is unshaded. -/
def unshadedCentres (i : D.Component) : Finset (Fin D.numCrossings) :=
  (selfCrossings i).filter fun c => pointShaded hj s (bandCentre j c) = false

theorem card_shadedMiddle_add_swap :
    (shadedMiddle hj s i).card + (shadedMiddle hj s.swap i).card = (middleRegions j i).card := by
  simp only [shadedMiddle, pointShaded_swap, Bool.not_eq_true']
  simpa using card_filter_add_card_filter_not (s := middleRegions j i)
    (fun R => pointShaded hj s (regionPoint j R) = true)

theorem card_unshadedCentres_add_swap :
    (unshadedCentres hj s i).card + (unshadedCentres hj s.swap i).card =
      (selfCrossings (D := D) i).card := by
  simp only [unshadedCentres, pointShaded_swap, Bool.not_eq_false']
  rw [add_comm]
  simpa using card_filter_add_card_filter_not (s := selfCrossings (D := D) i)
    (fun c => pointShaded hj s (bandCentre j c) = true)

/-- Deleting the band loses four crossings for each region in its middle, two being given back
for each crossing of it with itself. -/
theorem numCrossings_add_selfCrossings (hj : ∀ x, 0 < j x) (hi : 3 ≤ j i) :
    (D.cable j).numCrossings + 2 * (selfCrossings (D := D) i).card =
      (D.cable (bandLess j i)).numCrossings + 2 * (middleRegions j i).card := by
  classical
  change (∑ c, D.strandCopies j (c, false) * D.strandCopies j (c, true)) + _ =
    (∑ c, D.strandCopies (bandLess j i) (c, false) * D.strandCopies (bandLess j i) (c, true)) + _
  have hM : (middleRegions j i).card = ∑ c, ((middleSquares j i c).card +
      ((if D.componentAt (c, false) = i then 1 else 0) +
        if D.componentAt (c, true) = i then 1 else 0)) := by
    rw [middleRegions, card_disjSum, card_disjSum, card_biUnion, sum_add_distrib]
    · rw [card_product, card_empty, card_singleton, mul_one, card_filter, Fintype.sum_prod_type]
      refine congrArg₂ (· + ·) (by simp) (congrArg (· + 0) (sum_congr rfl fun c _ => ?_))
      rw [Fintype.sum_bool, add_comm]
    · intro c _ c' _ hne
      exact disjoint_left.2 fun x hx hx' => hne
        ((mem_singleton.1 (mem_product.1 hx).1).symm.trans (mem_singleton.1 (mem_product.1 hx').1))
  rw [hM, selfCrossings, card_filter, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [strandCopies_bandLess, strandCopies_bandLess]
  have hl := fun h : D.componentAt (c, false) = i => strandCopies_eq_apply (j := j) h
  have hu := fun h : D.componentAt (c, true) = i => strandCopies_eq_apply (j := j) h
  set A := D.strandCopies j (c, false)
  set B := D.strandCopies j (c, true)
  set Y1 := upperLevel j c 1 with hY1
  by_cases h1 : D.componentAt (c, false) = i <;> by_cases h2 : D.componentAt (c, true) = i
  · have hY1' : 0 < Y1 ∧ Y1 < B := by
      rw [hY1, upperLevel]; have := hu h2; split_ifs <;> omega
    have hA := hl h1
    have hB := hu h2
    have e : middleSquares j i c = ({1} : Finset ℕ) ×ˢ Ioo 0 B ∪ Ioo 0 A ×ˢ ({Y1} : Finset ℕ) := by
      ext ⟨X, Y⟩
      simp only [mem_middleSquares, mem_union, mem_product, mem_singleton, mem_Ioo, IsMiddle, h1,
        h2,
        true_and, ← hY1]
      constructor
      · rintro ⟨hX, hY, h | h⟩
        exacts [Or.inl ⟨h, hY⟩, Or.inr ⟨hX, h⟩]
      · rintro (⟨rfl, hY⟩ | ⟨hX, rfl⟩)
        exacts [⟨⟨one_pos, by omega⟩, hY, Or.inl rfl⟩, ⟨hX, hY1', Or.inr rfl⟩]
    have hi' : ({1} : Finset ℕ) ×ˢ Ioo 0 B ∩ Ioo 0 A ×ˢ ({Y1} : Finset ℕ) = {(1, Y1)} := by
      ext ⟨X, Y⟩
      simp only [mem_inter, mem_product, mem_singleton, mem_Ioo, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, -⟩, -, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hY1'⟩, ⟨one_pos, by omega⟩, rfl⟩
    have := card_union_add_card_inter (({1} : Finset ℕ) ×ˢ Ioo 0 B)
      (Ioo 0 A ×ˢ ({Y1} : Finset ℕ))
    rw [← e, hi', card_singleton, card_product, card_product, card_singleton, card_singleton,
      Nat.card_Ioo, Nat.card_Ioo] at this
    simp only [h1, h2, and_self, if_true]
    rw [hA, hB] at this ⊢
    obtain ⟨n, hn⟩ : ∃ n, j i = n + 3 := ⟨j i - 3, by omega⟩
    rw [hn] at this ⊢
    rw [show n + 3 - 2 = n + 1 by omega]
    ring_nf at this ⊢
    omega
  · have e : middleSquares j i c = ({1} : Finset ℕ) ×ˢ Ioo 0 B := by
      ext ⟨X, Y⟩
      simp only [mem_middleSquares, mem_product, mem_singleton, mem_Ioo, IsMiddle, h1, h2,
        true_and, false_and, or_false]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨⟨by omega, by have := hl h1; omega⟩, h.2, h.1⟩⟩
    rw [e, card_product, card_singleton, Nat.card_Ioo]
    simp only [h1, h2, and_false, if_true, if_false]
    rw [hl h1]
    obtain ⟨n, hn⟩ : ∃ n, j i = n + 3 := ⟨j i - 3, by omega⟩
    rw [hn, show n + 3 - 2 = n + 1 by omega]
    rcases B.eq_zero_or_pos with h0 | h0
    · exact absurd h0 (hj _).ne'
    ring_nf
    omega
  · have hB := hu h2
    have hY1' : 0 < Y1 ∧ Y1 < B := by
      rw [hY1, upperLevel]; split_ifs <;> omega
    have e : middleSquares j i c = Ioo 0 A ×ˢ ({Y1} : Finset ℕ) := by
      ext ⟨X, Y⟩
      simp only [mem_middleSquares, mem_product, mem_singleton, mem_Ioo, IsMiddle, h1, h2,
        true_and, false_and, false_or, ← hY1]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by rw [h.2]; exact hY1', h.2⟩⟩
    rw [e, card_product, card_singleton, Nat.card_Ioo]
    simp only [h1, h2, false_and, if_true, if_false]
    rw [hB]
    obtain ⟨n, hn⟩ : ∃ n, j i = n + 3 := ⟨j i - 3, by omega⟩
    rw [hn, show n + 3 - 2 = n + 1 by omega]
    rcases A.eq_zero_or_pos with h0 | h0
    · exact absurd h0 (hj _).ne'
    ring_nf
    omega
  · have e : middleSquares j i c = ∅ := by
      ext ⟨X, Y⟩; simp [mem_middleSquares, IsMiddle, h1, h2]
    simp [e, h1, h2]

variable {F : Type*} [Field F]

variable (hj s) in
open Classical in
/-- The function of the points with given values on the shaded middle regions, zero elsewhere. -/
def middleValue (i : D.Component) :
    ({R // R ∈ shadedMiddle hj s i} → F) →ₗ[F] (Fin D.numCrossings × ℕ × ℕ → F) where
  toFun φ P := if h : D.regionLabel j P ∈ shadedMiddle hj s i then φ ⟨_, h⟩ else 0
  map_add' φ φ' := funext fun P => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r φ := funext fun P => by
    simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

open Classical in
theorem middleValue_apply (φ : {R // R ∈ shadedMiddle hj s i} → F)
    (P : Fin D.numCrossings × ℕ × ℕ) :
    middleValue hj s i φ P =
      if h : D.regionLabel j P ∈ shadedMiddle hj s i then φ ⟨_, h⟩ else 0 := rfl

theorem isGlued_middleValue (φ : {R // R ∈ shadedMiddle hj s i} → F) :
    D.IsGlued j (middleValue hj s i φ) := fun v g hg => by
  classical
  exact congrArg (fun R : D.Region => if h : R ∈ shadedMiddle hj s i then φ ⟨R, h⟩ else 0)
    (isGlued_regionLabel hj v g hg)

theorem middleValue_eq_zero (hD : D.IsPlanar) (hi : 3 ≤ j i)
    (φ : {R // R ∈ shadedMiddle hj s i} → F) (c : Fin D.numCrossings) {X Y : ℕ}
    (hX : X ≤ D.strandCopies j (c, false)) (hY : Y ≤ D.strandCopies j (c, true))
    (h : ¬ IsMiddle j i (c, X, Y) ∨ pointShaded hj s (c, X, Y) = false) :
    middleValue hj s i φ (c, X, Y) = 0 := by
  rw [middleValue_apply, dif_neg]
  intro hR
  obtain ⟨hM, hs⟩ := mem_filter.1 hR
  rcases h with h | h
  · exact h ((regionLabel_mem_middleRegions_iff hi c hY).1 hM)
  · obtain ⟨⟨h1, h2⟩, -, h3⟩ := regionPoint_mem hi hM
    have := pointShaded_eq_of_regionLabel_eq (hj := hj) (s := s) hD hX hY h1 h2 (h3 hj).symm
    rw [h] at this
    exact absurd (this.trans hs) Bool.false_ne_true

theorem middleValue_regionPoint (hi : 3 ≤ j i) (φ : {R // R ∈ shadedMiddle hj s i} → F)
    (R : {R // R ∈ shadedMiddle hj s i}) :
    middleValue hj s i φ (regionPoint j R.1) = φ R := by
  have h := (regionPoint_mem hi (mem_filter.1 R.2).1).2.2 hj
  rw [middleValue_apply, dif_pos (by rw [h]; exact R.2)]
  exact congrArg φ (Subtype.ext h)

end Canon.LinkDiagram

end
