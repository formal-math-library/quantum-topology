/-
The computable search for a normal sphere that is no vertex link.
-/
import Canon.Lemmas.NormalSurface.Gluing.SphereSearch
import Canon.Lemmas.NormalSurfaces.Decide.Classes

/-!
# The search for a normal sphere that is no vertex link

Among the lists with entries below the bound on indecomposable solutions a candidate of
`NormalSurfaces.IsNonLinkCandidate` that is indecomposable is looked for; one of Euler
characteristic one is doubled.  When nothing is found every normal sphere is a vertex link, and
on oriented tetrahedra what is found are the coordinates of a normal sphere that is none.

## Main definitions and results

* `NormalSurfaces.findNonLinkSphere`, with `NormalSurfaces.primrec_findNonLinkSphere`.
* `NormalSurfaces.forall_normalSphere_isVertexLink_of_find`: nothing found.
* `NormalSurfaces.exists_sphere_of_find`: something found.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing Metric

namespace NormalSurfaces

/-- No octagon and at most one kind of square in each tetrahedron. -/
def isSquareList (c l : List ℕ) : Bool :=
  allBelow c.headI fun t =>
    (allBelow 3 fun k => coordAt l t (7 + k) == 0) && allBelow 3 fun i => allBelow 3 fun j =>
      (i == j) || ((coordAt l t (4 + i) == 0) || (coordAt l t (4 + j) == 0))

/-- Twice the Euler characteristic is two, compared without subtraction. -/
def isEulerOneList (c l : List ℕ) : Bool :=
  2 * (doubleWeightList c l / 2) + 2 * (sumBelow (10 * c.headI) fun i => l.getD i 0) ==
    arcTotalList c l + 2

/-- The list is that of the link of the vertex at the corner numbered `i`. -/
def isLinkListAt (c l : List ℕ) (i : ℕ) : Bool :=
  allBelow c.headI fun t => allBelow 10 fun k =>
    coordAt l t k == bif decide (k < 4) && isSameVertex c i (4 * t + k) then 1 else 0

/-- The list is that of an indecomposable candidate. -/
def isNonLinkList (c l : List ℕ) : Bool :=
  isMatchingList c l && (isSquareList c l &&
    ((isEulerOneList c l ||
        (isEulerTwoList c l && !anyBelow (4 * c.headI) fun i => isLinkListAt c l i)) &&
      ((!allBelow (10 * c.headI) fun i => l.getD i 0 == 0) &&
        (sphereBox c).all fun y => !isSmallerSolution c l y)))

/-- The coordinates of a normal sphere that is no vertex link, if the search finds them. -/
def findNonLinkSphere (c : List ℕ) : Option (List ℕ) :=
  ((sphereBox c).filter fun l => isNonLinkList c l).head?.map fun l =>
    bif isEulerTwoList c l then l else l.map (2 * ·)

section Primrec

variable {α : Type*} [Primcodable α]

/-- The lists of the search are primitive recursive in the list of the gluing. -/
theorem primrec_sphereBox : Primrec sphereBox := by
  have hbound := primrec_solutionBound 1
  exact primrec_boxList.comp (Primrec.nat_mul.comp (Primrec.const 10) Primrec.list_headI)
    (hbound.comp (Primrec.nat_mul.comp (Primrec.const 16) Primrec.list_headI))

/-- Filtering a list by a test is primitive recursive. -/
theorem primrec_list_filter {β : Type*} [Primcodable β] {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun x => (f x).filter (p x) :=
  (Primrec.list_foldr hf (Primrec.const [])
    (Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun x => by
    induction f x with
    | nil => rfl
    | cons a L ih => cases h : p x a <;> simp [ih, h]

/-- The test for squares is primitive recursive. -/
theorem primrec_isSquareList : Primrec₂ isSquareList := by
  have h1 : Primrec fun q : ((List ℕ × List ℕ) × ℕ) × ℕ =>
      coordAt q.1.1.2 q.1.2 (7 + q.2) == 0 :=
    Primrec.beq.comp (primrec_coordAt (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst) (Primrec.nat_add.comp (Primrec.const 7) Primrec.snd))
      (Primrec.const 0)
  have hl : Primrec fun q : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have ht : Primrec fun q : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hz : ∀ {i : ((((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ) → ℕ}, Primrec i →
      Primrec fun q => coordAt q.1.1.1.2 q.1.1.2 (4 + i q) == 0 := fun hi =>
    Primrec.beq.comp (primrec_coordAt hl ht (Primrec.nat_add.comp (Primrec.const 4) hi))
      (Primrec.const 0)
  have h2 := Primrec.or.comp (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.or.comp (hz (Primrec.snd.comp Primrec.fst)) (hz Primrec.snd))
  exact (primrec_allBelow (α := List ℕ × List ℕ) (Primrec.list_headI.comp Primrec.fst)
    (Primrec.and.comp
      (primrec_allBelow (α := (List ℕ × List ℕ) × ℕ) (Primrec.const 3) h1.to₂)
      (primrec_allBelow (α := (List ℕ × List ℕ) × ℕ) (Primrec.const 3)
        (primrec_allBelow (α := ((List ℕ × List ℕ) × ℕ) × ℕ) (Primrec.const 3)
          h2.to₂).to₂)).to₂).to₂

/-- The candidate test is primitive recursive. -/
theorem primrec_isNonLinkList : Primrec₂ isNonLinkList := by
  have hN : Primrec fun q : List ℕ × List ℕ => 10 * q.1.headI :=
    Primrec.nat_mul.comp (Primrec.const 10) (Primrec.list_headI.comp Primrec.fst)
  have hget : Primrec fun q : (List ℕ × List ℕ) × ℕ => q.1.2.getD q.2 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hone : Primrec₂ isEulerOneList := by
    have hb : Primrec fun q : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
        arcListSum q.1.1.1.2 q.1.1.2 q.1.2 q.2 :=
      primrec_arcListSum (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hB := primrec_sumBelow (α := ((List ℕ × List ℕ) × ℕ) × ℕ)
      (f := fun q b => arcListSum q.1.1.2 q.1.2 q.2 b) (Primrec.const 4) hb.to₂
    have hA := primrec_sumBelow (α := (List ℕ × List ℕ) × ℕ)
      (f := fun q a => sumBelow 4 fun b => arcListSum q.1.2 q.2 a b) (Primrec.const 4) hB.to₂
    exact (Primrec.beq.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.nat_div.comp primrec_doubleWeightList (Primrec.const 2)))
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_sumBelow hN hget.to₂)))
      (Primrec.nat_add.comp
        (primrec_sumBelow (Primrec.list_headI.comp Primrec.fst) hA.to₂) (Primrec.const 2))).to₂
  have hlink : Primrec fun q : (List ℕ × List ℕ) × ℕ => isLinkListAt q.1.1 q.1.2 q.2 := by
    have h : Primrec fun q : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
        coordAt q.1.1.1.2 q.1.2 q.2 ==
          bif decide (q.2 < 4) && isSameVertex q.1.1.1.1 q.1.1.2 (4 * q.1.2 + q.2) then 1
          else 0 :=
      Primrec.beq.comp
        (primrec_coordAt (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.cond
          (Primrec.and.comp (Primrec.nat_lt.comp Primrec.snd (Primrec.const 4)).decide
            (primrec_isSameVertex
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.nat_add.comp
                (Primrec.nat_mul.comp (Primrec.const 4) (Primrec.snd.comp Primrec.fst))
                Primrec.snd)))
          (Primrec.const 1) (Primrec.const 0))
    exact primrec_allBelow (Primrec.list_headI.comp (Primrec.fst.comp Primrec.fst))
      (primrec_allBelow (α := ((List ℕ × List ℕ) × ℕ) × ℕ) (Primrec.const 10) h.to₂).to₂
  have hsmall : Primrec fun q : (List ℕ × List ℕ) × List ℕ =>
      isSmallerSolution q.1.1 q.1.2 q.2 := by
    have hN' : Primrec fun q : (List ℕ × List ℕ) × List ℕ => 10 * q.1.1.headI :=
      hN.comp Primrec.fst
    have hg : Primrec fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => q.1.2.getD q.2 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hg' : Primrec fun q : ((List ℕ × List ℕ) × List ℕ) × ℕ => q.1.1.2.getD q.2 0 :=
      (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
    exact Primrec.and.comp
      (primrec_isMatchingList.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.and.comp (primrec_allBelow hN' (Primrec.nat_le.comp hg hg').decide.to₂)
        (Primrec.and.comp
          (Primrec.not.comp (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide)
          (Primrec.not.comp (primrec_allBelow hN' (Primrec.beq.comp hg (Primrec.const 0)).to₂))))
  exact (Primrec.and.comp primrec_isMatchingList (Primrec.and.comp primrec_isSquareList
    (Primrec.and.comp
    (Primrec.or.comp hone (Primrec.and.comp primrec_isEulerTwoList (Primrec.not.comp
      (primrec_anyBelow (Primrec.nat_mul.comp (Primrec.const 4)
        (Primrec.list_headI.comp Primrec.fst)) hlink.to₂))))
    (Primrec.and.comp
      (Primrec.not.comp (primrec_allBelow hN (Primrec.beq.comp hget (Primrec.const 0)).to₂))
      (primrec_list_all (primrec_sphereBox.comp Primrec.fst) (Primrec.not.comp hsmall).to₂))))).to₂

/-- The search is primitive recursive. -/
theorem primrec_findNonLinkSphere : Primrec findNonLinkSphere :=
  Primrec.option_map
    (Primrec.list_head?.comp (primrec_list_filter primrec_sphereBox primrec_isNonLinkList))
    (Primrec.cond (primrec_isEulerTwoList.comp Primrec.fst Primrec.snd) Primrec.snd
      (Primrec.list_map Primrec.snd
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂)).to₂

end Primrec

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {x : Fin n × Fin 10 → ℕ}

/-- The test for squares is correct. -/
theorem isSquareList_iff :
    isSquareList g.numberList (coordinateList x) = true ↔
      octagonCount x = 0 ∧ IsCompatible x := by
  have hk : ∀ (t : Fin n) (k : Fin 10), coordAt (coordinateList x) t k.val = x (t, k) :=
    coordAt_coordinateList x
  simp only [isSquareList, headI_numberList, Bool.and_eq_true, allBelow_iff_forall_fin,
    Bool.or_eq_true, beq_iff_eq, forall_and]
  constructor
  · rintro ⟨h1, h2⟩
    have ho : octagonCount x = 0 := Finset.sum_eq_zero fun t _ => by
      rw [← hk t 7, ← hk t 8, ← hk t 9]
      have := h1 t 0
      have := h1 t 1
      have := h1 t 2
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at *
      simp [*]
    refine ⟨ho, fun t k l hk4 hl4 hne => ?_⟩
    by_cases hk7 : 7 ≤ k.val
    · exact Or.inl (apply_eq_zero_of_octagonCount ho t k hk7)
    by_cases hl7 : 7 ≤ l.val
    · exact Or.inr (apply_eq_zero_of_octagonCount ho t l hl7)
    unfold IsMiddleType at hk4 hl4
    have h3 := h2 t ⟨k.val - 4, by omega⟩ ⟨l.val - 4, by omega⟩
    simp only [Nat.add_sub_cancel' hk4, Nat.add_sub_cancel' hl4, hk] at h3
    rcases h3 with h3 | h3
    · exact absurd (Fin.ext (by omega)) hne
    · exact h3
  · rintro ⟨ho, hc⟩
    refine ⟨fun t k => ?_, fun t i j => ?_⟩
    · rw [← apply_eq_zero_of_octagonCount ho t ⟨7 + k.val, by omega⟩ (Nat.le_add_right 7 _), ← hk]
    · rcases eq_or_ne i.val j.val with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        rw [← show ((⟨4 + i.val, by omega⟩ : Fin 10)).val = 4 + i.val from rfl,
          ← show ((⟨4 + j.val, by omega⟩ : Fin 10)).val = 4 + j.val from rfl, hk, hk]
        exact hc t _ _ (Nat.le_add_right 4 _) (Nat.le_add_right 4 _) fun e => h (by
          simpa [Fin.ext_iff] using e)

/-- The test for Euler characteristic one is correct. -/
theorem isEulerOneList_iff (hx : SolvesAll g.matchingEquations x) :
    isEulerOneList g.numberList (coordinateList x) = true ↔ g.HasEulerCharacteristic x 1 := by
  have harc : arcTotalList g.numberList (coordinateList x) =
      ∑ t, ∑ a, ∑ b, arcSum x (t, a) b := by
    simp only [arcTotalList, headI_numberList, sumBelow_eq_univ]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => arcListSum_eq x (t, a) b
  rw [isEulerOneList, beq_iff_eq, harc, headI_numberList, sumBelow_coordinateList,
    HasEulerCharacteristic, g.coordinateWeight_eq hx, eulerTwice]
  constructor <;> intro h
  · have h' := congrArg (fun k : ℕ => (k : ℤ)) h
    push_cast at h' ⊢
    linarith
  · push_cast at h
    zify
    linarith

/-- The test for a vertex link is correct. -/
theorem isLinkListAt_iff (p : Fin n × Fin 4) :
    isLinkListAt g.numberList (coordinateList x) (4 * p.1.val + p.2.val) = true ↔
      x = g.linkCoordinates (g.vertex p.1 p.2) := by
  simp only [isLinkListAt, headI_numberList, allBelow_iff_forall_fin, beq_iff_eq,
    coordAt_coordinateList, funext_iff, Prod.forall]
  refine forall₂_congr fun t k => ?_
  simp only [linkCoordinates]
  by_cases hk : k.val < 4
  · have h := isSameVertex_iff g p (t, ⟨k.val, hk⟩)
    by_cases hv : g.vertex t ⟨k.val, hk⟩ = g.vertex p.1 p.2
    · simp [hk, hv, h.2 hv.symm]
    · have hf : isSameVertex g.numberList (4 * p.1.val + p.2.val) (4 * t.val + k.val) = false :=
        Bool.eq_false_iff.2 fun e => hv (h.1 e).symm
      simp [hk, hv, hf]
  · simp [hk]

/-- **The test is that for indecomposable candidates.** -/
theorem isNonLinkList_iff (hb : ∀ p, x p ≤ solutionBound 1 (16 * n)) :
    isNonLinkList g.numberList (coordinateList x) = true ↔
      IsNonLinkCandidate g x ∧ IsIndecomposableSolution g.matchingEquations x := by
  have hmem : ∀ y : Fin n × Fin 10 → ℕ, coordinateList y ∈ sphereBox g.numberList ↔
      ∀ p, y p ≤ solutionBound 1 (16 * n) := by
    intro y
    rw [sphereBox, headI_numberList, mem_boxList, length_coordinateList, eq_self, true_and]
    simp only [coordinateList, List.mem_flatMap, List.mem_ofFn]
    exact ⟨fun h p => h _ ⟨p.1, List.mem_finRange _, p.2, rfl⟩,
      fun h v ⟨t, _, k, hk⟩ => hk ▸ h (t, k)⟩
  have hinj : ∀ {y z : Fin n × Fin 10 → ℕ}, coordinateList y = coordinateList z → y = z :=
    fun {y z} h => funext fun p => by
      rw [← coordAt_coordinateList y p.1 p.2, ← coordAt_coordinateList z p.1 p.2, h]
  have hsmall : ∀ y : Fin n × Fin 10 → ℕ,
      isSmallerSolution g.numberList (coordinateList x) (coordinateList y) = true ↔
        SolvesAll g.matchingEquations y ∧ y ≤ x ∧ y ≠ x ∧ y ≠ 0 := by
    intro y
    simp only [isSmallerSolution, headI_numberList, Bool.and_eq_true, g.isMatchingList_iff,
      allBelow_iff, decide_eq_true_eq, Bool.not_eq_true', getD_coordinateList_le_iff,
      ← Bool.not_eq_true, beq_iff_eq, getD_coordinateList_eq_zero_iff]
    exact and_congr_right' (and_congr_right' (and_congr_left'
      ⟨fun h e => h (congrArg _ e), fun h e => h (hinj e)⟩))
  have hlink : x ≠ 0 → ((anyBelow (4 * n) fun i =>
      isLinkListAt g.numberList (coordinateList x) i) = true ↔
      ∃ v, x = g.linkCoordinates v) := by
    intro h0
    rw [anyBelow_iff]
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨p, rfl⟩ := exists_corner_code hi
      exact ⟨_, (isLinkListAt_iff p).1 h⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨⟨t, k⟩, hk⟩ := Function.ne_iff.1 h0
      simp only [linkCoordinates, Pi.zero_apply] at hk
      split_ifs at hk with h4 hv
      · exact ⟨4 * t.val + k.val, by omega,
          (isLinkListAt_iff (t, ⟨k.val, h4⟩)).2 (by rw [hv])⟩
      all_goals exact (hk rfl).elim
  simp only [isNonLinkList, Bool.and_eq_true, Bool.or_eq_true, g.isMatchingList_iff,
    isSquareList_iff, headI_numberList, Bool.not_eq_true', ← Bool.not_eq_true, allBelow_iff,
    beq_iff_eq, getD_coordinateList_eq_zero_iff, List.all_eq_true]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩
    refine ⟨⟨h1, h3, h2, ?_⟩, h5, h1, fun y hy hyx => ?_⟩
    · rw [isEulerOneList_iff h1, g.isEulerTwoList_iff h1, hlink h5] at h4
      exact h4.imp_right fun h => ⟨h.1, fun v e => h.2 ⟨v, e⟩⟩
    · by_contra hne
      push Not at hne
      exact h6 _ ((hmem y).2 fun p => (hyx p).trans (hb p))
        ((hsmall y).2 ⟨hy, hyx, hne.2, hne.1⟩)
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5, -, h6⟩
    refine ⟨h1, ⟨h3, h2⟩, ?_, h5, fun l hl hsm => ?_⟩
    · rw [isEulerOneList_iff h1, g.isEulerTwoList_iff h1, hlink h5]
      exact h4.imp_right fun h => ⟨h.1, fun ⟨v, e⟩ => h.2 v e⟩
    · have hlen : l.length = 10 * n := by
        rw [sphereBox, headI_numberList, mem_boxList] at hl
        exact hl.1
      obtain ⟨y, rfl⟩ := exists_coordinateList_eq hlen
      obtain ⟨hy, hyx, hne, hne0⟩ := (hsmall y).1 hsm
      exact (h6 y hy hyx).elim hne0 hne

/-- Doubling the list doubles the coordinates. -/
theorem coordinateList_two_nsmul :
    (coordinateList x).map (2 * ·) = coordinateList (2 • x) := by
  simp [coordinateList, List.map_flatMap]

/-- **When nothing is found every normal sphere is a vertex link.** -/
theorem forall_normalSphere_isVertexLink_of_find (hrev : g.HasNoReversedEdge)
    (h : findNonLinkSphere g.numberList = none) :
    ∀ S : Set g.space, g.IsNormalSurface S →
      Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ∃ v, g.IsVertexLink v S := by
  refine forall_normalSphere_isVertexLink hrev fun ⟨x, hx, hi⟩ => ?_
  have hb : ∀ p, x p ≤ solutionBound 1 (16 * n) := fun p =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans
      (g.sum_le_of_indecomposable hi)
  rw [findNonLinkSphere, Option.map_eq_none_iff, List.head?_eq_none_iff, List.filter_eq_nil_iff]
    at h
  refine h (coordinateList x) ?_ ((isNonLinkList_iff hb).2 ⟨hx, hi⟩)
  rw [sphereBox, headI_numberList, mem_boxList, length_coordinateList]
  refine ⟨rfl, fun v hv => ?_⟩
  simp only [coordinateList, List.mem_flatMap, List.mem_ofFn] at hv
  obtain ⟨t, -, k, rfl⟩ := hv
  exact hb (t, k)

/-- **On oriented tetrahedra what is found lists the coordinates of a normal sphere that is no
vertex link.** -/
theorem exists_sphere_of_find (hrev : g.HasNoReversedEdge) (hs : HasSigns g) {l : List ℕ}
    (h : findNonLinkSphere g.numberList = some l) :
    ∃ y, coordinateList y = l ∧ SolvesAll g.matchingEquations y ∧ IsCompatible y ∧
      octagonCount y = 0 ∧ g.IsConnectedCoordinates y ∧ g.HasEulerCharacteristic y 2 ∧
      (∀ v, y ≠ g.linkCoordinates v) ∧ ∀ p, y p ≤ 2 * solutionBound 1 (16 * n) := by
  rw [findNonLinkSphere, Option.map_eq_some_iff] at h
  obtain ⟨l₀, hl₀, rfl⟩ := h
  obtain ⟨hbox, htest⟩ := List.mem_filter.1 (List.mem_of_head? hl₀)
  rw [sphereBox, headI_numberList, mem_boxList] at hbox
  obtain ⟨x, rfl⟩ := exists_coordinateList_eq hbox.1
  have hb : ∀ p, x p ≤ solutionBound 1 (16 * n) := fun p => hbox.2 _ (by
    simp only [coordinateList, List.mem_flatMap, List.mem_ofFn]
    exact ⟨p.1, List.mem_finRange _, p.2, rfl⟩)
  obtain ⟨hx, hi⟩ := (isNonLinkList_iff hb).1 htest
  obtain ⟨y, hy, h1, h2, h3, h4, h5, h6⟩ := exists_nonLink_sphere_of_indecomposable hrev hs hx hi
  refine ⟨y, ?_, h1, h2, h3, h4, h5, h6, fun p => ?_⟩
  · rcases hy with ⟨rfl, hχ⟩ | ⟨rfl, hχ⟩
    · rw [(g.isEulerTwoList_iff hx.1).2 hχ, cond_true]
    · have : isEulerTwoList g.numberList (coordinateList x) = false := Bool.eq_false_iff.2
        fun e => by
          have := ((g.isEulerTwoList_iff hx.1).1 e).unique g hχ
          omega
      rw [this, cond_false, coordinateList_two_nsmul]
  · rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have := hb p
      omega
    · have := hb p
      simp only [Pi.smul_apply, smul_eq_mul]
      omega

end NormalSurfaces
