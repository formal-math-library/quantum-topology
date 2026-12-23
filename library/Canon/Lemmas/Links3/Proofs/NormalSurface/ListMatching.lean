import Canon.Lemmas.Links3.Proofs.NormalSurface.TriangulationGluing
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscList
import Canon.NormalSurfaces.Counting

/-!
# The matching equations on lists of tetrahedra

A list of tetrahedra is a list of lists of labels, and seven numbers for each tetrahedron are
written one after another.  The test `NormalSurfaces.Haken.isMatchedList` holds exactly when these
numbers satisfy the matching equations of the gluing that pairs the faces with the same labels.

## Main results

* `Published3.Links.ListMatching.isMatchedList_iff`: the test is the system of matching equations.
-/

open NormalSurfaces NormalSurfaces.Haken NormalSurface TetrahedralGluing

namespace Published3.Links.ListMatching

open TriangulationGluing

variable {m N : ℕ} (V : Fin m → Fin 4 → Fin N)

/-- The lists of labels of tetrahedra with labelled corners. -/
def labelLists : List (List ℕ) := List.ofFn fun i => List.ofFn fun b => (V i b : ℕ)

/-- A member of the list. -/
theorem getD_labelLists (i : Fin m) :
    (labelLists V).getD i [] = List.ofFn fun b => (V i b : ℕ) := by
  rw [labelLists, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The label of a corner. -/
theorem cornerLabel_labelLists (i : Fin m) (b : Fin 4) :
    cornerLabel (labelLists V) i b = V i b := by
  rw [cornerLabel, getD_labelLists, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- The labels of a member are those of its corners. -/
theorem hasLabel_labelLists (i : Fin m) (v : Fin N) :
    hasLabel (labelLists V) i v = true ↔ v ∈ tetraSet V i := by
  rw [hasLabel, getD_labelLists, decide_eq_true_eq, List.idxOf_lt_length_iff, List.mem_ofFn,
    mem_tetraSet]
  simp [Fin.val_inj]

variable {V} (hV : ∀ i, Function.Injective (V i))

include hV in
/-- The labels that a part cuts off are those on the marked side of the disc type. -/
theorem inPart_labelLists (i : Fin m) (k : Fin 7) (b : Fin 4) :
    inPart (labelLists V) i k (V i b) = decide (b ∈ discSide k) := by
  have hb : ∀ a : Fin 4, (cornerLabel (labelLists V) i a == (V i b : ℕ)) = decide (b = a) :=
    fun a => by
      rw [cornerLabel_labelLists, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, Fin.val_inj,
        (hV i).eq_iff, eq_comm]
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
    at h0 h1 h2 h3
  fin_cases k <;> simp [inPart, partCorners, discSide, h0, h1, h2, h3]

include hV in
/-- The arcs at a corner of a face are counted alike. -/
theorem cornerCount_labelLists (l : List ℕ) (i : Fin m) {a p q r : Fin 4}
    (h : [a, p, q, r].Nodup) :
    cornerCount (labelLists V) l i (V i p) (V i q) (V i r) =
      arcsAt (fun x : Fin m × Fin 7 => discEntry l x.1 x.2) i a p := by
  have key : ∀ (k : Fin 7) (a p q r : Fin 4), [a, p, q, r].Nodup →
      (((q ∈ discSide k ↔ r ∈ discSide k) ∧ ¬ (p ∈ discSide k ↔ q ∈ discSide k)) ↔
        (k = p.castLE (by norm_num) ∨ (4 ≤ k.val ∧ (a ∈ discSide k ↔ p ∈ discSide k)))) := by
    decide
  have hdisj : Disjoint ({p.castLE (by norm_num)} : Finset (Fin 7))
      (Finset.univ.filter fun k : Fin 7 => 4 ≤ k.val ∧ (a ∈ discSide k ↔ p ∈ discSide k)) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_filter]
    rintro ⟨-, h4, -⟩
    exact absurd p.isLt (not_lt.2 h4)
  rw [cornerCount, sumBelow_eq, Finset.sum_range, arcsAt]
  have hterm : ∀ k : Fin 7, (bif inPart (labelLists V) i k (V i q) ==
      inPart (labelLists V) i k (V i r) && !(inPart (labelLists V) i k (V i p) ==
        inPart (labelLists V) i k (V i q)) then discEntry l i k else 0) =
      if k = p.castLE (by norm_num) ∨ (4 ≤ k.val ∧ (a ∈ discSide k ↔ p ∈ discSide k)) then
        discEntry l i k else 0 := fun k => by
    rw [inPart_labelLists hV, inPart_labelLists hV, inPart_labelLists hV, Bool.cond_eq_ite]
    refine if_congr (Iff.trans ?_ (key k a p q r h)) rfl rfl
    simp
  rw [Finset.sum_congr rfl fun k _ => hterm k, ← Finset.sum_filter, Finset.filter_or,
    Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_union hdisj, Finset.sum_singleton]

include hV in
/-- **The test on lists is the system of matching equations**: if no triangle is in more than two of
the listed tetrahedra, a list of seven numbers for each of them passes the test exactly when these
numbers satisfy the matching equations of the gluing along the common triangles. -/
theorem isMatchedList_iff {G : PartialGluing m} (hG : IsGluingOf V G)
    (htwo : ∀ i a j k, j ≠ i → k ≠ i → triangleSet V i a ⊆ tetraSet V j →
      triangleSet V i a ⊆ tetraSet V k → j = k) (l : List ℕ) :
    isMatchedList (labelLists V) l = true ↔
      SatisfiesMatching G fun x => l.getD (7 * x.1 + x.2) 0 := by
  have hlen : (labelLists V).length = m := List.length_ofFn
  have hothers : ∀ a p : Fin 4, p ≠ a → ∃ q r, [a, p, q, r].Nodup := by decide
  have hface : ∀ p q r : Fin 4, p ≠ q → p ≠ r → q ≠ r → ∃ a, [a, p, q, r].Nodup ∧
      ∀ c, c ≠ a → c = p ∨ c = q ∨ c = r := by decide
  -- the equation at a corner of two glued faces, in the two readings
  have key : ∀ i a j b σ p q r, G.pairing (i, a) = some ((j, b), σ) → [a, p, q, r].Nodup →
      (cornerCount (labelLists V) l i (V i p) (V i q) (V i r) =
        cornerCount (labelLists V) l j (V i p) (V i q) (V i r) ↔
      arcsAt (fun x : Fin m × Fin 7 => discEntry l x.1 x.2) i a p =
        arcsAt (fun x : Fin m × Fin 7 => discEntry l x.1 x.2) j b (σ p)) := by
    intro i a j b σ p q r hpair h
    have hσ : [b, σ p, σ q, σ r].Nodup := by
      have := h.map σ.injective
      rwa [List.map_cons, G.pairing_opposite _ _ _ hpair] at this
    have hm : ∀ c ∈ [p, q, r], V j (σ c) = V i c := fun c hc =>
      (hG.glued i a j b σ hpair).2 c fun e => (List.nodup_cons.1 h).1 (e ▸ hc)
    rw [cornerCount_labelLists hV l i h, ← cornerCount_labelLists hV l j hσ, hm p (by simp),
      hm q (by simp), hm r (by simp)]
  -- the test at three corners of a member
  have hbool : ∀ b₁ b₂ b₃ c₁ c₂ c₃ d : Bool,
      ((b₁ || (b₂ || b₃)) || (!(c₁ && (c₂ && c₃)) || d)) = true ↔ (b₁ = false → b₂ = false →
        b₃ = false → c₁ = true → c₂ = true → c₃ = true → d = true) := by decide
  have test : ∀ i k : Fin m, ∀ p q r : Fin 4, isMatchedAt (labelLists V) l i k p q r = true ↔
      (p ≠ q → p ≠ r → q ≠ r → V i p ∈ tetraSet V k → V i q ∈ tetraSet V k →
        V i r ∈ tetraSet V k → cornerCount (labelLists V) l i (V i p) (V i q) (V i r) =
          cornerCount (labelLists V) l k (V i p) (V i q) (V i r)) := by
    intro i k p q r
    simp only [isMatchedAt, hbool, cornerLabel_labelLists, hasLabel_labelLists, beq_iff_eq,
      beq_eq_false_iff_ne, ne_eq, Fin.val_inj]
  rw [isMatchedList, allBelow_iff, hlen]
  simp only [allBelow_iff]
  constructor
  · rintro H i a ⟨j, b⟩ σ hpair p hp
    obtain ⟨q, r, h⟩ := hothers a p hp
    refine (key i a j b σ p q r hpair h).1 ?_
    have hmem : ∀ c ∈ [p, q, r], V i c ∈ tetraSet V j := fun c hc =>
      hG.triangleSet_subset_of_pairing hpair ((mem_triangleSet V).2
        ⟨c, fun e => (List.nodup_cons.1 h).1 (e ▸ hc), rfl⟩)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact (test i j p q r).1 (H i i.2 j j.2 p p.2 q q.2 r r.2) h.2.1.1 h.2.1.2 h.2.2.1
      (hmem p (by simp)) (hmem q (by simp)) (hmem r (by simp))
  · intro H i hi k hk p hp q hq r hr
    refine (test ⟨i, hi⟩ ⟨k, hk⟩ ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩).2 fun hpq hpr hqr h₁ h₂ h₃ => ?_
    rcases eq_or_ne k i with rfl | hki
    · rfl
    obtain ⟨a, h, hc⟩ := hface _ _ _ hpq hpr hqr
    have hsub : triangleSet V ⟨i, hi⟩ a ⊆ tetraSet V ⟨k, hk⟩ := fun v hv => by
      obtain ⟨c, hca, rfl⟩ := (mem_triangleSet V).1 hv
      rcases hc c hca with rfl | rfl | rfl <;> assumption
    obtain ⟨b, σ, hpair⟩ := hG.exists_pairing_eq htwo (fun e => hki (congrArg Fin.val e)) hsub
    exact (key _ a _ b σ _ _ _ hpair h).2 (H _ a _ σ hpair _ fun e =>
      (List.nodup_cons.1 h).1 (by rw [← e]; exact List.mem_cons_self))

end Published3.Links.ListMatching
