import Canon.Lemmas.WKnot.FiniteType

/-!
# Semi-virtual crossings

A singular diagram of a long w-knot is resolved by replacing one semi-virtual crossing after the
other by the difference of the real and the virtual crossing, the sign being that of the crossing.

* `WKnot.SingularDiagram.eq_resolution_iff`: this rule determines the resolution.
-/

open Finset

namespace WKnot

namespace LongGaussDiagram

/-- The arrows of a diagram are numbered in the order of their tails. -/
theorem fst_getElem_tails_word (G : LongGaussDiagram) {k : ℕ} (hk : k < (tails G.word).length) :
    (tails G.word)[k].1 = k := by
  have h := List.getElem_of_eq G.isGaussWord.1 (i := k) (by simpa using hk)
  simpa using h

/-- A crossing is made virtual by deleting its arrow. -/
theorem erase_singleton (G : LongGaussDiagram) {i : ℕ} (hi : i < G.crossings) :
    G.erase {i} = ofWord (deleteArrow (G.arrowAt i) G.word) := by
  refine congrArg ofWord (List.filter_congr fun l hl => decide_eq_decide.2 (not_congr ?_))
  rw [mem_singleton]
  exact ⟨fun h => G.fst_injOn_tails_word _ (G.valid_word.mem_arrows_iff.1 (arrowOf_mem_arrows hl)) _
    (G.arrowAt_mem hi) h, fun h => congrArg Prod.fst h⟩

/-- When the crossing `i` is made virtual, the later crossings are moved forward by one. -/
theorem tails_deleteArrow_arrowAt (G : LongGaussDiagram) {i : ℕ} (hi : i < G.crossings) :
    tails (deleteArrow (G.arrowAt i) G.word) = (tails G.word).eraseIdx i := by
  have hd := G.valid_word.1
  have hi : i < (tails G.word).length := hi
  have h : (tails G.word)[i] = G.arrowAt i :=
    (G.arrowAt_fst (List.getElem_mem hi)).symm.trans
      (congrArg G.arrowAt (G.fst_getElem_tails_word hi))
  rw [tails_deleteArrow, ← List.erase_eq_eraseIdx_of_idxOf (a := G.arrowAt i), hd.erase_eq_filter]
  · exact List.filter_congr fun b _ => by by_cases hb : b = G.arrowAt i <;> simp [hb]
  · rw [← h]
    exact hd.idxOf_getElem i hi

end LongGaussDiagram

namespace SingularDiagram

variable (K : SingularDiagram) {i : ℕ}

/-- A semi-virtual crossing can be made virtual. -/
theorem exists_virtual (hi : i ∈ K.semivirtual) : ∃ V : SingularDiagram,
    V.diagram = K.diagram.erase {i} ∧
      (∀ j, j ∈ V.semivirtual ↔ (if j < i then j else j + 1) ∈ K.semivirtual) ∧
      V.resolution = resW (deleteArrow (K.diagram.arrowAt i) K.diagram.word)
        (K.diagram.arrowSet (K.semivirtual.erase i)) := by
  have hin : i < K.diagram.crossings := mem_range.1 (K.subset hi)
  have hd := K.diagram.valid_word.deleteArrow (K.diagram.arrowAt i)
  have ht := K.diagram.tails_deleteArrow_arrowAt hin
  have hN : ∀ a ∈ K.diagram.arrowSet (K.semivirtual.erase i),
      a ∈ tails (deleteArrow (K.diagram.arrowAt i) K.diagram.word) := by
    intro a ha
    obtain ⟨h, h'⟩ := LongGaussDiagram.mem_arrowSet.1 ha
    rw [tails_deleteArrow]
    refine List.mem_filter.2 ⟨h, decide_eq_true fun e => (mem_erase.1 h').1 ?_⟩
    rw [e]
    rfl
  obtain ⟨hsub, -, he⟩ := resW_eq_sum hd hN
  refine ⟨⟨_, _, hsub⟩, (K.diagram.erase_singleton hin).symm, fun j => ?_, he.symm⟩
  have hlen : ((tails K.diagram.word).eraseIdx i).length + 1 = (tails K.diagram.word).length :=
    List.length_eraseIdx_add_one hin
  have hget : ∀ hj : j < ((tails K.diagram.word).eraseIdx i).length,
      ((tails K.diagram.word).eraseIdx i)[j].1 = if j < i then j else j + 1 := by
    intro hj
    rw [List.getElem_eraseIdx]
    split_ifs <;> exact K.diagram.fst_getElem_tails_word _
  rw [mem_image, ht]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hj := List.idxOf_lt_length_of_mem (ht ▸ hN a ha)
    have h := hget hj
    rw [List.getElem_idxOf] at h
    rw [← h]
    exact mem_of_mem_erase (LongGaussDiagram.mem_arrowSet.1 ha).2
  · intro h
    have hj : j < ((tails K.diagram.word).eraseIdx i).length := by
      have h' := mem_range.1 (K.subset h)
      unfold LongGaussDiagram.crossings at h' hin
      split_ifs at h' <;> omega
    refine ⟨((tails K.diagram.word).eraseIdx i)[j], LongGaussDiagram.mem_arrowSet.2
      ⟨List.mem_of_mem_eraseIdx (List.getElem_mem hj), ?_⟩, (ht ▸ hd.1).idxOf_getElem j hj⟩
    rw [hget hj]
    refine mem_erase.2 ⟨?_, h⟩
    split_ifs <;> omega

variable {K} {R V : SingularDiagram}

/-- **A semi-virtual crossing is the difference of the real and the virtual crossing**, up to its
sign. -/
theorem resolution_eq_smul_sub (hi : i ∈ K.semivirtual) (hR : R.diagram = K.diagram)
    (hR' : R.semivirtual = K.semivirtual.erase i) (hV : V.diagram = K.diagram.erase {i})
    (hV' : ∀ j, j ∈ V.semivirtual ↔ (if j < i then j else j + 1) ∈ K.semivirtual) :
    K.resolution = (K.diagram.sign i : ℚ) • (R.resolution - V.resolution) := by
  have hin : i < K.diagram.crossings := mem_range.1 (K.subset hi)
  obtain ⟨V', h, h', he⟩ := K.exists_virtual hi
  obtain rfl : V = V' := by
    cases V
    cases V'
    obtain rfl := hV.trans h.symm
    obtain rfl := Finset.ext fun j => (hV' j).trans (h' j).symm
    rfl
  have ha : K.diagram.arrowAt i ∉ K.diagram.arrowSet (K.semivirtual.erase i) := fun h =>
    notMem_erase _ _ (LongGaussDiagram.mem_arrowSet.1 h).2
  have hs : K.diagram.arrowSet K.semivirtual =
      insert (K.diagram.arrowAt i) (K.diagram.arrowSet (K.semivirtual.erase i)) := by
    rw [K.diagram.arrowSet_eq_image K.subset,
      K.diagram.arrowSet_eq_image ((erase_subset _ _).trans K.subset), ← image_insert,
      insert_erase hi]
  rw [resolution_eq_resW, hs, resW_insert ha, he, resolution_eq_resW R, hR, hR']
  congr 1
  exact congrArg _ (K.diagram.sign_fst (K.diagram.arrowAt_mem hin)).symm

/-- **The resolution of singular diagrams.**  It is the only map from the singular diagrams to the
formal sums of w-knots that sends a diagram without semi-virtual crossings to its w-knot and
replaces every semi-virtual crossing `i` by the real crossing minus the virtual one if it is
positive, and by the virtual crossing minus the real one if it is negative.  Here `R` is the diagram
in which `i` is real and `V` the one in which it is virtual. -/
theorem eq_resolution_iff {F : SingularDiagram → LongWKnot →₀ ℚ} :
    F = resolution ↔
      (∀ K, K.semivirtual = ∅ → F K = Finsupp.single (LongWKnot.mk K.diagram) 1) ∧
        ∀ K R V : SingularDiagram, ∀ i ∈ K.semivirtual,
          R.diagram = K.diagram → R.semivirtual = K.semivirtual.erase i →
          V.diagram = K.diagram.erase {i} →
          (∀ j, j ∈ V.semivirtual ↔ (if j < i then j else j + 1) ∈ K.semivirtual) →
          F K = (K.diagram.sign i : ℚ) • (F R - F V) := by
  have h₀ : ∀ K : SingularDiagram, K.semivirtual = ∅ →
      K.resolution = Finsupp.single (LongWKnot.mk K.diagram) 1 := by
    intro K hK
    simp [resolution, hK, LongGaussDiagram.erase_empty]
  constructor
  · rintro rfl
    exact ⟨h₀, fun K R V i hi hR hR' hV hV' => resolution_eq_smul_sub hi hR hR' hV hV'⟩
  · rintro ⟨h, h'⟩
    funext K
    induction hn : K.semivirtual.card using Nat.strong_induction_on generalizing K with
    | _ n ih =>
      obtain hK | ⟨i, hi⟩ := K.semivirtual.eq_empty_or_nonempty
      · rw [h K hK, h₀ K hK]
      · obtain ⟨V, hV, hV', -⟩ := K.exists_virtual hi
        let R : SingularDiagram :=
          ⟨K.diagram, K.semivirtual.erase i, (erase_subset _ _).trans K.subset⟩
        have hlt := card_erase_lt_of_mem hi
        have hc : V.semivirtual.card ≤ (K.semivirtual.erase i).card := by
          refine card_le_card_of_injOn (fun j => if j < i then j else j + 1) (fun j hj => ?_)
            fun j _ k _ e => ?_
          · refine mem_coe.2 (mem_erase.2 ⟨?_, (hV' j).1 hj⟩)
            dsimp only
            split_ifs <;> omega
          · dsimp only at e
            split_ifs at e <;> omega
        rw [h' K R V i hi rfl rfl hV hV', resolution_eq_smul_sub hi (R := R) rfl rfl hV hV',
          ih _ (hn ▸ hlt) R rfl, ih _ (hn ▸ hc.trans_lt hlt) V rfl]

end SingularDiagram

end WKnot
