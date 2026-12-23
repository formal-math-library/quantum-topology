import Canon.Lemmas.Tangle.Ext
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Tangle.Elementary
import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations
import Canon.Topology.Knot.Kontsevich.QTangle

/-!
# Tangles in a box and tangles with a skeleton: boundary words and vertical strands

A tangle is given twice in the library: by `TangleB`, which does not list its end points, and by
`Tangle X`, whose skeleton `X` lists them from left to right. The words of signs on the two
boundary lines and the tangle of vertical strands are defined for both; they agree.

## Main results

* `SharedLemmasB.TangleForms.topWord_toTangleB`, `SharedLemmasB.TangleForms.botWord_toTangleB`: the
  word of signs of a boundary line, computed from the tangle in its box, is that of the skeleton.
* `SharedLemmasB.TangleForms.exists_toTangleB_eq_strands_iff`: vertical strands have the skeleton of
  strands exactly when all of them are directed downwards.
-/

open Set

namespace SharedLemmasB.TangleForms

variable {X : TangleSkeleton}

/-- The end point of an arc is the one that the skeleton lists. -/
theorem endPoint_toTangleB (T : Tangle X) (e : Fin X.arcs × Bool) :
    T.toTangleB.endPoint e = TangleB.tripleOfEuclid (Sum.elim
      (fun k => !₂[T.topX k, 0, T.height]) (fun k => !₂[T.bottomX k, 0, 0]) (X.ends e)) :=
  congrArg TangleB.tripleOfEuclid (T.arc_end e.1 e.2)

/-- An end point lies on the top face of the box exactly when the skeleton lists it there. -/
theorem isTopEnd_toTangleB_iff (T : Tangle X) (e : Fin X.arcs × Bool) :
    T.toTangleB.IsTopEnd e ↔ (X.ends e).isLeft = true := by
  rw [TangleB.IsTopEnd, endPoint_toTangleB]
  rcases X.ends e with k | k
  · simp [TangleB.tripleOfEuclid_vec, Tangle.toTangleB]
  · simp [TangleB.tripleOfEuclid_vec, Tangle.toTangleB, T.height_pos.ne]

/-- The word of signs on the top line of a tangle is that of its skeleton, with `true` for `+1`. -/
theorem topWord_toTangleB (T : Tangle X) :
    T.toTangleB.topWord = X.topWord.toList.map fun s => decide (s = 1) := by
  refine (T.toTangleB.faceWord_eq_map true (L := List.ofFn fun k => X.ends.symm (.inl k))
    (fun e => ?_) ?_).trans ?_
  · rw [List.mem_ofFn', isTopEnd_toTangleB_iff]
    rcases h : X.ends e with k | k <;> simp [Equiv.symm_apply_eq, h]
  · rw [List.pairwise_ofFn]
    intro i j hij
    simpa [endPoint_toTangleB, TangleB.tripleOfEuclid_vec] using T.topX_strictMono hij
  · rw [TangleSkeleton.topWord, FreeMonoid.toList_ofList, List.map_ofFn, List.map_ofFn]
    congr 1
    funext k
    have h : T.toTangleB.IsTopEnd (X.ends.symm (.inl k)) := by simp [isTopEnd_toTangleB_iff]
    cases hb : (X.ends.symm (.inl k)).2 <;> simp [TangleB.endSign, h, hb]

/-- The word of signs on the bottom line of a tangle is that of its skeleton, with `true` for
`+1`. -/
theorem botWord_toTangleB (T : Tangle X) :
    T.toTangleB.botWord = X.bottomWord.toList.map fun s => decide (s = 1) := by
  refine (T.toTangleB.faceWord_eq_map false (L := List.ofFn fun k => X.ends.symm (.inr k))
    (fun e => ?_) ?_).trans ?_
  · rw [List.mem_ofFn', isTopEnd_toTangleB_iff]
    rcases h : X.ends e with k | k <;> simp [Equiv.symm_apply_eq, h]
  · rw [List.pairwise_ofFn]
    intro i j hij
    simpa [endPoint_toTangleB, TangleB.tripleOfEuclid_vec] using T.bottomX_strictMono hij
  · rw [TangleSkeleton.bottomWord, FreeMonoid.toList_ofList, List.map_ofFn, List.map_ofFn]
    congr 1
    funext k
    have h : ¬ T.toTangleB.IsTopEnd (X.ends.symm (.inr k)) := by simp [isTopEnd_toTangleB_iff]
    cases hb : (X.ends.symm (.inr k)).2 <;> simp [TangleB.endSign, h, hb]

/-- The tangle of vertical strands with a given word of signs is a tangle on the skeleton of
strands, each from a top point to the point below it, exactly when every sign is `+`. -/
theorem exists_toTangleB_eq_strands_iff (w : List Bool) :
    (∃ T : Tangle (TangleSkeleton.strands w.length), T.toTangleB = TangleB.strands w) ↔
      ∀ b ∈ w, b = true := by
  constructor
  · rintro ⟨T, hT⟩ b hb
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hb
    have h : (TangleB.strands w).IsTopEnd (i, false) :=
      hT ▸ (isTopEnd_toTangleB_iff T (i, false)).2 rfl
    have h' : (if w.get i then (1 : ℝ) else 0) = 1 :=
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (TangleB.Curve.strand_zero _ _ _)).symm.trans h
    by_contra hn
    rw [if_neg hn] at h'
    exact zero_ne_one h'
  · intro hw
    have hx : ∀ i : Fin w.length, 1 / 2 + ((i : ℕ) : ℝ) ∈ Ioo 0 (TangleB.strands w).width :=
      fun i => ⟨((TangleB.strands w).endPoint_mem_endLines (i, false)).1,
        ((TangleB.strands w).endPoint_mem_endLines (i, false)).2.1⟩
    have hmono : StrictMono fun i : Fin w.length => 1 / 2 + ((i : ℕ) : ℝ) := fun i j hij => by
      simpa using hij
    refine ⟨{
      width := (TangleB.strands w).width
      height := 1
      width_pos := (TangleB.strands w).width_pos
      height_pos := one_pos
      circ := fun i => i.elim0
      arc := fun i t => TangleB.tripleOfEuclid.symm ((TangleB.strands w).arc i t)
      circ_contDiff := fun i => i.elim0
      arc_contDiff := fun i =>
        TangleB.tripleOfEuclid.symm.contDiff.comp ((TangleB.strands w).arc_contDiff i)
      circ_deriv_ne_zero := fun i => i.elim0
      arc_deriv_ne_zero := fun i t ht h => by
        rw [TangleB.deriv_tripleOfEuclid_symm_comp ((TangleB.strands w).arc_contDiff i),
          ContinuousLinearEquiv.map_eq_zero_iff] at h
        exact (TangleB.strands w).arc_deriv_ne_zero i t ht h
      injective := by
        rintro (⟨j, _⟩ | ⟨i, t⟩) (⟨j', _⟩ | ⟨i', t'⟩) h
        · exact j.elim0
        · exact j.elim0
        · exact j'.elim0
        · obtain ⟨rfl, ht⟩ := (TangleB.strands w).arc_injective i i' t.1 t.2 t'.1 t'.2
            (TangleB.tripleOfEuclid.symm.injective h)
          rw [Subtype.ext ht]
      topX := fun i => 1 / 2 + ((i : ℕ) : ℝ)
      bottomX := fun i => 1 / 2 + ((i : ℕ) : ℝ)
      topX_strictMono := hmono
      bottomX_strictMono := hmono
      topX_mem := hx
      bottomX_mem := hx
      arc_end := fun i b => by
        apply TangleB.tripleOfEuclid.injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        have hi : w.get i = true := hw _ (List.get_mem w i)
        show TangleB.Curve.strand _ 1 (w.get i) _ = _
        rw [hi]
        cases b <;> simp [TangleB.Curve.strand_zero, TangleB.Curve.strand_one,
          TangleB.tripleOfEuclid_vec]
      circ_mem := fun i => i.elim0
      arc_mem := fun i t ht => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (TangleB.strands w).arc_mem_openBox i t ht
        exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ }, ?_⟩
    exact TangleB.ext_of rfl rfl (fun i t => TangleB.tripleOfEuclid.apply_symm_apply _)
      fun j => j.elim0

end SharedLemmasB.TangleForms
