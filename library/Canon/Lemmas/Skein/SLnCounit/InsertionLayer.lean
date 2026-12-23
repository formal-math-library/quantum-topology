/-
A diagram between two groups of vertical strands.
-/
import Canon.Lemmas.Skein.SLnCounit.EndRow
import Canon.Lemmas.Skein.SLnCounit.ValuesJuxtapose
import Canon.Lemmas.Skein.SLnCounit.WallEntries
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# A layer that acts on the middle of a row

A diagram juxtaposed between two cylinders has the entries of the diagram on the states of its
own ends and keeps the others, so that its value is an insertion.  Juxtaposed rows of end points
are again a row.

## Main results

* `Skein.SLnCounit.endRow_tensor`: the juxtaposition of two rows.
* `Skein.SLnCounit.strandCount_endRow`: the number of strands of a row.
* `Skein.SLnCounit.exists_insertionLayer`: the layer and its entries.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

/-- The places of two rows side by side. -/
def pairPlaces {m m' : ℕ} (q : Fin m → ℝ) (q' : Fin m' → ℝ) : Fin (m + m') → ℝ :=
  Fin.append (fun i => q i / 2) fun i => (1 + q' i) / 2

variable {m m' : ℕ} {q : Fin m → ℝ} {q' : Fin m' → ℝ}

/-- The places of two rows side by side lie in the open interval. -/
theorem pairPlaces_mem (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (hq' : ∀ i, q' i ∈ Ioo (0 : ℝ) 1)
    (i : Fin (m + m')) : pairPlaces q q' i ∈ Ioo (0 : ℝ) 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [pairPlaces, Fin.append_left]
    exact ⟨by linarith [(hq j).1], by linarith [(hq j).2]⟩
  · rw [pairPlaces, Fin.append_right]
    exact ⟨by linarith [(hq' j).1], by linarith [(hq' j).2]⟩

/-- The places of two rows side by side increase. -/
theorem strictMono_pairPlaces (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (hmono : StrictMono q)
    (hq' : ∀ i, q' i ∈ Ioo (0 : ℝ) 1) (hmono' : StrictMono q') :
    StrictMono (pairPlaces q q') := fun i j => by
  refine Fin.addCases (fun a => Fin.addCases (fun b h => ?_) (fun b _ => ?_) j)
    (fun a => Fin.addCases (fun b h => ?_) (fun b h => ?_) j) i <;>
    simp only [pairPlaces, Fin.append_left, Fin.append_right]
  · linarith [hmono (show a < b from h)]
  · linarith [(hq a).2, (hq' b).1]
  · exact absurd h (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
  · linarith [hmono' (show a < b by simp only [Fin.lt_def, Fin.val_natAdd] at h ⊢; omega)]

variable {k : Fin m → Bool} {k' : Fin m' → Bool} {hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1}
  {hmono : StrictMono q} {hq' : ∀ i, q' i ∈ Ioo (0 : ℝ) 1} {hmono' : StrictMono q'}

/-- **Two rows side by side are a row.** -/
theorem endRow_tensor :
    (endRow (R := R) (n := n) v k q hq hmono).tensor (endRow v k' q' hq' hmono') =
      endRow v (Fin.append k k') (pairPlaces q q') (pairPlaces_mem hq hq')
        (strictMono_pairPlaces hq hmono hq' hmono') := by
  have hpt : ∀ (b : Block) (y : ℝ) (x : Bool), b = Block.lHalf ∨ b = Block.rHalf →
      Boundary.movePt b ((1 / 2, y), ((1 : ℝ), (0 : ℝ)), colour (R := R) (n := n) v, x) =
        ((1 / 2, (b.app (1 / 2, y)).2), (1, 0), colour v, x) := by
    rintro b y x (rfl | rfl) <;>
      simp [Boundary.movePt, Block.lHalf, Block.rHalf, Block.app_rect, Block.lin_rect]
  have h : ((endRow (R := R) (n := n) v k q hq hmono).tensor (endRow v k' q' hq' hmono')).pts =
      (endRow (R := R) (n := n) v (Fin.append k k') (pairPlaces q q') (pairPlaces_mem hq hq')
        (strictMono_pairPlaces hq hmono hq' hmono')).pts := by
    show Boundary.movePt Block.lHalf '' range _ ∪ Boundary.movePt Block.rHalf '' range _ = range _
    rw [← range_comp, ← range_comp]
    ext z
    simp only [mem_union, mem_range, Function.comp_apply, hpt _ _ _ (Or.inl rfl),
      hpt _ _ _ (Or.inr rfl)]
    simp only [Block.lHalf, Block.rHalf, Block.app_rect]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd m' i, by simp [pairPlaces]; ring⟩
      · exact ⟨Fin.natAdd m i, by simp [pairPlaces]; ring⟩
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun j => Or.inl ⟨j, ?_⟩) (fun j => Or.inr ⟨j, ?_⟩) i <;>
        simp [pairPlaces] <;> ring
  revert h
  generalize (endRow (R := R) (n := n) v k q hq hmono).tensor (endRow v k' q' hq' hmono') = A
  generalize endRow (R := R) (n := n) v (Fin.append k k') (pairPlaces q q') _ _ = B
  intro h
  cases A
  cases B
  cases h
  rfl

/-- A row has a strand for each of its points. -/
theorem strandCount_endRow :
    strandCount (endRow (R := R) (n := n) v k q hq hmono).evalObj.word = m := by
  rw [strandCount_evalObj (x := false) (by rintro _ ⟨i, rfl⟩; rfl), pointList_endRow,
    List.length_ofFn]

variable {Al Br Y Y' : Boundary (VectorCat R n v)}

/-- The value of a cylinder over centred points has the entries of an identity. -/
theorem entry_cylinderDiagram (hA : Al.IsCentred) (a b : List (Fin n)) :
    entry (Al.cylinderDiagram.presentedVal (VectorCat.isRibbon_twist v) hA hA) a b =
      if a.length = strandCount Al.evalObj.word ∧ a = b then 1 else 0 := by
  rw [(isCentredEvaluation_presentedVal (VectorCat.isRibbon_twist v)).vertical hA
    Al.isVertical_cylinderDiagram, entry_id]

/-- **The layer**: a diagram between vertical strands, whose value acts as that of the diagram on
the middle of the row. -/
theorem exists_insertionLayer (hAl : Al.IsCentred) (hBr : Br.IsCentred) (hY : Y.IsCentred)
    (hY' : Y'.IsCentred) (P : Diagram Y Y') :
    ∃ L : Diagram (Al.tensor (Y.tensor Br)) (Al.tensor (Y'.tensor Br)),
      L.figure = Al.cylinder.map (Block.tube fun _ => Block.lHalf) ⊔
        (P.figure.map (Block.tube fun _ => Block.lHalf) ⊔
          Br.cylinder.map (Block.tube fun _ => Block.rHalf)).map
          (Block.tube fun _ => Block.rHalf) ∧
      IsInsertion (L.presentedVal (VectorCat.isRibbon_twist v) (hAl.tensor (hY.tensor hBr))
          (hAl.tensor (hY'.tensor hBr)))
        (P.presentedVal (VectorCat.isRibbon_twist v) hY hY')
        (strandCount Al.evalObj.word) (strandCount Br.evalObj.word) := by
  obtain ⟨M, hM⟩ := Diagram.exists_isTensor P Br.cylinderDiagram
  obtain ⟨L, hL⟩ := Diagram.exists_isTensor Al.cylinderDiagram M
  have hM' : M.figure = P.figure.map (Block.tube fun _ => Block.lHalf) ⊔
      Br.cylinderDiagram.figure.map (Block.tube fun _ => Block.rHalf) := hM
  refine ⟨L, ?_, ⟨?_, fun {l y r l' y' r'} hl hy hr hl' hy' hr' => ?_⟩⟩
  · rw [hL, hM', Al.figure_cylinderDiagram, Br.figure_cylinderDiagram]
  · exact (Preserves.evalObjTensor Al (Y.tensor Br)).1.symm.trans
      (congrArg (strandCount Al.evalObj.word + ·) (Preserves.evalObjTensor Y Br).1.symm)
  · rw [entry_presentedVal_isTensor hL hAl hAl (hY.tensor hBr) (hY'.tensor hBr) hl hl',
      entry_presentedVal_isTensor hM hY hY' hBr hBr hy hy', entry_cylinderDiagram hAl,
      entry_cylinderDiagram hBr]
    by_cases h1 : l = l' <;> by_cases h2 : r = r' <;> simp [h1, h2, hl', hr']

end Skein.SLnCounit

end
