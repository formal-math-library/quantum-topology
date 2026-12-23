import Canon.Lemmas.Supplements.CobordismAction.FilledPicture
import Canon.Lemmas.Supplements.CobordismAction.FilledStrata
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BaseChangeFill
import Canon.Lemmas.Supplements.CobordismAction.Proofs.CutRegionModel

/-!
# Cutting out the singularities of a bordism with a picture and filling them again

A framed bordism with a picture to a standard cell is cut open along the strands and beads of the
picture, and these are filled again.  The result is the base change of the strand region, as a
framed family over itself, to the bordism whose framing follows the picture.

## Main results

* `Supplements.fillMember_cutTuple`: the filled bordism.
* `Supplements.fillPicture_cutTuple`: its picture.
-/

open CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l m : ℕ} {len k : Fin 3 → ℕ}

/-- The regular part of the cut region does not depend on the parameter. -/
theorem preimage_cutGraphs_zero {l' : ℕ} (f : Fin (l + 1) → Fin (l' + 1)) :
    GraphInf.map f ⁻¹' cutGraphs len l' 0 = cutGraphs len l 0 :=
  Set.ext fun z => (mem_cutGraphs_zero_iff (z := GraphInf.map f z)).trans
    (mem_cutGraphs_zero_iff (z := z)).symm

/-- The strands of the cut region do not depend on the parameter. -/
theorem preimage_cutGraphs_two {l' : ℕ} (f : Fin (l + 1) → Fin (l' + 1)) :
    GraphInf.map f ⁻¹' cutGraphs len l' 2 = cutGraphs len l 2 :=
  Set.ext fun z => (mem_cutGraphs_two_iff (z := GraphInf.map f z)).trans
    (mem_cutGraphs_two_iff (z := z)).symm

/-- The beads of the cut region do not depend on the parameter. -/
theorem preimage_cutGraphs_three {l' : ℕ} (f : Fin (l + 1) → Fin (l' + 1)) :
    GraphInf.map f ⁻¹' cutGraphs len l' 3 = cutGraphs len l 3 :=
  Set.ext fun z => (mem_cutGraphs_three_iff (z := GraphInf.map f z)).trans
    (mem_cutGraphs_three_iff (z := z)).symm

/-- The images of the points of a bordism under a picture are labelled. -/
theorem IsPicture.mem_labelledRegion {θ : Fin (l + 1) →o Fin ((Cell.standard len).dim + 1)}
    {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}
    (h : IsPicture (Cell.standard len) θ I G P) {x : TotalInf 3 l} {q : Fin 3 → ℝ}
    (hq : IsImageOutside P cutCore x q) : q ∈ labelledRegion len :=
  Supplements.mem_labelledRegion (y := (q, ExtSimplex.map θ x.2.2))
    (hq.imp (fun ⟨_, hB⟩ => h.mapsTo _ hB) And.right)

variable (q : PictureTuple (Cell.standard len) m k l) (β : Fin m)

/-- **Cutting out the singularities and filling them again**: the result is the base change of the
strand region. -/
theorem fillMember_cutTuple : fillMember ((cutModel len).cutTuple q) β =
    baseChange (cutModel len).place cutCore (filledRegion l)
      (((cutModel len).follow q).1.2.1.1.2 β) (((cutModel len).follow q).1.2.2 β) := by
  have h₀ : GraphInf.map q.1.1 ⁻¹' (cutModel len).graph 0 = cutGraphs len l 0 :=
    preimage_cutGraphs_zero _
  have h₂ : GraphInf.map q.1.1 ⁻¹' (cutModel len).graph 2 = cutGraphs len l 2 :=
    preimage_cutGraphs_two _
  have h₃ : GraphInf.map q.1.1 ⁻¹' (cutModel len).graph 3 = cutGraphs len l 3 :=
    preimage_cutGraphs_three _
  change fillGraph ((cutModel len).cutGraph q 0 β) ((cutModel len).cutGraph q 2 β)
    ((cutModel len).cutGraph q 3 β) = _
  rw [RegionModel.cutGraph, RegionModel.cutGraph, RegionModel.cutGraph, h₀, h₂, h₃]
  refine (fillGraph_baseChange (fun i => (by norm_num : 2 ≤ 7).trans ((cutModel len).dim_le_place i))
    _ _ _).trans (baseChange_congr fun zM _ zU hq => mem_fillGraph_cutGraphs_iff
      ((((cutModel len).follow q).2 β).mem_labelledRegion hq))

/-- **The picture on the filled bordism** comes from the one on the strand region. -/
theorem fillPicture_cutTuple : fillPicture (((cutModel len).cutTuple q).1.2 2 β)
    (((cutModel len).cutTuple q).1.2 3 β) =
      pictureChange (cutModel len).place (filledPicture l) (((cutModel len).follow q).1.2.2 β) := by
  have h₂ : GraphInf.map q.1.1 ⁻¹' (cutModel len).graph 2 = cutGraphs len l 2 :=
    preimage_cutGraphs_two _
  have h₃ : GraphInf.map q.1.1 ⁻¹' (cutModel len).graph 3 = cutGraphs len l 3 :=
    preimage_cutGraphs_three _
  have hP := ((cutModel len).follow q).2 β
  change fillPicture ((cutModel len).cutGraph q 2 β) ((cutModel len).cutGraph q 3 β) = _
  rw [RegionModel.cutGraph, RegionModel.cutGraph, h₂, h₃]
  refine (fillPicture_baseChange (fun i h => ?_) (fun z hz => ?_) (fun z hz => ?_)
    fun z hz w => exists_frameValue_eq_of_support ((cutModel len).follow q).1.2.1
      (hP.support z hz) w).trans ?_
  · have := (cutModel len).dim_le_place i
    rw [h] at this
    exact absurd this (by norm_num : ¬ 7 ≤ 0)
  · obtain ⟨v, t, -, -, -, e, -⟩ := mem_cutGraphs_two_iff.1 hz
    rw [← show (strandCurve v t).2 = z.1.1.2.1 from (congrArg Prod.snd e :)]
    exact strandCurve_mem_cutCore v t
  · obtain ⟨e, h, -⟩ := mem_cutGraphs_three_iff.1 hz
    rw [← show beadPoint e = z.1.1.2.1 from (congrArg Prod.snd h :)]
    show gapOffset (beadPoint e 0) ^ 2 + gapOffset (beadPoint e 1) ^ 2 ≤ 3 / 4
    rw [show gapOffset (beadPoint e 0) = 0 from congrFun (gapVector_beadPoint e) 0,
      show gapOffset (beadPoint e 1) = 0 from congrFun (gapVector_beadPoint e) 1]
    norm_num
  · have key : ∀ y ∈ ((cutModel len).follow q).1.2.2 β, y.2.1 ∈ labelledRegion len := fun y hy =>
      hP.mem_labelledRegion (Or.inl ⟨y.2.2, hy⟩)
    ext z
    constructor
    · rintro ⟨y, hy, w, hw, e₁, h⟩
      exact ⟨y, hy, w, (mem_filledPicture_iff (e₁ ▸ key y hy)).2 hw, e₁, h⟩
    · rintro ⟨y, hy, w, hw, e₁, h⟩
      exact ⟨y, hy, w, (mem_filledPicture_iff (e₁ ▸ key y hy)).1 hw, e₁, h⟩

end Supplements
