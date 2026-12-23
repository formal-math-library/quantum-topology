/-
Mirror images of plane tangles that draw words.
-/
import Canon.Lemmas.PlaneTangle.Mirror
import Canon.Lemmas.PlaneTangle.Tangents
import Canon.Lemmas.PlaneTangle.Turns
import Canon.Lemmas.PlaneTangle.UpsideDown

/-!
# Mirror images of plane tangles that draw words

The mirror image of a framed tangle, with the height reversed, draws the mirror image of the word.

## Main results

* `PlaneTangle.Draws.mirror`: mirror images draw mirror images.
-/

open Set Filter Topology ShadedPlanar FurtherTheorems FurtherTheorems.FramedCurves Autonomous.WordCat
  FurtherNotions.PlanarIsotopy

noncomputable section

namespace PlaneTangle

variable {a b : List Bool} {ω : List (Slab strandSig)} {S : Set ℂ} {z : ℂ}

/-- The strands of the mirror image of a word. -/
theorem row_mirror (h : IsPath a ω b) {k k' : ℕ} (hk : k + k' = ω.length) :
    row b (mirror ω) k' = row a ω k := by
  cases k' with
  | zero =>
    obtain rfl : k = ω.length := hk
    exact (row_length h).symm
  | succ k' =>
    have h1 : k < ω.length := by omega
    have h2 : (mirror ω)[k']? = some ⟨ω[k].left, mirrorGen ω[k].gen, ω[k].right⟩ := by
      rw [mirror, List.getElem?_reverse (by simp; omega), List.getElem?_map, List.length_map,
        show ω.length - 1 - k' = k by omega, List.getElem?_eq_getElem h1]
      rfl
    rw [row_src h h1, row, h2]
    simp [Slab.tgt, Slab.src, mirrorGen_cod]

/-- The slices of the mirror image of a word. -/
theorem map_slice_mirror (ω : List (Slab strandSig)) :
    (mirror ω).map slice = ((ω.map slice).map turnSlice).reverse := by
  rw [mirror, List.map_reverse, List.map_map, List.map_map]
  congr 2
  funext s
  obtain ⟨l, g, r⟩ := s
  cases g with
  | box i => exact i.elim
  | cup x => rfl
  | cap x => rfl

/-- The turning points upside down. -/
theorem turns_upsideDown (S : Set ℂ) : turns (upsideDown ⁻¹' S) = {y | 1 - y ∈ turns S} := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl, hr⟩
    exact ⟨upsideDown q, hq, rfl, fun h => hr (isRegularAt_upsideDown h)⟩
  · rintro ⟨q, hq, hqy, hr⟩
    refine ⟨upsideDown q, by simpa using hq, by rw [upsideDown_im, hqy, sub_sub_cancel],
      fun h => hr ?_⟩
    have h1 := isRegularAt_upsideDown (S := upsideDown ⁻¹' S) (z := q) h
    rwa [← preimage_comp, show upsideDown ∘ upsideDown = id from funext upsideDown_upsideDown,
      preimage_id] at h1

theorem point_upsideDown (z : ℂ) : point (upsideDown z) = mapCoord height (1 - ·) (point z) := by
  refine ext_coords (by simp) ?_ fun i => i.elim0
  rw [mapCoord_of_ne (Fin.castSucc_ne_last _), point_row, point_row, upsideDown_re]

/-- The picture of a mirror image. -/
theorem pic_eq_of_isMirror {M : FramedCurves 0 b a} {N : FramedCurves 0 a b} (h : M.IsMirror N) :
    pic M = upsideDown ⁻¹' pic N := by
  ext z
  rw [mem_preimage, pic, pic, mem_ofPred_eq, mem_ofPred_eq, point_upsideDown, h.1]
  rfl

/-- The normal vectors of a mirror image. -/
theorem re_nor_of_isMirror {M : FramedCurves 0 b a} {N : FramedCurves 0 a b} (h : M.IsMirror N)
    (hz : z ∈ pic M) : (nor M z).re = (nor N (upsideDown z)).re := by
  obtain ⟨h1, h2⟩ := id h
  have h3 : upsideDown z ∈ pic N := by
    rw [pic_eq_of_isMirror h] at hz
    exact hz
  rw [nor, nor, flat_symm_re, flat_symm_re, M.frameAt_eq hz, N.frameAt_eq h3, h2 ⟨point z, hz⟩ 0,
    coordReflection_apply]
  have h4 : (FramedCurves.row : Fin (0 + 2)) ≠ height := Fin.castSucc_ne_last _
  simp only [point_upsideDown, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_neg h4,
    smul_zero, sub_zero]

/-- **Mirror images of plane tangles draw mirror images of words.** -/
theorem Draws.mirror {M : FramedCurves 0 b a} {N : FramedCurves 0 a b} (h : M.IsMirror N)
    (hN : Draws N ω) : Draws M (mirror ω) := by
  obtain ⟨X, v, A, B, hS⟩ := hN.isDrawing
  have hM := pic_eq_of_isMirror h
  refine ⟨isPath_mirror hN.isPath, ⟨X, v, B, A, ?_⟩, fun q hq hy => ?_⟩
  · have h1 := isDrawing_upsideDown hS
    rwa [sub_self, sub_zero, ← map_slice_mirror, ← hM] at h1
  · have hqN : upsideDown q ∈ pic N := by rwa [hM] at hq
    have hyN : (upsideDown q).im ∉ turns (pic N) := fun h1 => hy (by
      rw [hM, turns_upsideDown]
      exact h1)
    have h1 := hN.direction _ hqN hyN
    rw [re_nor_of_isMirror h hq, ← h1, hM, leftCount_upsideDown]
    congr 1
    refine row_mirror hN.isPath ?_
    have h2 : turns (upsideDown ⁻¹' pic N) ∩ Iio q.im =
        (1 - ·) '' (turns (pic N) ∩ Ioi (upsideDown q).im) := by
      ext y
      rw [turns_upsideDown]
      constructor
      · rintro ⟨h3, h4⟩
        refine ⟨1 - y, ⟨h3, ?_⟩, sub_sub_cancel 1 y⟩
        simpa using h4
      · rintro ⟨x, ⟨h3, h4⟩, rfl⟩
        refine ⟨by simpa using h3, ?_⟩
        simp only [mem_Ioi, upsideDown_im] at h4
        exact sub_lt_comm.1 h4
    rw [h2, ncard_image_of_injective _ sub_right_injective, ← ncard_union_eq ?_
      ((finite_heights hS).inter_of_left _) ((finite_heights hS).inter_of_left _),
      ← inter_union_distrib_left, Iio_union_Ioi, ← Set.sdiff_eq, sdiff_singleton_eq_self hyN,
      ncard_turns_eq_length hS, List.length_map]
    exact Set.disjoint_left.2 fun x h3 h4 => lt_asymm (mem_Iio.1 h3.2) (mem_Ioi.1 h4.2)

end PlaneTangle
