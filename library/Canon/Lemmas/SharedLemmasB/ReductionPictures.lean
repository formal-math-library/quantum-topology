/-
The pictures of the moves on curve diagrams as moves on the sets of their points.
-/
import Canon.Lemmas.SharedLemmasB.DiscPicture
import Canon.Lemmas.CurveDiagram.RimPoint
import Canon.Lemmas.MarkedSurface.DiskTangle.DiskOpen
import Canon.Lemmas.MarkedSurface.OpenArcCover
import Canon.MarkedSurface.Skein
import Canon.Skein.Bracelet.Basic

/-!
# The pictures of the moves

The moves (U), (P), (M) on a family of smooth curves are given by the picture that the family shows
in an embedded disc, `CurveDiagram.IsPictureIn`; on sets of points they are given by the discs that
the curves bound. This file passes from the first form to the second.

## Main statements

* `SharedLemmasB.ReductionPictures.isLoopRemoval`: the picture of a loop is a loop that bounds a disc.
* `SharedLemmasB.ReductionPictures.hasMonogon`: the picture of a monogon is a monogon.
* `SharedLemmasB.ReductionPictures.diff_eq_diff`: a diagram that replaces another one in a disc has
  the same points off the open disc.
-/

open Set Metric Topology MarkedSurface CurveDiagram
open scoped Manifold ContDiff

namespace SharedLemmasB.ReductionPictures

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
  {D D' : CurveDiagram (𝓡∂ 2) S P} {e : closedBall (0 : ℂ) 1 → S} {Q A B : Set ℂ}

/-- **The picture of a loop** round at most one marked point, the centre of the disc, is a loop that
bounds a disc. -/
theorem isLoopRemoval (hQ : Q ⊆ {0}) (h : D.IsPictureIn e Q circlePicture) :
    IsLoopRemoval ↑P D.support (D.support \ e '' {z | ‖(z : ℂ)‖ < 1}) (e '' {z | (z : ℂ) ∈ Q}) := by
  obtain ⟨he, heP, heD⟩ := h
  have hcirc : ∀ z : closedBall (0 : ℂ) 1, ‖2 * (z : ℂ) - 0‖ = 1 ↔
      ‖(z : ℂ)‖ < 1 ∧ (z : ℂ) ∈ circlePicture := fun z => by
    rw [sub_zero, norm_mul, Complex.norm_two, circlePicture, mem_ofPred_eq]
    constructor
    · exact fun h => ⟨by linarith, by linarith⟩
    · exact fun h => by rw [h.2]; norm_num
  have hC : e '' {z | ‖2 * (z : ℂ) - 0‖ = 1} = D.support ∩ e '' {z | ‖(z : ℂ)‖ < 1} := by
    rw [heD]
    exact congrArg _ (Set.ext hcirc)
  refine ⟨_, _, isDisk_inner he (a := 0) (by simp), ?_, ?_, ?_, ?_⟩
  · rw [hC, sdiff_union_inter]
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z, hz, rfl⟩, -, hze⟩
    refine hze ⟨z, ?_, rfl⟩
    rw [mem_ofPred_eq, sub_zero, norm_mul, Complex.norm_two] at hz
    rw [mem_ofPred_eq]
    linarith
  · ext x
    constructor
    · rintro ⟨⟨z, -, rfl⟩, hx⟩
      exact heP.subset ⟨hx, mem_range_self z⟩
    · intro hx
      obtain ⟨z, hz, rfl⟩ := id hx
      refine ⟨⟨z, ?_, rfl⟩, (heP.symm.subset hx).1⟩
      rw [mem_ofPred_eq, show (z : ℂ) = 0 from hQ hz]
      simp
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z, hz, rfl⟩, w, hw, hwz⟩
    obtain rfl := he.injective hwz
    rw [mem_ofPred_eq, show (w : ℂ) = 0 from hQ hz] at hw
    simp at hw

section Open

variable [SecondCountableTopology S] [IsManifold (𝓡∂ 2) ∞ S]

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The open part of an embedded disc is open. -/
theorem isOpen_image_ball (he : IsEmbedding e) : IsOpen (e '' {z | ‖(z : ℂ)‖ < 1}) := by
  have h : IsDisk (range e) (e '' {z | ‖(z : ℂ)‖ = 1}) := ⟨e, he, rfl, rfl⟩
  convert h.isOpen_diff_of_isMarkedSurface (I := 𝓡∂ 2) (M := ∅)
    ⟨finrank_euclideanSpace_fin, finite_empty⟩ using 1
  rw [← image_univ, ← image_sdiff he.injective]
  congr 1
  ext z
  have hz := mem_closedBall_zero_iff.1 z.2
  exact ⟨fun h => ⟨mem_univ z, ne_of_lt h⟩, fun h => lt_of_le_of_ne hz h.2⟩

/-- **The picture of a monogon** is a monogon. -/
theorem hasMonogon (hK : IsClosed D.support) (h : D.IsPictureIn e {1} monogonPicture) :
    HasMonogon ↑P D.support := by
  obtain ⟨he, heP, heD⟩ := h
  have hCD : e '' {z | ‖2 * (z : ℂ) - 1‖ = 1} ⊆ D.support := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = 2 * z - 1 :=
      ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    have hc : ‖(2⁻¹ : ℂ)‖ ≤ 2⁻¹ := by rw [norm_inv, Complex.norm_two]
    have h := rimPoint_mem_of_inter_eq he.continuous hc heD (fun w hw =>
      ⟨norm_half_add_half_mul_lt hw, by
        rw [monogonPicture, mem_ofPred_eq, add_sub_cancel_left, norm_mul, Circle.norm_coe,
          mul_one, norm_inv, Complex.norm_two]⟩) hK Subset.rfl w
    convert h
    refine Subtype.ext ?_
    rw [coe_rimPoint, hw]
    simp only [Icc.coe_one, Complex.ofReal_one, one_mul]
    ring
  refine ⟨_, _, D.support \ e '' {z | ‖(z : ℂ)‖ < 1}, e ⟨1, by simp⟩,
    isDisk_inner he (a := 1) (by simp), hK.sdiff (isOpen_image_ball he), ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx => ?_) (union_subset sdiff_subset hCD)
    by_cases hxe : x ∈ e '' {z | ‖(z : ℂ)‖ < 1}
    · obtain ⟨z, ⟨-, hz⟩, rfl⟩ := heD.subset ⟨hx, hxe⟩
      refine Or.inr ⟨z, ?_, rfl⟩
      rw [mem_ofPred_eq, show 2 * (z : ℂ) - 1 = 2 * (z - 2⁻¹) by ring, norm_mul,
        Complex.norm_two, show ‖(z : ℂ) - 2⁻¹‖ = 2⁻¹ from hz]
      norm_num
    · exact Or.inl ⟨hx, hxe⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, -, hze⟩
    have h1 : 1 ≤ ‖(z : ℂ)‖ := not_lt.1 fun h => hze ⟨z, h, rfl⟩
    exact congrArg e (Subtype.ext (eq_one_of_norm_le hz h1))
  · ext x
    constructor
    · rintro ⟨⟨z, -, rfl⟩, hx⟩
      obtain ⟨w, hw, hwz⟩ := heP.subset ⟨hx, mem_range_self z⟩
      exact hwz ▸ congrArg e (Subtype.ext hw)
    · rintro rfl
      exact ⟨⟨_, by norm_num, rfl⟩, (heP.symm.subset ⟨_, rfl, rfl⟩).1⟩
  · exact ⟨_, by norm_num, rfl⟩

end Open

/-- **A diagram that replaces another one in a disc has the same points off the open disc**, if the
marked points of the disc are inside. The marked points of a diagram are limits of its other
points. -/
theorem diff_eq_diff (hQ : ∀ z ∈ Q, ‖z‖ < 1) (hD : IsCurveDiagram ↑P D.support)
    (hD' : IsCurveDiagram ↑P D'.support) (h : D.Replaces e Q A B D') :
    D'.support \ e '' {z | ‖(z : ℂ)‖ < 1} = D.support \ e '' {z | ‖(z : ℂ)‖ < 1} := by
  obtain ⟨⟨he, heP, -⟩, -, h⟩ := h
  have hcl : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  have key : ∀ K K' : Set S, IsCurveDiagram ↑P K → IsCurveDiagram ↑P K' →
      K \ (e '' {z | ‖(z : ℂ)‖ < 1} ∪ ↑P) ⊆ K' →
      K \ e '' {z | ‖(z : ℂ)‖ < 1} ⊆ K' \ e '' {z | ‖(z : ℂ)‖ < 1} := by
    rintro K K' hK hK' hKK' x ⟨hxK, hx⟩
    refine ⟨?_, hx⟩
    by_cases hxP : x ∈ (P : Set S)
    · have hxe : x ∈ (range e)ᶜ := by
        rintro hxe
        obtain ⟨z, hz, rfl⟩ := heP.subset ⟨hxP, hxe⟩
        exact hx ⟨z, hQ z hz, rfl⟩
      refine hK'.isCompact.isClosed.closure_subset_iff.2 ?_
        (hcl.isOpen_compl.closure_inter ⟨hK.mem_closure_diff ⟨hxK, hxP⟩, hxe⟩)
      exact fun y hy => hKK' ⟨hy.1.1, fun h => h.elim (fun h => hy.2 (image_subset_range _ _ h))
        hy.1.2⟩
    · exact hKK' ⟨hxK, fun h => h.elim hx hxP⟩
  exact Subset.antisymm (key _ _ hD' hD (h ▸ sdiff_subset)) (key _ _ hD hD' (h ▸ sdiff_subset))

end SharedLemmasB.ReductionPictures
