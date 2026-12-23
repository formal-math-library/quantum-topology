/-
Restrictions of images of pointed curves, and parts of parts.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Split

/-!
# Images on parts of surfaces

A part of a part is a part, and a diffeomorphism of marked surfaces which carries a part onto a
part carries the restriction of a pointed curve to the restriction of its image.

## Main results

* `FarTopology.ConformalBlocks.IsPiece.trans`: parts of parts.
* `FarTopology.ConformalBlocks.IsPiece.isImage_restrictCurve`: restrictions of images.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.IsPiece

variable {A W U : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier}
  {e : A.points → W.points} {κ : W.surface.carrier → U.surface.carrier} {f : W.points → U.points}
  {n k k' : ℕ}

/-- **A part of a part is a part.** -/
theorem trans (h : IsPiece ι e) (h' : IsPiece κ f) : IsPiece (κ ∘ ι) (f ∘ e) where
  isOpenEmbedding := h'.isOpenEmbedding.comp h.isOpenEmbedding
  isClosed_range := by
    rw [range_comp]
    exact (IsClosedEmbedding.mk h'.isOpenEmbedding.isEmbedding h'.isClosed_range).isClosedMap _
      h.isClosed_range
  contMDiff := h'.contMDiff.comp h.contMDiff
  mfderiv_comp g x := (h.mfderiv_comp (g ∘ κ) x).trans (h'.mfderiv_comp g (ι x))
  mfderiv_path γ t := (h'.mfderiv_path (ι ∘ γ) t).trans (h.mfderiv_path γ t)
  preservesAt_comp g x := (h.preservesAt_comp (g ∘ κ) x).trans (h'.preservesAt_comp g (ι x))
  coe_point a := (h'.coe_point (e a)).trans (congrArg κ (h.coe_point a))
  exists_point p hp := by
    obtain ⟨x, hx⟩ := hp
    obtain ⟨q, rfl⟩ := h'.exists_point p ⟨ι x, hx⟩
    obtain ⟨a, rfl⟩ := h.exists_point q
      ⟨x, h'.isOpenEmbedding.injective (hx.trans (h'.coe_point q))⟩
    exact ⟨a, rfl⟩
  ray_eq a := (h'.ray_eq (e a)).trans (h.ray_eq a)
  exists_dualLoop a ha γ hγ := by
    obtain ⟨b, hb, hd⟩ := h.exists_dualLoop a ha γ hγ
    exact h'.exists_dualLoop b hb _ hd

/-- Restricting twice is restricting to the part of the part. -/
theorem isExtension_restrictCurve_trans (h : IsPiece ι e) (h' : IsPiece κ f)
    {c : PointedCurve U n} {j : Fin k ↪ Fin k'} {j' : Fin k' ↪ Fin n}
    (hj' : ∀ i, c.point (.inr i) ∈ range κ ↔ i ∈ range j')
    (hj'' : ∀ i, c.point (.inr i) ∈ range (κ ∘ ι) ↔ i ∈ range (j.trans j'))
    (hj : ∀ i, (h'.restrictCurve c j' hj').point (.inr i) ∈ range ι ↔ i ∈ range j) :
    IsExtension (Embedding.refl (Fin k)) ((h.trans h').restrictCurve c (j.trans j') hj'')
      (h.restrictCurve (h'.restrictCurve c j' hj') j hj) := by
  refine ⟨h.mdifferentiable_of_comp (h'.restrictCurve c j' hj').complexStructure
    (h'.mdifferentiable_of_comp c.complexStructure
      ((h.trans h').mdifferentiable c.complexStructure)), fun i => ?_⟩
  have hi : i.map id (Embedding.refl (Fin k)) = i := by cases i <;> rfl
  have hm : (i.map e j).map f j' = i.map (f ∘ e) (j.trans j') := by cases i <;> rfl
  rw [hi]
  refine ⟨h.isOpenEmbedding.injective (h'.isOpenEmbedding.injective ?_), .of_eq (funext fun x => ?_)⟩
  · rw [h.map_point hj, h'.map_point hj', hm]
    exact ((h.trans h').map_point hj'' i).symm
  · show c.coord ((i.map e j).map f j') (κ (ι x)) = c.coord (i.map (f ∘ e) (j.trans j')) (κ (ι x))
    rw [hm]

variable {A' W' : MarkedSurface} {ι' : A'.surface.carrier → W'.surface.carrier}
  {e' : A'.points → W'.points}

/-- **A diffeomorphism carrying a part onto a part carries the restriction of a curve to the
restriction of its image.** -/
theorem isImage_restrictCurve (h : IsPiece ι e) (h' : IsPiece ι' e')
    {φ : Morphism.MarkedDiffeo W W'} {ψ : Morphism.MarkedDiffeo A A'}
    (hsq : ∀ x, φ.1 (ι x) = ι' (ψ.1 x)) {c : PointedCurve W n} {c' : PointedCurve W' n}
    (hc : PointedCurve.IsImage φ c c') {j : Fin k ↪ Fin n}
    (hj : ∀ i, c.point (.inr i) ∈ range ι ↔ i ∈ range j)
    (hj' : ∀ i, c'.point (.inr i) ∈ range ι' ↔ i ∈ range j) :
    PointedCurve.IsImage ψ (h.restrictCurve c j hj) (h'.restrictCurve c' j hj') := by
  refine ⟨?_, fun l => h'.isOpenEmbedding.injective ?_, fun l => ?_, fun a => ?_⟩
  · refine h'.mdifferentiable_of_comp c'.complexStructure ?_
    exact fun x => ((hc.1.comp (h.mdifferentiable c.complexStructure)) x).congr_of_eventuallyEq
      (.of_forall fun y => (hsq y).symm)
  · refine (h'.map_point hj' (.inr l)).trans ?_
    refine (hc.2.1 (j l)).trans ?_
    rw [← hsq]
    exact congrArg φ.1 (h.map_point hj (.inr l)).symm
  · have hk := hc.2.2.1 (j l)
    rw [show c.point (.inr (j l)) = ι ((h.restrictCurve c j hj).point (.inr l)) from
      (h.map_point hj (.inr l)).symm] at hk
    filter_upwards [(h.isOpenEmbedding.continuous.tendsto _).eventually hk] with y hy
    show c'.coord (.inr (j l)) (ι' (ψ.1 y)) = c.coord (.inr (j l)) (ι y)
    rw [← hsq]
    exact hy
  · have hk := hc.2.2.2 (e a)
    have ht : Tendsto ι (𝓝 (a : A.surface.carrier)) (𝓝 (e a : W.surface.carrier)) :=
      (h.coe_point a).symm ▸ h.isOpenEmbedding.continuous.tendsto _
    filter_upwards [ht.eventually hk] with y hy
    have he : e' ⟨ψ.1 a, (ψ.2.apply_mem_points_iff a).2 a.2⟩ =
        ⟨φ.1 (e a), (φ.2.apply_mem_points_iff (e a)).2 (e a).2⟩ :=
      Subtype.ext ((h'.coe_point _).trans
        ((hsq a).symm.trans (congrArg φ.1 (h.coe_point a).symm)))
    show c'.coord (.inl (e' ⟨ψ.1 a, _⟩)) (ι' (ψ.1 y)) = c.coord (.inl (e a)) (ι y)
    rw [he, ← hsq]
    exact hy

end FarTopology.ConformalBlocks.IsPiece

end
