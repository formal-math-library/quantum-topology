/-
The result of an oriented Dehn surgery is a closed manifold.
-/
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The result of a surgery is a closed manifold

Let `g` be a surgery map from an oriented 3-manifold `Y` to an oriented manifold `M`
(`Manifold3.IsSurgeryMap`).  The manifold `M` is covered by the image of the complement of the
link and by the new solid tori, which are images of manifolds without boundary under maps with
invertible differentials.  Hence `M` has no boundary point, whatever its model is; and when `M`
is charted over the half-space of dimension `3` and `Y` is compact, `M` is compact.

## Main results

* `Manifold3.IsSurgeryMap.isInteriorPoint`: every point of the result of a surgery is an
  interior point.
* `Manifold3.IsSurgeryMap.compactSpace_of_halfSpace`: the result of a surgery on a compact
  manifold, charted over the half-space, is compact.
* `Manifold3.IsSurgeryMap.nonempty_homeomorph_of_emptyLink`: the result of a surgery along a
  link without components is homeomorphic to the manifold.
-/

open scoped Manifold ContDiff
open Set

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ}

/-- Every point of the result of a surgery is an interior point: it lies in the image of the
complement of the link or in a new solid torus, and both are parametrized by maps with invertible
differentials defined on manifolds without boundary. -/
theorem IsSurgeryMap.isInteriorPoint {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    {oM : Manifold.Orientation I' M} {g : Y → M} (hg : IsSurgeryMap oY T p q oM g) (x : M) :
    I'.IsInteriorPoint x := by
  obtain ⟨-, -, h, r, s, -, hgs, ⟨oU, -, hgo⟩, hhs, hho, hcov, -⟩ := hg
  have hx : x ∈ range (fun y : L.complement => g y) ∪ ⋃ i, range (h i) := hcov ▸ mem_univ x
  rcases hx with ⟨y, rfl⟩ | hx
  · exact ((hgs y).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (SurgeryData.bijective_mfderiv_of_preservesAt (hgo y)).2
      BoundarylessManifold.isInteriorPoint
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
    exact ((hhs i z).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (SurgeryData.bijective_mfderiv_of_preservesAt (hho i z)).2
      BoundarylessManifold.isInteriorPoint

/-- The result of a surgery on a compact 3-manifold is compact, also when it is charted over the
half-space: it has no boundary, so it may be charted over `ℝ³` instead, where the new solid
tori form a tube. -/
theorem IsSurgeryMap.compactSpace_of_halfSpace [CompactSpace Y] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {oM : Manifold.Orientation (𝓡∂ 3) M} {g : Y → M} (hg : IsSurgeryMap oY T p q oM g) :
    CompactSpace M := by
  have hb : BoundarylessManifold (𝓡∂ 3) M := ⟨fun x => hg.isInteriorPoint x⟩
  obtain ⟨hT2, -, h, r, s, he, hgs, -, hhs, hho, hcov, hdet, hglue, -⟩ := hg
  let φ : M ≃ₘ^∞⟮𝓡∂ 3, 𝓡 3⟯ Manifold.OverEuclidean 3 M := Manifold.OverEuclidean.diffeomorph 3 M ∞
  have hφ : ∀ x, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) φ x) := fun x =>
    (φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  have hc : CompactSpace (Manifold.OverEuclidean 3 M) :=
    SurgeryData.compactSpace (T := T) (p := p) (q := q) (r := r) (s := s)
      (e := fun y : L.complement => φ (g y)) (h := fun i z => φ (h i z))
      (φ.toHomeomorph.isEmbedding.comp he.isEmbedding)
      (fun i => φ.contMDiff.comp (hhs i))
      (fun i z => by
        have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡∂ 3) (I'' := 𝓡 3) z
          (φ.mdifferentiable (by simp) (h i z)) ((hhs i z).mdifferentiableAt (by simp))
        rw [show (fun z => φ (h i z)) = φ ∘ h i from rfl, hc]
        exact (hφ _).comp (SurgeryData.bijective_mfderiv_of_preservesAt (hho i z)))
      (by
        rw [eq_univ_iff_forall]
        intro m
        have hm : φ.symm m ∈ range (fun y : L.complement => g y) ∪ ⋃ i, range (h i) :=
          hcov ▸ mem_univ _
        rcases hm with ⟨y, hy⟩ | hm
        · exact Or.inl ⟨y, by simp [hy]⟩
        · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
          exact Or.inr (mem_iUnion.2 ⟨i, z, by simp [hz]⟩))
      hdet (fun i y t u θ hy => congrArg φ (hglue i y t u θ hy))
  exact φ.toHomeomorph.symm.compactSpace

/-- Surgery along a link without components does nothing: the surgery map is a surjective open
embedding, so the result of the surgery is homeomorphic to the manifold. -/
theorem IsSurgeryMap.nonempty_homeomorph_of_emptyLink {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
    {oM : Manifold.Orientation I' M} {g : Y → M} {L : Knot.Link (𝓡 3) Y 0} {T : Knot.Tube L}
    {p q : Fin 0 → ℤ} (hg : IsSurgeryMap oY T p q oM g) : Nonempty (Y ≃ₜ M) := by
  obtain ⟨-, -, h, r, s, hemb, -, -, -, -, hcov, -⟩ := hg
  have hL : (L.complement : Set Y) = univ :=
    eq_univ_of_forall fun x => (L.mem_complement x).2 fun i => i.elim0
  have hsurj : Function.Surjective fun y : L.complement => g y := by
    intro m
    have hm : m ∈ range (fun y : L.complement => g y) ∪ ⋃ i, range (h i) := hcov ▸ mem_univ m
    rcases hm with hm | hm
    · exact hm
    · obtain ⟨i, -⟩ := mem_iUnion.1 hm
      exact i.elim0
  exact ⟨((Homeomorph.Set.univ Y).symm.trans (Homeomorph.setCongr hL.symm)).trans
    (hemb.isEmbedding.toHomeomorphOfSurjective hsurj)⟩

end Manifold3
