/-
Closed surfaces as compact orientable surfaces with glued boundary circles.
-/
import Canon.Lemmas.Surface.ClosedTypes.Gluing
import Canon.Lemmas.Surface.InteriorModelUnoriented
import Canon.Lemmas.Surface.OddCut.Glued
import Canon.Lemmas.Port.Manifold.Surface.Smoothable

/-!
# Closed surfaces as glued surfaces

A compact connected Hausdorff space charted over the plane has a smooth structure, so it is the
image of a compact orientable surface with glued boundary circles.  No circle stays free, since
the image of a point of a free circle would not be planar.

* `Surface.IsCircleGluing.not_isPlanarAt_image`: free circles go to points that are not planar.
* `Surface.exists_isClosedGluing_of_chartedSpace`: the gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

namespace Surface

/-- The image of a point of a free circle is not planar. -/
theorem IsCircleGluing.not_isPlanarAt_image {P X : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X] {a b d : ℕ} {γfold : Fin a → Circle → P}
    {γtube : Fin b → Bool → Circle → P} {γfree : Fin d → Circle → P} {q : P → X}
    (h : IsCircleGluing γfold γtube γfree q) (hq : Surjective q) (i : Fin d) (z : Circle) :
    ¬ IsPlanarAt (q (γfree i z)) := fun hpl => by
  set C : Set P := (⋃ k, range (γfold k)) ∪ ⋃ k : Fin b × Bool, range (γtube k.1 k.2)
  have hCc : IsCompact C :=
    (isCompact_iUnion fun k => isCompact_range (h.continuous_circle (Sum.inl k))).union
      (isCompact_iUnion fun k => isCompact_range (h.continuous_circle (Sum.inr (Sum.inl k))))
  have hone : ∀ {x y}, q x = q y → x ∉ C → x = y := fun {x y} hxy hx => by
    rcases (h.eq_iff x y).1 hxy with h1 | ⟨k, w, h1, -⟩ | ⟨k, s, w, h1, -⟩
    · exact h1
    · exact (hx (Or.inl (mem_iUnion.2 ⟨k, w, h1.symm⟩))).elim
    · exact (hx (Or.inr (mem_iUnion.2 ⟨(k, s), w, h1.symm⟩))).elim
  have hfree : γfree i z ∉ C := by
    rintro (hm | hm) <;> obtain ⟨k, w, hw⟩ := mem_iUnion.1 hm
    · exact disjoint_left.1 (h.pairwise_disjoint (i := Sum.inl k) (j := Sum.inr (Sum.inr i))
        Sum.inl_ne_inr) ⟨w, hw⟩ ⟨z, rfl⟩
    · exact disjoint_left.1 (h.pairwise_disjoint (i := Sum.inr (Sum.inl k))
        (j := Sum.inr (Sum.inr i)) (by simp)) ⟨w, hw⟩ ⟨z, rfl⟩
  set U : Set X := (q '' C)ᶜ
  have hU : IsOpen U := (hCc.image h.continuous).isClosed.isOpen_compl
  have hpre : ∀ x ∈ q ⁻¹' U, x ∉ C := fun x hx hxC => hx ⟨x, hxC, rfl⟩
  have hx₀ : q (γfree i z) ∈ U := fun ⟨y, hy, hyq⟩ => hfree (hone hyq.symm hfree ▸ hy)
  have hqU : IsClosedMap (U.restrictPreimage q) := h.continuous.isClosedMap.restrictPreimage U
  have hbij : Bijective (U.restrictPreimage q) :=
    ⟨fun x y hxy => Subtype.ext (hone (congrArg Subtype.val hxy) (hpre x.1 x.2)),
      U.restrictPreimage_surjective hq⟩
  let e : q ⁻¹' U ≃ₜ U := (isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨h.continuous.restrictPreimage, hqU, hbij⟩).homeomorph
  refine h.not_isPlanarAt (Sum.inr (Sum.inr i)) z ?_
  have h1 : IsPlanarAt (e ⟨γfree i z, hx₀⟩) :=
    (isPlanarAt_subtype_iff hU).1 (show IsPlanarAt ((e ⟨γfree i z, hx₀⟩ : U) : X) from hpl)
  exact (isPlanarAt_subtype_iff (hU.preimage h.continuous)).2 ((isPlanarAt_homeomorph_iff e).1 h1)

/-- **Closed surfaces are glued surfaces.** -/
theorem exists_isClosedGluing_of_chartedSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] :
    ∃ g a b, IsClosedGluing X g a b := by
  have hint : Port.manifoldInterior 2 X = univ := eq_univ_of_forall fun x =>
    ⟨(chartAt ℂ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph,
      mem_chart_source ℂ x⟩
  obtain ⟨cs, hcs⟩ := Port.exists_chartedSpace_isManifold_of_surface hint
  obtain ⟨M, _, _, _, _, _, _, j, hj, hjr, hconn⟩ :=
    Manifold.exists_interior_model_unoriented (J := 𝓡 2) (F := X) finrank_euclideanSpace_fin
  rw [ModelWithCorners.interior_eq_univ] at hjr
  have : ConnectedSpace M := hconn inferInstance
  let J : M ≃ₜ X := hj.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hjr)
  have : CompactSpace M := J.symm.compactSpace
  obtain ⟨P, _, _, _, g, a, b, d, γfold, γtube, γfree, q₀, hP, hq₀, hK, -⟩ :=
    exists_glued_domain (isCompact_univ (X := M))
  have hq : IsCircleGluing γfold γtube γfree (J ∘ q₀) :=
    { hq₀ with
      continuous := J.continuous.comp hq₀.continuous
      eq_iff := fun x y => J.injective.eq_iff.trans (hq₀.eq_iff x y) }
  have hqs : Surjective (J ∘ q₀) := J.surjective.comp fun x => hK (mem_univ x)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : γfree = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
    exact ⟨g, a, b, P, ‹_›, ‹_›, ‹_›, γfold, γtube, J ∘ q₀, hP, hq, hqs⟩
  · exact absurd (isPlanarAt_of_isInteriorPoint (𝓡 2) finrank_euclideanSpace_fin
      BoundarylessManifold.isInteriorPoint) (hq.not_isPlanarAt_image hqs ⟨0, hd⟩ 1)

end Surface
