/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.FaceLiftPieces
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Surface.EdgeGluingSeam
import Canon.Skein.Splitting

/-!
# Two cuts of a surface commute

Let the surface `S₁` be obtained from `S` by gluing two boundary edges, with the projection
`p : S → S₁`, and `S₁₂` from `S₁` by gluing two further boundary edges, with the projection
`q : S₁ → S₁₂`.  A stated tangle of `S₁₂` can be lifted to `S` at once, along `q ∘ p`, or in two
steps, first along `q` and then along `p`.  The two procedures give the same stated tangles of
`S`, so the composite of the two splitting homomorphisms sends the class of a tangle in good
position to the sum of the classes of its lifts along `q ∘ p`.  This depends only on the
composite projection: when `S₁₂` is also obtained through another surface `S₂`, by the two
gluings in the other order, the two composites of splitting homomorphisms agree on the classes
of the tangles in good position for both, and are equal when these classes span.

## Main results

* `Skein.IsSplittingHom.lifts_comp`, `Skein.IsSplittingHom.finsum_lifts_comp`: lifts of lifts
  along one map after another, and the sum over them.
* `Surface.IsEdgeGluing.mem_boundary_of_apply_mem_boundary`,
  `Surface.IsEdgeGluing.eq_or_mem_boundary`, `Surface.IsEdgeGluing.preimage_image_image`,
  `Surface.IsEdgeGluing.eq_of_apply_mem_image_image`,
  `Surface.IsEdgeGluing.disjoint_image_image`,
  `Surface.IsEdgeGluing.disjoint_image_image_boundary`: the projection of an edge gluing and
  boundary points; the seam of a first gluing under a second one.
* `Skein.IsSplittingHom.comp_apply_mk`: the composite of two splitting homomorphisms on the
  class of a tangle in good position.
* `Skein.IsSplittingHom.comp_eq_comp_of_forall`: two cuts commute, when every class has a
  representative in good position for both.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₁ S₂ S₁₂ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [TopologicalSpace S₁₂] [ChartedSpace H S₁₂] [IsManifold I ∞ S₁₂]

namespace IsSplittingHom

/-! ### Lifts of lifts -/

section Lifts

variable {p : S → S₁} {q : S₁ → S₁₂} {T : StatedSurfaceTangle I S₁₂}

/-- A stated tangle has finitely many lifts along a map. -/
theorem finite_lifts (q : S₁ → S₁₂) (T : StatedSurfaceTangle I S₁₂) : (lifts q T).Finite :=
  (StatedTangle.finite_setOf_fst_eq (Prod.map q id ⁻¹' T.1.1)).subset fun _ hQ => hQ.1 ()

/-- **Lifts of lifts.**  Let `q : S₁ → S₁₂` identify only boundary points and let `p : S → S₁`
be onto and send only boundary points to boundary points.  If the stated tangle `T` of `S₁₂`
has a lift along `q`, then its lifts along `q ∘ p` are the lifts along `p` of its lifts along
`q`. -/
theorem lifts_comp (hp : Function.Surjective p)
    (hbd : ∀ d, p d ∈ I.boundary S₁ → d ∈ I.boundary S)
    (hq : ∀ x y, q x = q y → x = y ∨ (x ∈ I.boundary S₁ ∧ y ∈ I.boundary S₁))
    (hne : (lifts q T).Nonempty) : lifts (q ∘ p) T = ⋃ T₁ ∈ lifts q T, lifts p T₁ := by
  obtain ⟨K₁, hK₁⟩ := hne
  ext T₀
  rw [mem_iUnion₂]
  constructor
  · intro hT₀
    obtain ⟨L₁, hL₁, hL₁'⟩ := StatedTangle.IsFaceLift.exists_piece (χ₁ := fun _ : Unit => p)
      (χ := fun _ : Unit => q ∘ p) (φ := id) (j := q) (fun x => ⟨(), hp x⟩) (fun _ d => hbd d)
      (fun _ _ => rfl) hq hK₁ hT₀
    exact ⟨L₁, hL₁, hL₁'⟩
  · rintro ⟨T₁, hT₁, hT₀⟩
    exact StatedTangle.IsFaceLift.of_piece (χ₁ := fun _ : Unit => p) (χ := fun _ : Unit => q ∘ p)
      (φ := id) (j := q) Function.surjective_id (fun _ _ => rfl) hq hT₁ hT₀

/-- A stated tangle is determined by a lift of it along a map onto the surface. -/
theorem eq_of_mem_lifts (hp : Function.Surjective p) {T₁ T₁' : StatedSurfaceTangle I S₁}
    {T₀ : StatedSurfaceTangle I S} (h : T₀ ∈ lifts p T₁) (h' : T₀ ∈ lifts p T₁') : T₁ = T₁' :=
  StatedTangle.IsFaceLift.eq_of_cover h h' fun x => ⟨(), hp x⟩

/-- **The sum over the lifts of the lifts** is the sum over the lifts along the composite. -/
theorem finsum_lifts_comp {M : Type*} [AddCommMonoid M] (hp : Function.Surjective p)
    (hbd : ∀ d, p d ∈ I.boundary S₁ → d ∈ I.boundary S)
    (hq : ∀ x y, q x = q y → x = y ∨ (x ∈ I.boundary S₁ ∧ y ∈ I.boundary S₁))
    (hne : (lifts q T).Nonempty) (f : StatedSurfaceTangle I S → M) :
    ∑ᶠ T₁ ∈ lifts q T, ∑ᶠ T₀ ∈ lifts p T₁, f T₀ = ∑ᶠ T₀ ∈ lifts (q ∘ p) T, f T₀ := by
  rw [lifts_comp hp hbd hq hne]
  refine (finsum_mem_biUnion ?_ (finite_lifts q T) fun T₁ _ => finite_lifts p T₁).symm
  intro T₁ _ T₁' _ hne'
  exact Set.disjoint_left.2 fun T₀ h h' => hne' (eq_of_mem_lifts hp h h')

end Lifts

end IsSplittingHom

end Skein

/-! ### Edge gluings and boundary points -/

namespace Surface.IsEdgeGluing

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₁ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {o : Manifold.Orientation I S} {o₁ : Manifold.Orientation I S₁} {a b : Set S} {p : S → S₁}

/-- A point which the projection of an edge gluing sends to the boundary is a boundary point. -/
theorem mem_boundary_of_apply_mem_boundary (h : IsEdgeGluing o o₁ a b p) {d : S}
    (hd : p d ∈ I.boundary S₁) : d ∈ I.boundary S := by
  by_contra hnot
  have hint : I.IsInteriorPoint d :=
    (I.isInteriorPoint_or_isBoundaryPoint d).resolve_right hnot
  exact ((I.isBoundaryPoint_iff_not_isInteriorPoint (p d)).1 hd)
    (Skein.isInteriorPoint_of_preserves h.contMDiff h.2.2.2.2.1 hint)

/-- Two points with the same image under the projection of an edge gluing are equal or are both
boundary points. -/
theorem eq_or_mem_boundary (h : IsEdgeGluing o o₁ a b p) {x y : S} (hxy : p x = p y) :
    x = y ∨ (x ∈ I.boundary S ∧ y ∈ I.boundary S) := by
  rcases h.eq_or_mem_of_eq hxy with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h.subset_boundary_left h'.1, h.symm.subset_boundary_left h'.2⟩
  · exact Or.inr ⟨h.symm.subset_boundary_left h'.1, h.subset_boundary_left h'.2⟩

end General

section HalfSpace

variable {n : ℕ} [NeZero n] {S S₁ S₁₂ : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S] [TopologicalSpace S₁]
  [ChartedSpace (EuclideanHalfSpace n) S₁] [IsManifold (𝓡∂ n) ∞ S₁] [TopologicalSpace S₁₂]
  [ChartedSpace (EuclideanHalfSpace n) S₁₂] [IsManifold (𝓡∂ n) ∞ S₁₂]
  {o : Manifold.Orientation (𝓡∂ n) S} {o₁ : Manifold.Orientation (𝓡∂ n) S₁}
  {o₁₂ : Manifold.Orientation (𝓡∂ n) S₁₂} {a b : Set S} {p : S → S₁} {A B : Set S₁}
  {q : S₁ → S₁₂}

/-- **A second gluing does not touch the seam of the first.**  If `S₁` is glued from `S` along
the edges `a` and `b`, and `S₁₂` from `S₁` along two boundary edges, then the preimage in `S₁`
of the image of the first seam is the first seam. -/
theorem preimage_image_image (h : IsEdgeGluing o o₁ a b p) (h' : IsEdgeGluing o₁ o₁₂ A B q) :
    q ⁻¹' (q '' (p '' a)) = p '' a := by
  have hdis := Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S₁))
  refine Subset.antisymm ?_ (subset_preimage_image q _)
  rintro z ⟨w, hw, hwz⟩
  rcases h'.eq_or_mem_of_eq hwz with h1 | h1 | h1
  · exact h1 ▸ hw
  · exact absurd (h'.subset_boundary_left h1.1) (hdis (h.image_subset_interior hw))
  · exact absurd (h'.symm.subset_boundary_left h1.1) (hdis (h.image_subset_interior hw))

/-- A second gluing identifies no point of the seam of the first with another point. -/
theorem eq_of_apply_mem_image_image (h : IsEdgeGluing o o₁ a b p)
    (h' : IsEdgeGluing o₁ o₁₂ A B q) {x y : S₁} (hxy : q x = q y)
    (hx : q x ∈ q '' (p '' a)) : x = y := by
  have hdis := Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S₁))
  have hx' : x ∈ p '' a := by
    rw [← h.preimage_image_image h']
    exact hx
  rcases h'.eq_or_mem_of_eq hxy with h1 | h1 | h1
  · exact h1
  · exact absurd (h'.subset_boundary_left h1.1) (hdis (h.image_subset_interior hx'))
  · exact absurd (h'.symm.subset_boundary_left h1.1) (hdis (h.image_subset_interior hx'))

/-- **The two seams of two gluings in a row are disjoint.**  If `S₁` is glued from `S` along the
edges `a` and `b`, and `S₁₂` from `S₁` along the boundary edges `A` and `B`, then the image in
`S₁₂` of the first seam does not meet the second seam. -/
theorem disjoint_image_image (h : IsEdgeGluing o o₁ a b p) (h' : IsEdgeGluing o₁ o₁₂ A B q) :
    Disjoint (q '' (p '' a)) (q '' A) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxy : x = y := h.eq_of_apply_mem_image_image h' hyx.symm (mem_image_of_mem q hx)
  exact Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S₁))
    (h.image_subset_interior hx) (hxy ▸ h'.subset_boundary_left hy)

/-- The image of the seam of a first gluing under a second gluing does not meet the boundary. -/
theorem disjoint_image_image_boundary (h : IsEdgeGluing o o₁ a b p)
    (h' : IsEdgeGluing o₁ o₁₂ A B q) : Disjoint (q '' (p '' a)) ((𝓡∂ n).boundary S₁₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hb
  exact Set.disjoint_left.1 ((𝓡∂ n).disjoint_interior_boundary (M := S₁))
    (h.image_subset_interior hx) (h'.mem_boundary_of_apply_mem_boundary hb)

end HalfSpace

end Surface.IsEdgeGluing

/-! ### The composite of two splitting homomorphisms -/

namespace Skein.IsSplittingHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S S₁ S₂ S₁₂ : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  [TopologicalSpace S₁₂] [ChartedSpace H S₁₂] [IsManifold I ∞ S₁₂]
  {o : Manifold.Orientation I S} {o₁ : Manifold.Orientation I S₁}
  {o₂ : Manifold.Orientation I S₂} {o₁₂ : Manifold.Orientation I S₁₂}
  {R : Type*} [CommRing R] {r : Rˣ}

/-- **Two cuts in a row.**  Let `θ` be the splitting homomorphism of the gluing `p : S → S₁` and
`η` that of the gluing `q : S₁ → S₁₂`.  For a stated tangle `T` of `S₁₂` which is vertically
transverse to the seam of `q` and has a lift along `q`, and all of whose lifts along `q` are
vertically transverse to the seam of `p`, the composite `θ ∘ η` sends the class of `T` to the sum
of the classes of its lifts along `q ∘ p`. -/
theorem comp_apply_mk {a b : Set S} {p : S → S₁} {A B : Set S₁} {q : S₁ → S₁₂}
    {θ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r}
    {η : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₁ R r} (hθ : IsSplittingHom a b p θ)
    (hη : IsSplittingHom A B q η) {T : StatedSurfaceTangle I S₁₂}
    (hT : T.IsVerticallyTransverse (q '' A)) (hne : (lifts q T).Nonempty)
    (hT₁ : ∀ T₁ ∈ lifts q T, T₁.IsVerticallyTransverse (p '' a)) :
    θ (η (StatedSkein.mk o₁₂ R r T)) =
      ∑ᶠ T₀ ∈ lifts (q ∘ p) T, StatedSkein.mk o R r T₀ := by
  have h1 : θ (∑ᶠ T₁ ∈ lifts q T, StatedSkein.mk o₁ R r T₁) =
      ∑ᶠ T₁ ∈ lifts q T, θ (StatedSkein.mk o₁ R r T₁) :=
    (θ : StatedSkein o₁ R r →+ StatedSkein o R r).map_finsum_mem _ (finite_lifts q T)
  rw [hη.2 T hT, h1, finsum_mem_congr rfl fun T₁ h => hθ.2 T₁ (hT₁ T₁ h)]
  exact finsum_lifts_comp hθ.1.isQuotientMap.surjective
    (fun _ hd => hθ.1.mem_boundary_of_apply_mem_boundary hd)
    (fun _ _ hxy => hη.1.eq_or_mem_boundary hxy) hne _

/-- **Two cuts commute on the classes of good tangles.**  Let `S₁` and `S₂` be obtained from `S`
by gluing two pairs of boundary edges, and `S₁₂` from each of them by gluing the other pair, the
two composite projections from `S` to `S₁₂` being equal.  Suppose that every class of stated
tangles of `S₁₂` has a representative with a property `P`, and that a tangle with `P` is
vertically transverse to the two seams in `S₁₂`, has a lift to `S₁` and to `S₂`, and all these
lifts are vertically transverse to the seam of the other gluing.  Then the two composites of
splitting homomorphisms, through `S₁` and through `S₂`, are equal. -/
theorem comp_eq_comp_of_forall {a₁ b₁ a₂ b₂ : Set S} {p₁ : S → S₁} {p₂ : S → S₂}
    {q₁ : S₁ → S₁₂} {q₂ : S₂ → S₁₂} {θ₁ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r}
    {θ₂ : StatedSkein o₂ R r →ₐ[R] StatedSkein o R r}
    {η₁ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₁ R r}
    {η₂ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₂ R r}
    (hθ₁ : IsSplittingHom a₁ b₁ p₁ θ₁) (hθ₂ : IsSplittingHom a₂ b₂ p₂ θ₂)
    (hη₁ : IsSplittingHom (p₁ '' a₂) (p₁ '' b₂) q₁ η₁)
    (hη₂ : IsSplittingHom (p₂ '' a₁) (p₂ '' b₁) q₂ η₂) (hq : q₁ ∘ p₁ = q₂ ∘ p₂)
    (P : StatedSurfaceTangle I S₁₂ → Prop)
    (hrep : ∀ T, ∃ T', P T' ∧ StatedSkein.mk o₁₂ R r T' = StatedSkein.mk o₁₂ R r T)
    (h₁ : ∀ T, P T → T.IsVerticallyTransverse (q₁ '' (p₁ '' a₂)) ∧ (lifts q₁ T).Nonempty ∧
      ∀ T₁ ∈ lifts q₁ T, T₁.IsVerticallyTransverse (p₁ '' a₁))
    (h₂ : ∀ T, P T → T.IsVerticallyTransverse (q₂ '' (p₂ '' a₁)) ∧ (lifts q₂ T).Nonempty ∧
      ∀ T₂ ∈ lifts q₂ T, T₂.IsVerticallyTransverse (p₂ '' a₂)) :
    θ₁.comp η₁ = θ₂.comp η₂ := by
  refine StatedSkein.algHom_ext o₁₂ R r fun T => ?_
  obtain ⟨T', hT', e⟩ := hrep T
  obtain ⟨h₁a, h₁b, h₁c⟩ := h₁ T' hT'
  obtain ⟨h₂a, h₂b, h₂c⟩ := h₂ T' hT'
  rw [← e, AlgHom.comp_apply, AlgHom.comp_apply, comp_apply_mk hθ₁ hη₁ h₁a h₁b h₁c,
    comp_apply_mk hθ₂ hη₂ h₂a h₂b h₂c, hq]

end Skein.IsSplittingHom
