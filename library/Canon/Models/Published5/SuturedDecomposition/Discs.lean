import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Manifold3.Irreducible.Sanity
import Canon.Surface.Basic.Sanity
import Canon.Surface.ChiMinus.Sanity
import Canon.Sutured.Basic

/-!
# Sutured manifolds whose boundary surfaces are discs

An irreducible sutured manifold for which `R(γ)` consists of finitely many disjoint discs is taut.

## Main results

* `Published5.SuturedDecomposition.Test.isTaut_of_discs`
* `Published5.SuturedDecomposition.Test.isIrreducible_sum`
-/

open Function Set Topology Sutured
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SuturedDecomposition.Test

section Discs

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι] {D : ι → Set X}
  (hc : ∀ i, IsClosed (D i)) (hd : Pairwise (Disjoint on D))

include hc hd in
/-- Each of finitely many disjoint closed sets is open in their union. -/
theorem isOpen_preimage (i : ι) : IsOpen ((↑) ⁻¹' D i : Set ↥(⋃ i, D i)) := by
  have h : ((↑) ⁻¹' D i : Set ↥(⋃ i, D i)) = ((↑) ⁻¹' ⋃ j : {j // j ≠ i}, D j)ᶜ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hx j hj => disjoint_left.1 (hd j.2) hj hx, fun hx => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 x.2
    by_cases h : j = i
    · exact h ▸ hj
    · exact absurd hj (hx ⟨j, h⟩)
  rw [h]
  exact ((isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hc j).preimage
    continuous_subtype_val).isOpen_compl

include hc hd in
/-- A connected subset of the union lies in one of the sets. -/
theorem exists_subset_of_isPreconnected {T : Set X} (hT : IsPreconnected T) (hne : T.Nonempty)
    (hs : T ⊆ ⋃ i, D i) : ∃ i, T ⊆ D i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hs hx)
  refine ⟨i, fun y hy => ?_⟩
  have hT' : IsPreconnected ((↑) ⁻¹' T : Set ↥(⋃ i, D i)) :=
    IsInducing.subtypeVal.isPreconnected_image.1 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hs])
  exact hT'.subset_isClopen ⟨(hc i).preimage continuous_subtype_val, isOpen_preimage hc hd i⟩
    ⟨⟨x, hs hx⟩, hx, hi⟩ (show (⟨y, hs hy⟩ : ↥(⋃ i, D i)) ∈ _ from hy)

variable (he : ∀ i, Nonempty (D i ≃ₜ Metric.closedBall (0 : ℂ) 1))

omit [Finite ι] in
include he in
/-- A disc is connected. -/
theorem isPreconnected_disc (i : ι) : IsPreconnected (D i) := by
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  rw [isPreconnected_iff_preconnectedSpace]
  exact (he i).some.symm.surjective.denseRange.preconnectedSpace (he i).some.symm.continuous

include hc hd he in
/-- The components of the union are the discs. -/
theorem exists_component_eq {x : X} (hx : x ∈ ⋃ i, D i) :
    ∃ i, connectedComponentIn (⋃ i, D i) x = D i := by
  obtain ⟨i, hi⟩ := exists_subset_of_isPreconnected hc hd isPreconnected_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩ (connectedComponentIn_subset _ _)
  exact ⟨i, hi.antisymm ((isPreconnected_disc he i).subset_connectedComponentIn
    (hi (mem_connectedComponentIn hx)) (subset_iUnion D i))⟩

include hc hd he in
/-- Disjoint discs are incompressible. -/
theorem isLoopIncompressible_discs : Manifold3.IsLoopIncompressible (⋃ i, D i) := by
  intro d hdi hpre
  set C : Set (Metric.closedBall (0 : ℂ) 1) := {z | ‖(z : ℂ)‖ = 1}
  obtain ⟨γ, hγ, hrange⟩ : Surface.IsSimpleClosedCurve (d '' C) :=
    (Surface.boundsDisk_boundary_closedBall.image hdi).isSimpleClosedCurve
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  obtain ⟨i, hT⟩ := exists_subset_of_isPreconnected hc hd
    (hrange ▸ isPreconnected_range hγ.continuous) (hrange ▸ range_nonempty γ)
    (hpre ▸ image_preimage_subset d _ : d '' C ⊆ ⋃ i, D i)
  let f := (he i).some
  let g : Circle → Metric.closedBall (0 : ℂ) 1 := fun z => f ⟨γ z, hT (hrange ▸ mem_range_self z)⟩
  have hg : IsEmbedding g := f.isEmbedding.comp (hγ.codRestrict _ _)
  have h2 := (Surface.IsSimpleClosedCurve.boundsDisk_closedBall ⟨g, hg, rfl⟩).image
    (e := inclusion (subset_iUnion D i) ∘ f.symm)
    ((IsEmbedding.inclusion _).comp f.symm.isEmbedding)
  convert h2 using 1
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz⟩ : (y : X) ∈ range γ := hrange ▸ hy
    exact ⟨g z, mem_range_self z, Subtype.ext (by simp [g, hz])⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    show _ ∈ d '' C
    simp only [g, Function.comp_apply, Homeomorph.symm_apply_apply, Set.coe_inclusion]
    exact hrange ▸ mem_range_self z

/-- A set of the family as a subspace of the union. -/
def discHomeomorph (D : ι → Set X) (i : ι) :
    D i ≃ₜ ↥((↑) ⁻¹' D i : Set ↥(⋃ i, D i)) where
  toFun x := ⟨⟨x.1, mem_iUnion.2 ⟨i, x.2⟩⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

include hc hd he in
/-- The complexity of disjoint discs is `0`. -/
theorem hasChiMinus_discs : Surface.HasChiMinus ↥(⋃ i, D i) 0 := by
  have := Fintype.ofFinite ι
  have h := Surface.ChiMinusSanity.hasChiMinus_of_fintype
    (fun i => ((↑) ⁻¹' D i : Set ↥(⋃ i, D i))) (fun _ => 0) (fun _ => 1)
    (isOpen_preimage hc hd) (fun i j hij => (hd hij).preimage _) (by
      rw [← preimage_iUnion]; exact Subtype.coe_preimage_self _) fun i =>
    Surface.BasicSanity.isOfType_closedDisc_complex.of_homeomorph
      ((he i).some.symm.trans (discHomeomorph D i))
  simpa [Surface.chiMinusOfType] using h

end Discs

/-- A disjoint union of irreducible spaces is irreducible. -/
theorem isIrreducible_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Manifold3.IsIrreducible X) (hY : Manifold3.IsIrreducible Y) :
    Manifold3.IsIrreducible (X ⊕ Y) := by
  intro c hc
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  have hside : range c ⊆ range Sum.inl ∨ range c ⊆ range Sum.inr :=
    (isPreconnected_range hc.continuous).subset_or_subset IsOpenEmbedding.inl.isOpen_range
      IsOpenEmbedding.inr.isOpen_range isCompl_range_inl_range_inr.disjoint
      (by simp [range_inl_union_range_inr])
  rcases hside with h | h
  · choose f hf using fun p => h (mem_range_self p)
    have hi : IsOpenEmbedding (Sum.inl : X → X ⊕ Y) := .inl
    have h' := (hX f (.of_comp f hi (by
      rwa [show Sum.inl ∘ f = c from funext hf]))).image_of_isOpenEmbedding hi
    rwa [← range_comp, show (Sum.inl ∘ fun x => f (x, 0)) = fun x => c (x, 0) from
      funext fun x => hf _] at h'
  · choose f hf using fun p => h (mem_range_self p)
    have hi : IsOpenEmbedding (Sum.inr : Y → X ⊕ Y) := .inr
    have h' := (hY f (.of_comp f hi (by
      rwa [show Sum.inr ∘ f = c from funext hf]))).image_of_isOpenEmbedding hi
    rwa [← range_comp, show (Sum.inr ∘ fun x => f (x, 0)) = fun x => c (x, 0) from
      funext fun x => hf _] at h'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- An irreducible sutured manifold for which `R(γ)` consists of disjoint discs is taut. -/
theorem isTaut_of_discs {γ : SuturedManifold o} (hM : Manifold3.IsIrreducible M) {ι : Type*}
    [Finite ι] {D : ι → Set M} (hR : γ.surfaceR = ⋃ i, D i) (hc : ∀ i, IsClosed (D i))
    (hd : Pairwise (Disjoint on D)) (he : ∀ i, Nonempty (D i ≃ₜ Metric.closedBall (0 : ℂ) 1)) :
    γ.IsTaut := by
  rw [SuturedManifold.IsTaut, hR]
  refine ⟨hM, fun x hx => ?_, isLoopIncompressible_discs hc hd he, 0, hasChiMinus_discs hc hd he,
    fun _ _ _ _ => Nat.zero_le _⟩
  obtain ⟨i, hi⟩ := exists_component_eq hc hd he hx
  rw [hi]
  exact Manifold3.not_nonempty_homeomorph_sphere_of_homeomorph_closedBall (he i)

end Published5.SuturedDecomposition.Test
