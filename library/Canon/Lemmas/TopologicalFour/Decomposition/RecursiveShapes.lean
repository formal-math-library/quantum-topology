/-
Recursively starlike-equivalent sets are squeezable.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.Recursive
import Canon.TopologicalFour.Decomposition.Shapes

/-!
# Shrinking null collections of recursively starlike-equivalent sets

* `TopologicalFour.isSqueezable_of_isRecursivelyStarlikeEquivalent`: such a set is squeezable.
* `TopologicalFour.exists_homeomorph_shrink_supportedIn`: Bing's condition, supported in an open
  set which contains the nondegenerate fibres.
* `TopologicalFour.exists_homeomorph_near_supportedIn`: near homeomorphisms, supported likewise.
-/

open Metric Set TopologicalFour.Decomposition

namespace TopologicalFour

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A set that is recursively starlike-equivalent in a finite-dimensional model is squeezable. -/
theorem isSqueezable_of_isRecursivelyStarlikeEquivalent {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] {K : Set X} (hK : IsRecursivelyStarlikeEquivalent V K) :
    IsSqueezable K := by
  obtain ⟨k, G, ⟨x₀, hx₀⟩, rfl, hcl, hstep⟩ := hK
  refine isSqueezable_of_filtration (F := V) k G (hx₀ ▸ subsingleton_singleton)
    (fun i hi => (hcl i hi).isCompact) fun i hi => ?_
  obtain ⟨hsub, Y, _, q, ⟨hq, hqeq⟩, e, hsrc, -, c, -, hstar⟩ := hstep i hi
  refine ⟨hsub, q ⁻¹' e.source, e ∘ q, c, e.open_source.preimage hq.continuous,
    image_subset_iff.1 hsrc,
    e.continuousOn.comp hq.continuous.continuousOn (mapsTo_preimage q e.source),
    fun x hx y hy => congrArg e ((hqeq x y).2 (Or.inr ⟨hx, hy⟩)),
    fun x hx y hy h => (hqeq x y).1 (e.injOn hx hy h), fun W hW hWo hsat => ?_,
    by rwa [image_comp]⟩
  rw [image_comp]
  refine e.isOpen_image_of_subset_source ?_ (image_subset_iff.2 hW)
  rw [← hq.isCoinducing.isOpen_preimage]
  convert hWo using 1
  refine subset_antisymm (fun x ⟨y, hy, hxy⟩ => ?_) (subset_preimage_image q W)
  rcases (hqeq y x).1 hxy with rfl | ⟨hy', hx'⟩
  · exact hy
  · rcases hsat with h | h
    · exact h hx'
    · exact absurd hy (disjoint_left.1 h hy')

variable {Y : Type*} [MetricSpace Y] {f : X → Y}

/-- A null collection of recursively starlike-equivalent fibres inside an open set is shrunk by
homeomorphisms supported in that open set. -/
theorem exists_homeomorph_shrink_supportedIn (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (hf : Continuous f)
    (hnull : ∀ δ > (0 : ℝ), {y : Y | δ < diam (f ⁻¹' {y})}.Finite)
    (hsh : ∀ y, (f ⁻¹' {y}).Nontrivial → IsRecursivelyStarlikeEquivalent V (f ⁻¹' {y}))
    {U : Set X} (hU : IsOpen U) (hfU : ∀ y, (f ⁻¹' {y}).Nontrivial → f ⁻¹' {y} ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, (∀ x, x ∉ U → h x = x) ∧ (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε :=
  exists_homeomorph_shrink_of_null_squeezable hf hnull
    (fun y hy => isSqueezable_of_isRecursivelyStarlikeEquivalent (hsh y hy)) hU.isClosed_compl
    (fun y hy => disjoint_compl_left_iff_subset.2 (hfU y hy)) hε

/-- A surjection whose nondegenerate fibres form a null collection of recursively
starlike-equivalent sets inside an open set is near homeomorphisms that agree with it outside
that open set. -/
theorem exists_homeomorph_near_supportedIn (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (hf : Continuous f) (hs : Function.Surjective f)
    (hnull : ∀ δ > (0 : ℝ), {y : Y | δ < diam (f ⁻¹' {y})}.Finite)
    (hsh : ∀ y, (f ⁻¹' {y}).Nontrivial → IsRecursivelyStarlikeEquivalent V (f ⁻¹' {y}))
    {U : Set X} (hU : IsOpen U) (hfU : ∀ y, (f ⁻¹' {y}).Nontrivial → f ⁻¹' {y} ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, (∀ x, x ∉ U → g x = f x) ∧ ∀ x, dist (g x) (f x) < ε :=
  exists_homeomorph_near_of_null_squeezable hf hs hnull
    (fun y hy => isSqueezable_of_isRecursivelyStarlikeEquivalent (hsh y hy)) hU.isClosed_compl
    (fun y hy => disjoint_compl_left_iff_subset.2 (hfU y hy)) hε

end TopologicalFour
