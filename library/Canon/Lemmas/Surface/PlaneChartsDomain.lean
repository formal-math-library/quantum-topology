/-
Invariance of domain for maps of open sets between spaces with charts in vector spaces.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Invariance of domain between locally Euclidean spaces

The form of invariance of domain in which the map is continuous and injective on one open set
only, the source and the target being covered by charts with values in finite-dimensional real
normed spaces of one dimension (for surfaces, the plane).

## Main results

* `Brouwer.isOpen_image_of_injOn_of_charts`.
-/

open Set Topology Module

namespace Brouwer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Invariance of domain** between spaces locally homeomorphic to open sets of vector spaces of
one dimension: the image of an open set under a map continuous and injective on it is open. -/
theorem isOpen_image_of_injOn_of_charts (hdim : finrank ℝ E = finrank ℝ F)
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X E, x ∈ φ.source)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y F, y ∈ ψ.source)
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : ContinuousOn f U) (hi : InjOn f U) :
    IsOpen (f '' U) := by
  have hN : ∀ p : U, ∃ φ : OpenPartialHomeomorph U E, p ∈ φ.source := by
    intro p
    obtain ⟨φ, hφ⟩ := hX p
    refine ⟨φ.subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩, ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact hφ
  have := isOpenMap_of_continuous_of_injective hdim continuous_id Function.injective_id hN hY
    hf.domRestrict hi.injective univ isOpen_univ
  rwa [Set.image_univ, Set.range_domRestrict] at this

end Brouwer
