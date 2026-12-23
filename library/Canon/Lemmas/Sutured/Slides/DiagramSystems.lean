/-
The complete systems of circles of the balanced diagrams with one surface.
-/
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.Isotopy.SurfaceIdentification
import Canon.Lemmas.Sutured.Slides.LowerKilled
import Canon.Lemmas.Sutured.Slides.SystemTransport

/-!
# The systems of circles of diagrams with one surface

Each family of circles of a balanced diagram is a complete system on its surface, since a set of
the surface whose closure in the manifold reaches the boundary has no compact closure in the
surface.  When a second diagram has the same surface, its families are complete systems on the
surface of the first, killed by the families of the first and killing them.

## Main results

* `Sutured.BalancedDiagram.isCompleteSystem_lower`,
  `Sutured.BalancedDiagram.isCompleteSystem_upper`.
* `Sutured.BalancedDiagram.exists_lower_system`, `Sutured.BalancedDiagram.exists_upper_system`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- A set of the surface whose closure in the manifold reaches the boundary has no compact
closure in the surface. -/
theorem not_isCompact_closure_of_reaches {S : Set D.Surface}
    (hS : (closure (D.inclusion '' S) ∩ (𝓡∂ 3).boundary M).Nonempty) :
    ¬IsCompact (closure S) := by
  rintro hK
  obtain ⟨q, hq, hqb⟩ := hS
  obtain ⟨y, -, rfl⟩ :=
    closure_minimal (image_mono subset_closure) (hK.image D.isEmbedding.continuous).isClosed hq
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (D.range_inclusion.subset (mem_range_self y)).1 hqb

/-- The lower circles form a complete system. -/
theorem isCompleteSystem_lower : Slides.IsCompleteSystem D.lower :=
  ⟨D.lower_isSmoothEmbedding, D.lower_pairwise_disjoint, fun p hp =>
    D.not_isCompact_closure_of_reaches (D.lower_reaches p hp)⟩

/-- The upper circles form a complete system. -/
theorem isCompleteSystem_upper : Slides.IsCompleteSystem D.upper :=
  ⟨D.upper_isSmoothEmbedding, D.upper_pairwise_disjoint, fun p hp =>
    D.not_isCompact_closure_of_reaches (D.upper_reaches p hp)⟩

/-- Families of circles of two diagrams with one surface that kill each other give complete
systems on the first surface that do. -/
theorem exists_system (D' : BalancedDiagram γ) (h : range D'.inclusion = range D.inclusion)
    {n m : ℕ} {c : Fin n → Circle → D.Surface} {c' : Fin m → Circle → D'.Surface}
    (hc' : Slides.IsCompleteSystem c')
    (hk : ∀ j, Slides.IsKilledBy (fun i => range (c i))
      (D.inclusion ⁻¹' range (D'.inclusion ∘ c' j)))
    (hk' : ∀ i, Slides.IsKilledBy (fun j => range (c' j))
      (D'.inclusion ⁻¹' range (D.inclusion ∘ c i))) :
    ∃ δ : Fin m → Circle → D.Surface, (∀ j, D.inclusion ∘ δ j = D'.inclusion ∘ c' j) ∧
      Slides.IsCompleteSystem δ ∧ (∀ j, Slides.IsKilledBy (fun i => range (c i)) (range (δ j))) ∧
      ∀ i, Slides.IsKilledBy (fun j => range (δ j)) (range (c i)) := by
  obtain ⟨e, -, he⟩ := exists_diffeomorph_of_range_eq D' D h.symm
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  have := HeegaardFloer.SmoothEmbedding.isManifold_real D'.Surface
  refine ⟨fun j => e ∘ c' j, fun j => funext fun z => he _, hc'.map e,
    fun j => ?_, fun i => ?_⟩
  · refine (hk j).mono ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨z, (he _).symm⟩
  · intro G _ φ hφ hA
    obtain ⟨u, hu⟩ := hk' i G (fun a b => φ (e a) (e b))
      (FloerAnalysis.isLocalCocycle_comap hφ e.continuous)
      fun j => FloerAnalysis.Killed.comap e.continuous (by rw [← range_comp]; exact hA j)
    refine (FloerAnalysis.Killed.map_homeomorph e.toHomeomorph ⟨u, hu⟩).mono ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨e.symm (c i z), ⟨z, ?_⟩, e.apply_symm_apply _⟩
    rw [← he, e.apply_symm_apply]
    rfl

/-- The lower circles of a diagram with the same surface form a complete system on the surface
which is killed by the lower circles and kills them. -/
theorem exists_lower_system (D' : BalancedDiagram γ)
    (h : range D'.inclusion = range D.inclusion) :
    ∃ δ : Fin D'.size → Circle → D.Surface, (∀ j, D.inclusion ∘ δ j = D'.lowerInM j) ∧
      Slides.IsCompleteSystem δ ∧ (∀ j, Slides.IsKilledBy (fun i => range (D.lower i))
        (range (δ j))) ∧ ∀ i, Slides.IsKilledBy (fun j => range (δ j)) (range (D.lower i)) :=
  D.exists_system D' h D'.isCompleteSystem_lower (isKilledBy_lower D D' h)
    (isKilledBy_lower D' D h.symm)

/-- The upper circles of a diagram with the same surface form a complete system on the surface
which is killed by the upper circles and kills them. -/
theorem exists_upper_system (D' : BalancedDiagram γ)
    (h : range D'.inclusion = range D.inclusion) :
    ∃ δ : Fin D'.size → Circle → D.Surface, (∀ j, D.inclusion ∘ δ j = D'.upperInM j) ∧
      Slides.IsCompleteSystem δ ∧ (∀ j, Slides.IsKilledBy (fun i => range (D.upper i))
        (range (δ j))) ∧ ∀ i, Slides.IsKilledBy (fun j => range (δ j)) (range (D.upper i)) :=
  D.exists_system D' h D'.isCompleteSystem_upper (isKilledBy_upper D D' h)
    (isKilledBy_upper D' D h.symm)

end Sutured.BalancedDiagram

end
