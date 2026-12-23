/-
Homeomorphisms between subsets of manifolds carry interior points to interior points.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Invariance of the interior

* `Brouwer.mem_interior_iff_of_homeomorph`: a homeomorphism between subsets of two spaces that
  are locally homeomorphic to finite-dimensional normed spaces of one dimension carries the
  interior of the one to the interior of the other.
-/

open Set Module Topology

namespace Brouwer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedded copy in `Y` of an open subset of a manifold of the same dimension is open, so a
homeomorphism of subsets sends interior points to interior points. -/
theorem mem_interior_of_homeomorph (hdim : finrank ℝ E = finrank ℝ F)
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X E, x ∈ φ.source)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y F, y ∈ ψ.source)
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) {a : A} (ha : (a : X) ∈ interior A) :
    (e a : Y) ∈ interior B := by
  let U : TopologicalSpace.Opens X := ⟨interior A, isOpen_interior⟩
  let f : U → Y := fun u => (e ⟨u.1, interior_subset u.2⟩ : Y)
  have hf : Continuous f :=
    continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hinj : Function.Injective f := fun u v h =>
    Subtype.ext (congrArg Subtype.val (e.injective (Subtype.ext h)) :)
  have hU : ∀ u : U, ∃ φ : OpenPartialHomeomorph U E, u ∈ φ.source := fun u => by
    obtain ⟨φ, hφ⟩ := hX u.1
    exact ⟨φ.subtypeRestr ⟨u⟩, by simpa using hφ⟩
  have ho : IsOpen (range f) := (isOpenMap_of_continuous_of_injective hdim continuous_id
    Function.injective_id hU hY hf hinj).isOpen_range
  exact interior_maximal (range_subset_iff.2 fun u => (e _).2) ho ⟨⟨a, ha⟩, rfl⟩

/-- A homeomorphism of subsets of manifolds of one dimension sends exactly the interior points to
interior points. -/
theorem mem_interior_iff_of_homeomorph (hdim : finrank ℝ E = finrank ℝ F)
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X E, x ∈ φ.source)
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y F, y ∈ ψ.source)
    {A : Set X} {B : Set Y} (e : A ≃ₜ B) (a : A) :
    (e a : Y) ∈ interior B ↔ (a : X) ∈ interior A :=
  ⟨fun h => e.symm_apply_apply a ▸ mem_interior_of_homeomorph hdim.symm hY hX e.symm h,
    mem_interior_of_homeomorph hdim hX hY e⟩

end Brouwer
