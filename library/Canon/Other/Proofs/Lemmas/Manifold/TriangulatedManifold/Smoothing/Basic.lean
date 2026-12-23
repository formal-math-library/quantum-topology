import Canon.Other.Proofs.Lemmas.Manifold.ClosedSimplex
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.Triangulation.Singular

/-!
# Points of a realisation and charts by injective maps

A point of the realisation of a complex has non-negative weights adding up to one whose support is
a face. An injective continuous map on an open subset of a locally Euclidean space into one of the
same dimension is a chart.

## Main results

* `Canon.PLSmoothing.positiveSupport_mem_faces`
* `Canon.PLSmoothing.exists_openPartialHomeomorph_of_injOn`
-/

noncomputable section

open Set Topology

namespace Canon.PLSmoothing

variable {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V}
  {x : V → ℝ}

/-- The vertices at which a point has positive weight. -/
def positiveSupport (x : V → ℝ) : Finset V := {v | 0 < x v}

theorem mem_positiveSupport {v : V} : v ∈ positiveSupport x ↔ 0 < x v := by
  simp [positiveSupport]

/-- The weights of a point of the realisation are non-negative. -/
theorem nonneg_of_mem (hx : x ∈ geometricRealization K) (v : V) : 0 ≤ x v := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 hx
  exact hs.1.1 v

/-- The weights of a point of the realisation add up to one. -/
theorem sum_eq_one_of_mem (hx : x ∈ geometricRealization K) : ∑ v, x v = 1 := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 hx
  exact hs.1.2

/-- A point has no weight off the vertices at which it is positive. -/
theorem eq_zero_of_notMem_positiveSupport (hx : x ∈ geometricRealization K) {v : V}
    (hv : v ∉ positiveSupport x) : x v = 0 :=
  le_antisymm (not_lt.1 fun h ↦ hv (mem_positiveSupport.2 h)) (nonneg_of_mem hx v)

/-- The support of a point of the realisation is a face. -/
theorem positiveSupport_mem_faces (hx : x ∈ geometricRealization K) :
    positiveSupport x ∈ K.faces := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  refine (K.isRelLowerSet_faces hs).2 (fun v hv ↦ ?_) ?_
  · by_contra h
    exact (mem_positiveSupport.1 hv).ne' (hxs.2 v h)
  · obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (show ∑ v, x v ≠ 0 by rw [hxs.1.2]; exact one_ne_zero)
    exact ⟨v, mem_positiveSupport.2 (lt_of_le_of_ne (hxs.1.1 v) (Ne.symm hv))⟩

/-- Non-negative weights adding up to one, supported in a face, give a point of the realisation. -/
theorem mem_geometricRealization {s : Finset V} (hs : s ∈ K.faces) (h0 : ∀ v, 0 ≤ x v)
    (h1 : ∑ v, x v = 1) (hx : ∀ v ∉ s, x v = 0) : x ∈ geometricRealization K :=
  mem_iUnion₂.2 ⟨s, hs, ⟨h0, h1⟩, hx⟩

section Chart

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open subspace of a locally Euclidean space is locally Euclidean. -/
theorem mem_manifoldInterior_opens (hX : ∀ x : X, x ∈ manifoldInterior n X) {U : Set X}
    (hU : IsOpen U) (x : U) : x ∈ manifoldInterior n U := by
  obtain ⟨c, hc⟩ := hX x
  exact ⟨((⟨U, hU⟩ : TopologicalSpace.Opens X).openPartialHomeomorphSubtypeCoe ⟨x⟩).trans c,
    mem_univ _, hc⟩

/-- An injective continuous map on an open set between locally Euclidean spaces of one dimension
is a chart. -/
theorem exists_openPartialHomeomorph_of_injOn [Nonempty X] (hX : ∀ x : X, x ∈ manifoldInterior n X)
    (hY : ∀ y : Y, y ∈ manifoldInterior n Y) {U : Set X} (hU : IsOpen U) {f : X → Y}
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = U ∧ ⇑e = f :=
  ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hf
    (isOpenMap_of_injective_interior (mem_manifoldInterior_opens hX hU) hY hf.domRestrict
      hinj.injective) hU, rfl, rfl⟩

end Chart

end Canon.PLSmoothing

end
