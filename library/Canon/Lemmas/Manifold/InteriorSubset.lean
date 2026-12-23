/-
Subsets of a compact manifold which contain its interior.
-/
import Canon.Lemmas.Manifold.InwardPush
import Mathlib.Topology.Homotopy.Equiv

/-!
# Subsets between a manifold and its interior

A compact manifold with corners is pushed into its interior.  So a subset which contains the
interior has the same components as the manifold, and its part in a component is homotopy equivalent
to the component.

## Main results

* `Manifold.bijective_connectedComponentsMap_val`: the components.
* `Manifold.nonempty_homotopyEquiv_component`: the homotopy equivalence.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F] [T2Space F]
  [CompactSpace F] {A : Set F}

/-- A compact manifold is pushed into its interior, within every subset that contains the
interior. -/
theorem exists_push_subset (hA : J.interior F ⊆ A) :
    ∃ φ : unitInterval × F → F, Continuous φ ∧ (∀ x, φ (0, x) = x) ∧ (∀ x, φ (1, x) ∈ A) ∧
      ∀ t, ∀ x ∈ A, φ (t, x) ∈ A := by
  obtain ⟨φ, hφ, hφ0, hφu, hφC⟩ := exists_inward_push (I := J)
    (J.isClosed_boundary (M := F) (n := ∞) (by simp)).isCompact
  have hint : ∀ u : ℝ, 0 < u → ∀ x, φ u x ∈ A := fun u hu x => hA <|
    (J.isInteriorPoint_or_isBoundaryPoint x).elim ((hφu u).2.2 x) (hφC u hu x)
  refine ⟨fun p => φ p.1 p.2, hφ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd), fun x => hφ0 x,
    fun x => hint 1 one_pos x, fun t x hx => ?_⟩
  rcases t.2.1.eq_or_lt with h | h
  · show φ (t : ℝ) x ∈ A
    rwa [← h, hφ0]
  · exact hint _ h x

/-- **A subset that contains the interior has the components of the manifold.** -/
theorem bijective_connectedComponentsMap_val (hA : J.interior F ⊆ A) :
    Bijective
      (continuous_subtype_val : Continuous (Subtype.val : A → F)).connectedComponentsMap := by
  obtain ⟨φ, hφ, hφ0, hφ1, hφA⟩ := exists_push_subset hA
  have hf : Continuous fun x => (⟨φ (1, x), hφ1 x⟩ : A) :=
    (hφ.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  refine bijective_iff_has_inverse.2 ⟨hf.connectedComponentsMap, fun c => ?_, fun c => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have h : IsPreconnected (range fun t : unitInterval => (⟨φ (t, x), hφA t x x.2⟩ : A)) :=
      isPreconnected_range ((hφ.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
    exact h.subset_connectedComponent ⟨0, Subtype.ext (hφ0 x)⟩ ⟨1, rfl⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have h : IsPreconnected (range fun t : unitInterval => φ (t, x)) :=
      isPreconnected_range (hφ.comp (continuous_id.prodMk continuous_const))
    exact h.subset_connectedComponent ⟨0, hφ0 x⟩ ⟨1, rfl⟩

/-- **The part of a component in a subset that contains the interior** is homotopy equivalent to the
component. -/
theorem nonempty_homotopyEquiv_component (hA : J.interior F ⊆ A) (p : ConnectedComponents F) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(A ∩ ConnectedComponents.mk ⁻¹' {p})
      ↥(ConnectedComponents.mk ⁻¹' {p} : Set F)) := by
  obtain ⟨φ, hφ, hφ0, hφ1, hφA⟩ := exists_push_subset hA
  have hp : ∀ t x, x ∈ (ConnectedComponents.mk ⁻¹' {p} : Set F) →
      φ (t, x) ∈ (ConnectedComponents.mk ⁻¹' {p} : Set F) := fun t x hx => by
    have h : IsPreconnected (range fun t : unitInterval => φ (t, x)) :=
      isPreconnected_range (hφ.comp (continuous_id.prodMk continuous_const))
    exact (ConnectedComponents.coe_eq_coe'.2
      (h.subset_connectedComponent ⟨0, hφ0 x⟩ ⟨t, rfl⟩)).trans hx
  let ι : C(↥(A ∩ ConnectedComponents.mk ⁻¹' {p}), ↥(ConnectedComponents.mk ⁻¹' {p} : Set F)) :=
    ⟨fun x => ⟨x, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let f : C(↥(ConnectedComponents.mk ⁻¹' {p} : Set F), ↥(A ∩ ConnectedComponents.mk ⁻¹' {p})) :=
    ⟨fun x => ⟨φ (1, x), hφ1 x, hp 1 x x.2⟩,
      (hφ.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id _) (f.comp ι) :=
    { toFun := fun q => ⟨φ (q.1, q.2), hφA q.1 q.2 q.2.2.1, hp q.1 q.2 q.2.2.2⟩
      continuous_toFun := (hφ.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hφ0 x)
      map_one_left := fun _ => rfl }
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.id _) (ι.comp f) :=
    { toFun := fun q => ⟨φ (q.1, q.2), hp q.1 q.2 q.2.2⟩
      continuous_toFun := (hφ.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hφ0 x)
      map_one_left := fun _ => rfl }
  exact ⟨⟨ι, f, ⟨H₁.symm⟩, ⟨H₂.symm⟩⟩⟩

end Manifold
