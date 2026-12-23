/-
The interior of an infinite cyclic covering of a compact manifold with boundary.
-/
import Canon.Lemmas.MixedLemmas.HalfSolvable.InteriorPush
import Canon.TopManifold.Orientation
import Mathlib.Topology.Covering.Quotient

/-!
# The interior of an infinite cyclic covering

The quotient covering of a group restricts to one over every part of the base, for instance over the
interior of a manifold with boundary.  The interior of a path connected manifold is path connected.

## Main results

* `MixedLemmas.HalfSolvable.exists_isAddQuotientCoveringMap_restrict`
* `MixedLemmas.HalfSolvable.pathConnectedSpace_manifoldInterior`
-/

open Set Topology TopManifold

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {n : ℕ} {p : E → W}

/-- The part of a quotient covering over a subset of the base. -/
theorem exists_isAddQuotientCoveringMap_restrict {G : Type*} [AddGroup G] [AddAction G E]
    (hp : IsAddQuotientCoveringMap p G) {S : Set W} {N : Set E} (hN : N = p ⁻¹' S) :
    ∃ _ : AddAction G N, IsAddQuotientCoveringMap (fun e : N => (⟨p e, hN.le e.2⟩ : S)) G ∧
      ∀ (k : G) (e : N), ((k +ᵥ e : N) : E) = k +ᵥ (e : E) := by
  subst hN
  let act : AddAction G (p ⁻¹' S) :=
    { vadd := fun k e => ⟨k +ᵥ e.1, by
        rw [mem_preimage, hp.map_vadd]
        exact e.2⟩
      zero_vadd := fun e => Subtype.ext (zero_vadd G e.1)
      add_vadd := fun j k e => Subtype.ext (add_vadd j k e.1) }
  refine ⟨act, ⟨?_, ?_, ?_, ?_⟩, fun k e => rfl⟩
  · exact (hp.isCoveringMap.restrictPreimage S).isQuotientMap
      (restrictPreimage_surjective S hp.surjective)
  · exact ⟨fun k => ((hp.continuous_const_vadd k).comp continuous_subtype_val).subtype_mk _⟩
  · intro a b
    rw [Subtype.ext_iff]
    exact hp.apply_eq_iff_mem_orbit.trans ⟨fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩,
      fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩⟩
  · intro e
    obtain ⟨U, hU, h⟩ := hp.disjoint e.1
    refine ⟨Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt hU, fun k => ?_⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    exact h k ⟨_, ⟨w, hw, rfl⟩, hw'⟩

/-- The interior of a path connected manifold, compact or not, is path connected. -/
theorem pathConnectedSpace_manifoldInterior [NeZero n] [PathConnectedSpace E]
    (hE : IsTopologicalManifold n E) : PathConnectedSpace ↥(manifoldInterior n E) := by
  have hmem : ∀ x : E, x ∈ manifoldInterior n E ↔ x ∉ boundary n E := fun x =>
    ⟨fun h => h, fun h _ => h⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨G₀, -, -, hG₀⟩ := exists_push_off_boundary_of_isCompact hE (isCompact_singleton (x := x₀))
  refine ⟨⟨⟨G₀ (x₀, 1), (hmem _).2 (hG₀ x₀ rfl)⟩⟩, fun x y => ?_⟩
  let γ : Path (x : E) y := PathConnectedSpace.somePath _ _
  obtain ⟨G, h0, h1, h2⟩ := exists_push_off_boundary_of_isCompact hE (isCompact_range γ.continuous)
  -- from a point to its image under the push
  have hstep : ∀ z : ↥(manifoldInterior n E), Joined z
      ⟨G (z, 1), (hmem _).2 (h1 z ((hmem _).1 z.2) 1)⟩ := fun z =>
    ⟨{ toFun := fun s => ⟨G (z, s), (hmem _).2 (h1 z ((hmem _).1 z.2) s)⟩
       continuous_toFun := by fun_prop
       source' := Subtype.ext (h0 z)
       target' := rfl }⟩
  refine (hstep x).trans (Joined.trans ?_ (hstep y).symm)
  exact ⟨{ toFun := fun s => ⟨G (γ s, 1), (hmem _).2 (h2 _ (mem_range_self s))⟩
           continuous_toFun := by fun_prop
           source' := Subtype.ext (by simp)
           target' := Subtype.ext (by simp) }⟩

end MixedLemmas.HalfSolvable
