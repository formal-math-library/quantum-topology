import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Published3.Topology.RelativeCohomologyMap

/-!
# Naturality of the exact sequence of a triple

For subsets `S' ⊆ S` and `T' ⊆ T` of a space `X` the homomorphisms in the exact sequences of the
triples `(X, S, T)` and `(X, S', T')` commute with the restrictions from the first to the second.

* `Published3.RelativeCohomology.restrictSubset_comp_comm`: the homomorphisms
  `H^n(X, S) → H^n(X, T)`.
* `Published3.RelativeCohomology.restrictSpace_comp_restrictSubset`: the restrictions
  `H^n(X, T) → H^n(S, T)`.
* `Published3.RelativeCohomology.connecting_comp_restrict`: the connecting homomorphisms.
-/

universe u v w

open AlgebraicTopology

namespace Published3.RelativeCohomology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A] {S S' T T' : Set X}

/-- Two successive passages to a smaller subset are one. -/
theorem restrictSubset_comp (n : ℕ) (hT : T ⊆ S) (hS : S ⊆ S') :
    (restrictSubset R A n hT).comp (restrictSubset R A n hS) =
      restrictSubset R A n (hT.trans hS) :=
  (relativeCohomology.map_comp R A n (ContinuousMap.id X) (ContinuousMap.id X) _ _
    fun _ hx => hS (hT hx)).symm

/-- The homomorphisms `H^n(X, S) → H^n(X, T)` of two triples commute with the restrictions. -/
theorem restrictSubset_comp_comm (n : ℕ) (hS : S' ⊆ S) (hT : T' ⊆ T) (hTS : T ⊆ S)
    (hTS' : T' ⊆ S') :
    (restrictSubset R A n hTS').comp (restrictSubset R A n hS) =
      (restrictSubset R A n hT).comp (restrictSubset R A n hTS) := by
  rw [restrictSubset_comp, restrictSubset_comp]

/-- The restrictions `H^n(X, T) → H^n(S, T)` of two triples commute with the restrictions. -/
theorem restrictSpace_comp_restrictSubset (n : ℕ) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    (restrictSpace R A S' T' n).comp (restrictSubset R A n hT) =
      (restrict R A n hS hT).comp (restrictSpace R A S T n) :=
  have h : Set.MapsTo ((ContinuousMap.id X).restrict S') (Subtype.val ⁻¹' T') T :=
    fun _ hx => hT hx
  (relativeCohomology.map_comp R A n (ContinuousMap.id X) ((ContinuousMap.id X).restrict S')
    _ _ h).symm.trans
  (relativeCohomology.map_comp R A n ((ContinuousMap.id X).restrict S)
    ⟨Set.inclusion hS, continuous_inclusion hS⟩ _ _ h)

/-- The connecting homomorphisms of two triples commute with the restrictions. -/
theorem connecting_comp_restrict (n : ℕ) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    (connecting R A S' T' n).comp (restrict R A n hS hT) =
      (restrictSubset R A (n + 1) hS).comp (connecting R A S T n) := by
  refine LinearMap.ext fun c => ?_
  have hSS : Set.MapsTo (ContinuousMap.id X) S' S := fun _ hx => hS hx
  have hTT : Set.MapsTo (⟨Set.inclusion hS, continuous_inclusion hS⟩ : C(↥S', ↥S))
      (Subtype.val ⁻¹' T') (Subtype.val ⁻¹' T) := fun _ hx => hT hx
  have key := relativeCohomology.map_connecting R A (ContinuousMap.id X) hSS
    ⟨Set.inclusion hS, continuous_inclusion hS⟩ (fun _ => rfl) hTT n c
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  unfold connecting restrict restrictSubset pullback
  exact key.symm

end Published3.RelativeCohomology
