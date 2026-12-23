/-
Sums over the pieces of a torus decomposition that satisfy a condition.
-/
import Canon.Lemmas.Manifold3.EmptyFamily
import Canon.Lemmas.TopManifold.Boundary

/-!
# Sums over the pieces of a torus decomposition

The volume of a torus decomposition is an infimum, over the minimal geometric decompositions
`𝒯` of a space `M`, of a sum over the pieces of `𝒯` that satisfy a condition `q`, of a number
`f P` attached to the piece `P`.  This file computes such infima, for every condition and every
function, in the two cases in which the empty family is the only minimal geometric decomposition
that matters: a space with a complete hyperbolic structure of finite volume, and a connected
Seifert fibred space.  It also carries the sums along a homeomorphism.

## Main results

* `Manifold3.iInf_minimal_tsum_eq_of_completeStructure`,
  `Manifold3.iInf_minimal_tsum_eq_zero_of_completeStructure`: on a space with a complete
  hyperbolic structure of finite volume the infimum is the term of the whole space, if the whole
  space satisfies the condition, and zero otherwise.
* `Manifold3.iInf_minimal_tsum_eq_zero_of_seifertFibration`: on a connected, locally connected
  Seifert fibred space the infimum is zero when the whole space fails the condition.
* `Manifold3.exists_completeStructure_univ_diff_boundary`, `Manifold3.volume_univ_diff_boundary`,
  `Manifold3.not_exists_completeStructure_univ_diff_of_boundary_eq_empty`: the whole space
  without its boundary points, for a space with a complete hyperbolic structure and for a space
  without boundary points.
* `Manifold3.tsum_subtype_and_congr`: a sum over the pieces that satisfy a condition, for an
  equivalent condition and an equal summand.
* `Manifold3.tsum_pieces_image_of_iff`, `Manifold3.iInf_tsum_pieces_le_of_homeomorph`,
  `Manifold3.volume_image_diff_boundary`: the sums and their infimum under a homeomorphism.
-/

open scoped ENNReal

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- On a space with a complete hyperbolic structure of finite volume the empty family is the
only minimal geometric decomposition and the whole space is its only piece: an infimum over the
minimal geometric decompositions of sums over the pieces that satisfy a condition is the term of
the whole space, when the whole space satisfies the condition. -/
theorem iInf_minimal_tsum_eq_of_completeStructure (S : Hyperbolic.CompleteStructure M)
    (hS : S.volume < ⊤) (q : Set M → Prop) (f : Set M → ℝ≥0∞) (hq : q Set.univ) :
    (⨅ (𝒯 : Set (Set M)) (_ : Minimal IsGeometricDecomposition 𝒯),
      ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧ q P}, f P.1) =
      f Set.univ := by
  have := S.connectedSpace
  rw [iInf_minimal_eq_of_empty (isGeometricDecomposition_empty_of_hyperbolic S hS)]
  exact tsum_components_eq_of_connected q f hq

/-- On a space with a complete hyperbolic structure of finite volume an infimum over the minimal
geometric decompositions of sums over the pieces that satisfy a condition is zero, when the whole
space does not satisfy the condition. -/
theorem iInf_minimal_tsum_eq_zero_of_completeStructure (S : Hyperbolic.CompleteStructure M)
    (hS : S.volume < ⊤) (q : Set M → Prop) (f : Set M → ℝ≥0∞) (hq : ¬ q Set.univ) :
    (⨅ (𝒯 : Set (Set M)) (_ : Minimal IsGeometricDecomposition 𝒯),
      ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧ q P}, f P.1) =
      0 := by
  have := S.connectedSpace
  rw [iInf_minimal_eq_of_empty (isGeometricDecomposition_empty_of_hyperbolic S hS)]
  exact tsum_components_eq_zero q f fun x => by
    rwa [PreconnectedSpace.connectedComponent_eq_univ]

/-- On a connected, locally connected space that admits a Seifert fibration an infimum over the
minimal geometric decompositions of sums over the pieces that satisfy a condition is zero, when
the whole space does not satisfy the condition. -/
theorem iInf_minimal_tsum_eq_zero_of_seifertFibration [ConnectedSpace M]
    [LocallyConnectedSpace M] (h : Nonempty (SeifertFibration M)) (q : Set M → Prop)
    (f : Set M → ℝ≥0∞) (hq : ¬ q Set.univ) :
    (⨅ (𝒯 : Set (Set M)) (_ : Minimal IsGeometricDecomposition 𝒯),
      ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧ q P}, f P.1) =
      0 := by
  rw [iInf_minimal_eq_of_empty (isGeometricDecomposition_empty_of_nonempty_seifertFibration h)]
  exact tsum_components_eq_zero q f fun x => by
    rwa [PreconnectedSpace.connectedComponent_eq_univ]

/-- A space with a complete hyperbolic structure of finite volume has no boundary points, so
the whole space without its boundary points carries such a structure too. -/
theorem exists_completeStructure_univ_diff_boundary (S : Hyperbolic.CompleteStructure M)
    (hS : S.volume < ⊤) :
    ∃ S' : Hyperbolic.CompleteStructure ↥((Set.univ : Set M) \ TopManifold.boundary 3 M),
      S'.volume < ⊤ := by
  have e : ↥((Set.univ : Set M) \ TopManifold.boundary 3 M) ≃ₜ M := by
    rw [S.boundary_eq_empty]
    exact (Homeomorph.setCongr (Set.sdiff_empty (s := (Set.univ : Set M)))).trans
      (Homeomorph.Set.univ M)
  exact ⟨S.transport e, by rwa [Hyperbolic.CompleteStructure.transport_volume]⟩

/-- The hyperbolic volume of a space with a complete hyperbolic structure, taken off its
boundary points, of which there are none, is the hyperbolic volume of the space. -/
theorem volume_univ_diff_boundary (S : Hyperbolic.CompleteStructure M) :
    Hyperbolic.volume ↥((Set.univ : Set M) \ TopManifold.boundary 3 M) = Hyperbolic.volume M := by
  rw [volume_univ_diff, S.boundary_eq_empty, volume_compl_empty]

/-- In a space without boundary points on which every complete hyperbolic structure has infinite
volume, the whole space without its boundary points carries no complete hyperbolic structure of
finite volume. -/
theorem not_exists_completeStructure_univ_diff_of_boundary_eq_empty
    (hb : TopManifold.boundary 3 M = ∅)
    (h : ∀ S : Hyperbolic.CompleteStructure M, S.volume = ⊤) :
    ¬ ∃ S : Hyperbolic.CompleteStructure ↥((Set.univ : Set M) \ TopManifold.boundary 3 M),
      S.volume < ⊤ := by
  rintro ⟨S, hS⟩
  have e : M ≃ₜ ↥((Set.univ : Set M) \ TopManifold.boundary 3 M) := by
    rw [hb]
    exact ((Homeomorph.setCongr (Set.sdiff_empty (s := (Set.univ : Set M)))).trans
      (Homeomorph.Set.univ M)).symm
  have h1 := h (S.transport e)
  rw [Hyperbolic.CompleteStructure.transport_volume] at h1
  exact absurd hS (by rw [h1]; exact lt_irrefl _)

omit [TopologicalSpace M] in
/-- A sum over the subsets that satisfy two conditions is unchanged when the second condition is
replaced by one that is equivalent to it, and the summand by one that is equal to it, on the
subsets that satisfy the first. -/
theorem tsum_subtype_and_congr {r q q' : Set M → Prop} {f f' : Set M → ℝ≥0∞}
    (hq : ∀ P, r P → (q P ↔ q' P)) (hf : ∀ P, r P → f P = f' P) :
    ∑' P : {P : Set M // r P ∧ q P}, f P.1 = ∑' P : {P : Set M // r P ∧ q' P}, f' P.1 := by
  rw [← (Equiv.subtypeEquivRight fun P => and_congr_right (hq P)).tsum_eq]
  exact tsum_congr fun P => hf P.1 P.2.1

section Homeomorph

variable {N : Type*} [TopologicalSpace N]

/-- The hyperbolic volume of a subset off the boundary points is unchanged when the space and the
subset are carried along a homeomorphism. -/
theorem volume_image_diff_boundary (e : M ≃ₜ N) (P : Set M) :
    Hyperbolic.volume ↥(e '' P \ TopManifold.boundary 3 N) =
      Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M) := by
  rw [← TopManifold.image_boundary e]
  exact Hyperbolic.CompleteStructure.iInf_volume_congr
    ((Homeomorph.setCongr (Set.image_sdiff e.injective P _)).symm.trans (e.image _).symm)

/-- A sum over the pieces of a family of subsets that satisfy a condition is unchanged when the
space and the family are carried along a homeomorphism, if the condition and the summand are
carried along too. -/
theorem tsum_pieces_image_of_iff (e : M ≃ₜ N) (𝒯 : Set (Set M)) {q : Set M → Prop}
    {q' : Set N → Prop} {f : Set M → ℝ≥0∞} {f' : Set N → ℝ≥0∞}
    (hq : ∀ P : Set M, q' (e '' P) ↔ q P) (hf : ∀ P : Set M, f' (e '' P) = f P) :
    ∑' Q : {Q : Set N // (∃ y ∉ ⋃₀ ((fun T => e '' T) '' 𝒯),
        Q = connectedComponentIn (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ y) ∧ q' Q}, f' Q.1 =
    ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧ q P}, f P.1 := by
  let φ : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧ q P} ≃
      {Q : Set N // (∃ y ∉ ⋃₀ ((fun T => e '' T) '' 𝒯),
        Q = connectedComponentIn (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ y) ∧ q' Q} :=
    { toFun := fun P => ⟨e '' P.1, exists_image_eq_connectedComponentIn e P.2.1,
        (hq P.1).2 P.2.2⟩
      invFun := fun Q => ⟨e.symm '' Q.1, by
          have h := exists_image_eq_connectedComponentIn e.symm Q.2.1
          rwa [image_symm_image_family] at h,
        (hq (e.symm '' Q.1)).1 ((e.image_symm_image Q.1).symm ▸ Q.2.2)⟩
      left_inv := fun P => Subtype.ext (e.symm_image_image P.1)
      right_inv := fun Q => Subtype.ext (e.image_symm_image Q.1) }
  rw [← φ.tsum_eq]
  exact tsum_congr fun P => hf P.1

/-- An infimum, over the families of subsets with a property that homeomorphisms preserve, of
sums over the pieces that satisfy a condition does not increase along a homeomorphism, if the
condition and the summand are carried along. -/
theorem iInf_tsum_pieces_le_of_homeomorph (e : M ≃ₜ N) {p : Set (Set M) → Prop}
    {p' : Set (Set N) → Prop} (hp : ∀ 𝒯, p 𝒯 → p' ((fun T => e '' T) '' 𝒯))
    {q : Set M → Prop} {q' : Set N → Prop} {f : Set M → ℝ≥0∞} {f' : Set N → ℝ≥0∞}
    (hq : ∀ P : Set M, q' (e '' P) ↔ q P) (hf : ∀ P : Set M, f' (e '' P) = f P) :
    (⨅ (𝒯 : Set (Set N)) (_ : p' 𝒯),
      ∑' Q : {Q : Set N // (∃ y ∉ ⋃₀ 𝒯, Q = connectedComponentIn (⋃₀ 𝒯)ᶜ y) ∧ q' Q}, f' Q.1) ≤
    ⨅ (𝒯 : Set (Set M)) (_ : p 𝒯),
      ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧ q P}, f P.1 := by
  refine le_iInf₂ fun 𝒯 h𝒯 => ?_
  refine iInf₂_le_of_le ((fun T => e '' T) '' 𝒯) (hp 𝒯 h𝒯) ?_
  exact le_of_eq (tsum_pieces_image_of_iff e 𝒯 hq hf)

end Homeomorph

end Manifold3
