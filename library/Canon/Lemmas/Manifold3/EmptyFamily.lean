/-
The empty family of tori as a geometric decomposition.
-/
import Canon.Hyperbolic.Volume
import Canon.Manifold3.GeometricDecomposition
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.GeometricPieces
import Canon.Lemmas.Hyperbolic.StructureTransport
import Mathlib.Order.Minimal
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The empty family of tori

A space all of whose connected components are Seifert fibred or hyperbolic is cut into geometric
pieces by the empty family of tori, and the empty family is then the only minimal geometric
decomposition. This file collects what is needed to compute with it.

* `Manifold3.minimal_iff_eq_empty`, `Manifold3.iInf_minimal_eq_of_empty`,
  `Manifold3.iInf_minimal_eq_top`: minimal families for a property that the empty family has, or
  that no family has, and infima over them.
* `Manifold3.isGeometricDecomposition_empty_iff_forall_connectedComponent`: the empty family is a
  geometric decomposition exactly when every connected component is Seifert fibred or hyperbolic.
* `Manifold3.isGeometricDecomposition_empty_of_hyperbolic`: the empty family in a space with a
  complete hyperbolic structure of finite volume.
* `Manifold3.nonempty_seifertFibration_connectedComponent`: a Seifert fibration of a locally
  connected space restricts to each connected component.
* `Manifold3.not_isGeometricDecomposition_of_subsingleton`: a one-point space has no geometric
  decomposition.
* `Manifold3.exists_image_eq_connectedComponentIn`, `Manifold3.tsum_pieces_image`: pieces of a
  family of subsets, and sums of hyperbolic volumes over them, under a homeomorphism.
* `Manifold3.tsum_components_eq_zero`, `Manifold3.tsum_components_eq_of_connected`: sums over the
  pieces of the empty family that satisfy a condition.
-/

open scoped ENNReal Topology

namespace Manifold3

variable {M : Type*}

/-- A property of families of subsets that the empty family has is minimal at the empty family
only. -/
theorem minimal_iff_eq_empty {p : Set (Set M) → Prop} (h : p ∅) {𝒯 : Set (Set M)} :
    Minimal p 𝒯 ↔ 𝒯 = ∅ := by
  constructor
  · intro hm
    exact Set.subset_empty_iff.1 (hm.2 h (Set.empty_subset _))
  · rintro rfl
    exact ⟨h, fun _ _ _ => Set.empty_subset _⟩

/-- An infimum over the minimal families of a property that the empty family has is the value
at the empty family. -/
theorem iInf_minimal_eq_of_empty {p : Set (Set M) → Prop} (h : p ∅)
    (F : Set (Set M) → ℝ≥0∞) : (⨅ (𝒯 : Set (Set M)) (_ : Minimal p 𝒯), F 𝒯) = F ∅ := by
  refine le_antisymm (iInf₂_le ∅ ((minimal_iff_eq_empty h).2 rfl)) (le_iInf₂ fun 𝒯 h𝒯 => ?_)
  rw [(minimal_iff_eq_empty h).1 h𝒯]

/-- An infimum over the minimal families of a property that no family has is `⊤`. -/
theorem iInf_minimal_eq_top {p : Set (Set M) → Prop} (h : ∀ 𝒯, ¬ p 𝒯)
    (F : Set (Set M) → ℝ≥0∞) : (⨅ (𝒯 : Set (Set M)) (_ : Minimal p 𝒯), F 𝒯) = ⊤ := by
  refine iInf₂_eq_top.2 fun 𝒯 h𝒯 => absurd h𝒯.1 (h 𝒯)

variable [TopologicalSpace M]

/-- A subset is a piece of the empty family exactly when it is a connected component. -/
theorem exists_eq_connectedComponentIn_empty_iff {P : Set M} :
    (∃ x ∉ ⋃₀ (∅ : Set (Set M)), P = connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x) ↔
      ∃ x, P = connectedComponent x := by
  simp only [Set.sUnion_empty, Set.mem_empty_iff_false, not_false_eq_true, true_and,
    Set.compl_empty, connectedComponentIn_univ]

/-- The empty family is a geometric decomposition exactly when every connected component of the
space is Seifert fibred or hyperbolic: its part off the boundary carries a complete hyperbolic
structure, of finite volume unless the space is compact with a boundary component that is not a
torus. -/
theorem isGeometricDecomposition_empty_iff_forall_connectedComponent :
    IsGeometricDecomposition (∅ : Set (Set M)) ↔
      ∀ x : M, Nonempty (SeifertFibration ↥(connectedComponent x)) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(connectedComponent x \ TopManifold.boundary 3 M),
          S.volume < ⊤ ∨ (CompactSpace M ∧ ∃ y ∈ TopManifold.boundary 3 M,
            IsEmpty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle)) := by
  unfold IsGeometricDecomposition
  simp only [Set.finite_empty, Set.pairwiseDisjoint_empty, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, true_and, Set.sUnion_empty, not_false_eq_true,
    forall_const]
  refine forall_congr' fun x => ?_
  rw [connectedComponentIn_compl_sUnion_empty]

/-- The whole space, as a subspace of itself, admits a Seifert fibration exactly when the space
does. -/
theorem nonempty_seifertFibration_univ_iff :
    Nonempty (SeifertFibration ↥(Set.univ : Set M)) ↔ Nonempty (SeifertFibration M) :=
  nonempty_seifertFibration_congr (Homeomorph.Set.univ M)

/-- A Seifert fibration of a locally connected space restricts to every connected component:
the components are open, and each fibre, being connected, lies in one of them. -/
theorem nonempty_seifertFibration_connectedComponent [LocallyConnectedSpace M]
    (h : Nonempty (SeifertFibration M)) (x : M) :
    Nonempty (SeifertFibration ↥(connectedComponent x)) := by
  obtain ⟨S⟩ := h
  refine ⟨S.restrict (connectedComponent x) isOpen_connectedComponent fun a ha b hab => ?_⟩
  have hsub : {y | S.fibres.r y a} ⊆ connectedComponent a :=
    (S.isConnected_fibre a).isPreconnected.subset_connectedComponent (S.fibres.refl a)
  rw [connectedComponent_eq ha]
  exact hsub (S.fibres.symm hab)

/-- The empty family is a geometric decomposition of a locally connected space that admits a
Seifert fibration. -/
theorem isGeometricDecomposition_empty_of_nonempty_seifertFibration [LocallyConnectedSpace M]
    (h : Nonempty (SeifertFibration M)) :
    IsGeometricDecomposition (∅ : Set (Set M)) :=
  isGeometricDecomposition_empty_iff_forall_connectedComponent.2 fun x =>
    Or.inl (nonempty_seifertFibration_connectedComponent h x)

/-- The empty family is a geometric decomposition of a connected space whose interior, the
complement of its boundary, carries a complete hyperbolic structure of finite volume. -/
theorem isGeometricDecomposition_empty_of_hyperbolic_compl [ConnectedSpace M]
    (S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 M)ᶜ) (hS : S.volume < ⊤) :
    IsGeometricDecomposition (∅ : Set (Set M)) := by
  refine isGeometricDecomposition_empty_iff_forall_connectedComponent.2 fun x => Or.inr ?_
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  refine ⟨S.transport
    (Homeomorph.setCongr (Set.compl_eq_univ_sdiff (TopManifold.boundary 3 M)).symm), Or.inl ?_⟩
  rwa [Hyperbolic.CompleteStructure.transport_volume]

/-- The empty family is a geometric decomposition of a space that carries a complete hyperbolic
structure of finite volume. -/
theorem isGeometricDecomposition_empty_of_hyperbolic (S : Hyperbolic.CompleteStructure M)
    (hS : S.volume < ⊤) : IsGeometricDecomposition (∅ : Set (Set M)) := by
  have := S.connectedSpace
  have e : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ M := by
    rw [S.boundary_eq_empty]
    exact (Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ M)
  refine isGeometricDecomposition_empty_of_hyperbolic_compl (S.transport e) ?_
  rwa [Hyperbolic.CompleteStructure.transport_volume]

/-- The hyperbolic volume of the whole space without a subset `B` is the hyperbolic volume of the
complement of `B`. -/
theorem volume_univ_diff (B : Set M) :
    Hyperbolic.volume ↥((Set.univ : Set M) \ B) = Hyperbolic.volume ↥Bᶜ :=
  Hyperbolic.CompleteStructure.iInf_volume_congr
    (Homeomorph.setCongr (Set.compl_eq_univ_sdiff B).symm)

/-- The hyperbolic volume of the complement of the empty set is the hyperbolic volume of the
space. -/
theorem volume_compl_empty :
    Hyperbolic.volume ↥(∅ : Set M)ᶜ = Hyperbolic.volume M :=
  Hyperbolic.CompleteStructure.iInf_volume_congr
    ((Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ M))

/-- A space with exactly one point has no geometric decomposition: it contains no torus, it is
not Seifert fibred, since a fibre would be a circle, and it is not hyperbolic. -/
theorem not_isGeometricDecomposition_of_subsingleton [Subsingleton M] [Nonempty M]
    (𝒯 : Set (Set M)) : ¬ IsGeometricDecomposition 𝒯 := by
  rintro ⟨-, -, htori, hpieces⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hcircle : (1 : Circle) ≠ -1 := fun h => Circle.neg_ne_self 1 h.symm
  by_cases hx : x ∈ ⋃₀ 𝒯
  · obtain ⟨T, hT, -⟩ := hx
    obtain ⟨⟨e⟩, -⟩ := htori T hT
    have h2 : ((1 : Circle), (1 : Circle)) = (-1, 1) :=
      e.symm.injective (Subsingleton.elim _ _)
    exact hcircle (congrArg Prod.fst h2)
  · rcases hpieces x hx with ⟨⟨S⟩⟩ | ⟨S, -⟩
    · obtain ⟨e⟩ := S.nonempty_fibre_homeomorph ⟨x, mem_connectedComponentIn hx⟩
      exact hcircle (e.symm.injective (Subsingleton.elim _ _))
    · exact (isEmpty_completeStructure_of_subsingleton _).false S

/-- The empty family is a geometric decomposition of the empty space. -/
theorem isGeometricDecomposition_empty_of_isEmpty [IsEmpty M] :
    IsGeometricDecomposition (∅ : Set (Set M)) :=
  isGeometricDecomposition_empty_iff_forall_connectedComponent.2 fun x => isEmptyElim x

/-- A sum over the pieces of the empty family that satisfy a condition vanishes when no connected
component satisfies the condition. -/
theorem tsum_components_eq_zero (q : Set M → Prop) (f : Set M → ℝ≥0∞)
    (hq : ∀ x, ¬ q (connectedComponent x)) :
    ∑' P : {P : Set M // (∃ x ∉ ⋃₀ (∅ : Set (Set M)),
      P = connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x) ∧ q P}, f P.1 = 0 := by
  have : IsEmpty {P : Set M // (∃ x ∉ ⋃₀ (∅ : Set (Set M)),
      P = connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x) ∧ q P} := by
    refine ⟨fun P => ?_⟩
    obtain ⟨x, hx⟩ := exists_eq_connectedComponentIn_empty_iff.1 P.2.1
    exact hq x (hx ▸ P.2.2)
  exact tsum_empty

/-- In a connected space the only piece of the empty family is the whole space: a sum over the
pieces that satisfy a condition is the term of the whole space when it satisfies the
condition. -/
theorem tsum_components_eq_of_connected [ConnectedSpace M] (q : Set M → Prop)
    (f : Set M → ℝ≥0∞) (hq : q Set.univ) :
    ∑' P : {P : Set M // (∃ x ∉ ⋃₀ (∅ : Set (Set M)),
      P = connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x) ∧ q P}, f P.1 = f Set.univ := by
  have huniv : (∃ x ∉ ⋃₀ (∅ : Set (Set M)),
      (Set.univ : Set M) = connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x) ∧ q Set.univ :=
    ⟨exists_eq_connectedComponentIn_empty_iff.2
      ⟨Classical.arbitrary M, (PreconnectedSpace.connectedComponent_eq_univ _).symm⟩, hq⟩
  have hall : ∀ P : {P : Set M // (∃ x ∉ ⋃₀ (∅ : Set (Set M)),
      P = connectedComponentIn (⋃₀ (∅ : Set (Set M)))ᶜ x) ∧ q P}, P = ⟨Set.univ, huniv⟩ := by
    intro P
    obtain ⟨x, hx⟩ := exists_eq_connectedComponentIn_empty_iff.1 P.2.1
    exact Subtype.ext (hx.trans (PreconnectedSpace.connectedComponent_eq_univ x))
  rw [tsum_eq_single ⟨Set.univ, huniv⟩ fun P hP => absurd (hall P) hP]

section Homeomorph

variable {N : Type*} [TopologicalSpace N]

/-- Carrying a family of subsets along a homeomorphism and back gives the family again. -/
theorem image_symm_image_family (e : M ≃ₜ N) (𝒯 : Set (Set M)) :
    (fun T => e.symm '' T) '' ((fun T => e '' T) '' 𝒯) = 𝒯 := by
  have h : (fun T : Set M => e.symm '' (e '' T)) = id := funext fun T => e.symm_image_image T
  rw [Set.image_image, h, Set.image_id]

/-- A homeomorphism carries the complement of the union of a family onto the complement of the
union of the image family. -/
theorem image_compl_sUnion_family (e : M ≃ₜ N) (𝒯 : Set (Set M)) :
    e '' (⋃₀ 𝒯)ᶜ = (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ := by
  rw [Set.image_compl_eq e.bijective, Set.image_sUnion]

/-- A homeomorphism carries the pieces of a family of subsets to the pieces of the image
family. -/
theorem exists_image_eq_connectedComponentIn (e : M ≃ₜ N) {𝒯 : Set (Set M)} {P : Set M}
    (h : ∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) :
    ∃ y ∉ ⋃₀ ((fun T => e '' T) '' 𝒯),
      e '' P = connectedComponentIn (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ y := by
  obtain ⟨x, hx, rfl⟩ := h
  have hx' : e x ∈ (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ := by
    rw [← image_compl_sUnion_family]
    exact Set.mem_image_of_mem e hx
  refine ⟨e x, hx', ?_⟩
  rw [e.image_connectedComponentIn hx, image_compl_sUnion_family]

/-- The sum, over the pieces of a family of subsets that admit no Seifert fibration, of the
hyperbolic volume of the piece minus a set `B` is unchanged when the space, the family and `B`
are carried along a homeomorphism. -/
theorem tsum_pieces_image (e : M ≃ₜ N) (B : Set M) (𝒯 : Set (Set M)) :
    ∑' Q : {Q : Set N // (∃ y ∉ ⋃₀ ((fun T => e '' T) '' 𝒯),
        Q = connectedComponentIn (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ y) ∧
        IsEmpty (SeifertFibration Q)},
      Hyperbolic.volume ↥(Q.1 \ e '' B) =
    ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
        IsEmpty (SeifertFibration P)},
      Hyperbolic.volume ↥(P.1 \ B) := by
  let φ : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
      IsEmpty (SeifertFibration P)} ≃
      {Q : Set N // (∃ y ∉ ⋃₀ ((fun T => e '' T) '' 𝒯),
        Q = connectedComponentIn (⋃₀ ((fun T => e '' T) '' 𝒯))ᶜ y) ∧
        IsEmpty (SeifertFibration Q)} :=
    { toFun := fun P => ⟨e '' P.1, exists_image_eq_connectedComponentIn e P.2.1,
        not_nonempty_iff.1 fun hn => (not_nonempty_iff.2 P.2.2)
          ((nonempty_seifertFibration_congr (e.image P.1)).2 hn)⟩
      invFun := fun Q => ⟨e.symm '' Q.1, by
          have h := exists_image_eq_connectedComponentIn e.symm Q.2.1
          rwa [image_symm_image_family] at h,
        not_nonempty_iff.1 fun hn => (not_nonempty_iff.2 Q.2.2)
          ((nonempty_seifertFibration_congr (e.symm.image Q.1)).2 hn)⟩
      left_inv := fun P => Subtype.ext (e.symm_image_image P.1)
      right_inv := fun Q => Subtype.ext (e.image_symm_image Q.1) }
  rw [← φ.tsum_eq]
  refine tsum_congr fun P => ?_
  exact Hyperbolic.CompleteStructure.iInf_volume_congr
    ((Homeomorph.setCongr (Set.image_sdiff e.injective P.1 B)).symm.trans (e.image _).symm)

end Homeomorph

end Manifold3
