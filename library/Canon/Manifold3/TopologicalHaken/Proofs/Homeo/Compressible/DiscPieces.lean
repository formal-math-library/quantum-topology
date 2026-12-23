/-
The coded pieces of a decomposition along discs are pieces.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.HakenBoundary
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleExterior
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.IrreduciblePart
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.InputInvolutions
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.RimComplete
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.RimComponents
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscBands
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscExistence
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Reduction

/-!
# The pieces of a decomposition

Let a datum decompose a listed Haken manifold, the space of its list a manifold.  A
component of the list reaches an end triangle unless it is everything, and an end triangle
reaches the boundary, so the component is irreducible.  It is no ball, so its boundary has no
sphere; it passes the rim test, so the boundary is injective and gives a surface that makes it
Haken.

## Main results

* `LowDimensionalTopology.DiscDatum.exists_mem_endTriangles_of_frontier`.
* `LowDimensionalTopology.DiscDatum.isIrreducible_piece`.
* `LowDimensionalTopology.DiscDatum.isPiece_of_mem_code`: the coded pieces are pieces.
-/

open Set Metric Topology AbstractSimplicialComplex LowDimensionalTopology.ListedGroup
open Manifold3 (IsTetrahedronList IsTopologicalHaken tetrahedraSpace)
open NormalSurfaces (tetraList sortLabels mem_tetraList mem_sortLabels)
open NormalSurfaces.Haken (componentList memberFace mem_componentList_iff sharesLabel_iff
  mem_of_mem_componentList isTetrahedronList_componentList tetrahedraSpace_componentList_subset
  hasSideList hasExactSidesList)

noncomputable section

namespace LowDimensionalTopology

/-- The sorted tetrahedra have the same space. -/
theorem tetrahedraSpace_tetraList {c : ℕ × List (List ℕ)} (hc : IsTetrahedronList c) :
    tetrahedraSpace (c.1, tetraList c) = tetrahedraSpace c := by
  have hset : ∀ k ∈ c.2, (Finset.univ.filter fun v : Fin (c.1 + 1) =>
      (v : ℕ) ∈ sortLabels c.1 k) = Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ k :=
    fun k hk => Finset.filter_congr fun v _ => mem_sortLabels_of_mem hc hk
  ext x
  simp only [tetrahedraSpace, mem_iUnion, exists_prop, mem_tetraList]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hx⟩
    exact ⟨k, hk, hset k hk ▸ hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, ⟨k, hk, rfl⟩, (hset k hk).symm ▸ hx⟩

/-- Off a closed set that covers the rest, a part of a set is a neighbourhood. -/
theorem mem_interior_preimage_of_isClosed {E : Type*} [TopologicalSpace E] {S T F : Set E}
    (hF : IsClosed F) {w : S} (hw : w.1 ∉ F) (hsub : S ⊆ T ∪ F) :
    w ∈ interior (Subtype.val ⁻¹' T : Set S) :=
  mem_interior.2 ⟨Subtype.val ⁻¹' Fᶜ, fun z hz => (hsub z.2).resolve_right hz,
    hF.isOpen_compl.preimage continuous_subtype_val, hw⟩

namespace DiscDatum

variable {D : DiscDatum} {c : ℕ × List (List ℕ)} {r : List ℕ}

/-- The list lies in the banded list. -/
theorem tetrahedraSpace_subset_bandedList :
    (tetrahedraSpace D.1 : Set (Fin (D.1.1 + 1) → ℝ)) ⊆ tetrahedraSpace (bandedList D) :=
  biUnion_mono (fun _ h => List.mem_append_left _ h) fun _ _ => le_rfl

/-- A component lies in the banded list. -/
theorem piece_subset_bandedList (hP : IsTetrahedronList D.1) (hr : r ∈ tetraList D.1) :
    (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) : Set (Fin (D.1.1 + 1) → ℝ)) ⊆
      tetrahedraSpace (bandedList D) :=
  ((tetrahedraSpace_componentList_subset (d := (D.1.1, tetraList D.1)) hr).trans
    (tetrahedraSpace_tetraList hP).subset).trans tetrahedraSpace_subset_bandedList

/-- A point of the space of a list lies on a member with all the labels at which it is not zero. -/
theorem exists_closedFace_of_mem {n : ℕ} {L : List (List ℕ)} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ tetrahedraSpace (n, L)) :
    ∃ l ∈ L, x ∈ closedFace (memberFace (n, L) l) ∧
      ∀ v : Fin (n + 1), x v ≠ 0 → (v : ℕ) ∈ l := by
  obtain ⟨l, hl, h⟩ := NormalSurfaces.Haken.mem_tetrahedraSpace_iff.1 hx
  refine ⟨l, hl, h, fun v hv => by_contra fun hvl => hv (h.2 v ?_)⟩
  simp [memberFace, hvl]

/-- A point of the frontier of a component is also on another tetrahedron. -/
theorem exists_member_off_piece (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    {w : tetrahedraSpace (bandedList D)}
    (hw : w ∈ frontier (Subtype.val ⁻¹'
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))) :
    (w.1 : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) ∧
      ∃ m ∈ tetraList (bandedList D), m ∉ (componentList (D.1.1, tetraList D.1) r).2 ∧
        (w.1 : Fin (D.1.1 + 1) → ℝ) ∈ closedFace (memberFace (D.1.1, tetraList D.1) m) := by
  classical
  refine ⟨(IsClosed.frontier_subset
    (NormalSurfaces.Haken.isClosed_componentList_space.preimage continuous_subtype_val)) hw, ?_⟩
  let others : Set (Fin (D.1.1 + 1) → ℝ) :=
    ⋃ m ∈ (tetraList (bandedList D)).toFinset.filter fun m =>
      m ∉ (componentList (D.1.1, tetraList D.1) r).2,
      closedFace (memberFace (D.1.1, tetraList D.1) m)
  have hoc : IsClosed others := Set.Finite.isClosed_biUnion (Finset.finite_toSet _)
    fun _ _ => isClosed_closedFace _
  by_contra hno
  refine hw.2 (mem_interior_preimage_of_isClosed (E := Fin (D.1.1 + 1) → ℝ) (F := others) hoc
    (fun h => ?_) fun z hz => ?_)
  · obtain ⟨m, hm, hwm⟩ := mem_iUnion₂.1 h
    obtain ⟨hm, hme⟩ := Finset.mem_filter.1 hm
    exact hno ⟨m, List.mem_toFinset.1 hm, hme, hwm⟩
  · obtain ⟨m, hm, hzm, -⟩ := exists_closedFace_of_mem
      ((tetrahedraSpace_tetraList (isTetrahedronList_bandedList hP hB)).ge hz)
    by_cases hme : m ∈ (componentList (D.1.1, tetraList D.1) r).2
    · exact .inl (NormalSurfaces.Haken.mem_componentList_space_iff.2 ⟨m, hme, hzm⟩)
    · exact .inr (mem_iUnion₂.2 ⟨m, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm, hme⟩, hzm⟩)

/-- A point of a component and of a tetrahedron outside it lies on an end triangle that is a side
of the component. -/
theorem exists_side_of_off_piece (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hr : r ∈ tetraList D.1) {x : Fin (D.1.1 + 1) → ℝ}
    (hx : x ∈ tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) {m : List ℕ}
    (hm : m ∈ tetraList (bandedList D)) (hme : m ∉ (componentList (D.1.1, tetraList D.1) r).2)
    (hxm : x ∈ closedFace (memberFace (D.1.1, tetraList D.1) m)) :
    ∃ u ∈ sideList (componentList (D.1.1, tetraList D.1) r),
      x ∈ closedFace (memberFace (D.1.1, tetraList D.1) u) ∧ ∃ q ∈ D.2.1, u ⊆ q := by
  set e := componentList (D.1.1, tetraList D.1) r
  have he : IsTetrahedronList e :=
    isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr
  obtain ⟨l, hl, hxl, hsupp⟩ := exists_closedFace_of_mem hx
  have hsupm : ∀ v : Fin (D.1.1 + 1), x v ≠ 0 → (v : ℕ) ∈ m := fun v hv =>
    by_contra fun h => hv (hxm.2 v (by simp [memberFace, h]))
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra! h
    simpa [h] using hxl.1.2
  have hlP : l ∈ tetraList D.1 :=
    mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hl
  have join : ∀ k ∈ tetraList D.1, (∃ a ∈ l, a ∈ k) → k ∈ e.2 := fun k hk ⟨a, ha, ha'⟩ =>
    (mem_componentList_iff (d := (D.1.1, tetraList D.1)) hr).2
      (((mem_componentList_iff (d := (D.1.1, tetraList D.1)) hr).1 hl).tail
        ⟨hk, sharesLabel_iff.2 ⟨a, ha, ha'⟩⟩)
  rcases mem_tetraList_bandedList.1 hm with hmP | ⟨q, hq, t, ht, rfl⟩
  · exact absurd (join m hmP ⟨v, hsupp v hv, hsupm v hv⟩) hme
  have hsq : ∀ a : Fin (D.1.1 + 1), x a ≠ 0 → (a : ℕ) ∈ q := fun a ha =>
    subset_of_mem_prism hB hq ht (mem_sortLabels.1 (hsupm a ha)).2
  -- all its labels are on one end
  obtain ⟨a, b, e₀, a', b', e', rfl, hnd⟩ := exists_eq_of_mem_bands hB hq
  obtain ⟨t₀, ht₀, ht₀q, hsupt⟩ : ∃ t₀ ∈ endTriangles D.2.1,
      t₀ ⊆ [a, b, e₀, a', b', e'] ∧ ∀ y : Fin (D.1.1 + 1), x y ≠ 0 → (y : ℕ) ∈ t₀ := by
    by_cases h : ∀ y : Fin (D.1.1 + 1), x y ≠ 0 → (y : ℕ) ∈ [a, b, e₀]
    · exact ⟨[a, b, e₀], List.mem_flatMap.2 ⟨_, hq, by simp⟩, by simp, h⟩
    · push Not at h
      obtain ⟨y, hy, hy'⟩ := h
      refine ⟨[a', b', e'], List.mem_flatMap.2 ⟨_, hq, by simp⟩, by simp, fun z hz => ?_⟩
      by_contra hz'
      have hzq := hsq z hz
      have hyq := hsq y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hzq hyq hz' hy'
      exact false_of_two_ends hP hB hq hlP (hsupp z hz) (hsupp y hy)
        (by simp; tauto) (by simp; tauto)
  obtain ⟨u, hu, hut⟩ := exists_side_of_mem_endTriangles hP hB ht₀
  have hu' := (mem_sideList_iff hP).1 hu
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hu'.2.2.2
  obtain ⟨hkT, huk⟩ := mem_membersOver.1 (hk ▸ Finset.mem_singleton_self k)
  have hke : k ∈ e.2 := join k hkT ⟨v, hsupp v hv, huk ((hut v).2 (hsupt v hv))⟩
  refine ⟨u, (mem_sideList_iff he).2 ⟨hu'.1, hu'.2.1, hu'.2.2.1, ?_⟩, ⟨hxl.1, fun y hy => ?_⟩,
    _, hq, fun y hy => ht₀q ((hut y).1 hy)⟩
  · rw [membersOver_piece hP hr hke huk (by intro h; simp [h] at hu')]
    exact hu'.2.2.2
  · by_contra hne
    exact hy (by simp [memberFace, (hut y).2 (hsupt y hne)])

/-- **The frontier of a component lies on end triangles**, which are sides of the component. -/
theorem exists_mem_endTriangles_of_frontier (hP : IsTetrahedronList D.1)
    (hB : isBands D.1 D.2.1 = true) (hr : r ∈ tetraList D.1)
    {w : tetrahedraSpace (bandedList D)}
    (hw : w ∈ frontier (Subtype.val ⁻¹'
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))) :
    ∃ u ∈ sideList (componentList (D.1.1, tetraList D.1) r),
      (w.1 : Fin (D.1.1 + 1) → ℝ) ∈ closedFace (memberFace (D.1.1, tetraList D.1) u) ∧
      ∃ q ∈ D.2.1, u ⊆ q := by
  obtain ⟨hwe, m, hm, hme, hwm⟩ := exists_member_off_piece hP hB hw
  exact exists_side_of_off_piece hP hB hr hwe hm hme hwm

/-- A label on a side is on the boundary. -/
theorem single_mem_sideSpace {n : ℕ} {L : List (List ℕ)} {u : List ℕ} (hu : u ∈ L)
    {a : Fin (n + 1)} (ha : (a : ℕ) ∈ u) :
    (Pi.single a (1 : ℝ) : Fin (n + 1) → ℝ) ∈ tetrahedraSpace (n, L) :=
  NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨u, hu, single_mem_stdSimplex ℝ a,
    fun x hx => Pi.single_eq_of_ne (fun h : x = a => hx (by simp [memberFace, h, ha])) _⟩

/-- A boundary point of a part is one in the preimage in a larger set. -/
theorem mem_manifoldBoundary_preimage {E : Type} [TopologicalSpace E] {S T : Set E} (h : T ⊆ S)
    (p : (Subtype.val ⁻¹' T : Set S)) (hp : p.1.1 ∈ Subtype.val '' Canon.manifoldBoundary 3 T) :
    p ∈ Canon.manifoldBoundary 3 (Subtype.val ⁻¹' T : Set S) := by
  let φ : (Subtype.val ⁻¹' T : Set S) ≃ₜ T :=
    { toFun := fun p => ⟨p.1.1, p.2⟩
      invFun := fun p => ⟨⟨p.1, h p.2⟩, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  rw [← Canon.image_manifoldBoundary φ] at hp
  obtain ⟨-, ⟨q, hq, rfl⟩, hqp⟩ := hp
  rwa [← show q = p from Subtype.ext (Subtype.ext hqp)]

/-- A part is homeomorphic to its preimage in a larger set, as irreducible as it. -/
theorem isIrreducible_of_preimage {E : Type} [TopologicalSpace E] {S T : Set E} (h : T ⊆ S)
    (hi : Manifold3.IsIrreducible (Subtype.val ⁻¹' T : Set S)) : Manifold3.IsIrreducible T := by
  let φ : T ≃ₜ (Subtype.val ⁻¹' T : Set S) :=
    { toFun := fun p => ⟨⟨p.1, h p.2⟩, p.2⟩
      invFun := fun p => ⟨p.1.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hi.of_isOpenEmbedding_of_isClosed_range φ.isOpenEmbedding
    φ.isClosedEmbedding.isClosed_range

/-- A side of a component in a band reaches the boundary of the banded list. -/
theorem exists_boundary_of_band_side (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hX : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace (bandedList D))) {u q : List ℕ}
    (hne : u ≠ []) (hle : ∀ a ∈ u, a ≤ D.1.1) (hq : q ∈ D.2.1) (huq : u ⊆ q) :
    ∃ p : tetrahedraSpace (bandedList D), p ∈ Canon.manifoldBoundary 3 _ ∧
      (p.1 : Fin (D.1.1 + 1) → ℝ) ∈ closedFace (memberFace (D.1.1, tetraList D.1) u) := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil u hne
  obtain ⟨v, hv, hav⟩ := exists_side_of_mem_band hP hB hq (huq ha)
  let a' : Fin (D.1.1 + 1) := ⟨a, Nat.lt_succ_of_le (hle a ha)⟩
  have hmem : (Pi.single a' (1 : ℝ) : Fin (D.1.1 + 1) → ℝ) ∈
      tetrahedraSpace ((bandedList D).1, sideList (bandedList D)) := single_mem_sideSpace hv hav
  rw [tetrahedraSpace_sideList hX, hX.boundary_eq_other] at hmem
  obtain ⟨p, hp, hpe⟩ := hmem
  exact ⟨p, hp, hpe ▸ ⟨single_mem_stdSimplex ℝ a', fun x hx =>
    Pi.single_eq_of_ne (fun h : x = a' => hx (by simp [memberFace, h, a', ha])) _⟩⟩

/-- A side of a component lies in it. -/
theorem closedFace_subset_piece {u k : List ℕ}
    (hk : k ∈ (componentList (D.1.1, tetraList D.1) r).2) (huk : u ⊆ k) :
    closedFace (memberFace (D.1.1, tetraList D.1) u) ⊆
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) :=
  fun x hx => NormalSurfaces.Haken.mem_componentList_space_iff.2 ⟨k, hk, hx.1, fun i hi =>
    hx.2 i fun h => hi (by simp [memberFace] at h ⊢; exact huk h)⟩

/-- The side spaces of a component are boundary in its preimage. -/
theorem mem_boundary_of_mem_side (hP : IsTetrahedronList D.1) (hr : r ∈ tetraList D.1)
    (hW : TopManifold.IsTopologicalManifold 3
      (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))) {u : List ℕ}
    (hu : u ∈ sideList (componentList (D.1.1, tetraList D.1) r))
    (p : (Subtype.val ⁻¹' tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) :
      Set (tetrahedraSpace (bandedList D))))
    (hp : (p.1.1 : Fin (D.1.1 + 1) → ℝ) ∈ closedFace (memberFace (D.1.1, tetraList D.1) u)) :
    p ∈ Canon.manifoldBoundary 3 _ := by
  refine mem_manifoldBoundary_preimage (piece_subset_bandedList hP hr) p ?_
  have h : (p.1.1 : Fin (D.1.1 + 1) → ℝ) ∈
      tetrahedraSpace ((componentList (D.1.1, tetraList D.1) r).1,
        sideList (componentList (D.1.1, tetraList D.1) r)) :=
    NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨u, hu, hp⟩
  rw [tetrahedraSpace_sideList hW, hW.boundary_eq_other] at h
  exact h

/-- A frontier point is joined in the boundary of its component to the old boundary. -/
theorem exists_joined_boundary (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hX : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace (bandedList D)))
    (hW : TopManifold.IsTopologicalManifold 3
      (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)))
    (hr : r ∈ tetraList D.1) {w : tetrahedraSpace (bandedList D)}
    (hw : w ∈ frontier (Subtype.val ⁻¹'
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r))) :
    ∃ C ⊆ Subtype.val '' Canon.manifoldBoundary 3 (Subtype.val ⁻¹'
        tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) :
          Set (tetrahedraSpace (bandedList D))),
      IsPreconnected C ∧ w ∈ C ∧
        (C ∩ Canon.manifoldBoundary 3 (tetrahedraSpace (bandedList D))).Nonempty := by
  obtain ⟨u, hu, hwu, q, hq, huq⟩ := exists_mem_endTriangles_of_frontier hP hB hr hw
  obtain ⟨k, hk, huk⟩ := exists_superset_of_mem_sideList hu
  obtain ⟨-, h3, hle, -⟩ := (mem_sideList_iff
    (isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr)).1 hu
  obtain ⟨p, hp, hpu⟩ :=
    exists_boundary_of_band_side hP hB hX (by intro h; simp [h] at h3) hle hq huq
  refine ⟨(Subtype.val ⁻¹' closedFace (memberFace (D.1.1, tetraList D.1) u) :
      Set (tetrahedraSpace (bandedList D))),
    fun x hx => ⟨⟨x, closedFace_subset_piece hk huk hx⟩,
      mem_boundary_of_mem_side hP hr hW hu _ hx, rfl⟩, ?_, hwu, p, hpu, hp⟩
  refine IsInducing.subtypeVal.isPreconnected_image.1 ((congrArg IsPreconnected ?_).mpr
    (convex_closedFace (memberFace (D.1.1, tetraList D.1) u)).isPreconnected)
  exact (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 fun x hx =>
    piece_subset_bandedList hP hr (closedFace_subset_piece hk huk hx))

/-- **Each component is irreducible.** -/
theorem isIrreducible_piece (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
    (hX : IsTopologicalHaken (tetrahedraSpace (bandedList D)))
    (hW : TopManifold.IsTopologicalManifold 3
      (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)))
    (hr : r ∈ tetraList D.1) :
    Manifold3.IsIrreducible (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) := by
  have := hX.2.2.1.t2Space
  refine isIrreducible_of_preimage (piece_subset_bandedList hP hr)
    (isIrreducible_of_frontier_joined
      (NormalSurfaces.Haken.isClosed_componentList_space.preimage continuous_subtype_val)
      hX.2.2.2.2.1 (fun w hw => ?_) fun w hw => exists_joined_boundary hP hB hX.2.2.1 hW hr hw)
  obtain ⟨u, hu, hwu, -⟩ := exists_mem_endTriangles_of_frontier hP hB hr hw
  exact mem_boundary_of_mem_side hP hr hW hu w hwu

/-- A component is a component of the list. -/
theorem exists_componentList_eq (hP : IsTetrahedronList D.1) (hr : r ∈ tetraList D.1) :
    ∃ k ∈ D.1.2, (tetrahedraSpace (componentList D.1 k) : Set (Fin (D.1.1 + 1) → ℝ)) =
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) := by
  have hd := NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList
    (isTetrahedronList_tetraList hP)
  obtain ⟨x, hx⟩ := (NormalSurfaces.Haken.isConnected_componentList hd hr).nonempty
  obtain ⟨k, hk, -, hxk⟩ := NormalSurfaces.Haken.exists_mem_componentsList
    ((tetrahedraSpace_tetraList hP).subset (tetrahedraSpace_componentList_subset hr hx))
  refine ⟨k, hk, ?_⟩
  rw [← NormalSurfaces.Haken.connectedComponentIn_eq hd hr hx,
    ← NormalSurfaces.Haken.connectedComponentIn_eq
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList hP) hk hxk]
  exact congrArg (connectedComponentIn · x) (tetrahedraSpace_tetraList hP).symm

/-- An injective homomorphism reflects the absence of involutions. -/
theorem eq_one_of_mul_self_of_injective {G H : Type} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) (hH : ∀ h : H, h * h = 1 → h = 1) (g : G) (hg : g * g = 1) :
    g = 1 :=
  hf (by rw [map_one, hH (f g) (by rw [← map_mul, hg, map_one])])

/-- A passing component has injective boundary when its group has no involution. -/
theorem hasInjectiveBoundary_piece (hP : IsTetrahedronList D.1)
    (hpass : ∀ e ∈ NormalSurfaces.Haken.componentsList D.1,
      NormalSurfaces.Haken.isPassingRim e [] = true) (hr : r ∈ tetraList D.1)
    (hor : Canon.IsOrientableManifold 3
      (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)))
    (hno : ∀ (x : tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) g,
      (g : FundamentalGroup _ x) * g = 1 → g = 1) :
    HasInjectiveBoundary (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) := by
  obtain ⟨k, hk, heq⟩ := exists_componentList_eq hP hr
  let e : tetrahedraSpace (componentList D.1 k) ≃ₜ
      tetrahedraSpace (componentList (D.1.1, tetraList D.1) r) := Homeomorph.setCongr heq
  refine HasInjectiveBoundary.of_homeomorph ?_ e
  have : ConnectedSpace (tetrahedraSpace (componentList D.1 k)) :=
    isConnected_iff_connectedSpace.1 (NormalSurfaces.Haken.isConnected_componentList
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList hP) hk)
  intro γ hγ
  by_contra hne
  have h := NormalSurfaces.Haken.isPassingRim_eq_false_of_loop (γ := γ) (z := [])
    (isTetrahedronList_componentList hP hk) (hor.of_homeomorph e.symm)
    (fun x => eq_one_of_mul_self_of_injective (FundamentalGroup.map_homeomorph_bijective e x).1
      (hno _))
    (fun p hp => absurd hp (by simp [NormalSurfaces.Haken.avoidedLines]))
    (fun t => by simp [NormalSurfaces.Haken.avoidedLines]) hne hγ
  rw [hpass _ (List.mem_map_of_mem hk)] at h
  exact Bool.noConfusion h

open scoped Manifold ContDiff in
/-- **An irreducible piece with boundary, no ball, is Haken with injective boundary.** -/
theorem isTopologicalHaken_of_hasInjectiveBoundary {W : Type} [TopologicalSpace W] [CompactSpace W]
    [ConnectedSpace W] (o : TopManifold.Orientation 3 W) (hor : Canon.IsOrientableManifold 3 W)
    (hirr : Manifold3.IsIrreducible W)
    (hb : (Canon.manifoldBoundary 3 W).Nonempty)
    (hball : IsEmpty (W ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : (∀ (x : W) (g : FundamentalGroup W x), g * g = 1 → g = 1) →
      HasInjectiveBoundary W) :
    IsTopologicalHaken W ∧ Manifold3.IsPi1Injective (TopManifold.boundary 3 W) := by
  have hM : TopManifold.IsTopologicalManifold 3 W := .ofOther hor.1
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := (hirr.toOther hM).exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have hXor := hor.of_homeomorph e
  have := hXor.1.t2Space
  have hXirr := (hirr.toOther hM).of_homeomorph e
  have hXb : (Canon.manifoldBoundary 3 X).Nonempty := by
    rw [← Canon.image_manifoldBoundary e]
    exact hb.image e
  have hsphere := hXirr.isEmpty_boundaryComponent_homeomorph_sphere
    ⟨fun f => hball.false (e.trans f)⟩
  have hXinj' := (hinj fun x => eq_one_of_mul_self_of_injective
    (FundamentalGroup.map_homeomorph_bijective e x).1 fun g hg =>
      NormalSurfaces.Haken.eq_one_of_mul_self_of_boundary hXor hXirr hXb hsphere
        hg).of_homeomorph e
  have hXinj : Canon.IsPi1Injective (Canon.manifoldBoundary 3 X) := by
    by_contra h
    obtain ⟨φ, hφ, -, R, hR, hRn⟩ := Canon.exists_disc_of_not_isPi1Injective_boundary h
    let r : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      ⟨fun u => ⟨Complex.closedBallHomeomorphEuclidean (Circle.toClosedBall u),
        mem_sphere_zero_iff_norm.2 <| by
          rw [Complex.norm_closedBallHomeomorphEuclidean]
          exact Circle.norm_coe u⟩, by fun_prop⟩
    let r' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle) :=
      ⟨fun z => ⟨(Complex.closedBallHomeomorphEuclidean.symm ⟨z, sphere_subset_closedBall z.2⟩ : ℂ),
        mem_sphere_zero_iff_norm.2 <| by
          rw [← Complex.norm_closedBallHomeomorphEuclidean,
            Complex.closedBallHomeomorphEuclidean.apply_symm_apply]
          exact mem_sphere_zero_iff_norm.1 z.2⟩, by fun_prop⟩
    have hn : ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(Canon.manifoldBoundary 3 X, X)).comp (R.comp r)).Nullhomotopic := by
      have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0, by simp⟩
      let Φ : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, X) := ⟨φ, hφ.continuous⟩
      let i : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        ⟨Set.inclusion sphere_subset_closedBall, continuous_inclusion _⟩
      have h0 := ((id_nullhomotopic (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp_right
        Φ).comp_left (i.comp r)
      convert h0 using 1
      exact ContinuousMap.ext fun u => hR (r u)
    refine hRn ?_
    have h1 := (hXinj' (R.comp r) hn).comp_left r'
    convert h1 using 1
    refine ContinuousMap.ext fun z => congrArg R (Subtype.ext ?_)
    show (z : EuclideanSpace ℝ (Fin 2)) = Complex.closedBallHomeomorphEuclidean
      (Complex.closedBallHomeomorphEuclidean.symm ⟨z, sphere_subset_closedBall z.2⟩)
    rw [Complex.closedBallHomeomorphEuclidean.apply_symm_apply]
  obtain ⟨S, hS⟩ := Manifold3.exists_isWitness_of_pi1Injective_boundary hXor hXb hsphere hXinj
  obtain ⟨-, -, hp, h2, hi, -⟩ := hS.image_of_isOpenEmbedding e.symm.isOpenEmbedding
    (by rw [e.symm.range_coe]; exact isClosed_univ) hM
  refine ⟨⟨inferInstance, inferInstance, hM, ⟨o⟩, hirr, _, hp, h2, hi⟩, ?_⟩
  have h := hXinj.image e.symm
  rw [Canon.image_manifoldBoundary e.symm, ← hM.boundary_eq_other] at h
  exact h

/-- A component of a decomposition of a listed Haken manifold is a connected orientable
irreducible manifold. -/
theorem exists_orientation_piece (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace D.1))
    (hr : r ∈ tetraList D.1) :
    ∃ _ : TopManifold.Orientation 3
        (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)),
      TopManifold.IsTopologicalManifold 3
          (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) ∧
      Canon.IsOrientableManifold 3 (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) ∧
      Manifold3.IsIrreducible (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) ∧
      IsTopologicalHaken (tetrahedraSpace (bandedList D)) := by
  obtain ⟨hct, hPt, hB, -, hh, -⟩ := isDecomposition_iff.1 hD
  have hP := NormalSurfaces.Haken.isTetrahedronList_of_test hPt
  obtain ⟨g⟩ := NormalSurfaces.Haken.nonempty_homeomorph_of_homeoTest
    (isTetrahedronList_bandedList hP hB) (NormalSurfaces.Haken.isTetrahedronList_of_test hct) hh
  have hX := Manifold3.isTopologicalHaken_of_homeomorph g.symm hc
  have hWm : TopManifold.IsTopologicalManifold 3
      (tetrahedraSpace (componentList (D.1.1, tetraList D.1) r)) :=
    ((TopManifold.IsTopologicalManifold.ofOther (hM.toOther.of_homeomorph
        (Homeomorph.setCongr (tetrahedraSpace_tetraList hP).symm)))).of_isOpenEmbedding
      (NormalSurfaces.Haken.isOpenEmbedding_inclusion_componentList
        (c := (D.1.1, tetraList D.1)) hr).1
  obtain ⟨oX⟩ := hX.2.2.2.1
  obtain ⟨o⟩ := FiniteTypeFoundations.nonempty_orientation_of_injective hWm hX.2.2.1 oX
    (continuous_inclusion (piece_subset_bandedList hP hr))
    (inclusion_injective (piece_subset_bandedList hP hr))
  exact ⟨o, hWm, NormalSurfaces.Haken.isOrientableManifold_of_orientation hWm o,
    isIrreducible_piece hP hB hX hWm hr, hX⟩

/-- **The coded pieces of a decomposition of a listed Haken manifold are pieces.** -/
theorem isPiece_of_mem_code (hc : IsTopologicalHaken (tetrahedraSpace c))
    (hD : isDecomposition c D = true)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace D.1))
    {x : PieceInput} (hx : x ∈ (code D).2) : IsPiece x := by
  obtain ⟨-, hPt, hB, hs, -, hpass⟩ := isDecomposition_iff.1 hD
  have hP := NormalSurfaces.Haken.isTetrahedronList_of_test hPt
  simp only [code, pieceLists, List.mem_map, List.mem_filter] at hx
  obtain ⟨e, ⟨⟨r, hr, rfl⟩, hball⟩, rfl⟩ := hx
  have hr : r ∈ tetraList D.1 := mem_of_mem_componentStarts hr
  set e := componentList (D.1.1, tetraList D.1) r
  have he : IsTetrahedronList e :=
    isTetrahedronList_componentList (isTetrahedronList_tetraList hP) hr
  have : CompactSpace (tetrahedraSpace e) := NormalSurfaces.compactSpace_tetrahedraSpace
  have : ConnectedSpace (tetrahedraSpace e) := isConnected_iff_connectedSpace.1
    (NormalSurfaces.Haken.isConnected_componentList
      (NormalSurfaces.Haken.ne_nil_and_le_of_isTetrahedronList (isTetrahedronList_tetraList hP))
      hr)
  obtain ⟨o, hWm, hor, hirr, hX⟩ := exists_orientation_piece hc hD hM hr
  suffices h : IsTopologicalHaken (tetrahedraSpace e) ∧
      Manifold3.IsPi1Injective (TopManifold.boundary 3 (tetrahedraSpace e)) by
    exact
      { isTetrahedronList := he
        isHaken := h.1
        pi1Injective := h.2
        noSphere := Export.isEmpty_boundaryComponent_homeomorph_sphere h.1
        bounds := boundsTest_piece hP hB hs hr
        side_coeff := fun u hu => side_coeff_piece he _ hu
        colour_side := fun u hu a ha => colours_side hP hB hr hu ha (by
          rw [List.getD_eq_getElem _ _ (List.length_pos_of_mem ha)]
          exact List.getElem_mem _) }
  by_cases hb : (Canon.manifoldBoundary 3 (tetrahedraSpace e)).Nonempty
  · refine isTopologicalHaken_of_hasInjectiveBoundary o hor hirr hb ⟨fun f => ?_⟩
      (hasInjectiveBoundary_piece hP hpass hr hor)
    have hside : hasSideList e = true :=
      (NormalSurfaces.Haken.hasSideList_iff_boundary_nonempty hWm).2
        (by rwa [hWm.boundary_eq_other])
    have hex : hasExactSidesList e = true := by
      by_contra h
      exact NormalSurfaces.Haken.not_isPi1Haken_of_homeomorph_closedBall f
        ((NormalSurfaces.Haken.isPi1Haken_iff_hasExactSidesList hWm ⟨o⟩ hirr
          hside).2 (by simpa using h))
    simp [isBallLike, hside, hex] at hball
  · -- without boundary the component is the banded space
    have hempty := not_nonempty_iff_eq_empty.1 hb
    refine ⟨?_, fun z => ((hWm.boundary_eq_other.trans hempty).le z.2).elim⟩
    · have hclopen : IsClopen (Subtype.val ⁻¹' tetrahedraSpace e :
          Set (tetrahedraSpace (bandedList D))) := by
        refine isClopen_iff_frontier_eq_empty.2 (eq_empty_of_forall_notMem fun w hw => ?_)
        obtain ⟨u, hu, hwu, -⟩ := exists_mem_endTriangles_of_frontier hP hB hr hw
        have hmem : (w.1 : Fin (D.1.1 + 1) → ℝ) ∈ tetrahedraSpace (e.1, sideList e) :=
          NormalSurfaces.Haken.mem_tetrahedraSpace_iff.2 ⟨u, hu, hwu⟩
        rw [tetrahedraSpace_sideList hWm, hWm.boundary_eq_other, hempty, image_empty] at hmem
        exact hmem
      have := hX.2.1
      obtain ⟨z⟩ := (inferInstance : Nonempty (tetrahedraSpace e))
      have huniv := hclopen.eq_univ
        ⟨⟨z.1, piece_subset_bandedList hP hr z.2⟩, z.2⟩
      have heq : (tetrahedraSpace (bandedList D) : Set (Fin (D.1.1 + 1) → ℝ)) =
          tetrahedraSpace e :=
        subset_antisymm (fun p hp => huniv.ge (mem_univ (⟨p, hp⟩ : tetrahedraSpace (bandedList D))))
          (piece_subset_bandedList hP hr)
      exact Manifold3.isTopologicalHaken_of_homeomorph (Homeomorph.setCongr heq) hX

end DiscDatum

end LowDimensionalTopology
