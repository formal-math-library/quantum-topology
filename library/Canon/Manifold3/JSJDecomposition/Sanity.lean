/-
Tests for the JSJ decomposition.
-/
import Canon.Manifold3.JSJDecomposition
import Canon.Manifold3.GeometricDecomposition.Sanity
import Canon.Manifold3.GeometricVolume
import Canon.Knot.Hyperbolic.Sanity
import Canon.Manifold3.Models.TorusBundles
import Canon.Manifold3.SeifertFibred.Sanity
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume
import Canon.Lemmas.Manifold3.CuspSeifertPiece
import Canon.Lemmas.Manifold3.JSJFamily
import Canon.Lemmas.Manifold3.MappingTorusFibrePieces
import Canon.Lemmas.Topology.MappingTorus.PeriodicFlow

/-!
# Tests for `Manifold3.IsJSJDecomposition`

Examples. The JSJ decomposition of a manifold that is itself Seifert fibred or hyperbolic is the
empty family, and no other family is a JSJ decomposition: the complement of a torus knot, whose
only piece is Seifert fibred; the complement of a hyperbolic link, such as the Borromean rings,
and a cusped orbit space of finite volume, whose only piece is hyperbolic; the 3-sphere, the
3-torus, the solid torus and the thickened torus. A JSJ decomposition with a torus: a fibre of
the torus bundle over the circle with monodromy the reflection `(a, b) ↦ (a, b⁻¹)`, a closed
3-manifold that is neither Seifert fibred nor hyperbolic; the fibre over another point of the
circle is a second JSJ decomposition, different from the first. A JSJ decomposition with a
hyperbolic piece next to a torus: a cusp of a hyperbolic manifold with a boundary plane is glued
to a Seifert fibred piece, and the torus of the gluing is needed.

Non-examples. A geometric decomposition with a torus too many: the middle level torus of the
thickened torus, the coordinate torus of the 3-torus, which is essential, and a horotorus of a
cusped hyperbolic manifold all cut off Seifert fibred or hyperbolic pieces, but they can be left
out. A family with a compressible torus. The empty family in a space that is not geometric: a
point, the closed half-space.

Properties. The notion is minimality, in Mathlib's sense, among geometric decompositions; every
geometric decomposition contains a JSJ decomposition; the tori of a JSJ decomposition are
finitely many disjoint two-sided incompressible tori, each of them is needed, and the pieces
are Seifert fibred or hyperbolic; a JSJ decomposition with a single torus is a torus that cuts a
space that is not geometric into geometric pieces; a homeomorphism carries JSJ decompositions to
JSJ decompositions; in the setting of the source, where no boundary component of a compact
space fails to be a torus, the hyperbolic pieces have finite volume; the volume of the torus
decomposition is an infimum over the JSJ decompositions.
-/

namespace Manifold3

open Set Topology
open scoped Manifold ENNReal

section General

variable {M : Type*} [TopologicalSpace M]

/-- A family of tori as the source asks for before minimality: finitely many pairwise disjoint
two-sided incompressible tori such that every component of the complement is Seifert fibred or
has an interior with a complete hyperbolic structure of finite volume. -/
def IsToralFamily (𝒯 : Set (Set M)) : Prop :=
  𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
    (∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T) ∧
    ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration (connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
      ∃ S : Hyperbolic.CompleteStructure
          ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M), S.volume < ⊤

/-- The notion is minimality in Mathlib's sense: a JSJ decomposition is a minimal element, for
inclusion, of the set of geometric decompositions. -/
theorem isJSJDecomposition_iff_minimal {𝒯 : Set (Set M)} :
    IsJSJDecomposition 𝒯 ↔ Minimal IsGeometricDecomposition 𝒯 :=
  minimal_iff_forall_lt.symm

/-- The notion of the source. In a space that is not compact, or all of whose boundary
components are tori, in particular in a compact space whose boundary is empty or consists of
tori, a family is a JSJ decomposition exactly when it consists of finitely many disjoint
two-sided incompressible tori that cut the space into pieces each of which is Seifert fibred or
has an interior with a complete hyperbolic structure of finite volume, and no proper subfamily
does the same. -/
theorem isJSJDecomposition_iff_isToralFamily
    (hM : CompactSpace M → ∀ y ∈ TopManifold.boundary 3 M,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} :
    IsJSJDecomposition 𝒯 ↔ IsToralFamily 𝒯 ∧ ∀ 𝒮 ⊂ 𝒯, ¬ IsToralFamily 𝒮 := by
  have h : ∀ 𝒮 : Set (Set M), IsGeometricDecomposition 𝒮 ↔ IsToralFamily 𝒮 := fun 𝒮 =>
    isGeometricDecomposition_iff_exists_volume_lt_top hM
  unfold IsJSJDecomposition
  rw [h]
  exact and_congr_right fun _ => forall₂_congr fun 𝒮 _ => not_congr (h 𝒮)

/-- A JSJ decomposition is a geometric decomposition: its members are finitely many pairwise
disjoint two-sided incompressible tori, and every piece is Seifert fibred or hyperbolic. -/
theorem IsJSJDecomposition.isGeometricDecomposition {𝒯 : Set (Set M)}
    (h : IsJSJDecomposition 𝒯) : IsGeometricDecomposition 𝒯 :=
  h.1

/-- The tori of a JSJ decomposition are finitely many, pairwise disjoint, and each of them is a
two-sided incompressible torus. -/
theorem IsJSJDecomposition.finite_and_pairwiseDisjoint_and_forall_mem {𝒯 : Set (Set M)}
    (h : IsJSJDecomposition 𝒯) :
    𝒯.Finite ∧ 𝒯.PairwiseDisjoint id ∧
      ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ IsTwoSided T ∧ IsIncompressible T :=
  ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

/-- A geometric decomposition contained in a JSJ decomposition is the whole of it. -/
theorem IsJSJDecomposition.eq_of_subset {𝒯 𝒮 : Set (Set M)} (h : IsJSJDecomposition 𝒯)
    (h𝒮 : IsGeometricDecomposition 𝒮) (hsub : 𝒮 ⊆ 𝒯) : 𝒮 = 𝒯 :=
  by_contra fun hne => h.2 𝒮 (hsub.ssubset_of_ne hne) h𝒮

/-- Every torus of a JSJ decomposition is needed: the family without one of its tori is not a
geometric decomposition. -/
theorem IsJSJDecomposition.not_isGeometricDecomposition_diff_singleton {𝒯 : Set (Set M)}
    (h : IsJSJDecomposition 𝒯) {T : Set M} (hT : T ∈ 𝒯) :
    ¬ IsGeometricDecomposition (𝒯 \ {T}) :=
  h.2 _ ⟨sdiff_subset, fun hsub => (hsub hT).2 rfl⟩

/-- Two JSJ decompositions of which one contains the other are equal. -/
theorem IsJSJDecomposition.eq_of_subset_of_isJSJDecomposition {𝒯 𝒮 : Set (Set M)}
    (h : IsJSJDecomposition 𝒯) (h𝒮 : IsJSJDecomposition 𝒮) (hsub : 𝒮 ⊆ 𝒯) : 𝒮 = 𝒯 :=
  h.eq_of_subset h𝒮.1 hsub

/-- Existence, given a geometric decomposition: every geometric decomposition contains a JSJ
decomposition. The family is finite, so tori can be left out until none is superfluous. -/
theorem exists_isJSJDecomposition_subset {𝒯 : Set (Set M)} (h : IsGeometricDecomposition 𝒯) :
    ∃ 𝒮 ⊆ 𝒯, IsJSJDecomposition 𝒮 := by
  obtain ⟨𝒮, h𝒮, hmin⟩ :=
    (h.1.finite_subsets.inter_of_left {𝒮 | IsGeometricDecomposition 𝒮}).exists_le_minimal
      (a := 𝒯) ⟨Subset.rfl, h⟩
  refine ⟨𝒮, h𝒮, hmin.prop.2, fun ℛ hℛ hgeo => ?_⟩
  exact hℛ.2 (hmin.2 ⟨hℛ.1.trans hmin.prop.1, hgeo⟩ hℛ.1)

/-- A space has a JSJ decomposition exactly when it has a geometric decomposition. -/
theorem exists_isJSJDecomposition_iff :
    (∃ 𝒯 : Set (Set M), IsJSJDecomposition 𝒯) ↔ ∃ 𝒯 : Set (Set M), IsGeometricDecomposition 𝒯 :=
  ⟨fun ⟨𝒯, h⟩ => ⟨𝒯, h.1⟩, fun ⟨_, h⟩ =>
    let ⟨𝒮, _, h𝒮⟩ := exists_isJSJDecomposition_subset h
    ⟨𝒮, h𝒮⟩⟩

/-- The empty family is a JSJ decomposition exactly when it is a geometric decomposition: when
every connected component of the space is Seifert fibred or hyperbolic. -/
theorem isJSJDecomposition_empty_iff :
    IsJSJDecomposition (∅ : Set (Set M)) ↔ IsGeometricDecomposition (∅ : Set (Set M)) :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ h𝒮 => absurd (empty_subset _) h𝒮.2⟩⟩

/-- Uniqueness where no torus is needed: if every connected component of the space is Seifert
fibred or hyperbolic, then the empty family is the only JSJ decomposition. -/
theorem isJSJDecomposition_iff_eq_empty (h : IsGeometricDecomposition (∅ : Set (Set M)))
    (𝒯 : Set (Set M)) : IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ := by
  constructor
  · intro h𝒯
    exact (h𝒯.eq_of_subset h (empty_subset 𝒯)).symm
  · rintro rfl
    exact isJSJDecomposition_empty_iff.2 h

/-- A JSJ decomposition with one torus: a single torus is a JSJ decomposition exactly when it is
a geometric decomposition and the space itself is not geometric, so that the torus cannot be
left out. -/
theorem isJSJDecomposition_singleton_iff (T : Set M) :
    IsJSJDecomposition {T} ↔
      IsGeometricDecomposition {T} ∧ ¬ IsGeometricDecomposition (∅ : Set (Set M)) := by
  constructor
  · intro h
    exact ⟨h.1, h.2 ∅ ⟨empty_subset _, fun hsub => hsub rfl⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun 𝒮 h𝒮 hgeo => h2 ?_⟩
    rcases subset_singleton_iff_eq.1 h𝒮.1 with rfl | rfl
    · exact hgeo
    · exact absurd Subset.rfl h𝒮.2

/-- A homeomorphism carries the JSJ decompositions of a space onto those of its image. -/
theorem IsJSJDecomposition.image_homeomorph {M' : Type*} [TopologicalSpace M'] (e : M ≃ₜ M')
    {𝒯 : Set (Set M)} (h : IsJSJDecomposition 𝒯) :
    IsJSJDecomposition ((fun T => e '' T) '' 𝒯) := by
  refine ⟨h.1.image_homeomorph e, fun 𝒮 h𝒮 hgeo => ?_⟩
  have hback := hgeo.image_homeomorph e.symm
  have hsub : (fun S => e.symm '' S) '' 𝒮 ⊆ 𝒯 := by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨T, hT, rfl⟩ := h𝒮.1 hS
    have h1 : e.symm '' (e '' T) = T := by
      rw [← image_comp]
      simp
    show e.symm '' (e '' T) ∈ 𝒯
    rwa [h1]
  have heq := h.eq_of_subset hback hsub
  apply h𝒮.2
  rintro _ ⟨T, hT, rfl⟩
  rw [← heq] at hT
  obtain ⟨S, hS, rfl⟩ := hT
  have h1 : e '' (e.symm '' S) = S := by
    rw [← image_comp]
    simp
  show e '' (e.symm '' S) ∈ 𝒮
  rwa [h1]

/-- The volume of the torus decomposition is the infimum, over the JSJ decompositions of the
space, of the sums of the hyperbolic volumes of the hyperbolic pieces: the pieces whose interior
carries a complete hyperbolic structure of finite volume. -/
theorem jsjVolume_eq_iInf_isJSJDecomposition :
    jsjVolume M = ⨅ (𝒯 : Set (Set M)) (_ : IsJSJDecomposition 𝒯),
      ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
          ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤},
        Hyperbolic.volume ↥(P.1 \ TopManifold.boundary 3 M) := by
  unfold jsjVolume
  simp only [isJSJDecomposition_iff_minimal]

end General

section Examples

/-- Torus knots: the complement of the torus knot `T(p, q)` in the 3-sphere is Seifert fibred,
so its JSJ decomposition has no torus, and its only piece, the complement itself, is Seifert
fibred. -/
theorem isJSJDecomposition_complement_torusKnot_iff (p q : ℤ) (h : Int.gcd p q = 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (𝒯 : Set (Set ↥(Knot.torusKnot p q h).complement)) :
    (IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅) ∧
      Nonempty (SeifertFibration ↥(Knot.torusKnot p q h).complement) :=
  ⟨isJSJDecomposition_iff_minimal.trans
      (minimal_isGeometricDecomposition_complement_torusKnot_iff p q h hp hq 𝒯),
    Knot.nonempty_seifertFibration_complement_torusKnot p q h hp hq⟩

/-- Hyperbolic links: the complement of a link in the 3-sphere that carries a complete
hyperbolic structure of finite volume is a single hyperbolic piece, and its JSJ decomposition
has no torus. -/
theorem isJSJDecomposition_complement_iff_of_isHyperbolic {n : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hL : L.IsHyperbolic) (𝒯 : Set (Set ↥L.complement)) : IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  isJSJDecomposition_iff_minimal.trans
    (minimal_isGeometricDecomposition_complement_iff_of_isHyperbolic hL 𝒯)

/-- The JSJ decomposition of the complement of the Borromean rings has no torus: the complement
is hyperbolic. -/
theorem isJSJDecomposition_complement_borromeanRings_iff
    (𝒯 : Set (Set ↥Knot.borromeanRings.complement)) : IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  isJSJDecomposition_complement_iff_of_isHyperbolic Knot.Link.isHyperbolic_borromeanRings 𝒯

/-- A cusped hyperbolic manifold: the JSJ decomposition of the orbit space of hyperbolic
3-space under the congruence subgroup of level `2 + i` of the Picard group has no torus. -/
theorem isJSJDecomposition_picard_iff
    (𝒯 : Set (Set (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma
      Hyperbolic.UpperHalfSpace))) : IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  isJSJDecomposition_iff_minimal.trans (minimal_isGeometricDecomposition_picard_iff 𝒯).1

/-- The JSJ decomposition of the 3-sphere has no torus: the 3-sphere is Seifert fibred. -/
theorem isJSJDecomposition_sphere3_iff (𝒯 : Set (Set sphere3)) : IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  isJSJDecomposition_iff_minimal.trans (minimal_isGeometricDecomposition_sphere3_iff 𝒯).1

/-- The JSJ decomposition of the 3-torus has no torus: the 3-torus is Seifert fibred. -/
theorem isJSJDecomposition_torus3_iff (𝒯 : Set (Set ((Circle × Circle) × Circle))) :
    IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  isJSJDecomposition_iff_minimal.trans (minimal_isGeometricDecomposition_torus3_iff 𝒯)

/-- The JSJ decomposition of the solid torus `D² × S¹` has no torus. -/
theorem isJSJDecomposition_solidTorus_iff
    (𝒯 : Set (Set (Metric.closedBall (0 : ℂ) 1 × Circle))) : IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  isJSJDecomposition_iff_minimal.trans (minimal_isGeometricDecomposition_solidTorus_iff 𝒯)

/-- The JSJ decomposition of the thickened torus `T² × [0, 1]` has no torus. -/
theorem isJSJDecomposition_thickenedTorus_iff
    (𝒯 : Set (Set ((Circle × Icc (0 : ℝ) 1) × Circle))) : IsJSJDecomposition 𝒯 ↔ 𝒯 = ∅ :=
  isJSJDecomposition_iff_eq_empty ThickenedTorus.isGeometricDecomposition_empty 𝒯

end Examples

section NonExamples

/-- A torus too many. The level torus `T² × {1 / 2}` cuts the thickened torus `T² × [0, 1]` into
two thickened tori, so it is a geometric decomposition by itself; it is not a JSJ decomposition,
since the thickened torus is Seifert fibred and the torus can be left out. -/
theorem not_isJSJDecomposition_singleton_levelTorus_half :
    IsGeometricDecomposition {ThickenedTorus.levelTorus (1 / 2)} ∧
      ¬ IsJSJDecomposition {ThickenedTorus.levelTorus (1 / 2)} :=
  ⟨ThickenedTorus.isGeometricDecomposition_singleton_levelTorus_half, fun h =>
    singleton_ne_empty _ ((isJSJDecomposition_thickenedTorus_iff _).1 h)⟩

/-- Parallel tori: no family of level tori of the thickened torus is a JSJ decomposition, unless
it is empty. -/
theorem not_isJSJDecomposition_image_levelTorus {s : Set ℝ} (hs : s.Nonempty) :
    ¬ IsJSJDecomposition (ThickenedTorus.levelTorus '' s) := fun h =>
  (hs.image _).ne_empty ((isJSJDecomposition_thickenedTorus_iff _).1 h)

/-- An essential torus that is not a JSJ torus: the coordinate torus `S¹ × {1} × S¹` of the
3-torus is incompressible and not parallel to the boundary, and it is a geometric decomposition
by itself, but the 3-torus is Seifert fibred, so the torus is not a JSJ decomposition. -/
theorem not_isJSJDecomposition_singleton_torus3Coordinate :
    IsGeometricDecomposition {torus3Coordinate} ∧ ¬ IsBoundaryParallel torus3Coordinate ∧
      ¬ IsJSJDecomposition {torus3Coordinate} :=
  ⟨isGeometricDecomposition_singleton_torus3Coordinate.1,
    isGeometricDecomposition_singleton_torus3Coordinate.2, fun h =>
    singleton_ne_empty _ ((isJSJDecomposition_torus3_iff _).1 h)⟩

/-- A compressible torus: the torus of radius `1 / 2` in the solid torus is not a JSJ
decomposition, and no JSJ decomposition of any space has a torus that fails the loop condition
of incompressibility. -/
theorem not_isJSJDecomposition_of_not_isLoopIncompressible :
    ¬ IsJSJDecomposition {solidTorusInnerTorus} ∧
      ∀ {M : Type} [TopologicalSpace M] {𝒯 : Set (Set M)} {T : Set M}, T ∈ 𝒯 →
        ¬ IsLoopIncompressible T → ¬ IsJSJDecomposition 𝒯 :=
  ⟨fun h => not_isGeometricDecomposition_innerTorus h.1, fun hT hloop h =>
    not_isGeometricDecomposition_of_not_isLoopIncompressible hT hloop h.1⟩

/-- A hyperbolic piece next to a torus that is not a JSJ torus: there are a connected Hausdorff
space `M` and a torus `T` in `M` such that `T` alone is a geometric decomposition of `M` and a
piece whose closure contains `T` has no Seifert fibration, but `{T}` is not a JSJ decomposition:
the JSJ decomposition of `M` is empty. The space is a cusped hyperbolic orbit space of finite
volume with a boundary plane, and `T` is a horotorus of a cusp. -/
theorem exists_isGeometricDecomposition_singleton_not_isJSJDecomposition :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : Set M), T2Space M ∧ ConnectedSpace M ∧
      IsGeometricDecomposition {T} ∧ ¬ IsJSJDecomposition {T} ∧
      IsJSJDecomposition (∅ : Set (Set M)) ∧
      ∃ x ∉ T, IsEmpty (SeifertFibration (connectedComponentIn Tᶜ x)) ∧
        T ⊆ closure (connectedComponentIn Tᶜ x) := by
  obtain ⟨M, _, T, h1, h2, h3, h4, h5⟩ :=
    exists_isGeometricDecomposition_singleton_not_seifertFibration
  refine ⟨M, inferInstance, T, h1, h2, h3, fun h => h4 (isJSJDecomposition_iff_minimal.1 h), ?_,
    h5⟩
  by_contra hempty
  exact h4 (isJSJDecomposition_iff_minimal.1 ((isJSJDecomposition_singleton_iff T).2
    ⟨h3, fun h => hempty (isJSJDecomposition_empty_iff.2 h)⟩))

/-- A space that is not geometric and has no torus: a one-point space has no JSJ decomposition,
and neither has the disjoint union of the 3-torus and a point. -/
theorem not_isJSJDecomposition_unit :
    (∀ 𝒯 : Set (Set Unit), ¬ IsJSJDecomposition 𝒯) ∧
      ∀ 𝒯 : Set (Set (((Circle × Circle) × Circle) ⊕ Unit)), ¬ IsJSJDecomposition 𝒯 :=
  ⟨fun 𝒯 h => not_isGeometricDecomposition_unit 𝒯 h.1,
    fun 𝒯 h => not_isGeometricDecomposition_torus3_sum_unit 𝒯 h.1⟩

/-- Finite volume: the empty family is not a JSJ decomposition of the closed half-space of
`ℝ³`, whose interior, hyperbolic 3-space, has infinite volume. -/
theorem not_isJSJDecomposition_empty_halfSpace :
    ¬ IsJSJDecomposition (∅ : Set (Set (EuclideanHalfSpace 3))) := fun h =>
  not_isGeometricDecomposition_empty_halfSpace.1 h.1

end NonExamples

section TorusBundle

open Manifold

/-- The reflection `(a, b) ↦ (a, b⁻¹)` of the torus is an involution. -/
theorem reflection_pow_two : TorusOverHalfSpace.reflection.toHomeomorph ^ 2 = 1 := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ := TorusOverHalfSpace.ofProd.surjective x
  change TorusOverHalfSpace.reflection (TorusOverHalfSpace.reflection (TorusOverHalfSpace.mk a b)) =
    TorusOverHalfSpace.mk a b
  rw [TorusOverHalfSpace.reflection_mk, TorusOverHalfSpace.reflection_mk, inv_inv]

/-- The torus bundle of the reflection, which is compact, carries no complete hyperbolic
structure: the closed orbits of its translation flow are central in its fundamental group. -/
theorem isEmpty_completeStructure_reflectionTorusBundle :
    IsEmpty (Hyperbolic.CompleteStructure ReflectionTorusBundle) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨z, hz1, hzc⟩ := ReflectionTorusBundle.isPresentation_proj.exists_ne_one_forall_mul_comm
    two_ne_zero reflection_pow_two (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos))
  obtain ⟨w, hw, hw1, hwc⟩ := S.exists_mem_ne_one_forall_mul_comm
    (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) hz1 hzc
  exact S.volume_lt_top_of_compactSpace.ne (S.volume_eq_top_of_central w hw hw1 hwc)

/-- The torus bundle of the reflection is not geometric: the empty family is not a geometric
decomposition of it. -/
theorem not_isGeometricDecomposition_empty_reflectionTorusBundle :
    ¬ IsGeometricDecomposition (∅ : Set (Set ReflectionTorusBundle)) := by
  intro h
  have := ReflectionTorusBundle.connectedSpace
  rcases isGeometricDecomposition_empty_iff.1 h
    (ReflectionTorusBundle.proj (TorusOverHalfSpace.mk 1 1, 0)) with ⟨⟨S⟩⟩ | ⟨S, -⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ] at S
    exact SeifertFibredSanity.isEmpty_seifertFibration_reflectionTorusBundle.2.2.2.2.false
      (S.map (Homeomorph.Set.univ _))
  · rw [PreconnectedSpace.connectedComponent_eq_univ, ReflectionTorusBundle.topBoundary_eq_empty,
      sdiff_empty] at S
    exact isEmpty_completeStructure_reflectionTorusBundle.false
      (S.transport (Homeomorph.Set.univ _).symm)

/-- A JSJ decomposition with a torus. The torus bundle over the circle with monodromy the
reflection `(a, b) ↦ (a, b⁻¹)`, the product of the Klein bottle and the circle, is a closed
3-manifold that is not orientable, so it lies outside the setting of the source; it carries no
Seifert fibration, a Seifert fibred space being orientable here, and no complete hyperbolic
structure. Its fibre torus is incompressible and cuts it into one piece, an open thickened
torus, which is Seifert fibred. So the fibre alone is a JSJ decomposition of the bundle. -/
theorem isJSJDecomposition_singleton_fibre :
    IsJSJDecomposition {ReflectionTorusBundle.fibre} ∧
      IsEmpty (SeifertFibration ReflectionTorusBundle) ∧
      IsEmpty (Hyperbolic.CompleteStructure ReflectionTorusBundle) ∧
      ∀ x ∉ ReflectionTorusBundle.fibre,
        Nonempty (SeifertFibration (connectedComponentIn ReflectionTorusBundle.fibreᶜ x)) :=
  ⟨(isJSJDecomposition_singleton_iff _).2
      ⟨MappingTorusFibre.isGeometricDecomposition_singleton
        ReflectionTorusBundle.isPresentation_proj ReflectionTorusBundle.isTopologicalManifold
        ReflectionTorusBundle.topBoundary_eq_empty,
      not_isGeometricDecomposition_empty_reflectionTorusBundle⟩,
    SeifertFibredSanity.isEmpty_seifertFibration_reflectionTorusBundle.2.2.2.2,
    isEmpty_completeStructure_reflectionTorusBundle,
    fun _ hx => MappingTorusFibre.nonempty_seifertFibration_connectedComponentIn_compl
      ReflectionTorusBundle.isPresentation_proj hx⟩

/-- The JSJ decomposition is unique up to isotopy only: the fibre of the torus bundle of the
reflection over the point `1 / 2` of the base circle is another JSJ decomposition of the bundle,
different from the fibre over the base point. -/
theorem isJSJDecomposition_singleton_fibre_half :
    IsJSJDecomposition {range fun x : TorusOverHalfSpace => ReflectionTorusBundle.proj (x, 1 / 2)} ∧
      (range fun x : TorusOverHalfSpace => ReflectionTorusBundle.proj (x, 1 / 2)) ≠
        ReflectionTorusBundle.fibre := by
  have h := MappingTorusFibre.isGeometricDecomposition_singleton
    (ReflectionTorusBundle.isPresentation_proj.translate (1 / 2))
    ReflectionTorusBundle.isTopologicalManifold ReflectionTorusBundle.topBoundary_eq_empty
  simp only [zero_add] at h
  refine ⟨(isJSJDecomposition_singleton_iff _).2
    ⟨h, not_isGeometricDecomposition_empty_reflectionTorusBundle⟩, fun heq => ?_⟩
  have h1 : ReflectionTorusBundle.proj (TorusOverHalfSpace.mk 1 1, 1 / 2) ∈
      ReflectionTorusBundle.fibre := heq ▸ mem_range_self (TorusOverHalfSpace.mk 1 1)
  obtain ⟨n, hn⟩ := ReflectionTorusBundle.proj_mem_fibre_iff.1 h1
  have h2 : (1 : ℝ) = 2 * n := by
    have : (1 / 2 : ℝ) = n := hn
    linarith
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- Uniqueness holds up to isotopy, not on the nose: there is a compact connected Hausdorff
space with two different JSJ decompositions, each of them a single torus. -/
theorem exists_isJSJDecomposition_singleton_ne :
    ∃ (M : Type) (_ : TopologicalSpace M) (T T' : Set M), CompactSpace M ∧ T2Space M ∧
      ConnectedSpace M ∧ T ≠ T' ∧ IsJSJDecomposition {T} ∧ IsJSJDecomposition {T'} :=
  ⟨ReflectionTorusBundle, inferInstance, _, _, ReflectionTorusBundle.compactSpace,
    ReflectionTorusBundle.t2Space, ReflectionTorusBundle.connectedSpace,
    isJSJDecomposition_singleton_fibre_half.2, isJSJDecomposition_singleton_fibre_half.1,
    isJSJDecomposition_singleton_fibre.1⟩

end TorusBundle

section HyperbolicPiece

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- A JSJ decomposition with a hyperbolic piece next to a cut torus: there is a connected
3-manifold `M` with a torus `T` that is by itself a JSJ decomposition, such that one component
of the complement of `T` has `T` in its closure, is not Seifert fibred and has a complete
hyperbolic structure of finite volume off the boundary of `M`. The space is the orbit space of
the congruence subgroup of level `2 + i` of the Picard group with a boundary plane in one cusp,
glued along another cusp to the product of the circle and a plane with three punctures; it is
not compact, and it is neither Seifert fibred nor hyperbolic, so `T` is needed. -/
theorem exists_isJSJDecomposition_singleton_hyperbolic_piece :
    ∃ (M : Type) (_ : TopologicalSpace M) (T : Set M), TopManifold.IsTopologicalManifold 3 M ∧
      ConnectedSpace M ∧ IsJSJDecomposition {T} ∧
      ∃ x ∉ T, IsEmpty (SeifertFibration (connectedComponentIn Tᶜ x)) ∧
        T ⊆ closure (connectedComponentIn Tᶜ x) ∧
        ∃ S : CompleteStructure ↥(connectedComponentIn Tᶜ x \ TopManifold.boundary 3 M),
          S.volume < ⊤ := by
  obtain ⟨G, g, hG, hg, hdisj⟩ := Picard.exists_isClosedEmbedding_isCuspHoroball_disjoint
  have hS : picardModel.volume < ⊤ :=
    lt_of_le_of_lt (picardModel.volume_le_of_covers Picard.measurableSet_coverSet
      Picard.exists_mem_isomGamma_mem_coverSet) Picard.volume_coverSet_lt_top
  have := picardModel.t2Space
  obtain ⟨M, _, T, hM, hc, hT, hts, hinc, hpieces, hSF, hhyp, x, hx, hxSF, hxT⟩ :=
    exists_torus_hyperbolic_seifert picardModel hS hG hg hdisj
  have h1 : IsGeometricDecomposition ({T} : Set (Set M)) := by
    refine ⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_, fun y hy => ?_⟩
    · rintro _ rfl
      exact ⟨hT, hts, hinc⟩
    · rw [sUnion_singleton] at hy ⊢
      exact (hpieces y hy).imp id fun ⟨S, hS⟩ => ⟨S, Or.inl hS⟩
  refine ⟨M, inferInstance, T, hM, hc, (isJSJDecomposition_singleton_iff T).2 ⟨h1, fun h => ?_⟩,
    x, hx, hxSF, hxT, (hpieces x hx).resolve_left fun ⟨F⟩ => hxSF.false F⟩
  rcases isGeometricDecomposition_empty_iff.1 h x with ⟨⟨F⟩⟩ | ⟨S, -⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ] at F
    exact hSF.false (F.map (Homeomorph.Set.univ _))
  · rw [PreconnectedSpace.connectedComponent_eq_univ, ← compl_eq_univ_sdiff] at S
    exact hhyp.false S

end HyperbolicPiece

end Manifold3
