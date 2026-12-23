/-
Tests for the volume of the torus decomposition of a 3-manifold.
-/
import Canon.Manifold3.GeometricVolume
import Canon.Manifold3.GeometricDecomposition.Sanity
import Canon.Hyperbolic.Volume.Sanity
import Canon.Lemmas.Manifold3.BoundaryPlane
import Canon.Lemmas.Manifold3.BoundaryPlaneKnot
import Canon.Lemmas.Manifold3.EmptyFamily
import Canon.Lemmas.Manifold3.HyperbolicPieces
import Canon.Lemmas.Manifold3.SeifertProduct
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Kirby.HopfNoFiniteVolume
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.HyperbolicLinkPieces
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.TorusKnotComplement
import Canon.Lemmas.Knot.TorusKnotNoFiniteVolume
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.FigureEight
import Canon.Knot.Hyperbolic.Sanity
import Canon.Hyperbolic.Lobachevsky
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Manifold3.jsjVolume`

* Hyperbolic manifolds: a space that carries a complete hyperbolic structure of finite volume is
  its own hyperbolic piece, and its volume is its hyperbolic volume `Hyperbolic.volume`; for a
  connected space with boundary whose interior carries such a structure it is the hyperbolic
  volume of the interior. The volume is at most the volume of every complete hyperbolic structure
  on the space.
* Values with nothing assumed, for a link of the source in the 3-sphere: the complement of the
  Borromean rings has volume `16 Λ(π/4) = 7.327…`, for the Lobachevsky function `Λ`; the empty
  family is its only family of Jaco-Shalen-Johannson tori. This number is not the one divided by
  the volume `v₃` of the regular ideal tetrahedron, which is smaller than `7.23`. A second value:
  the orbit space of the group of the Whitehead link has volume `8 Λ(π/4) = 3.66…`.
* Manifolds without hyperbolic piece have volume zero: a connected Seifert fibred space without
  boundary points on which every complete hyperbolic structure has infinite volume. Examples:
  the 3-sphere, the complement of the unknot, of every torus knot `T(p, q)` and of every knot
  isotopic to a torus knot, and the complement of the Hopf link, the torus link `T(2, 2)`.
* Topological invariance: homeomorphic spaces have the same volume, and the volume of the
  complement is an isotopy invariant of links in the 3-sphere.
* The formula of the source: when the family of Jaco-Shalen-Johannson tori is unique up to a
  homeomorphism of the space, the infimum is the sum for that family; for a link complement in
  the 3-sphere, which has no boundary points, it is the sum of the hyperbolic volumes of the
  pieces that carry a complete hyperbolic structure of finite volume.
* A second reading: the hyperbolic pieces are the pieces that admit no Seifert fibration. On a
  space without boundary points the sum over those pieces is the same number, when no piece of a
  family of Jaco-Shalen-Johannson tori is both Seifert fibred and hyperbolic of finite volume.
* The examples of the source with a torus, from the decomposition that they rest on, which is a
  hypothesis here: a decomposition with one hyperbolic piece has the hyperbolic volume of that
  piece, as for a cable of the figure-eight knot, cut by one torus into a hyperbolic and a
  Seifert fibred piece. The complement of the figure-eight knot has volume `6 Λ(π/3)` if that is
  its hyperbolic volume.
* Manifolds with boundary: a complete hyperbolic manifold with a cusp is the interior of a
  connected Hausdorff space whose boundary is a plane, and the volume of that space is the
  hyperbolic volume of the manifold, the boundary points being left out. For the orbit space of
  the congruence subgroup of level `2 + i` of the Picard group this volume is neither zero nor
  infinite: it lies between `π / 32` and `56/3`. The same for a circle embedded in a Hausdorff
  3-manifold with boundary whose complement has that orbit space as its interior.
* Spaces outside the scope: a space with no geometric decomposition has volume `⊤`, for instance
  a one-point space; the empty space has volume zero.
-/

namespace Manifold3

universe u

open scoped ENNReal Manifold
open Metric

section General

variable {M : Type*} [TopologicalSpace M]

/-- A manifold with boundary whose interior is hyperbolic: a connected space whose interior, the
complement of its boundary, carries a complete hyperbolic structure of finite volume has the
hyperbolic volume of its interior as its volume. -/
theorem jsjVolume_eq_volume_compl_boundary [ConnectedSpace M]
    (hS : ∃ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 M)ᶜ, S.volume < ⊤) :
    jsjVolume M = Hyperbolic.volume ↥(TopManifold.boundary 3 M)ᶜ := by
  obtain ⟨S, hS⟩ := hS
  have hq : ∃ S' : Hyperbolic.CompleteStructure
      ↥((Set.univ : Set M) \ TopManifold.boundary 3 M), S'.volume < ⊤ :=
    ⟨S.transport (Homeomorph.setCongr
      (Set.compl_eq_univ_sdiff (TopManifold.boundary 3 M)).symm), by
        rwa [Hyperbolic.CompleteStructure.transport_volume]⟩
  unfold jsjVolume
  rw [iInf_minimal_eq_of_empty (isGeometricDecomposition_empty_of_hyperbolic_compl S hS),
    tsum_components_eq_of_connected
      (fun P => ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M),
        S.volume < ⊤)
      (fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M)) hq,
    volume_univ_diff]

/-- **Hyperbolic manifolds.** A space that carries a complete hyperbolic structure of finite
volume is its own hyperbolic piece: the empty family is its family of Jaco-Shalen-Johannson
tori, and its volume is its hyperbolic volume. -/
theorem jsjVolume_eq_volume_of_completeStructure (S : Hyperbolic.CompleteStructure M)
    (hS : S.volume < ⊤) : jsjVolume M = Hyperbolic.volume M := by
  unfold jsjVolume
  rw [iInf_minimal_tsum_eq_of_completeStructure S hS _
      (fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M))
      (exists_completeStructure_univ_diff_boundary S hS),
    volume_univ_diff_boundary S]

/-- The volume of a space that carries a complete hyperbolic structure is at most the volume of
that structure. -/
theorem jsjVolume_le_volume (S : Hyperbolic.CompleteStructure M) :
    jsjVolume M ≤ S.volume := by
  by_cases hS : S.volume < ⊤
  · rw [jsjVolume_eq_volume_of_completeStructure S hS]
    exact iInf_le _ S
  · rw [not_lt_top_iff.mp hS]
    exact le_top

/-- **No hyperbolic piece.** A connected, locally connected space without boundary points that
admits a Seifert fibration, and on which every complete hyperbolic structure has infinite volume,
has volume zero: the empty family is its family of Jaco-Shalen-Johannson tori, and its only
piece, the space itself, is not hyperbolic. -/
theorem jsjVolume_eq_zero_of_seifertFibration [ConnectedSpace M] [LocallyConnectedSpace M]
    (h : Nonempty (SeifertFibration M)) (hb : TopManifold.boundary 3 M = ∅)
    (hS : ∀ S : Hyperbolic.CompleteStructure M, S.volume = ⊤) : jsjVolume M = 0 := by
  unfold jsjVolume
  exact iInf_minimal_tsum_eq_zero_of_seifertFibration h
    (fun P => ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤)
    (fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M))
    (not_exists_completeStructure_univ_diff_of_boundary_eq_empty hb hS)

/-- A space with no geometric decomposition has volume `⊤`. -/
theorem jsjVolume_eq_top_of_forall_not
    (h : ∀ 𝒯 : Set (Set M), ¬ IsGeometricDecomposition 𝒯) :
    jsjVolume M = ⊤ :=
  iInf_minimal_eq_top h _

/-- A space with exactly one point, which is not a 3-manifold, has volume `⊤`. -/
theorem jsjVolume_eq_top_of_subsingleton [Subsingleton M] [Nonempty M] : jsjVolume M = ⊤ :=
  jsjVolume_eq_top_of_forall_not not_isGeometricDecomposition_of_subsingleton

/-- The empty space has volume zero: it has no piece. -/
theorem jsjVolume_eq_zero_of_isEmpty [IsEmpty M] : jsjVolume M = 0 := by
  unfold jsjVolume
  rw [iInf_minimal_eq_of_empty isGeometricDecomposition_empty_of_isEmpty]
  exact tsum_components_eq_zero
    (fun P => ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤)
    (fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M)) fun x => isEmptyElim x

/-- **A second reading: the pieces that admit no Seifert fibration.** On a space without boundary
points the volume is also the infimum, over the families of Jaco-Shalen-Johannson tori, of the
sums of the hyperbolic volumes of the pieces that admit no Seifert fibration, when no piece of
such a family is both Seifert fibred and hyperbolic of finite volume, as the theory of
3-manifolds says. -/
theorem jsjVolume_eq_iInf_tsum_isEmpty_seifertFibration (hb : TopManifold.boundary 3 M = ∅)
    (h : ∀ 𝒯 : Set (Set M), Minimal IsGeometricDecomposition 𝒯 → ∀ x ∉ ⋃₀ 𝒯,
      Nonempty (SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) →
        ∀ S : Hyperbolic.CompleteStructure
          ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M), S.volume = ⊤) :
    jsjVolume M =
      ⨅ (𝒯 : Set (Set M)) (_ : Minimal IsGeometricDecomposition 𝒯),
        ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
            IsEmpty (SeifertFibration P)},
          Hyperbolic.volume ↥(P.1 \ TopManifold.boundary 3 M) := by
  unfold jsjVolume
  refine iInf_congr fun 𝒯 => iInf_congr fun h𝒯 => ?_
  refine tsum_subtype_and_congr
    (r := fun P => ∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x)
    (q := fun P => ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M),
      S.volume < ⊤)
    (q' := fun P => IsEmpty (SeifertFibration ↥P))
    (f := fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M))
    (f' := fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M))
    (fun P hP => ?_) (fun P _ => rfl)
  obtain ⟨x, hx, rfl⟩ := hP
  constructor
  · rintro ⟨S, hS⟩
    refine not_nonempty_iff.1 fun hn => ?_
    rw [h 𝒯 h𝒯 x hx hn S] at hS
    exact lt_irrefl _ hS
  · intro hn
    rcases h𝒯.1.2.2.2 x hx with hsf | ⟨S, hS | ⟨-, y, hy, -⟩⟩
    · exact absurd hsf (not_nonempty_iff.2 hn)
    · exact ⟨S, hS⟩
    · rw [hb] at hy
      exact absurd hy (Set.notMem_empty y)

end General

section Homeomorph

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A homeomorphism carries a minimal geometric decomposition, a family of Jaco-Shalen-Johannson
tori, to a minimal geometric decomposition. -/
theorem minimal_isGeometricDecomposition_image (e : M ≃ₜ N) {𝒯 : Set (Set M)}
    (h : Minimal IsGeometricDecomposition 𝒯) :
    Minimal IsGeometricDecomposition ((fun T => e '' T) '' 𝒯) := by
  refine ⟨h.1.image_homeomorph e, fun 𝒮 h𝒮 hle => ?_⟩
  have h1 : IsGeometricDecomposition ((fun T => e.symm '' T) '' 𝒮) :=
    h𝒮.image_homeomorph e.symm
  have h2 : (fun T => e.symm '' T) '' 𝒮 ⊆ 𝒯 := by
    have h0 := Set.image_mono (f := fun T : Set N => e.symm '' T) hle
    rwa [image_symm_image_family] at h0
  have h4 := Set.image_mono (f := fun T : Set M => e '' T) (h.2 h1 h2)
  rwa [show (fun T : Set M => e '' T) '' ((fun T : Set N => e.symm '' T) '' 𝒮) = 𝒮 from
    image_symm_image_family e.symm 𝒮] at h4

/-- A homeomorphism carries the hyperbolic pieces to the hyperbolic pieces: the image of a subset
carries, off the boundary points, a complete hyperbolic structure of finite volume exactly when
the subset does. -/
theorem exists_completeStructure_image_diff_boundary_iff (e : M ≃ₜ N) (P : Set M) :
    (∃ S : Hyperbolic.CompleteStructure ↥(e '' P \ TopManifold.boundary 3 N), S.volume < ⊤) ↔
      ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤ := by
  rw [← Hyperbolic.volume_lt_top_iff, ← Hyperbolic.volume_lt_top_iff,
    volume_image_diff_boundary e P]

/-- The volume does not increase along a homeomorphism. -/
theorem jsjVolume_le_of_homeomorph (e : M ≃ₜ N) : jsjVolume N ≤ jsjVolume M := by
  unfold jsjVolume
  exact iInf_tsum_pieces_le_of_homeomorph e
    (q := fun P => ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M),
      S.volume < ⊤)
    (q' := fun Q => ∃ S : Hyperbolic.CompleteStructure ↥(Q \ TopManifold.boundary 3 N),
      S.volume < ⊤)
    (f := fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M))
    (f' := fun Q => Hyperbolic.volume ↥(Q \ TopManifold.boundary 3 N))
    (fun 𝒯 h𝒯 => minimal_isGeometricDecomposition_image e h𝒯)
    (exists_completeStructure_image_diff_boundary_iff e)
    (fun P => volume_image_diff_boundary e P)

/-- The volume is a topological invariant: homeomorphic spaces, such as the complements of two
knots that differ by a homeomorphism of the 3-sphere, have the same volume. -/
theorem jsjVolume_congr (e : M ≃ₜ N) : jsjVolume N = jsjVolume M :=
  le_antisymm (jsjVolume_le_of_homeomorph e) (jsjVolume_le_of_homeomorph e.symm)

/-- The infimum in the definition does not matter when the family of Jaco-Shalen-Johannson tori
is unique up to a homeomorphism of the space, as the decomposition theorem says it is, up to
isotopy, for the manifolds of the source: if every minimal geometric decomposition of `M` is the
image of the minimal geometric decomposition `𝒯` under a homeomorphism of `M` onto itself, then
the volume of `M` is the sum for `𝒯` of the hyperbolic volumes of the interiors of the
hyperbolic pieces. -/
theorem jsjVolume_eq_tsum_of_forall_exists_homeomorph {𝒯 : Set (Set M)}
    (h𝒯 : Minimal IsGeometricDecomposition 𝒯)
    (huniq : ∀ 𝒮 : Set (Set M), Minimal IsGeometricDecomposition 𝒮 →
      ∃ e : M ≃ₜ M, 𝒮 = (fun T => e '' T) '' 𝒯) :
    jsjVolume M =
      ∑' P : {P : Set M // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
          ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤},
        Hyperbolic.volume ↥(P.1 \ TopManifold.boundary 3 M) := by
  unfold jsjVolume
  refine le_antisymm (iInf₂_le 𝒯 h𝒯) (le_iInf₂ fun 𝒮 h𝒮 => ?_)
  obtain ⟨e, rfl⟩ := huniq 𝒮 h𝒮
  exact (tsum_pieces_image_of_iff e 𝒯
    (q := fun P => ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M),
      S.volume < ⊤)
    (q' := fun Q => ∃ S : Hyperbolic.CompleteStructure ↥(Q \ TopManifold.boundary 3 M),
      S.volume < ⊤)
    (f := fun P => Hyperbolic.volume ↥(P \ TopManifold.boundary 3 M))
    (f' := fun Q => Hyperbolic.volume ↥(Q \ TopManifold.boundary 3 M))
    (exists_completeStructure_image_diff_boundary_iff e)
    (fun P => volume_image_diff_boundary e P)).ge

/-- A decomposition with one hyperbolic piece, the pattern of the examples of the source: if the
family `𝒯` of Jaco-Shalen-Johannson tori of `M` is unique up to a homeomorphism of `M`, the
interior of the piece `H` cut off by `𝒯` carries a complete hyperbolic structure of finite
volume and the interior of no other piece does, then the volume of `M` is the hyperbolic volume
of the interior of `H`. -/
theorem jsjVolume_eq_volume_of_one_piece {𝒯 : Set (Set M)}
    (h𝒯 : Minimal IsGeometricDecomposition 𝒯)
    (huniq : ∀ 𝒮 : Set (Set M), Minimal IsGeometricDecomposition 𝒮 →
      ∃ e : M ≃ₜ M, 𝒮 = (fun T => e '' T) '' 𝒯)
    {H : Set M} (hH : ∃ x ∉ ⋃₀ 𝒯, H = connectedComponentIn (⋃₀ 𝒯)ᶜ x)
    (hHS : ∃ S : Hyperbolic.CompleteStructure ↥(H \ TopManifold.boundary 3 M), S.volume < ⊤)
    (hrest : ∀ x ∉ ⋃₀ 𝒯, connectedComponentIn (⋃₀ 𝒯)ᶜ x ≠ H →
      ∀ S : Hyperbolic.CompleteStructure
        ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 M), S.volume = ⊤) :
    jsjVolume M = Hyperbolic.volume ↥(H \ TopManifold.boundary 3 M) := by
  rw [jsjVolume_eq_tsum_of_forall_exists_homeomorph h𝒯 huniq]
  refine (tsum_eq_single (⟨H, hH, hHS⟩ : {P : Set M //
    (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
      ∃ S : Hyperbolic.CompleteStructure ↥(P \ TopManifold.boundary 3 M), S.volume < ⊤})
    fun P hP => ?_)
  obtain ⟨P, ⟨x, hx, rfl⟩, S, hS⟩ := P
  have hne : connectedComponentIn (⋃₀ 𝒯)ᶜ x ≠ H := fun h => hP (Subtype.ext h)
  rw [hrest x hx hne S] at hS
  exact absurd hS (lt_irrefl _)

end Homeomorph

section Examples

/-- The 3-sphere has volume zero: it is Seifert fibred and, being compact and simply connected,
it carries no complete hyperbolic structure. -/
theorem jsjVolume_sphere : jsjVolume (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = 0 :=
  iInf_minimal_tsum_eq_zero_of_homeomorph_sphere (Homeomorph.refl _)
    fun P => Hyperbolic.volume
      ↥(P \ TopManifold.boundary 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))

/-- A link complement in the 3-sphere has no boundary points. -/
theorem boundary_complement_sphere_eq_empty {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    TopManifold.boundary 3 ↥L.complement = ∅ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact TopManifold.boundary_eq_empty_of_chartedSpace

/-- The volume of the complement is an isotopy invariant of links in the 3-sphere: by isotopy
extension, isotopic links have homeomorphic complements. -/
theorem jsjVolume_complement_eq_of_isotopic {m : ℕ}
    {L L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.IsotopicB L') :
    jsjVolume ↥L'.complement = jsjVolume ↥L.complement := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
  have hset : φ '' (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      (L'.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    change φ '' L.carrierᶜ = L'.carrierᶜ
    rw [Set.image_compl_eq φ.bijective, hφ]
  exact jsjVolume_congr ((φ.image _).trans (Homeomorph.setCongr hset))

/-- **Hyperbolic links.** The volume of the complement of a hyperbolic link of the 3-sphere, one
whose complement carries a complete hyperbolic structure of finite volume, is the hyperbolic
volume of the complement. -/
theorem jsjVolume_complement_eq_volume_of_isHyperbolic {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.IsHyperbolic) :
    jsjVolume ↥L.complement = Hyperbolic.volume ↥L.complement := by
  obtain ⟨S, -, hS⟩ := h
  exact jsjVolume_eq_volume_of_completeStructure S hS

/-- **No hyperbolic piece, for links.** The complement of a link of the 3-sphere has volume zero
when it is connected and Seifert fibred and every complete hyperbolic structure on it has
infinite volume. -/
theorem jsjVolume_complement_eq_zero_of_seifertFibration {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    [ConnectedSpace ↥L.complement] (h : Nonempty (SeifertFibration ↥L.complement))
    (hS : ∀ S : Hyperbolic.CompleteStructure ↥L.complement, S.volume = ⊤) :
    jsjVolume ↥L.complement = 0 := by
  have := Knot.locallyConnectedSpace_opens_sphere L.complement
  exact jsjVolume_eq_zero_of_seifertFibration h (boundary_complement_sphere_eq_empty L) hS

/-- The complement of the unknot in the 3-sphere has volume zero: it is Seifert fibred, and its
fundamental group is cyclic, so that every complete hyperbolic structure on it has infinite
volume. -/
theorem jsjVolume_complement_unknot : jsjVolume ↥Knot.unknot.toSphere.complement = 0 :=
  have := Knot.Link.pathConnectedSpace_complement_knot Knot.unknot.toSphere
  jsjVolume_complement_eq_zero_of_seifertFibration _
    Knot.nonempty_seifertFibration_complement_unknot Knot.Link.volume_eq_top_toSphere_unknot

/-- The complement in the 3-sphere of the great circle `x₂ = x₃ = 0`, an unknot, has volume
zero. -/
theorem jsjVolume_compl_greatCircle :
    jsjVolume ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}ᶜ) = 0 := by
  have hset : (Knot.unknot.toSphere.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) 3 = 0}ᶜ := by
    change Knot.unknot.toSphere.carrierᶜ = _
    rw [Knot.OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
    rfl
  exact (jsjVolume_congr (Homeomorph.setCongr hset)).trans jsjVolume_complement_unknot

/-- **Torus knots.** The complement of every torus knot `T(p, q)` has volume zero: for `p` and
`q` non-zero it is Seifert fibred and the centre of its group is not trivial, so that every
complete hyperbolic structure on it has infinite volume; otherwise the knot is an unknot. -/
theorem jsjVolume_complement_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    jsjVolume ↥(Knot.torusKnot p q h).complement = 0 := by
  by_cases hd : p ∣ q ∨ q ∣ p
  · exact (jsjVolume_complement_eq_of_isotopic
      (Knot.torusKnot_isotopic_unknot_of_dvd p q h hd)).symm.trans jsjVolume_complement_unknot
  · have hp : p ≠ 0 := fun hp => hd (Or.inr (hp ▸ dvd_zero q))
    have hq : q ≠ 0 := fun hq => hd (Or.inl (hq ▸ dvd_zero p))
    have := Knot.Link.pathConnectedSpace_complement_knot (Knot.torusKnot p q h)
    exact jsjVolume_complement_eq_zero_of_seifertFibration _
      (Knot.nonempty_seifertFibration_complement_torusKnot p q h hp hq)
      (Knot.volume_eq_top_of_completeStructure_complement_torusKnot p q h)

/-- The complement of the trefoil `T(2, 3)` has volume zero. -/
theorem jsjVolume_complement_trefoil :
    jsjVolume ↥(Knot.torusKnot 2 3 (by decide)).complement = 0 :=
  jsjVolume_complement_torusKnot 2 3 _

/-- The complement of a knot of the 3-sphere that is isotopic to a torus knot has volume zero. -/
theorem jsjVolume_complement_eq_zero_of_isotopic_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : L.IsotopicB (Knot.torusKnot p q h)) : jsjVolume ↥L.complement = 0 :=
  (jsjVolume_complement_eq_of_isotopic hL).symm.trans (jsjVolume_complement_torusKnot p q h)

/-- A link with two components and no hyperbolic piece: the complement of the Hopf link, the
torus link `T(2, 2)`, has volume zero. It is the product of a torus and an open interval, which
is Seifert fibred, and its group is abelian, so that every complete hyperbolic structure on it
has infinite volume. -/
theorem jsjVolume_complement_complexHopf : jsjVolume ↥Kirby.complexHopf.complement = 0 :=
  have := Kirby.pathConnectedSpace_complement_complexHopf
  jsjVolume_complement_eq_zero_of_seifertFibration _
    Kirby.nonempty_seifertFibration_complement_complexHopf
    Kirby.volume_eq_top_of_completeStructure_complement_complexHopf

/-- **The value for the Borromean rings, with nothing assumed.** The complement of the Borromean
rings in the 3-sphere has volume `16 Λ(π/4)`, for the Lobachevsky function `Λ`: it carries a
complete hyperbolic structure of finite volume, so it is its own hyperbolic piece, and all
complete hyperbolic structures on it have volume `16 Λ(π/4)`. -/
theorem jsjVolume_complement_borromeanRings :
    jsjVolume ↥Knot.borromeanRings.complement =
      ENNReal.ofReal (16 * Hyperbolic.lobachevsky (Real.pi / 4)) := by
  rw [jsjVolume_complement_eq_volume_of_isHyperbolic Knot.Link.isHyperbolic_borromeanRings,
    Knot.volume_complement_borromeanRings]

/-- Numerically, the volume of the complement of the Borromean rings is `7.327…`: it is neither
zero nor infinite. -/
theorem lt_jsjVolume_complement_borromeanRings_and_lt :
    ENNReal.ofReal 7.326 < jsjVolume ↥Knot.borromeanRings.complement ∧
      jsjVolume ↥Knot.borromeanRings.complement < ENNReal.ofReal 7.332 := by
  obtain ⟨-, -, -, h1, h2⟩ := Knot.exists_completeStructure_complement_borromeanRings_volume_eq
  rw [jsjVolume_complement_borromeanRings]
  exact ⟨ENNReal.ofReal_lt_ofReal_iff'.2 ⟨h1, by linarith⟩,
    ENNReal.ofReal_lt_ofReal_iff'.2 ⟨h2, by norm_num⟩⟩

/-- The volume is not divided by the volume `v₃` of the regular ideal tetrahedron: for the
Borromean rings the quotient of `16 Λ(π/4)` by `v₃` is smaller than `7.23`, and the volume of
the complement is larger than `7.32`. -/
theorem jsjVolume_complement_borromeanRings_ne_div_v3 :
    jsjVolume ↥Knot.borromeanRings.complement ≠
      ENNReal.ofReal (16 * Hyperbolic.lobachevsky (Real.pi / 4) / Hyperbolic.v3) := by
  obtain ⟨-, -, -, h1, h2⟩ := Knot.exists_completeStructure_complement_borromeanRings_volume_eq
  have h3 := Hyperbolic.one_lt_v3
  have hpos : (0 : ℝ) < Hyperbolic.v3 := by linarith
  rw [jsjVolume_complement_borromeanRings]
  intro h
  have h4 := (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by positivity)).1 h
  rw [eq_div_iff hpos.ne'] at h4
  nlinarith

/-- The same value with the link written out: there is a link with three components in the
3-sphere, the unit sphere of `ℝ⁴`, whose complement has volume `16 Λ(π/4)`, a number between
`7.326` and `7.332`, and for which the empty family is the only family of Jaco-Shalen-Johannson
tori. With `h = -cos (2θ) / 3` and `r = √(1 - h²)`, its components are the closed curves
`(0, r cos θ, r sin θ, h)`, `(r sin θ, 0, r cos θ, h)` and `(r cos θ, r sin θ, 0, h)`, the
Borromean rings. -/
theorem exists_link_sphere_jsjVolume_complement_eq :
    ∃ L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (∀ θ : ℝ, (L 0 θ : EuclideanSpace ℝ (Fin 4)) =
        !₂[0, √(1 - (-Real.cos (2 * θ) / 3) ^ 2) * Real.cos θ,
          √(1 - (-Real.cos (2 * θ) / 3) ^ 2) * Real.sin θ, -Real.cos (2 * θ) / 3]) ∧
      (∀ θ : ℝ, (L 1 θ : EuclideanSpace ℝ (Fin 4)) =
        !₂[√(1 - (-Real.cos (2 * θ) / 3) ^ 2) * Real.sin θ, 0,
          √(1 - (-Real.cos (2 * θ) / 3) ^ 2) * Real.cos θ, -Real.cos (2 * θ) / 3]) ∧
      (∀ θ : ℝ, (L 2 θ : EuclideanSpace ℝ (Fin 4)) =
        !₂[√(1 - (-Real.cos (2 * θ) / 3) ^ 2) * Real.cos θ,
          √(1 - (-Real.cos (2 * θ) / 3) ^ 2) * Real.sin θ, 0, -Real.cos (2 * θ) / 3]) ∧
      (∀ 𝒯 : Set (Set ↥L.complement), Minimal IsGeometricDecomposition 𝒯 ↔ 𝒯 = ∅) ∧
      jsjVolume ↥L.complement = ENNReal.ofReal (16 * Hyperbolic.lobachevsky (Real.pi / 4)) ∧
      ENNReal.ofReal 7.326 < jsjVolume ↥L.complement ∧
      jsjVolume ↥L.complement < ENNReal.ofReal 7.332 :=
  ⟨Knot.borromeanRings, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    minimal_isGeometricDecomposition_complement_iff_of_isHyperbolic
      Knot.Link.isHyperbolic_borromeanRings,
    jsjVolume_complement_borromeanRings, lt_jsjVolume_complement_borromeanRings_and_lt.1,
    lt_jsjVolume_complement_borromeanRings_and_lt.2⟩

/-- **A second value with nothing assumed.** The orbit space of hyperbolic 3-space by the group
of the Whitehead link, generated by the Möbius transformations `z ↦ z + 1` and
`z ↦ z / ((-1 + i) z + 1)`, has volume `8 Λ(π/4) = 3.66…`: it is its own hyperbolic piece, and
all complete hyperbolic structures on it have this volume. -/
theorem jsjVolume_whitehead_group :
    jsjVolume (MulAction.orbitRel.Quotient Hyperbolic.Whitehead.group
        Hyperbolic.UpperHalfSpace) =
      ENNReal.ofReal (8 * Hyperbolic.lobachevsky (Real.pi / 4)) := by
  have h := Hyperbolic.volume_whitehead_group
  rw [jsjVolume_eq_volume_of_completeStructure Hyperbolic.Whitehead.model
    ((h.1 Hyperbolic.Whitehead.model).trans_lt ENNReal.ofReal_lt_top), h.2]

/-- The formula of the source for a link complement in the 3-sphere, which has no boundary
points: if the family `𝒯` of Jaco-Shalen-Johannson tori of the complement is unique up to a
homeomorphism of the complement, then the volume is the sum of the hyperbolic volumes of the
hyperbolic pieces cut off by `𝒯`, the pieces that carry a complete hyperbolic structure of
finite volume. -/
theorem jsjVolume_complement_eq_tsum {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    {𝒯 : Set (Set ↥L.complement)} (h𝒯 : Minimal IsGeometricDecomposition 𝒯)
    (huniq : ∀ 𝒮 : Set (Set ↥L.complement), Minimal IsGeometricDecomposition 𝒮 →
      ∃ e : ↥L.complement ≃ₜ ↥L.complement, 𝒮 = (fun T => e '' T) '' 𝒯) :
    jsjVolume ↥L.complement =
      ∑' P : {P : Set ↥L.complement // (∃ x ∉ ⋃₀ 𝒯, P = connectedComponentIn (⋃₀ 𝒯)ᶜ x) ∧
          ∃ S : Hyperbolic.CompleteStructure ↥P, S.volume < ⊤},
        Hyperbolic.volume ↥P.1 := by
  have hvol : ∀ P : Set ↥L.complement,
      Hyperbolic.volume ↥(P \ TopManifold.boundary 3 ↥L.complement) = Hyperbolic.volume ↥P :=
    fun P => by
      rw [boundary_complement_sphere_eq_empty L]
      exact Hyperbolic.CompleteStructure.iInf_volume_congr
        (Homeomorph.setCongr (Set.sdiff_empty (s := P)))
  rw [jsjVolume_eq_tsum_of_forall_exists_homeomorph h𝒯 huniq]
  exact tsum_subtype_and_congr
    (fun P _ => by
      rw [← Hyperbolic.volume_lt_top_iff, ← Hyperbolic.volume_lt_top_iff, hvol P])
    (fun P _ => hvol P)

/-- The pattern of the example of the source, the `(2, 1)`-cable of the figure-eight knot, for a
link of the 3-sphere: if the single torus `T` is the Jaco-Shalen-Johannson family of the
complement, unique up to a homeomorphism of the complement, and cuts it into the two pieces `H`
and `E`, of which `H` carries a complete hyperbolic structure of finite volume and `E`, a
Seifert fibred piece, carries none, then the volume of the complement is the hyperbolic volume
of `H`. -/
theorem jsjVolume_complement_eq_volume_of_two_pieces {m : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    {T H E : Set ↥L.complement}
    (hT : Minimal IsGeometricDecomposition ({T} : Set (Set ↥L.complement)))
    (huniq : ∀ 𝒮 : Set (Set ↥L.complement), Minimal IsGeometricDecomposition 𝒮 →
      ∃ e : ↥L.complement ≃ₜ ↥L.complement, 𝒮 = {e '' T})
    (hH : ∃ x ∉ T, H = connectedComponentIn Tᶜ x)
    (hHE : ∀ x ∉ T, connectedComponentIn Tᶜ x = H ∨ connectedComponentIn Tᶜ x = E)
    (hHS : ∃ S : Hyperbolic.CompleteStructure ↥H, S.volume < ⊤)
    (hE : ∀ S : Hyperbolic.CompleteStructure ↥E, S.volume = ⊤) :
    jsjVolume ↥L.complement = Hyperbolic.volume ↥H := by
  have hb := boundary_complement_sphere_eq_empty L
  have e : ∀ P : Set ↥L.complement,
      ↥(P \ TopManifold.boundary 3 ↥L.complement) ≃ₜ ↥P := fun P => by
    rw [hb]
    exact Homeomorph.setCongr (Set.sdiff_empty (s := P))
  have hU : ⋃₀ ({T} : Set (Set ↥L.complement)) = T := Set.sUnion_singleton T
  obtain ⟨S, hS⟩ := hHS
  rw [jsjVolume_eq_volume_of_one_piece (H := H) hT
    (fun 𝒮 h𝒮 => by
      obtain ⟨e, he⟩ := huniq 𝒮 h𝒮
      exact ⟨e, by rw [he, Set.image_singleton]⟩)
    (by rwa [hU])
    ⟨S.transport (e H), by rwa [Hyperbolic.CompleteStructure.transport_volume]⟩
    (fun x hx hne S' => by
      have hc : connectedComponentIn (⋃₀ ({T} : Set (Set ↥L.complement)))ᶜ x = E := by
        rw [hU] at hx hne ⊢
        exact (hHE x hx).resolve_left hne
      have h1 := hE ((S'.transport (e _).symm).transport (Homeomorph.setCongr hc.symm))
      rwa [Hyperbolic.CompleteStructure.transport_volume,
        Hyperbolic.CompleteStructure.transport_volume] at h1)]
  exact Hyperbolic.CompleteStructure.iInf_volume_congr (e H)

/-- The value of the source for the figure-eight knot, `6 Λ(π/3)`, from the theorem that it
rests on, which is a hypothesis here: if the hyperbolic volume of the complement of the
figure-eight knot is `6 Λ(π/3)`, then the volume of the complement is `6 Λ(π/3)`. -/
theorem jsjVolume_complement_figureEight
    (hvol : Hyperbolic.volume ↥Knot.figureEight.toSphere.complement =
      ENNReal.ofReal (6 * Hyperbolic.lobachevsky (Real.pi / 3))) :
    jsjVolume ↥Knot.figureEight.toSphere.complement =
      ENNReal.ofReal (6 * Hyperbolic.lobachevsky (Real.pi / 3)) := by
  obtain ⟨S, hS⟩ := Hyperbolic.volume_lt_top_iff.mp (hvol ▸ ENNReal.ofReal_lt_top)
  rw [jsjVolume_eq_volume_of_completeStructure S hS, hvol]

/-- A space with boundary and a hyperbolic interior. A complete hyperbolic manifold `X` of finite
volume with a cusp, a closed copy of `S¹ × S¹ × [1, ∞)`, is the complement of the boundary in a
connected Hausdorff space `M` whose boundary is a plane. This space needs no torus, and its
volume is the hyperbolic volume of `X`: the boundary points are left out of the piece. -/
theorem exists_jsjVolume_eq_volume_of_cusp {X : Type u} [TopologicalSpace X]
    (S : Hyperbolic.CompleteStructure X) (hS : S.volume < ⊤)
    {G : Circle × Circle × Set.Ici (1 : ℝ) → X} (hG : Topology.IsClosedEmbedding G) :
    ∃ (M : Type u) (_ : TopologicalSpace M), T2Space M ∧ ConnectedSpace M ∧
      Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ ℂ) ∧
      Nonempty (X ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) ∧
      IsGeometricDecomposition (∅ : Set (Set M)) ∧
      jsjVolume M = Hyperbolic.volume X := by
  have := S.t2Space
  obtain ⟨M, _, hT2, hconn, he, ⟨e⟩, -⟩ := exists_boundary_plane S hG
  have hS' : (S.transport e.symm).volume < ⊤ := by
    rwa [Hyperbolic.CompleteStructure.transport_volume]
  refine ⟨M, _, hT2, hconn, he, ⟨e⟩,
    isGeometricDecomposition_empty_of_hyperbolic_compl _ hS', ?_⟩
  rw [jsjVolume_eq_volume_compl_boundary ⟨_, hS'⟩]
  exact Hyperbolic.CompleteStructure.iInf_volume_congr e.symm

/-- A space with boundary and one hyperbolic piece of positive finite volume: the orbit space of
hyperbolic 3-space by the congruence subgroup of level `2 + i` of the Picard group is the
complement of the boundary in a connected Hausdorff space `M` whose boundary is a plane. This
space needs no torus, and its volume is the hyperbolic volume of the orbit space, which is
finite and at least `π / 32`: every complete hyperbolic structure on the orbit space has a cusp,
and a cusp has volume at least `π / 32`. -/
theorem exists_jsjVolume_eq_volume_picard :
    ∃ (M : Type) (_ : TopologicalSpace M), T2Space M ∧ ConnectedSpace M ∧
      Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ ℂ) ∧
      Nonempty (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma
        Hyperbolic.UpperHalfSpace ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) ∧
      IsGeometricDecomposition (∅ : Set (Set M)) ∧
      jsjVolume M = Hyperbolic.volume
        (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma Hyperbolic.UpperHalfSpace) ∧
      jsjVolume M < ⊤ ∧ ENNReal.ofReal (Real.pi / 32) ≤ jsjVolume M := by
  obtain ⟨G, hG, -⟩ := Hyperbolic.exists_isClosedEmbedding_cusp_picard
  have hfin : Hyperbolic.picardModel.volume < ⊤ :=
    lt_of_le_of_lt (Hyperbolic.picardModel.volume_le_of_covers
      Hyperbolic.Picard.measurableSet_coverSet Hyperbolic.Picard.exists_mem_isomGamma_mem_coverSet)
      Hyperbolic.Picard.volume_coverSet_lt_top
  obtain ⟨M, _, hT2, hconn, he, he', hdec, hvol⟩ :=
    exists_jsjVolume_eq_volume_of_cusp Hyperbolic.picardModel hfin hG
  exact ⟨M, _, hT2, hconn, he, he', hdec, hvol, hvol ▸ Hyperbolic.volume_picard_lt_top,
    hvol ▸ Hyperbolic.le_volume_picard⟩

/-- Numbers for the space with boundary: the volume of the space `M` whose interior is the orbit
space of the congruence subgroup of level `2 + i` of the Picard group lies between
`π / 32 = 0.098…` and `56/3 = 18.66…`, so that it is neither zero nor infinite. If, as
Mostow–Prasad rigidity says, all complete hyperbolic structures on the orbit space have the same
volume, then the volume of `M` is the volume of each of them, a number that is at least `15`. -/
theorem exists_jsjVolume_picard_le :
    ∃ (M : Type) (_ : TopologicalSpace M), T2Space M ∧ ConnectedSpace M ∧
      Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ ℂ) ∧
      Nonempty (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma
        Hyperbolic.UpperHalfSpace ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) ∧
      ENNReal.ofReal (Real.pi / 32) ≤ jsjVolume M ∧
      jsjVolume M ≤ ENNReal.ofReal (56 / 3) ∧
      ((∀ S S' : Hyperbolic.CompleteStructure
          (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma Hyperbolic.UpperHalfSpace),
          S.volume = S'.volume) →
        (∀ S : Hyperbolic.CompleteStructure
          (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma Hyperbolic.UpperHalfSpace),
          jsjVolume M = S.volume) ∧ ENNReal.ofReal 15 ≤ jsjVolume M) := by
  obtain ⟨M, _, hT2, hconn, he, he', -, hvol, -, hpos⟩ := exists_jsjVolume_eq_volume_picard
  refine ⟨M, _, hT2, hconn, he, he', hpos, ?_, fun h => ⟨fun S => ?_, ?_⟩⟩
  · rw [hvol]
    exact Hyperbolic.volume_picard_le
  · rw [hvol]
    exact Hyperbolic.volume_eq_of_forall_eq S fun S' => h S' S
  · rw [hvol]
    exact (Hyperbolic.le_volume_picard_and_volume_picard_le h).1

/-- The complement of an embedded circle, with boundary and a hyperbolic interior of positive
finite volume, with nothing assumed. There are a Hausdorff 3-manifold with boundary `N`, modelled
on the closed half-space, and a circle `c` embedded in `N` as a closed subset whose complement
has a plane as its boundary and the orbit space of the congruence subgroup of level `2 + i` of
the Picard group as the complement of its boundary: `N` is the orbit space with a boundary plane
attached in one cusp and another cusp closed by a circle, and `c` is this circle. The complement
of the circle needs no torus, and its volume is the hyperbolic volume of the orbit space, a
number between `π / 32` and `56/3`. -/
theorem exists_circle_jsjVolume_complement_eq_volume_picard :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanHalfSpace 3) N)
      (_ : T2Space N) (c : Circle → N), Topology.IsClosedEmbedding c ∧
      Nonempty (↥(TopManifold.boundary 3 ↥(Set.range c)ᶜ) ≃ₜ ℂ) ∧
      Nonempty (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma
        Hyperbolic.UpperHalfSpace ≃ₜ ↥(TopManifold.boundary 3 ↥(Set.range c)ᶜ)ᶜ) ∧
      IsGeometricDecomposition (∅ : Set (Set ↥(Set.range c)ᶜ)) ∧
      jsjVolume ↥(Set.range c)ᶜ = Hyperbolic.volume
        (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma Hyperbolic.UpperHalfSpace) ∧
      ENNReal.ofReal (Real.pi / 32) ≤ jsjVolume ↥(Set.range c)ᶜ ∧
      jsjVolume ↥(Set.range c)ᶜ ≤ ENNReal.ofReal (56 / 3) := by
  obtain ⟨N, tN, cN, hN, c, hc, hconn, ⟨e₁⟩, ⟨e₂⟩, -⟩ :=
    Hyperbolic.Picard.exists_circle_compl_boundary_plane
  have hfin : (Hyperbolic.picardModel.transport e₂.symm).volume < ⊤ := by
    rw [Hyperbolic.CompleteStructure.transport_volume]
    exact lt_of_le_of_lt (Hyperbolic.picardModel.volume_le_of_covers
      Hyperbolic.Picard.measurableSet_coverSet Hyperbolic.Picard.exists_mem_isomGamma_mem_coverSet)
      Hyperbolic.Picard.volume_coverSet_lt_top
  have hvol : jsjVolume ↥(Set.range c)ᶜ = Hyperbolic.volume
      (MulAction.orbitRel.Quotient Hyperbolic.Picard.isomGamma Hyperbolic.UpperHalfSpace) := by
    rw [jsjVolume_eq_volume_compl_boundary ⟨_, hfin⟩]
    exact Hyperbolic.CompleteStructure.iInf_volume_congr e₂.symm
  exact ⟨N, tN, cN, hN, c, hc, ⟨e₁⟩, ⟨e₂⟩,
    isGeometricDecomposition_empty_of_hyperbolic_compl _ hfin, hvol,
    hvol ▸ Hyperbolic.le_volume_picard, hvol ▸ Hyperbolic.volume_picard_le⟩

/-- A one-point space has volume `⊤`. -/
theorem jsjVolume_punit : jsjVolume PUnit = ⊤ :=
  jsjVolume_eq_top_of_subsingleton

end Examples

end Manifold3
