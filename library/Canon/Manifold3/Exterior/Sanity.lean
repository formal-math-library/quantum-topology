/-
Tests for exteriors of links in 3-manifolds.
-/
import Canon.Knot.CompactComplement.Sanity
import Canon.Knot.Exterior
import Canon.Lemmas.Manifold3.LinkTubeExterior
import Canon.Lemmas.Manifold3.SmoothTubeExterior
import Canon.Lemmas.TopManifold.Closed
import Canon.Manifold3.Exterior
import Canon.Manifold3.ToroidalBoundary.Sanity

/-!
# Tests for `Manifold3.IsExterior`

* examples: the solid torus is an exterior of the unknot of the 3-sphere
  (`isExterior_solidTorus`), a 3-manifold without the open tubes around disjoint circles is one
  (`isExterior_compl_openTubes`), and the 3-torus is an exterior of the empty link in itself
  (`isExterior_empty_threeTorus`);
* the empty link has no other exterior than the manifold (`isExterior_empty_iff`);
* links with the other notions: a compact complement of a link of the 3-sphere is an exterior
  (`isExterior_of_isCompactComplement`), and the exteriors of a knot of the 3-sphere are, up to
  homeomorphism, those of `Knot.IsExterior` (`isExterior_iff_exists_knotIsExterior`);
* non-examples: the complement of a link is no exterior of it (`not_isExterior_compl`), neither is
  the ball (`not_isExterior_closedBall`), nor euclidean space in a compact manifold
  (`not_isExterior_euclideanSpace`), nor is any compact space in a manifold that is not compact
  (`not_isExterior_of_noncompact`); a point and a set with interior are no links
  (`not_isExterior_singleton`, `not_isExterior_of_interior_nonempty`), and a point is no manifold
  to have links (`not_isExterior_empty_unit`);
* properties: the exterior of a link in a closed manifold is compact with one torus for each
  component as boundary (`IsExterior.nonempty_homeomorph_boundary`,
  `IsExterior.nonempty_homeomorph_component`), its interior is the complement of the link
  (`IsExterior.nonempty_interiors_homeomorph`), and being an exterior is invariant under
  homeomorphisms (`IsExterior.of_homeomorph`).
-/

namespace Manifold3

open Metric Set TopManifold Topology
open scoped Manifold

/-- **Example.**  The solid torus is an exterior of the unknot in the 3-sphere. -/
theorem isExterior_solidTorus :
    IsExterior Knot.SphereTube.greatCircle.carrier (closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨ν, hν, hcore, htube⟩ := exists_openTube_greatCircle
  refine ⟨(isClosedManifold_iff_isTopologicalManifold.1 (isClosedManifold_sphere 3)).1,
    1, ν, hν, hcore, ?_⟩
  rw [htube]
  exact Knot.CompactComplementSanity.nonempty_homeomorph_of_isCompactComplement_greatCircle
    (Knot.CompactComplementSanity.isCompactComplement_exterior (Knot.SphereTube.tube 0))

/-- **Example.**  The 3-torus is an exterior of the empty link in itself. -/
theorem isExterior_empty_threeTorus :
    IsExterior (∅ : Set ((Circle × Circle) × Circle)) ((Circle × Circle) × Circle) :=
  ⟨isTopologicalManifold_threeTorus, 0, fun p => p.1.elim0, .of_isEmpty _, image_eq_empty.2
    (eq_empty_of_isEmpty _), ⟨(Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by
      rw [eq_empty_of_isEmpty {p : Fin 0 × (Circle × ℂ) | ‖p.2.2‖ < 1}]
      simp))⟩⟩

/-- **The construction of the sources.**  A 3-manifold without the open tubes around the cores of
disjoint open solid tori is an exterior of the link that the cores form. -/
theorem isExterior_compl_openTubes {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
    {ν : Fin n × (Circle × ℂ) → N} (hν : IsOpenEmbedding ν) :
    IsExterior (ν '' {p | p.2.2 = 0}) ↥(ν '' {p | ‖p.2.2‖ < 1})ᶜ :=
  LinkTube.isExterior_compl_tubes hν

variable {N : Type} [TopologicalSpace N] {L : Set N} {M M' : Type} [TopologicalSpace M]
  [TopologicalSpace M']

/-- The empty link has the manifold as its only exterior. -/
theorem isExterior_empty_iff (hN : IsTopologicalManifold 3 N) :
    IsExterior (∅ : Set N) M ↔ Nonempty (M ≃ₜ N) := by
  constructor
  · intro h
    obtain ⟨n, ν, -, hcore, ⟨e⟩⟩ := h.exists_tubes
    have : IsEmpty (Fin n × (Circle × ℂ)) := by
      refine ⟨fun p => ?_⟩
      have := (hcore ▸ mem_image_of_mem ν (show (p.1, (p.2.1, (0 : ℂ))) ∈
        {q : Fin n × (Circle × ℂ) | q.2.2 = 0} from rfl) :)
      exact (this : ν _ ∈ (∅ : Set N))
    refine ⟨(e.trans (Homeomorph.setCongr ?_)).trans (Homeomorph.Set.univ N)⟩
    rw [eq_empty_of_isEmpty {p : Fin n × (Circle × ℂ) | ‖p.2.2‖ < 1}]
    simp
  · rintro ⟨e⟩
    refine ⟨hN, 0, fun p => p.1.elim0, .of_isEmpty _, image_eq_empty.2 (eq_empty_of_isEmpty _),
      ⟨e.trans ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr ?_))⟩⟩
    rw [eq_empty_of_isEmpty {p : Fin 0 × (Circle × ℂ) | ‖p.2.2‖ < 1}]
    simp

/-- **Non-example.**  A point is no manifold to have exteriors. -/
theorem not_isExterior_empty_unit : ¬ IsExterior (∅ : Set Unit) Unit :=
  fun h => not_isTopologicalManifold_of_discreteTopology h.isTopologicalManifold_ambient

/-- A link is no open set unless it is empty. -/
theorem IsExterior.interior_eq_empty (h : IsExterior L M) : interior L = ∅ := by
  obtain ⟨n, ν, hν, rfl, -⟩ := h.exists_tubes
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨⟨i, u, w⟩, hw, rfl⟩ := interior_subset hy
  obtain rfl : w = 0 := hw
  have hopen : IsOpen ((fun z : ℂ => ν (i, u, z)) ⁻¹' interior (ν '' {p | p.2.2 = 0})) :=
    isOpen_interior.preimage (hν.continuous.comp (by fun_prop))
  have hsub : (fun z : ℂ => ν (i, u, z)) ⁻¹' interior (ν '' {p | p.2.2 = 0}) = {0} := by
    refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2 hy)
    obtain ⟨p, hp, hpe⟩ := interior_subset hz
    rw [hν.injective hpe] at hp
    exact hp
  rw [hsub] at hopen
  exact not_isOpen_singleton _ hopen

/-- **Non-example.**  A set with interior, such as a thickened link, is no link. -/
theorem not_isExterior_of_interior_nonempty (hL : (interior L).Nonempty) :
    ¬ IsExterior L M :=
  fun h => hL.ne_empty h.interior_eq_empty

/-- **Non-example.**  A point is no link. -/
theorem not_isExterior_singleton (x : N) : ¬ IsExterior ({x} : Set N) M := by
  intro h
  obtain ⟨n, ⟨e⟩⟩ := h.exists_link_homeomorph
  have h1 := e.symm.injective.subsingleton
  let i : Fin n := (e ⟨x, rfl⟩).1
  have h2 := congrArg (fun p : Fin n × Circle => (p.2 : ℂ))
    (Subsingleton.elim (i, (1 : Circle)) (i, Circle.exp Real.pi))
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- **Non-example.**  In a compact connected manifold the complement of a link is no exterior of
it, as it is not compact. -/
theorem not_isExterior_compl [T2Space N] [CompactSpace N] (hL : L.Nonempty) :
    ¬ IsExterior L ↥Lᶜ := by
  intro h
  have := h.compactSpace
  have hopen : IsOpen L :=
    isClosed_compl_iff.1 (isCompact_iff_compactSpace.2 this).isClosed
  exact hL.ne_empty (hopen.interior_eq ▸ h.interior_eq_empty)

/-- **Non-example.**  The closed ball is an exterior of no link in a closed manifold: its boundary
is a sphere. -/
theorem not_isExterior_closedBall (hN : IsClosedManifold 3 N) :
    ¬ IsExterior L (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  fun h => not_hasToroidalBoundary_closedBall (h.hasToroidalBoundary hN)

/-- **Non-example.**  Euclidean space is an exterior of no link in a compact manifold. -/
theorem not_isExterior_euclideanSpace [CompactSpace N] :
    ¬ IsExterior L (EuclideanSpace ℝ (Fin 3)) := fun h =>
  have := h.compactSpace
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) isCompact_univ

/-- **Non-example.**  In a manifold that is not compact no link has a compact exterior, as the
closed tubes around it are compact. -/
theorem not_isExterior_of_noncompact [T2Space N] [NoncompactSpace N] [CompactSpace M] :
    ¬ IsExterior L M := by
  intro h
  obtain ⟨n, ν, hν, -, ⟨e⟩⟩ := h.exists_tubes
  have := e.compactSpace
  have hK : IsCompact (ν '' {p | ‖p.2.2‖ < 1})ᶜ := isCompact_iff_compactSpace.2 this
  have hT : IsCompact (ν '' ((univ : Set (Fin n)) ×ˢ ((univ : Set Circle) ×ˢ
      closedBall (0 : ℂ) 1))) :=
    (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall 0 1))).image hν.continuous
  refine noncompact_univ N ((hK.union hT).of_isClosed_subset isClosed_univ fun y _ => ?_)
  by_cases hy : y ∈ ν '' {p | ‖p.2.2‖ < 1}
  · obtain ⟨p, hp, rfl⟩ := hy
    exact Or.inr ⟨p, ⟨trivial, trivial, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, rfl⟩
  · exact Or.inl hy

/-- A space homeomorphic to an exterior is an exterior. -/
theorem IsExterior.of_homeomorph (h : IsExterior L M) (e : M ≃ₜ M') : IsExterior L M' := by
  obtain ⟨n, ν, hν, hcore, ⟨f⟩⟩ := h.exists_tubes
  exact ⟨h.isTopologicalManifold_ambient, n, ν, hν, hcore, ⟨e.symm.trans f⟩⟩

/-- The boundary of an exterior in a closed manifold is one torus for each component. -/
theorem IsExterior.nonempty_homeomorph_boundary (hN : IsClosedManifold 3 N)
    (h : IsExterior L M) : ∃ n : ℕ, Nonempty (↥L ≃ₜ Fin n × Circle) ∧
      Nonempty (↥(TopManifold.boundary 3 M) ≃ₜ Fin n × (Circle × Circle)) := by
  let := hN.chartedSpace
  have := hN.t2Space
  obtain ⟨n, ν, hν, rfl, ⟨e⟩⟩ := h.exists_tubes
  obtain ⟨f⟩ := LinkTube.nonempty_homeomorph_boundary_compl_tubes hν
  refine ⟨n, ⟨(hν.isEmbedding.homeomorphImage _).symm.trans
    { toFun := fun p => (p.1.1, p.1.2.1)
      invFun := fun p => ⟨(p.1, (p.2, 0)), rfl⟩
      left_inv := fun ⟨⟨i, u, w⟩, hw⟩ => Subtype.ext (Prod.ext rfl (Prod.ext rfl (Eq.symm hw)))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }⟩, ⟨?_⟩⟩
  exact ((e.image (TopManifold.boundary 3 M)).trans
    (Homeomorph.setCongr (TopManifold.image_boundary e))).trans f

/-- Every boundary component of an exterior is a torus. -/
theorem IsExterior.nonempty_homeomorph_component (hN : IsClosedManifold 3 N) (h : IsExterior L M)
    {x : M} (hx : x ∈ TopManifold.boundary 3 M) :
    Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) x) ≃ₜ Circle × Circle) :=
  (h.hasToroidalBoundary hN).nonempty_homeomorph_component hx

/-- Two exteriors of the same link in a closed manifold have homeomorphic interiors. -/
theorem IsExterior.nonempty_interiors_homeomorph (hN : IsClosedManifold 3 N)
    (h : IsExterior L M) (h' : IsExterior L M') :
    Nonempty (↥(TopManifold.boundary 3 M)ᶜ ≃ₜ ↥(TopManifold.boundary 3 M')ᶜ) :=
  let ⟨e⟩ := h.nonempty_interior_homeomorph hN
  let ⟨e'⟩ := h'.nonempty_interior_homeomorph hN
  ⟨e.trans e'.symm⟩

/-- **Link with `Knot.Link.IsCompactComplement`.**  Every compact complement of a link of the
3-sphere is an exterior of it. -/
theorem isExterior_of_isCompactComplement {n : ℕ}
    {K : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : K.IsCompactComplement X) :
    IsExterior K.carrier X := by
  obtain ⟨T, rfl⟩ := h
  obtain ⟨ν, hν, hcore, htube⟩ := exists_openTubes_of_tube T
  refine ⟨(isClosedManifold_iff_isTopologicalManifold.1 (isClosedManifold_sphere 3)).1,
    n, ν, hν, hcore, ?_⟩
  rw [htube]
  exact ⟨Homeomorph.refl _⟩

/-- **Link with `Knot.IsExterior`.**  The exteriors of a knot of the 3-sphere are, up to
homeomorphism, the complements of open tubular neighbourhoods of it. -/
theorem isExterior_iff_exists_knotIsExterior
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : Nonempty (↥K ≃ₜ Circle)) :
    IsExterior K M ↔ ∃ E, Knot.IsExterior K E ∧ Nonempty (M ≃ₜ E) := by
  constructor
  · intro h
    obtain ⟨n, ν, hν, hcore, ⟨e⟩⟩ := h.exists_tubes
    obtain ⟨f⟩ := hK
    have : ConnectedSpace ↥K := f.symm.surjective.connectedSpace f.symm.continuous
    have hne : ∀ i j : Fin n, i = j := by
      let g₀ : Fin n × Circle ≃ₜ {p : Fin n × (Circle × ℂ) | p.2.2 = 0} :=
        { toFun := fun p => ⟨(p.1, (p.2, 0)), rfl⟩
          invFun := fun p => (p.1.1, p.1.2.1)
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨i, u, w⟩, hw⟩ =>
            Subtype.ext (Prod.ext rfl (Prod.ext rfl (Eq.symm hw)))
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      let g : Fin n × Circle ≃ₜ ↥K :=
        g₀.trans ((hν.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hcore))
      intro i j
      have := g.symm.surjective.connectedSpace g.symm.continuous
      have hc : IsPreconnected (univ : Set (Fin n)) := by
        have := isPreconnected_univ.image (Prod.fst : Fin n × Circle → Fin n)
          continuous_fst.continuousOn
        rwa [image_univ, range_eq_univ.2 fun a => ⟨(a, 1), rfl⟩] at this
      exact hc.subsingleton trivial trivial
    obtain ⟨⟨x, hx⟩⟩ : Nonempty ↥K := ⟨f.symm 1⟩
    obtain ⟨⟨i₀, p₀⟩, -, -⟩ := hcore.symm ▸ hx
    refine ⟨(ν '' {p | ‖p.2.2‖ < 1})ᶜ, ⟨fun p => ν (i₀, p),
      LinkTube.isOpenEmbedding_slice hν i₀, ?_, ?_⟩, ⟨e⟩⟩
    · rw [← hcore]
      ext y
      exact ⟨fun ⟨p, hp, h⟩ => ⟨(i₀, p), hp, h⟩,
        fun ⟨⟨i, p⟩, hp, h⟩ => ⟨p, hp, by rw [hne i₀ i]; exact h⟩⟩
    · refine congrArg compl (Set.ext fun y => ?_)
      exact ⟨fun ⟨⟨i, p⟩, hp, h⟩ => ⟨p, hp, by rw [hne i₀ i]; exact h⟩,
        fun ⟨p, hp, h⟩ => ⟨(i₀, p), hp, h⟩⟩
  · rintro ⟨E, ⟨ν, hν, rfl, rfl⟩, ⟨e⟩⟩
    refine ⟨(isClosedManifold_iff_isTopologicalManifold.1 (isClosedManifold_sphere 3)).1,
      1, fun p => ν p.2, hν.comp (Homeomorph.uniqueProd (Fin 1) _).isOpenEmbedding, ?_, ?_⟩
    · ext y
      exact ⟨fun ⟨⟨_, p⟩, hp, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨(0, p), hp, h⟩⟩
    · refine ⟨e.trans (Homeomorph.setCongr (congrArg compl (Set.ext fun y => ?_)))⟩
      exact ⟨fun ⟨p, hp, h⟩ => ⟨(0, p), hp, h⟩, fun ⟨⟨_, p⟩, hp, h⟩ => ⟨p, hp, h⟩⟩

end Manifold3
