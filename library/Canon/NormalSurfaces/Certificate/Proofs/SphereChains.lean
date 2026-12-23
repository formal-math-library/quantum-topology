/-
Every union of 3-spheres has a short chain of crushings and subdivisions to a gluing that closes.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Failure
import Canon.Lemmas.NormalSurfaces.Closing.Sphere
import Canon.Lemmas.NormalSurfaces.Decide.CrushLoop
import Canon.Lemmas.NormalSurfaces.Descent.CrushPairs
import Canon.Lemmas.NormalSurfaces.Descent.Extend
import Canon.Lemmas.NormalSurfaces.Certificate.Chain
import Canon.NormalSurfaces.Certificate.Proofs.Stage
import Canon.NormalSurfaces.ZeroEfficient.Proofs.VertexLinks.Sphere

/-!
# Chains exist

A union of spheres that does not close has either an extreme crushing sphere without squares in
pairs, or a component with one vertex and no normal sphere but the link.  Crushing the first
lowers the tetrahedra outside pairs.  When every component of the second kind gives such a sphere
too, or can be subdivided and crushed so that they go down as well, there is a chain of at most
twice as many steps.

## Main results

* `NormalSurfaces.exists_extreme_crushingSphere_or_component`: the two cases.
* `NormalSurfaces.exists_sphereChain_of_octagonStep`: the chain.

This file contains lemmas and auxiliary definitions only.
-/

open Metric TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- Extended coordinates that miss a corner of each vertex of the component do so for every
vertex of the gluing. -/
theorem exists_corner_extendFromComponent {r : Fin n} {x : Fin (componentCard g r) × Fin 10 → ℕ}
    (hlink : ∀ c : Fin (componentCard g r) × Fin 4, ∃ d : Fin (componentCard g r) × Fin 4,
      (componentGluing g r).endPair (d.1, d.2, d.2) =
          (componentGluing g r).endPair (c.1, c.2, c.2) ∧
        x (d.1, d.2.castLE (by norm_num)) = 0) (c : Fin n × Fin 4) :
    ∃ d : Fin n × Fin 4, g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
      extendFromComponent g r x (d.1, d.2.castLE (by norm_num)) = 0 := by
  by_cases h : InComponent g r c.1
  · obtain ⟨i, hi⟩ := exists_componentEmb_eq g h
    obtain ⟨d, hd, hd0⟩ := hlink (i, c.2)
    refine ⟨(componentEmb g r d.1, d.2), ?_, ?_⟩
    · have e := congrArg (componentEndPair g r) hd
      simpa [componentEndPair_endPair, hi] using e
    · simpa [extendFromComponent_componentEmb] using hd0
  · exact ⟨c, rfl, extendFromComponent_of_not h _⟩

/-- A component with one vertex holds no pair. -/
theorem not_isPairTetrahedron_of_oneVertex {r : Fin n}
    (h1 : ∀ p q : Fin (componentCard g r) × Fin 4,
      (componentGluing g r).vertex p.1 p.2 = (componentGluing g r).vertex q.1 q.2)
    {t : Fin n} (ht : InComponent g r t) : ¬IsPairTetrahedron g t := by
  rintro ⟨π, hπ⟩
  obtain ⟨i, rfl⟩ := exists_componentEmb_eq g ht
  exact hπ.componentGluing.endPair_one_ne hπ.componentGluing
    (((componentGluing g r).vertex_eq_vertex_iff (i, π 1) (i, π 0)).1 (h1 (i, π 1) (i, π 0)))

/-- An indecomposable solution that is no vertex link misses a corner of each vertex. -/
theorem exists_corner_of_indecomposable {x : Fin n × Fin 10 → ℕ}
    (hi : IsIndecomposableSolution g.matchingEquations x) (hc : IsCompatible x)
    (hne : ∀ v, x ≠ g.linkCoordinates v) (c : Fin n × Fin 4) :
    ∃ d : Fin n × Fin 4, g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
      x (d.1, d.2.castLE (by norm_num)) = 0 := by
  by_contra hall
  push Not at hall
  refine hne (g.vertex c.1 c.2) (g.linkCoordinates_eq_of_le
    (isConnectedCoordinates_of_indecomposable hi hc) (fun e => ?_) fun p => ?_).symm
  · have := congrFun e (c.1, c.2.castLE (by norm_num))
    simp [linkCoordinates_castLE] at this
  · obtain ⟨t, k⟩ := p
    simp only [linkCoordinates]
    split_ifs with h4 hv
    · have := hall (t, ⟨k.val, h4⟩) ((g.vertex_eq_vertex_iff (t, ⟨k.val, h4⟩) c).1 hv)
      exact Nat.one_le_iff_ne_zero.2 this
    all_goals exact Nat.zero_le _

/-- Coordinates of a component that miss a corner of each vertex and have no square in a pair
give an extreme crushing sphere of the whole without squares in pairs. -/
theorem exists_extreme_crushingSphere_of_component (hM : TopManifold.IsClosedManifold 3 g.space)
    (hS : IsSphereUnion g.space) {r : Fin n} {x : Fin (componentCard g r) × Fin 10 → ℕ}
    (hx : SolvesAll (componentGluing g r).matchingEquations x) (hc : IsCompatible x)
    (ho : octagonCount x = 0) {χ : ℤ}
    (hχ : (componentGluing g r).HasEulerCharacteristic x χ) (hpos : 0 < χ)
    (hlink : ∀ c : Fin (componentCard g r) × Fin 4, ∃ d : Fin (componentCard g r) × Fin 4,
      (componentGluing g r).endPair (d.1, d.2, d.2) =
          (componentGluing g r).endPair (c.1, c.2, c.2) ∧
        x (d.1, d.2.castLE (by norm_num)) = 0)
    (hpair : ∀ i, IsPairTetrahedron g (componentEmb g r i) →
      ∀ k : Fin 10, 4 ≤ k.val → x (i, k) = 0) :
    ∃ y, IsExtremeSolution g.matchingEquations y ∧ IsCrushingSphere g y ∧
      ∀ t, IsPairTetrahedron g t → squareTypes y t = none := by
  obtain ⟨y, hy, hsupp, hcr⟩ := exists_extreme_crushingSphere
    (g.hasNoReversedEdge_of_isClosedManifold hM) (hasSigns_of_isSphereUnion hM hS)
    (fun _ => isExactCocycle_of_isSphereUnion hM hS) (solvesAll_extendFromComponent hx)
    (isCompatible_extendFromComponent hc) (octagonCount_extendFromComponent.trans ho)
    (hasEulerCharacteristic_extendFromComponent hx hχ) hpos
    (exists_corner_extendFromComponent hlink)
  refine ⟨y, hy, hcr, fun t ht => squareTypes_eq_none_iff.2 fun k => by_contra fun e => ?_⟩
  refine hsupp _ e ?_
  by_cases h : InComponent g r t
  · obtain ⟨i, rfl⟩ := exists_componentEmb_eq g h
    rw [extendFromComponent_componentEmb]
    exact hpair i ht _ (by simp)
  · exact extendFromComponent_of_not h _

/-- **A union of spheres that does not close has an extreme crushing sphere without squares in
pairs, or a component with one vertex, no pair and no normal sphere but the link.** -/
theorem exists_extreme_crushingSphere_or_component (hM : TopManifold.IsClosedManifold 3 g.space)
    (hS : IsSphereUnion g.space) (h : ¬Closes g) :
    (∃ y, IsExtremeSolution g.matchingEquations y ∧ IsCrushingSphere g y ∧
      ∀ t, IsPairTetrahedron g t → squareTypes y t = none) ∨
    ∃ r, (∀ p q : Fin (componentCard g r) × Fin 4,
        (componentGluing g r).vertex p.1 p.2 = (componentGluing g r).vertex q.1 q.2) ∧
      (∀ S : Set (componentGluing g r).space, (componentGluing g r).IsNormalSurface S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ∃ v, (componentGluing g r).IsVertexLink v S) ∧
      ∀ t, InComponent g r t → ¬IsPairTetrahedron g t := by
  obtain ⟨r, hr⟩ := exists_not_closes_component h
  have hMr := isClosedManifold_componentGluing g hM r
  have hrev := (componentGluing g r).hasNoReversedEdge_of_isClosedManifold hMr
  have := connectedSpace_componentGluing g r
  by_cases h1 : ∀ p q : Fin (componentCard g r) × Fin 4,
      (componentGluing g r).vertex p.1 p.2 = (componentGluing g r).vertex q.1 q.2
  · by_cases hN : ∃ x, IsNonLinkCandidate (componentGluing g r) x ∧
        IsIndecomposableSolution (componentGluing g r).matchingEquations x
    · obtain ⟨x, ⟨hx, hc, ho, hχ⟩, hi⟩ := hN
      obtain ⟨χ, hχ', hpos⟩ : ∃ χ, (componentGluing g r).HasEulerCharacteristic x χ ∧ 0 < χ := by
        rcases hχ with e | ⟨e, -⟩
        exacts [⟨1, e, by norm_num⟩, ⟨2, e, by norm_num⟩]
      have hne : ∀ v, x ≠ (componentGluing g r).linkCoordinates v := by
        rcases hχ with e | ⟨-, hv⟩
        · intro v hv
          obtain ⟨⟨⟨i, k⟩, hk⟩, -⟩ := isConnectedCoordinates_of_indecomposable hi hc
          simp only [hv, linkCoordinates] at hk
          split_ifs at hk with h4 h5
          · have e' := hasEulerCharacteristic_linkCoordinates_of_isClosedManifold
              (componentGluing g r) hMr i ⟨k.val, h4⟩
            rw [h5, ← hv] at e'
            simp only [HasEulerCharacteristic] at e e'
            omega
          all_goals omega
        · exact hv
      exact Or.inl (exists_extreme_crushingSphere_of_component hM hS hx hc ho hχ' hpos
        (exists_corner_of_indecomposable hi hc hne) fun i hi' =>
          absurd hi' (not_isPairTetrahedron_of_oneVertex h1 (inComponent_componentEmb g r i)))
    · exact Or.inr ⟨r, h1, forall_normalSphere_isVertexLink hrev hN,
        fun t => not_isPairTetrahedron_of_oneVertex h1⟩
  · push Not at h1
    obtain ⟨p, q, hpq⟩ := h1
    obtain ⟨P, hP, hmem⟩ := exists_grownEdges_pairs (componentGluing g r)
    obtain ⟨x, χ, hx, hc, ho, hχ, h2, hlink, hsq⟩ := exists_eulerCharacteristic_pos_of_not_closes
      hrev (fun v hv => isSphericalVertex_of_isClosedManifold _ hMr hv)
      ⟨p, q, fun e => hpq (((componentGluing g r).vertex_eq_vertex_iff p q).2 e)⟩ hP hr
    refine Or.inl (exists_extreme_crushingSphere_of_component hM hS hx hc ho hχ (by omega) hlink
      fun i hi k hk => ?_)
    obtain ⟨π, hπ⟩ := hi
    obtain ⟨ha, hb⟩ := hmem i π hπ.componentGluing
    exact hsq i (π 0) (π 1) (π 2) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) ha hb k hk

/-- **Every union of spheres has a chain of at most twice as many steps as it has tetrahedra
outside pairs**, when the components with one vertex and no normal sphere but the link give such a
sphere to crush or can be subdivided and crushed so that these go down. -/
theorem exists_sphereChain_of_octagonStep (hstep : IsSoundStep)
    (hoct : ∀ (k : ℕ) (h : TetrahedralGluing (Fin k)) (r : Fin k),
      TopManifold.IsClosedManifold 3 h.space → IsSphereUnion h.space →
      (∀ p q : Fin (componentCard h r) × Fin 4,
        (componentGluing h r).vertex p.1 p.2 = (componentGluing h r).vertex q.1 q.2) →
      (∀ S : Set (componentGluing h r).space, (componentGluing h r).IsNormalSurface S →
        Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
          ∃ v, (componentGluing h r).IsVertexLink v S) →
      (∀ t, InComponent h r t → ¬IsPairTetrahedron h t) →
      (∃ y, IsExtremeSolution h.matchingEquations y ∧ IsCrushingSphere h y ∧
        ∀ t, IsPairTetrahedron h t → squareTypes y t = none) ∨
      ∃ t π z, IsExtremeSolution (octagonSubdivision h t π).matchingEquations z ∧
        IsCrushingSphere (octagonSubdivision h t π) z ∧
        pairMeasure (crushed (octagonSubdivision h t π) z) + 1 ≤ pairMeasure h)
    {n : ℕ} (g : TetrahedralGluing (Fin n)) (hM : TopManifold.IsClosedManifold 3 g.space)
    (hS : IsSphereUnion g.space) :
    ∃ k ≤ 2 * pairMeasure g, HasSphereChain k g := by
  induction hm : pairMeasure g using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    subst hm
    by_cases h : Closes g
    · exact ⟨0, Nat.zero_le _, .closes hM h⟩
    have hs := hasSigns_of_isSphereUnion hM hS
    have hex := hasExactSmallCocycles_of_isSphereUnion hM hS
    rcases (exists_extreme_crushingSphere_or_component hM hS h).elim Or.inl
        (fun ⟨r, h1, hN, hP⟩ => hoct n g r hM hS h1 hN hP) with
      ⟨y, hy, hcr, hpair⟩ | ⟨t, π, z, hz, hcr, hle⟩
    · obtain ⟨hM', -, hiff⟩ := hstep n g y hM hs hex hcr
      obtain ⟨t, ht⟩ := hcr.exists_square
      have hle := pairMeasure_crushed_add_le hpair (T := {t}) (by simpa using ht)
      rw [Finset.card_singleton] at hle
      obtain ⟨k, hk, hchain⟩ := ih _ (by omega) (crushed g y) hM' (hiff.1 hS) rfl
      exact ⟨k + 1, by omega, .crush hM hs hex hy hcr hchain⟩
    · obtain ⟨e⟩ := nonempty_octagonSubdivision_space_homeomorph g t π
      have hMs := hM.of_homeomorph e
      have hSs := hS.of_homeomorph e
      have hss := hasSigns_of_isSphereUnion hMs hSs
      have hexs := hasExactSmallCocycles_of_isSphereUnion hMs hSs
      obtain ⟨hM', -, hiff⟩ := hstep _ _ z hMs hss hexs hcr
      obtain ⟨k, hk, hchain⟩ := ih _ (by omega) (crushed _ z) hM' (hiff.1 hSs) rfl
      exact ⟨k + 1 + 1, by omega, .subdivide t π (.crush hMs hss hexs hz hcr hchain)⟩

end NormalSurfaces
