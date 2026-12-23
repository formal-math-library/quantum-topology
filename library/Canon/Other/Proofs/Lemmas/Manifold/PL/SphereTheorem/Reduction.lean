import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Cover
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Exists
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.OffBoundary
import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.Topology.SquareHomotopy

/-!
# An essential square over a covered polyhedron

A non-trivial element of the second homotopy group of a 3-manifold lifts to the universal covering
of its component, is moved there off the boundary, and then lies over the interior of a covered
polyhedron.
-/

open Set Topology Geometry
open scoped Manifold unitInterval Topology.Homotopy

namespace Canon.SphereTheorem

universe u

/-- A non-trivial second homotopy group gives a square in a simply connected covering, not
null-homotopic, over the interior of a covered polyhedron, whose simplices near it keep off the
boundary. -/
theorem exists_essential_square {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsPLManifold (𝓡∂ 3) M] {x : M}
    (hx : Nontrivial (HomotopyGroup.Pi 2 M x)) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : SimplyConnectedSpace X)
      (_ : LocallyPathConnectedSpace X) (p : X → M) (κ : Type) (_ : Fintype κ)
      (K K₂ : SimplicialComplex ℝ (κ → ℝ)) (ρ : (κ → ℝ) → M) (coord : M → κ → ℝ) (z : X)
      (v : Ω^ (Fin 2) X z), IsCoveredPolyhedron p K K₂ ρ coord ∧
        ¬ GenLoop.Homotopic v GenLoop.const ∧
        (∀ w, p (v w) ∈ ρ '' (K.space \ plBoundary 3 K.space)) ∧
        ∀ s ∈ K.faces, (ρ '' convexHull ℝ (s : Set (κ → ℝ)) ∩ range (p ∘ v)).Nonempty →
          Disjoint (convexHull ℝ (s : Set (κ → ℝ))) (plBoundary 3 K.space) := by
  obtain ⟨X, _, p, hp, hrange, _, _⟩ := exists_cover x
  obtain ⟨e, rfl⟩ : x ∈ range p := hrange ▸ mem_connectedComponent
  obtain ⟨u, hu⟩ : ∃ u : Ω^ (Fin 2) M (p e), ¬ GenLoop.Homotopic u GenLoop.const := by
    by_contra hcon
    push Not at hcon
    exact not_subsingleton (HomotopyGroup.Pi 2 M (p e))
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun a b ↦ Quotient.sound ((hcon a).trans (hcon b).symm)⟩
  obtain ⟨b, hb⟩ := IsCoveringMap.exists_genLoop_lift hp le_rfl e u
  have : CompactSpace (range (u : (Fin 2 → I) → M)) :=
    isCompact_iff_compactSpace.1 (isCompact_range (map_continuous u.1))
  obtain ⟨g, ⟨G⟩, hg⟩ := exists_homotopic_off_boundary
    (⟨Subtype.val, continuous_subtype_val⟩ : C(range (u : (Fin 2 → I) → M), M))
  let G' : C(I × (Fin 2 → I), M) :=
    G.toContinuousMap.comp ⟨fun q ↦ (q.1, ⟨u q.2, mem_range_self q.2⟩),
      continuous_fst.prodMk (((map_continuous u.1).comp continuous_snd).subtype_mk _)⟩
  have hG0 : ∀ w, G' (0, w) = p (b.1 w) := fun w ↦ by
    simp only [G', ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    exact (G.apply_zero _).trans (hb w).symm
  let L := hp.liftHomotopy G' b.1 hG0
  have hpL : ∀ q, p (L q) = G' q :=
    fun q ↦ congrFun (hp.liftHomotopy_lifts G' b.1 hG0) q
  have hL0 : ∀ w, L (0, w) = b.1 w := hp.liftHomotopy_zero G' b.1 hG0
  have hLb : ∀ t, ∀ w ∈ Cube.boundary (Fin 2), ∀ w' ∈ Cube.boundary (Fin 2),
      L (t, w) = L (t, w') := fun t w hw w' hw' ↦ by
    refine congrFun (hp.eq_of_comp_eq (g₁ := fun t ↦ L (t, w)) (g₂ := fun t ↦ L (t, w'))
      (by fun_prop) (by fun_prop) (funext fun t ↦ ?_) 0 ?_) t
    · simp only [Function.comp_apply, hpL]
      exact congrArg G (Prod.ext rfl (Subtype.ext ((u.2 w hw).trans (u.2 w' hw').symm)))
    · simp only [hL0]
      exact (b.2 w hw).trans (b.2 w' hw').symm
  let v : Ω^ (Fin 2) X (L (1, fun _ ↦ 0)) :=
    ⟨L.comp ⟨fun w ↦ (1, w), by fun_prop⟩, fun w hw ↦ hLb 1 w hw _ ⟨0, .inl rfl⟩⟩
  have hpv : ∀ w, p (v w) = g ⟨u w, mem_range_self w⟩ := fun w ↦ by
    show p (L (1, w)) = _
    rw [hpL]
    exact G.apply_one _
  have hv : ¬ GenLoop.Homotopic v GenLoop.const := fun hnull ↦ by
    obtain ⟨F⟩ := homotopic_const_of_homotopic_moving b v
      { toContinuousMap := L, map_zero_left := hL0, map_one_left := fun w ↦ rfl } hLb hnull
    refine hu ?_
    have h1 : (⟨p, hp.continuous⟩ : C(X, M)).comp b.1 = u.1 := ContinuousMap.ext hb
    have h2 : ((⟨p, hp.continuous⟩ : C(X, M)).comp b.1).HomotopicRel
        ((⟨p, hp.continuous⟩ : C(X, M)).comp (GenLoop.const : Ω^ (Fin 2) X e).1)
        (Cube.boundary (Fin 2)) := ⟨F.compContinuousMap _⟩
    rw [h1] at h2
    exact h2
  obtain ⟨κ, _, K, K₂, ρ, coord, h, hC, hCs⟩ := exists_isCoveredPolyhedron hp
    (C := range (p ∘ v)) (isCompact_range (hp.continuous.comp (map_continuous v.1)))
    (range_nonempty _) (range_comp_subset_range _ p)
    (hg.mono_left (range_subset_iff.2 fun w ↦ mem_range.2 ⟨_, (hpv w).symm⟩))
  exact ⟨X, _, inferInstance, inferInstance, p, κ, inferInstance, K, K₂, ρ, coord, _, v, h, hv,
    fun w ↦ hC (mem_range_self w), hCs⟩

end Canon.SphereTheorem
