/-
Diffeomorphisms of a surface with boundary that keep the paths between boundary points.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.Disc
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.NearBoundary
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Proofs.OneCircle

/-!
# Rigidity of surfaces with boundary

On a compact connected oriented surface with boundary, a diffeomorphism which is the identity near
the boundary and keeps the classes of the paths between boundary points is isotopic to the identity
through diffeomorphisms that fix a neighbourhood of the boundary.

Route: fill the boundary circles by discs, one after the other, up to the last one.

## Main results

* `StatementNotions.OpenModuli.KeepsPaths.classHom_eq_one`.
-/

open Set Function Metric Topology Filter
open StableMappingClass StableMappingClass.EarleEells
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

/-- A surface with a boundary circle in its type has boundary. -/
theorem boundary_nonempty_of_isOfType {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {g m : ℕ}
    (hS : Surface.IsOfType S g (m + 1) 0) : ((𝓡∂ 2).boundary S).Nonempty := by
  obtain ⟨d, -, -, hdb, -⟩ := exists_boundary_circles_basis hS
  exact ⟨d 0 1, (hdb.trans boundary_eq.symm).subset (mem_iUnion.2 ⟨0, mem_range_self 1⟩)⟩

/-- The extension to a filled surface is the identity near the remaining boundary. -/
theorem extend_mem_nearFixing {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanHalfSpace 2) S'] [IsManifold (𝓡∂ 2) ∞ S']
    {o' : Manifold.Orientation (𝓡∂ 2) S'} (Φ : DiscFilling o o') [CompactSpace S] [T2Space S']
    (k : nearFixing o) : (Φ.extend k : S' ≃ₜ S') ∈ nearFixing o' := by
  refine ⟨(Φ.extend k).2, fun b' hb' => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Φ.boundary_subset hb'
  exact extendMap_eventuallyEq_id_of_boundary Φ.contMDiff_map.continuous Φ.injective_map
    (k.2.2 b hb)

/-- **Rigidity.** A diffeomorphism that keeps the paths between boundary points has the trivial
mapping class relative to the boundary. -/
theorem KeepsPaths.classHom_eq_one {g : ℕ} : ∀ (n : ℕ) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (_ : Surface.IsOfType S g (n + 1) 0) {k : nearFixing o}
    (_ : KeepsPaths (k : S ≃ₜ S)), DiscFilling.classHom o k = 1 := by
  intro n
  induction n with
  | zero =>
    intro S _ _ _ _ _ o hS k hk
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have := hS.connectedSpace
      let k' : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
        ⟨(k : S ≃ₜ S).toEquiv, k.2.1.1.1.1, k.2.1.1.1.2.1⟩
      obtain ⟨W, hW, hbW, h⟩ := exists_mem_isotopyGroup_of_disc o hS k'
        (W := interior {x | (k : S ≃ₜ S) x = x}) isOpen_interior
        (fun b hb => mem_interior_iff_mem_nhds.2 (k.2.2 b hb)) fun x hx => by
          have h1 := interior_subset hx
          exact h1
      exact classHom_eq_one_of_mem (boundary_nonempty_of_isOfType (m := 0) hS) hW hbW h
    · exact hk.classHom_eq_one_of_one_circle hS hg
  | succ n ih =>
    intro S _ _ _ _ _ o hS k hk
    have := hS.connectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
    have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨d, hdi, -, hdb, -⟩ := exists_boundary_circles_basis (m := n + 1) hS
    obtain ⟨S', _, _, _, o', Φ, hS', -, -⟩ := DiscFilling.exists_filling o (n := n + 1) hS (d 0)
      (hdi 0) ((subset_iUnion (fun k => range (d k)) 0).trans (hdb.trans boundary_eq.symm).subset)
    have := hS'.t2Space
    have := hS'.compactSpace
    exact hk.classHom_eq_one_of_extend (m := n + 1) hS (Or.inr (Nat.succ_ne_zero n))
      (boundary_nonempty_of_isOfType hS')
      (ih hS' (k := ⟨Φ.extend k, extend_mem_nearFixing Φ k⟩) (hk.extend Φ))

end StatementNotions.OpenModuli
