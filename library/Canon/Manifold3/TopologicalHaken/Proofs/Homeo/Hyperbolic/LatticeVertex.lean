/-
Lattice vertices of rigid splittings.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspSubgroups
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.Extension
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic

/-!
# Lattice vertices

Let a vertex of a rigid splitting have trivial fibre, let the elements of `P` that fix it form a
lattice with translations at the cusps, let every free abelian subgroup of rank two of them fix an
edge at the vertex, and let only the identity of the stabiliser commute with them.  Then the
stabiliser of the vertex is a group of isometries, and the edges at the vertex correspond
equivariantly to the parabolic fixed points: the edge groups are exactly the stabilisers of the
cusps and each cusp class occurs for one orbit of edges.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting.exists_latticeVertex`.
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology.Splitting.IsRigidSplitting

universe u

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V} {P : Subgroup O}
  [P.Normal] {small : Set V} {fibre : V → O}

/-- An element of `P` that fixes two edges at a vertex with trivial fibre is the identity. -/
theorem eq_one_of_two_edges (h : IsRigidSplitting P T small fibre) {v w w' : V} (hv : v ∉ small)
    (hfib : fibre v = 1) (hw : T.Adj v w) (hw' : T.Adj v w') (hne : w ≠ w') {g : O} (hg : g ∈ P)
    (hgv : g • v = v) (hgw : g • w = w) (hgw' : g • w' = w') : g = 1 := by
  obtain ⟨n, hn, j, e⟩ := h.star v hv hw hw' hne g hg hgw hgv hgw'
  rw [hfib, one_zpow] at e
  exact h.torsionFree g hg n hn e

/-- The elements of `P` that fix an edge at a vertex with trivial fibre form a maximal
commutative subgroup of those that fix the vertex, and it is not cyclic. -/
theorem edge_commutative_maximal (h : IsRigidSplitting P T small fibre) {v w : V}
    (hv : v ∉ small) (hfib : fibre v = 1) (hw : T.Adj v w) :
    let E : Subgroup (P.subgroupOf (stabilizer O v)) :=
      (stabilizer O w).comap ((stabilizer O v).subtype.comp (Subgroup.subtype _))
    (∀ g ∈ E, ∀ k ∈ E, Commute g k) ∧ ¬ IsCyclic E ∧
      ∀ g, (∀ y ∈ E, Commute g y) → g ∈ E := by
  intro E
  set ι : P.subgroupOf (stabilizer O v) →* O :=
    (stabilizer O v).subtype.comp (Subgroup.subtype _)
  have hι : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hιP : ∀ g, ι g ∈ P := fun g => g.2
  have hιv : ∀ g, ι g • v = v := fun g => g.1.2
  have hmem : ∀ {g}, g ∈ E ↔ ι g • w = w := Iff.rfl
  have hpair : ∀ g ∈ E, ∀ k ∈ E, Commute (ι g) (ι k) := fun g hg k hk =>
    h.commute hw _ (hιP g) _ (hιP k) (hιv g) (hmem.1 hg) (hιv k) (hmem.1 hk)
  obtain ⟨x, hx, y, hy, hxv, hxw, hyv, hyw, hind⟩ := h.noncyclic hw
  have hx1 : x ≠ 1 := fun e => one_ne_zero (hind 1 0 (by simp [e])).1
  let X : P.subgroupOf (stabilizer O v) := ⟨⟨x, hxv⟩, hx⟩
  let Y : P.subgroupOf (stabilizer O v) := ⟨⟨y, hyv⟩, hy⟩
  refine ⟨fun g hg k hk => hι (by rw [map_mul, map_mul]; exact hpair g hg k hk), fun hc => ?_,
    fun g hg => ?_⟩
  · obtain ⟨⟨t, ht⟩, hgen⟩ := hc.exists_generator
    obtain ⟨m, hm⟩ := hgen ⟨X, hxw⟩
    obtain ⟨n, hn⟩ := hgen ⟨Y, hyw⟩
    have hm' : ι t ^ m = x := by
      rw [← map_zpow]
      exact congrArg (fun e => ι e.1) hm
    have hn' : ι t ^ n = y := by
      rw [← map_zpow]
      exact congrArg (fun e => ι e.1) hn
    obtain ⟨-, hm0⟩ := hind n m (by rw [← hm', ← hn', ← zpow_mul, ← zpow_mul, mul_comm])
    exact hx1 (by rw [← hm', hm0, zpow_zero])
  · by_contra hgE
    have hfix : x • ι g • w = ι g • w := by
      have e : ι g * x = x * ι g := by
        have := congrArg ι (hg X hxw).eq
        rwa [map_mul, map_mul] at this
      rw [← mul_smul, ← e, mul_smul, hxw]
    have hadj : T.Adj v (ι g • w) := by
      have := h.preservesAdj (ι g) hw
      rwa [hιv g] at this
    exact hx1 (h.eq_one_of_two_edges hv hfib hw hadj (fun e => hgE (hmem.2 e.symm)) hx hxv hxw
      hfix)

/-- **Lattice vertices.**  The stabiliser of the vertex is faithfully a group of isometries
extending the lattice, and the edges at the vertex are its parabolic fixed points. -/
theorem exists_latticeVertex (h : IsRigidSplitting P T small fibre) {v : V} (hv : v ∉ small)
    (hfib : fibre v = 1) (r : P.subgroupOf (stabilizer O v) →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel
    2))
    (hr : Function.Injective r) (hΓ : IsTorsionFreeLattice r.range)
    (htrans : ∀ a, ∀ g ∈ cuspStab r.range a, (∀ x, (a (g x)).height = (a x).height) →
      ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x))
    (hcent : ∀ g : stabilizer O v,
      (∀ k ∈ P.subgroupOf (stabilizer O v), g * k = k * g) → g = 1)
    (hcusp : ∀ H : Subgroup (P.subgroupOf (stabilizer O v)),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ w, T.Adj v w ∧ ∀ g ∈ H, ((g : stabilizer O v) : O) • w = w) :
    ∃ (ρ : stabilizer O v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
        (c : V → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)), Function.Injective ρ ∧
      (∀ k : P.subgroupOf (stabilizer O v), ρ k = r k) ∧
      (P.subgroupOf (stabilizer O v)).map ρ = r.range ∧
      (∀ w, T.Adj v w → ∃ k : P.subgroupOf (stabilizer O v), k ≠ 1 ∧
        fixedBoundary (r k) = {cuspPoint (c w)}) ∧
      (∀ w, T.Adj v w → ∀ g : stabilizer O v,
        boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : O) • w))) ∧
      (∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w') ∧
      ∀ γ ∈ r.range, γ ≠ 1 → (fixedBoundary γ).Subsingleton →
        ∃ w, T.Adj v w ∧ cuspPoint (c w) ∈ fixedBoundary γ := by
  classical
  obtain ⟨ρ, hρ, hρk, hmap⟩ := exists_faithful_extension_of_lattice
    (P.subgroupOf (stabilizer O v)) le_rfl r hr hΓ hcent
  let E : V → Subgroup (P.subgroupOf (stabilizer O v)) := fun w =>
    (stabilizer O w).comap ((stabilizer O v).subtype.comp (Subgroup.subtype _))
  have hchart : ∀ w, ∃ b : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2, T.Adj v w →
      (cuspStab r.range b).comap r = E w ∧
      ∀ g ∈ E w, g ≠ 1 → fixedBoundary (r g) = {cuspPoint b} := fun w => by
    by_cases hw : T.Adj v w
    · obtain ⟨hc, hn, hm⟩ := h.edge_commutative_maximal hv hfib hw
      obtain ⟨b, hb⟩ := exists_eq_comap_cuspStab htrans hr hΓ (E w) hc hn hm
      exact ⟨b, fun _ => hb⟩
    · exact ⟨1, fun hw' => absurd hw' hw⟩
  choose c hc using hchart
  have hne : ∀ w, T.Adj v w → ∃ k ∈ E w, k ≠ 1 := fun w hw => by
    by_contra! h0
    refine (h.edge_commutative_maximal hv hfib hw).2.1 ?_
    have : Subsingleton (E w) := ⟨fun a b => Subtype.ext ((h0 _ a.2).trans (h0 _ b.2).symm)⟩
    infer_instance
  have hinj : ∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w' := by
    intro w w' hw hw' e
    by_contra hww
    obtain ⟨k, hk, hk1⟩ := hne w hw
    have hk' : k ∈ E w' := by
      rw [← (hc w' hw').1, Subgroup.mem_comap]
      exact ⟨⟨k, rfl⟩, by rw [(hc w hw).2 k hk hk1, e]; rfl⟩
    refine hk1 (Subtype.ext (Subtype.ext ?_))
    exact h.eq_one_of_two_edges hv hfib hw hw' hww k.2 k.1.2 hk hk'
  have hequiv : ∀ w, T.Adj v w → ∀ g : stabilizer O v,
      boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : O) • w)) := by
    intro w hw g
    have hgw : T.Adj v ((g : O) • w) := by
      have := h.preservesAdj (g : O) hw
      rwa [g.2] at this
    obtain ⟨k, hk, hk1⟩ := hne w hw
    let k' : P.subgroupOf (stabilizer O v) := MulAut.conjNormal g k
    have hkw : ((k : stabilizer O v) : O) • w = w := hk
    have hk' : k' ∈ E ((g : O) • w) := by
      show ((g : O) * k * (g : O)⁻¹) • (g : O) • w = (g : O) • w
      rw [mul_smul, mul_smul, inv_smul_smul, hkw]
    have hk'1 : k' ≠ 1 := fun e => hk1 ((MulAut.conjNormal g).injective (e.trans (map_one _).symm))
    have e : r k' = ρ g * r k * (ρ g)⁻¹ := by
      rw [← hρk, ← hρk, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg ρ (MulAut.conjNormal_apply g k)
    have h2 := (hc _ hgw).2 k' hk' hk'1
    rw [e] at h2
    have h3 := boundaryMap_mem_fixedBoundary_conj (a := ρ g) (g := r k)
      (ξ := cuspPoint (c w)) (by rw [(hc w hw).2 k hk hk1]; rfl)
    rwa [h2] at h3
  refine ⟨ρ, c, hρ, hρk, hmap, fun w hw => ?_, hequiv, hinj, fun γ hγ hγ1 hs => ?_⟩
  · obtain ⟨k, hk, hk1⟩ := hne w hw
    exact ⟨k, hk1, (hc w hw).2 k hk hk1⟩
  obtain ⟨m, a, R, hcs⟩ := hΓ.exists_cuspSystem two_ne_zero (mk' 0 1 one_pos)
  obtain ⟨i, u, hu, hmem⟩ := hcs.exists_cusp γ hγ hγ1 hs
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨w, hw, hfix⟩ := hcusp _ (nonempty_mulEquiv_cuspGroup htrans hr hΓ hcs i)
  obtain ⟨δ, hδ, hδ1⟩ := hcs.exists_ne_one le_rfl i
  obtain ⟨k, rfl⟩ := hδ.1
  have hk1 : k ≠ 1 := fun e => hδ1 (by rw [e, map_one])
  have hpt : cuspPoint (c w) = cuspPoint (a i) := Set.singleton_eq_singleton_iff.1
    (((hc w hw).2 k (hfix k hδ) hk1).symm.trans (hcs.fixedBoundary_eq_singleton hΓ hδ hδ1))
  refine ⟨((u : stabilizer O v) : O) • w, ?_, ?_⟩
  · have := h.preservesAdj ((u : stabilizer O v) : O) hw
    rwa [(u : stabilizer O v).2] at this
  · rw [← hequiv w hw, hρk, hpt]
    exact hmem

end LowDimensionalTopology.Splitting.IsRigidSplitting
