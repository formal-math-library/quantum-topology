/-
Marked lattice vertices of rigid splittings are standard.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.VertexMarks
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.LatticeStandard

/-!
# Standard lattice vertices

Let a vertex of a rigid splitting have a stabiliser that is a group of isometries as in
`LowDimensionalTopology.Splitting.IsRigidSplitting.exists_latticeVertex`, listed by a presentation, and let
numbered ends mark the stabilisers of edges, one for each orbit.  Then the ends mark the cusps of
a certificate and the marked vertex is standard.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting.exists_marks_standard`.
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter

noncomputable section

namespace LowDimensionalTopology.Splitting.IsRigidSplitting

universe u

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V} {P : Subgroup O}
  [P.Normal] {small : Set V} {fibre : V → O}

/-- **A marked lattice vertex has a certificate with its marks and is standard.** -/
theorem exists_marks_standard (h : IsRigidSplitting P T small fibre) {v : V} (hv : v ∉ small)
    (hfib : fibre v = 1) [(P.subgroupOf (stabilizer O v)).FiniteIndex]
    (ρ : stabilizer O v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice ((P.subgroupOf (stabilizer O v)).map ρ))
    (htrans : ∀ a, ∀ g ∈ cuspStab ((P.subgroupOf (stabilizer O v)).map ρ) a,
      (∀ x, (a (g x)).height = (a x).height) →
        ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x))
    (c : V → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
    (hc : ∀ w, T.Adj v w → ∃ k : P.subgroupOf (stabilizer O v), k ≠ 1 ∧
      fixedBoundary (ρ k) = {cuspPoint (c w)})
    (hequiv : ∀ w, T.Adj v w → ∀ g : stabilizer O v,
      boundaryMap (ρ g) (cuspPoint (c w)) = cuspPoint (c ((g : O) • w)))
    (hinj : ∀ w w', T.Adj v w → T.Adj v w' → cuspPoint (c w) = cuspPoint (c w') → w = w')
    (hcusp : ∀ H : Subgroup (P.subgroupOf (stabilizer O v)),
      Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ w, T.Adj v w ∧ ∀ g ∈ H, ((g : stabilizer O v) : O) • w = w)
    {Q : Presentation} (φ : listedGroup Q ≃* stabilizer O v)
    {X : MarkedVertex (listedGroup Q)} {sm : Prop} (hsm : ¬sm)
    (hpar : ∀ g, X.parity g = 1 ↔ (φ g : O) ∈ P) (hXfib : X.fibre = 1) {ends : List ℕ}
    (hsub : ∀ e ∈ X.ends, e ∈ ends) (hev : ∀ e ∈ X.ends, IsEvenEnd X.parity (X.mark e))
    (hmark : ∀ e ∈ ends, (X.mark e).Injective) (edge : ℕ → V)
    (hedge : ∀ e ∈ ends, T.Adj v (edge e) ∧
      ∀ g, g ∈ (X.mark e).range ↔ (φ g : O) • edge e = edge e)
    (horb : ∀ e ∈ ends, ∀ e' ∈ ends, ∀ g, (φ g : O) • edge e = edge e' → e = e')
    (honto : ∀ w, T.Adj v w → ∃ e ∈ ends, ∃ g, (φ g : O) • edge e = w) :
    ∃ (k : ℕ) (D : LatticeData (listedGroup Q) (Fin k)),
      D.IsCertificate (ρ.comp φ.toMonoidHom) X.parity.ker ∧ D.Marks ends X.mark ∧
        IsStandardVertex X sm := by
  have hker : (P.subgroupOf (stabilizer O v)).comap φ.toMonoidHom = X.parity.ker :=
    Subgroup.ext fun g => (hpar g).symm
  obtain ⟨k, D, hD⟩ := exists_certificate_of_listed hρ hΓ htrans φ
  obtain ⟨e, he, hall, -⟩ :=
    h.exists_certificate_edges hv hfib φ ρ hρ hΓ htrans c hc hequiv hinj hcusp hD
  have hconj : ∀ (g z : listedGroup Q) (w : V),
      (φ (g⁻¹ * z * g) : O) • w = w ↔ (φ z : O) • (φ g : O) • w = (φ g : O) • w := fun g z w => by
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]
  have hm : D.Marks ends X.mark := by
    refine ⟨hmark, fun d hd => ?_, fun d hd d' hd' x hx => ?_, fun j => ?_⟩
    · obtain ⟨j, g, hg⟩ := hall _ (hedge d hd).1
      refine ⟨j, g, fun z => ?_⟩
      rw [(hedge d hd).2, (he j).2, hconj, hg]
    · have hadj : T.Adj v ((φ x : O) • edge d') := by
        have := h.preservesAdj (φ x : O) (hedge d' hd').1
        rwa [(φ x).2] at this
      obtain ⟨a, ha, b, hb, hav, haw, -, -, hind⟩ := h.noncyclic (hedge d hd).1
      have ha1 : a ≠ 1 := fun e => one_ne_zero (hind 1 0 (by simp [e])).1
      obtain ⟨z, hz⟩ := φ.surjective ⟨a, hav⟩
      have hzd : z ∈ (X.mark d).range := ((hedge d hd).2 z).2 (by rw [hz]; exact haw)
      have hax : a • (φ x : O) • edge d' = (φ x : O) • edge d' := by
        have := (hconj x z _).1 (((hedge d' hd').2 _).1 ((hx z).1 hzd))
        rwa [hz] at this
      have hw : edge d = (φ x : O) • edge d' := by
        by_contra hne
        exact ha1 (h.eq_one_of_two_edges hv hfib (hedge d hd).1 hadj hne ha hav haw hax)
      exact (horb d' hd' d hd x hw.symm).symm
    · obtain ⟨d, hd, g, hg⟩ := honto _ (he j).1
      refine ⟨d, hd, g⁻¹, fun z => ?_⟩
      rw [(hedge d hd).2, (he j).2, ← hg, ← hconj,
        show g⁻¹ * ((g⁻¹)⁻¹ * z * g⁻¹) * g = z by group]
  rw [hker] at hD
  exact ⟨k, D, hD, hm, isStandardVertex_lattice hsm hD hm hsub hXfib hev fun a ha hfin => by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have hφ := h.torsionFree _ ((hpar a).1 ha) n hn
      (by rw [← SubgroupClass.coe_pow, ← map_pow, hpow, map_one]; rfl)
    exact φ.injective (Subtype.ext (hφ.trans (by rw [map_one]; rfl)))⟩

end LowDimensionalTopology.Splitting.IsRigidSplitting
