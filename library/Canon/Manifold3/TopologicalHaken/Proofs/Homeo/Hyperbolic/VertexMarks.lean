/-
The cusps of a certificate of a lattice vertex are the orbits of its edges.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspSubgroups
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.CertificateEdges
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CertificateOfLattice
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.ExactPair
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.LatticeVertex

/-!
# Marks of lattice vertices

Let the stabiliser of a vertex of a rigid splitting be a group of isometries as in
`LowDimensionalTopology.Splitting.IsRigidSplitting.exists_latticeVertex`.  In every certificate of that
group the stabilisers of the cusps are then stabilisers of edges at the vertex, one for each
orbit, so the marks of the edges are marks of the cusps.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting.exists_certificate_edges`.
* `LowDimensionalTopology.exists_certificate_of_listed`: a listed vertex group has a certificate.
-/

open MulAction Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

open NormalSurfaces.Conjugacy

/-- **A listed group isomorphic to a group of isometries with a lattice has certificates.** -/
theorem exists_certificate_of_listed {S : Type*} [Group S] {K : Subgroup S} [K.Normal]
    [K.FiniteIndex] {ρ : S →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} (hρ : Function.Injective ρ)
    (hΓ : IsTorsionFreeLattice (K.map ρ))
    (htrans : ∀ a, ∀ g ∈ cuspStab (K.map ρ) a, (∀ x, (a (g x)).height = (a x).height) →
      ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x))
    {Q : Presentation} (φ : listedGroup Q ≃* S) :
    ∃ (k : ℕ) (D : LatticeData (listedGroup Q) (Fin k)),
      D.IsCertificate (ρ.comp φ.toMonoidHom) (K.comap φ.toMonoidHom) := by
  have hmap : (K.comap φ.toMonoidHom).map (ρ.comp φ.toMonoidHom) = K.map ρ := by
    rw [← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective φ.surjective]
  have : (K.comap φ.toMonoidHom).FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective _ φ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨k, D, -, -, ⟨m, N, hD⟩, -⟩ := exists_strictCertificate (ρ := ρ.comp φ.toMonoidHom)
    (hρ.comp φ.injective)
    (K.comap φ.toMonoidHom) (hmap ▸ hΓ) (hmap ▸ htrans) (mk' 0 1 one_pos) (Set.finite_range _)
    (closure_range_listedGen Q) 1 one_pos
  exact ⟨k, D, hD.isCertificate⟩

namespace Splitting.IsRigidSplitting

universe u

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V} {P : Subgroup O}
  [P.Normal] {small : Set V} {fibre : V → O}

/-- **Marks of a lattice vertex.**  For every certificate of the stabiliser the groups of the
cusps are the stabilisers of representatives of the orbits of edges at the vertex. -/
theorem exists_certificate_edges (h : IsRigidSplitting P T small fibre) {v : V} (hv : v ∉ small)
    (hfib : fibre v = 1) {G J : Type} [Group G] [Finite J] (φ : G ≃* stabilizer O v)
    [(P.subgroupOf (stabilizer O v)).FiniteIndex]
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
    {D : LatticeData G J} {σ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (hD : D.IsCertificate σ ((P.subgroupOf (stabilizer O v)).comap φ.toMonoidHom)) :
    ∃ e : J → V, (∀ j, T.Adj v (e j) ∧ ∀ g, g ∈ D.stab j ↔ (φ g : O) • e j = e j) ∧
      (∀ w, T.Adj v w → ∃ j, ∃ g : G, (φ g : O) • e j = w) ∧
      ∀ (i j : J) (g : G), (φ g : O) • e i = e j → i = j := by
  classical
  let P' := P.subgroupOf (stabilizer O v)
  let K := P'.comap φ.toMonoidHom
  let : MulAction G V := MulAction.compHom V ((stabilizer O v).subtype.comp φ.toMonoidHom)
  have hsmul : ∀ (g : G) (w : V), g • w = (φ g : O) • w := fun _ _ => rfl
  have hKP : ∀ {g : G}, g ∈ K → (φ g : O) ∈ P := fun hg => hg
  have : K.FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective _ φ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  have hmap : K.map (φ.toMonoidHom) = P' :=
    Subgroup.map_comap_eq_self_of_surjective φ.surjective _
  have htf : ∀ g ∈ K, IsOfFinOrder g → g = 1 := fun g hg hfin => by
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have := h.torsionFree _ (hKP hg) n hn
      (by rw [← SubgroupClass.coe_pow, ← map_pow, e, map_one]; rfl)
    exact φ.injective (Subtype.ext (this.trans (by rw [map_one]; rfl)))
  obtain ⟨Φ, hΦ⟩ := exists_isometry_conj le_rfl (ρ := ρ.comp φ.toMonoidHom) (ρ' := σ)
    (hρ.comp φ.injective) hD.injective K K (by rwa [← Subgroup.map_map, hmap])
    (hD.isTorsionFreeLattice htf) (MulEquiv.refl G) (Subgroup.map_id K)
  obtain ⟨e, he, honto, horb⟩ := hD.exists_edges (V := V) (N := {w | T.Adj v w}) htf
    (fun g w hw => by
      have := h.preservesAdj (φ g : O) hw
      rwa [(φ g).2] at this)
    (fun w hw x hx y hy hxw hyw => by
      have := h.commute hw _ (hKP hx) _ (hKP hy) (φ x).2 hxw (φ y).2 hyw
      exact φ.injective (Subtype.ext (by simpa using this.eq)))
    (fun w hw w' hw' x hx hxw hxw' => or_iff_not_imp_right.2 fun hne => φ.injective (Subtype.ext
      ((h.eq_one_of_two_edges hv hfib hw hw' hne (hKP hx) (φ x).2 hxw hxw').trans
        (by rw [map_one]; rfl))))
    (fun L hL hiso => by
      obtain ⟨f⟩ := hiso
      let ψ : L →* P' := (φ.toMonoidHom.comp L.subtype).codRestrict P' fun g => hL g.2
      have hψ : Function.Injective ψ := fun a b e =>
        Subtype.ext (φ.injective (congrArg Subtype.val e))
      obtain ⟨w, hw, hfix⟩ := hcusp ψ.range ⟨(MonoidHom.ofInjective hψ).symm.trans f⟩
      exact ⟨w, hw, fun g hg => hfix _ ⟨⟨g, hg⟩, rfl⟩⟩)
    (fun w hw => by
      obtain ⟨k, hk1, hfb⟩ := hc w hw
      have hkw : ((k : stabilizer O v) : O) • w = w := by
        have hadj : T.Adj v (((k : stabilizer O v) : O) • w) := by
          have := h.preservesAdj ((k : stabilizer O v) : O) hw
          rwa [(k : stabilizer O v).2] at this
        refine hinj _ _ hadj hw ?_
        rw [← hequiv w hw]
        have : cuspPoint (c w) ∈ fixedBoundary (ρ k) := by rw [hfb]; rfl
        exact this
      obtain ⟨g, hg⟩ := φ.surjective (k : stabilizer O v)
      have hr : (ρ.comp P'.subtype).range = P'.map ρ := by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]
      have hmem : ρ k ∈ cuspStab (ρ.comp P'.subtype).range (c w) :=
        ⟨⟨k, rfl⟩, by
          have : cuspPoint (c w) ∈ fixedBoundary (ρ k) := by rw [hfb]; rfl
          exact this⟩
      have hk1' : ρ k ≠ 1 := fun e => hk1 (Subtype.ext (hρ (e.trans (map_one ρ).symm)))
      obtain ⟨u, hu⟩ := exists_translation_of_parabolic (r := ρ.comp P'.subtype)
        (by rw [hr]; exact htrans) (by rwa [hr]) hmem hk1' (hfb ▸ Set.subsingleton_singleton) hmem
      refine ⟨g, show φ g ∈ P' by rw [hg]; exact k.2, fun e => hk1 (Subtype.ext ?_),
        show (φ g : O) • w = w by rw [hg]; exact hkw,
        linearRep Φ (cuspVector (c w) 1),
        linearRep Φ (linearRep (c w)⁻¹ ((1 : ℝ)⁻¹ • horizontalVector u)),
        (isFutureNull_cuspVector (c w) one_pos).map Φ, ?_, ?_⟩
      · rw [← hg, e, map_one]
        rfl
      · rw [lorentzProd_linearRep, lorentzProd_translationVector_cuspVector]
      · have hconj : σ g = Φ * ρ k * Φ⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, ← hg]
          ext x
          exact (hΦ g x).symm
        rw [hconj]
        exact (isTranslation_cuspVector one_pos hu).conj Φ)
  refine ⟨e, fun j => ⟨(he j).1, fun g => ?_⟩, honto, horb⟩
  rw [← (he j).2]
  rfl

end Splitting.IsRigidSplitting

end LowDimensionalTopology
