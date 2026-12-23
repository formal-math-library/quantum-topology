/-
The hyperbolic vertices of a closed splitting.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.TorusSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.LatticeVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PieceLattice
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.PiecePlanes

/-!
# Lattice vertices of a closed splitting

In the rigid splitting of a minimal torus decomposition of a closed manifold the stabiliser of a
vertex without fibre is the group of a hyperbolic piece.  So it is a lattice whose parabolic
fixed points are the edges at the vertex, as asked of a marked lattice vertex.

## Main results

* `LowDimensionalTopology.Chambers.exists_latticeVertex_closed`
-/

noncomputable section

open Set Function Topology MulAction Hyperbolic Hyperbolic.HalfSpaceModel
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)
open LowDimensionalTopology.Splitting (IsRigidSplitting)

namespace LowDimensionalTopology.Chambers

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}

/-- The subgroup that is everything has finite index in each subgroup. -/
theorem finiteIndex_top_subgroupOf {G : Type*} [Group G] (K : Subgroup G) :
    ((⊤ : Subgroup G).subgroupOf K).FiniteIndex :=
  ⟨by rw [Subgroup.top_subgroupOf, Subgroup.index_top]; exact one_ne_zero⟩

/-- **The lattice of a vertex without fibre**, with the edges at the vertex as its cusps. -/
theorem exists_latticeVertex_closed (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
    {F : FibrationChoice M} {small : Set (Piece x₀ C.surfaceᶜ)}
    {fibre : Piece x₀ C.surfaceᶜ → FundamentalGroup M x₀}
    (hsp : IsRigidSplitting (⊤ : Subgroup (FundamentalGroup M x₀)) (C.graph x₀) small fibre)
    {v : Piece x₀ C.surfaceᶜ} (hv : v ∉ small) (hfib : fibre v = 1)
    (hnone : ∀ t, ¬ IsVertexFibre C F v t) :
    ∃ (ρ : stabilizer (FundamentalGroup M x₀) v →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2))
      (c : Piece x₀ C.surfaceᶜ → (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)),
      Injective ρ ∧ IsTorsionFreeLattice
        (((⊤ : Subgroup (FundamentalGroup M x₀)).subgroupOf (stabilizer _ v)).map ρ) ∧
      (∀ a, ∀ g ∈ cuspStab
          (((⊤ : Subgroup (FundamentalGroup M x₀)).subgroupOf (stabilizer _ v)).map ρ) a,
        (∀ x, (a (g x)).height = (a x).height) →
          ∃ u, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) u (a x)) ∧
      (∀ w, (C.graph x₀).Adj v w →
        ∃ k : (⊤ : Subgroup (FundamentalGroup M x₀)).subgroupOf (stabilizer _ v), k ≠ 1 ∧
          fixedBoundary (ρ k) = {cuspPoint (c w)}) ∧
      (∀ w, (C.graph x₀).Adj v w → ∀ g : stabilizer (FundamentalGroup M x₀) v,
        boundaryMap (ρ g) (cuspPoint (c w)) =
          cuspPoint (c ((g : FundamentalGroup M x₀) • w))) ∧
      (∀ w w', (C.graph x₀).Adj v w → (C.graph x₀).Adj v w' →
        cuspPoint (c w) = cuspPoint (c w') → w = w') ∧
      ∀ H : Subgroup ((⊤ : Subgroup (FundamentalGroup M x₀)).subgroupOf (stabilizer _ v)),
        Nonempty (H ≃* Multiplicative (ℤ × ℤ)) → ∃ w, (C.graph x₀).Adj v w ∧
          ∀ g ∈ H,
            ((g : stabilizer (FundamentalGroup M x₀) v) : FundamentalGroup M x₀) • w = w := by
  obtain ⟨x, hx, γ, rfl⟩ := exists_rep v
  have hX := (piece_facts hM hirr hbdM h hne hC hx).1
  obtain ⟨H, hH⟩ := (((exists_hyperbolic_or_fibre hM hirr hbdM h hne hC (F := F) hx
    γ)).resolve_left fun ⟨t, ht⟩ => hnone t ht).2
  obtain ⟨f, hadj, -, -, hequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  have hinj := pieceHom_injective hM hirr hbdM h hne hC hx γ
  set v := Piece.of (cutSet_subset_compl C hx) (qmk γ)
  set P' := (⊤ : Subgroup (FundamentalGroup M x₀)).subgroupOf (stabilizer _ v)
  have : P'.FiniteIndex := finiteIndex_top_subgroupOf _
  let ι : P' →* FundamentalGroup M x₀ := (stabilizer _ v).subtype.comp P'.subtype
  have hιinj : Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hι : ι.range = (pieceHom hx γ).range := Subgroup.ext fun g =>
    ⟨fun ⟨k, hk⟩ => by rw [← hk]; exact exists_pieceHom_eq hx k.1.2,
      fun ⟨k, hk⟩ => ⟨⟨⟨g, by rw [← hk]; exact pieceHom_smul hx γ k⟩, Subgroup.mem_top _⟩, rfl⟩⟩
  let e : P' ≃* FundamentalGroup ↥(piece C x) (pieceBase hx) :=
    (MonoidHom.ofInjective hιinj).trans
      ((MulEquiv.subgroupCongr hι).trans (MonoidHom.ofInjective hinj).symm)
  obtain ⟨r, hr, hΓ, htrans⟩ := exists_latticeRep_toralPiece hX H hH (pieceBase hx)
  set r' := r.comp e.toMonoidHom with hr'def
  have hr'range : r'.range = r.range := by
    rw [hr'def, MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective,
      ← MonoidHom.range_eq_map]
  have hr' : Injective r' := hr.comp e.injective
  have hcusp : ∀ H : Subgroup P', Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w, (C.graph x₀).Adj v w ∧ ∀ g ∈ H,
        ((g : stabilizer (FundamentalGroup M x₀) v) : FundamentalGroup M x₀) • w = w :=
    fun K hK => by
    obtain ⟨iso⟩ := hK
    obtain ⟨w, hw, hfix⟩ := exists_neighbour_fixed hX H (pieceHom hx γ) hinj f hadj hequiv
      (K.map ι) ((Subgroup.map_le_range ι K).trans hι.le)
      ⟨(K.equivMapOfInjective ι hιinj).symm.trans iso⟩
    exact ⟨w, hw, fun g hg => hfix _ (Subgroup.mem_map_of_mem ι hg)⟩
  have hcent : ∀ g : stabilizer (FundamentalGroup M x₀) v,
      (∀ k ∈ P', g * k = k * g) → g = 1 := fun g hg => by
    let g' : P' := ⟨g, Subgroup.mem_top _⟩
    have h1 : r' g' = 1 := by
      refine eq_one_of_commute_lattice two_ne_zero (hr'range.symm ▸ hΓ) ?_
      rintro _ ⟨k, rfl⟩ p
      exact DFunLike.congr_fun (by
        rw [← map_mul, ← map_mul, show g' * k = k * g' from Subtype.ext (hg k k.2)] :
          r' g' * r' k = r' k * r' g') p
    exact congrArg Subtype.val (hr' (h1.trans (map_one r').symm) : g' = 1)
  obtain ⟨ρ, c, hρ, hρk, hmap, hc, hequiv', hci, -⟩ := hsp.exists_latticeVertex hv hfib r' hr'
    (hr'range ▸ hΓ) (hr'range ▸ htrans) hcent hcusp
  refine ⟨ρ, c, hρ, hmap ▸ hr'range ▸ hΓ, hmap ▸ hr'range ▸ htrans, fun w hw => ?_, hequiv', hci,
    hcusp⟩
  obtain ⟨k, hk, hkc⟩ := hc w hw
  exact ⟨k, hk, by rw [hρk]; exact hkc⟩

end LowDimensionalTopology.Chambers

end
