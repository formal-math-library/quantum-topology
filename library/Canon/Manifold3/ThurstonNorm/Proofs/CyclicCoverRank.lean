/-
The rational rank of an infinite cyclic cover is bounded by the Thurston norm.
-/
import Canon.Lemmas.CircleFibration.ConnectedPiece
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.ThurstonNorm.Proofs.BoundaryTorusClass
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive

/-!
# The rational rank of an infinite cyclic cover and the Thurston norm

If the infinite cyclic cover of a class of a compact 3-manifold has first homology of finite
rational rank, this rank is at most the norm of the class plus two.  If in addition the class
generates the first cohomology and the boundary consists of at least one torus, the piece of a
dual surface that bounds the rank meets the boundary, and the rank is at most the norm plus one.

## Main results

* `Manifold3.finrank_le_thurstonNormOfHom_add_two`
* `Manifold3.finrank_le_thurstonNormOfHom_add_one`
-/

open Set Topology Module
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold (𝓡∂ 3) ∞ M] in
/-- An openly embedded product of a surface without boundary circles with the line avoids the
boundary. -/
theorem notMem_boundary_of_isOpenEmbedding {C : Type*} [TopologicalSpace C] {g : ℕ}
    (hC : Surface.IsOfType C g 0 0) {Φ : C × ℝ → M} (hΦ : IsOpenEmbedding Φ) (p : C × ℝ) :
    Φ p ∉ (𝓡∂ 3).boundary M := by
  rw [← TopManifold.boundary_eq_modelBoundary,
    TopManifold.mem_boundary_iff_of_isOpenEmbedding hΦ]
  have hpl : Surface.IsPlanarAt p.1 := by
    by_contra h
    have h1 : p.1 ∈ TopManifold.boundary 2 C :=
      hC.topManifold_boundary_eq_setOf_not_isPlanarAt ▸ h
    rwa [hC.topManifold_boundary_eq_empty_iff.2 rfl] at h1
  obtain ⟨Θ, hΘ⟩ := TopManifold.exists_chart_prod (k := 2) (m := 1) hpl
    (x := p.2) ⟨((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).symm).toOpenPartialHomeomorph, mem_univ _⟩
  exact TopManifold.notMem_boundary_of_mem_source Θ hΘ

variable {x₀ : M} {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}

omit [SecondCountableTopology M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- **The rank is at most the norm plus two.** -/
theorem finrank_le_thurstonNormOfHom_add_two (hφ : Function.Surjective φ)
    [FiniteDimensional ℚ (Alexander.Module φ hφ →+ ℚ)] :
    (finrank ℚ (Alexander.Module φ hφ →+ ℚ) : ℕ∞) ≤ thurstonNormOfHom φ + 2 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rcases eq_or_ne (thurstonNormOfHom φ) ⊤ with h | h
  · rw [h, top_add]; exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
  obtain ⟨S, c, hS, hc, hcm⟩ := exists_dualSurface_le hm.ge
  obtain ⟨C, g, n, Φ, G, -, hle, -, -, -, -, hpos, hzero⟩ := hS.exists_piece_finrank_le hφ hc
  rw [← hm]
  have : Surface.chiMinusOfType g n = 2 * g + n - 2 := rfl
  have key : finrank ℚ (Alexander.Module φ hφ →+ ℚ) ≤ m + 2 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · have := hzero hn
      omega
    · have := hpos hn
      omega
  exact_mod_cast key

/-- **With a boundary torus and one class, the rank is at most the norm plus one.** -/
theorem finrank_le_thurstonNormOfHom_add_one (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) (hk : k ≠ 0) (hφ : Function.Surjective φ)
    (hgen : ∀ ψ : FundamentalGroup M x₀ →* Multiplicative ℤ, ∃ m : ℤ, ψ = φ ^ m)
    [FiniteDimensional ℚ (Alexander.Module φ hφ →+ ℚ)] :
    (finrank ℚ (Alexander.Module φ hφ →+ ℚ) : ℕ∞) ≤ thurstonNormOfHom φ + 1 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  rcases eq_or_ne (thurstonNormOfHom φ) ⊤ with h | h
  · rw [h, top_add]; exact le_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
  obtain ⟨S, c, hS, hc, hcm⟩ := exists_dualSurface_le hm.ge
  obtain ⟨C, g, n, Φ, G, htype, hle, hΦ, hG, -, hoff, hpos, -⟩ :=
    hS.exists_piece_finrank_le hφ hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    obtain ⟨i, ψ, δ, hψ⟩ := τ.exists_class_ne_one_on_torus o hk
    apply hψ
    set U : Set M := (Φ '' {p | p.2 = 0})ᶜ
    have hmem : ∀ z, τ.torus i z ∈ U := by
      rintro z ⟨p, -, hp⟩
      refine notMem_boundary_of_isOpenEmbedding htype hΦ p ?_
      rw [hp, ← τ.iUnion_range]
      exact mem_iUnion.2 ⟨i, mem_range_self z⟩
    let τU : C(Circle × Circle, U) := ⟨fun z => ⟨τ.torus i z, hmem z⟩,
      (τ.isEmbedding i).continuous.subtype_mk _⟩
    let a : U := τU (1, 1)
    obtain ⟨η⟩ : Nonempty (Path x₀ (a : M)) := ⟨PathConnectedSpace.somePath _ _⟩
    set E := FundamentalGroup.fundamentalGroupMulEquivOfPath η
    obtain ⟨j, hj⟩ := hgen (ψ.comp E.toMonoidHom)
    obtain ⟨δ', hδ'⟩ := E.surjective
      (FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) δ)
    have h0 : φ δ' = 1 := by
      have h1 := hoff a (FundamentalGroup.map τU (1, 1) δ)
      rw [← FundamentalGroup.map_comp_apply] at h1
      have h2 : FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) δ =
          FundamentalGroup.map ((⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)).comp τU)
            (1, 1) δ := rfl
      rw [h2] at hδ'
      rw [← hG δ']
      refine Eq.trans ?_ h1
      rw [← hδ', FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
      exact ((Circle.ofAdd_round_monodromy_exp _ _).trans
        (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _).symm).trans
        (Circle.ofAdd_round_monodromy_exp _ _).symm
    have h3 := DFunLike.congr_fun hj δ'
    rw [MonoidHom.zpow_apply, h0, one_zpow] at h3
    rw [← hδ']
    exact h3
  · have := hpos hn
    have : Surface.chiMinusOfType g n = 2 * g + n - 2 := rfl
    rw [← hm]
    have key : finrank ℚ (Alexander.Module φ hφ →+ ℚ) ≤ m + 1 := by omega
    exact_mod_cast key

end Manifold3
