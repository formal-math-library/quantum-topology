/-
Vertices whose fibre is inverted by a reflection.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FibredVertex
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.FlipSplitting
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalChamber

/-!
# Horizontal vertices

Let the group of a double extended by the flip act on a tree that extends the tree of a torus
decomposition of the double, and let the stabiliser of a vertex with a fibre be a mirror group.
If a mirror inverts the fibre the vertex has a horizontal model.

## Main results

* `LowDimensionalTopology.Chambers.exists_horizontalModel_of_vertexFibre`.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Canon (Piece TwoSidedCut manifoldBoundary)
open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter LowDimensionalTopology.Splitting
open LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Chambers

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [ConnectedSpace M] {D : Doubling X M} {a₀ : D.seam} {C : TwoSidedCut M}

/-- **A vertex whose fibre a reflection inverts has a horizontal model.** -/
theorem exists_horizontalModel_of_vertexFibre (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
    {F : FibrationChoice M} {v : Piece (D.base a₀) C.surfaceᶜ}
    {t : FundamentalGroup M (D.base a₀)} (ht : IsVertexFibre C F v t)
    {W : Type} [MulAction (D.FlipGroup a₀) W] {T : SimpleGraph W} {small : Set W}
    {fib : W → D.FlipGroup a₀}
    (hsplit : IsRigidSplitting
      (SemidirectProduct.inl : FundamentalGroup M (D.base a₀) →* D.FlipGroup a₀).range T small fib)
    {ι : Piece (D.base a₀) C.surfaceᶜ → W}
    (hstab : ∀ g, (SemidirectProduct.inl g : D.FlipGroup a₀) • ι v = ι v ↔ g • v = v)
    (hv : ι v ∉ small) (hfibv : fib (ι v) = SemidirectProduct.inl t)
    {ν : Piece (D.base a₀) C.surfaceᶜ → W}
    (hν : ∀ a, (C.graph (D.base a₀)).Adj v a → T.Adj (ι v) (ν a))
    (hνinj : ∀ a b, (C.graph (D.base a₀)).Adj v a → (C.graph (D.base a₀)).Adj v b → ν a = ν b →
      a = b)
    (hνsurj : ∀ z, T.Adj (ι v) z → ∃ a, (C.graph (D.base a₀)).Adj v a ∧ ν a = z)
    (hνsmul : ∀ g a, g • v = v → (SemidirectProduct.inl g : D.FlipGroup a₀) • ν a = ν (g • a))
    {G J : Type} [Group G] {H : J → Subgroup G}
    (Φ : MirrorGroup H ≃* stabilizer (D.FlipGroup a₀) (ι v))
    (hΦ : ∀ a, SemidirectProduct.rightHom (Φ a : D.FlipGroup a₀) = MirrorGroup.parity H a)
    {j₀ : J} (hinv : (Φ (MirrorGroup.mirror H j₀) : D.FlipGroup a₀) * SemidirectProduct.inl t *
      (Φ (MirrorGroup.mirror H j₀) : D.FlipGroup a₀) = (SemidirectProduct.inl t)⁻¹) :
    ∃ N : VertexModel T (SemidirectProduct.rightHom : D.FlipGroup a₀ →* Multiplicative (ZMod 2))
        (ι v),
      IsHorizontalKindModel N ∧
      (∀ sm : Prop, ¬ sm → IsStandardVertex { N.vertex with ends := N.glued } sm) ∧
      ∃ i k : ℤ, i ≠ 0 ∧ k ≠ 0 ∧ N.fibreVal ^ i = fib (ι v) ^ k := by
  obtain ⟨ε, g, r, n, α, β, e, a, hn, hg, hα, -, htv, hte, ha, hfix, hinj, hcov⟩ :=
    exists_fibredVertex hM hirr hbdM h hne hC ht
  have hker := SemidirectProduct.range_inl_eq_ker_rightHom (φ := D.flipAction a₀)
  obtain ⟨e', y, hfib, hadj, hfix', hinj', hcov'⟩ := exists_evenVertex
    (χ := SemidirectProduct.rightHom) SemidirectProduct.inl_injective hker
    (S := C.graph (D.base a₀))
    hstab hν hνinj hνsurj hνsmul
    (fun p b hp hb => by
      have := C.preservesAdj p hb
      rwa [hp] at this)
    Φ hΦ e hte htv a ha hfix hinj hcov
  rw [hker] at hsplit
  refine exists_horizontalKindModel hsplit hv Φ hΦ hn hα hg e' (by rw [hfibv]; exact hfib) y hadj
    hfix' hinj' hcov' (j₀ := j₀) (Φ.injective (Subtype.ext ?_))
  rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  rcases hfib with h1 | h1 <;> rw [h1]
  · exact hinv
  · have hsq : (Φ (MirrorGroup.mirror H j₀) : D.FlipGroup a₀) *
        Φ (MirrorGroup.mirror H j₀) = 1 := by
      rw [← Subgroup.coe_mul, ← map_mul, MirrorGroup.mirror_mul_self, map_one, OneMemClass.coe_one]
    have := congrArg (·⁻¹) hinv
    simp only [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right hsq] at this
    rw [inv_inv, mul_assoc]
    exact this

end LowDimensionalTopology.Chambers

end
