/-
Poincaré–Lefschetz duality for the dimensions of relative cohomology.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Comparison
import Canon.Lemmas.Manifold.LocalCohomology.PoincareLefschetz
import Canon.Lemmas.Manifold.LocalCohomology.Relative

/-!
# The dimensions of relative cohomology in complementary degrees

Let `M` be a compact oriented manifold of dimension `k + 1` whose boundary is the disjoint union
of two closed sets `R₁` and `R₂`.  By Poincaré–Lefschetz duality `H^p(M, R₁; ℝ)` and
`H^q(M, R₂; ℝ)` have the same dimension when `p + q = k + 1`.

## Main result

* `Manifold.finrank_relativeCohomology_eq_of_add_eq`
-/

open Set Module AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

open LocalCohomology DeRhamPeriods

universe u

variable {k : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M] {R₁ R₂ : Set M}

/-- One half of the equality of dimensions. -/
private theorem finrank_le (o : Orientation (𝓡∂ (k + 1)) M) (hR₁ : IsClosed R₁)
    (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂) (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂)
    {p q : ℕ} (hdim : p + q = k + 1) :
    finrank ℝ (relativeCohomology ℝ M ℝ R₁ p) ≤ finrank ℝ (relativeCohomology ℝ M ℝ R₂ q) := by
  have h₁ := eventually_mem_of_boundary_eq_union hR₂ hd hb
  have h₂ := eventually_mem_of_boundary_eq_union hR₁ hd.symm (hb.trans (union_comm _ _))
  have hs₁ : R₁ ⊆ (𝓡∂ (k + 1)).boundary M := hb ▸ subset_union_left
  have hs₂ : R₂ ⊆ (𝓡∂ (k + 1)).boundary M := hb ▸ subset_union_right
  obtain ⟨e₁, -⟩ := exists_relativeDeRham_equiv hR₁ hs₁ h₁ p
  obtain ⟨e₂, -⟩ := exists_relativeDeRham_equiv hR₂ hs₂ h₂ q
  rw [← e₁.finrank_eq, ← e₂.finrank_eq]
  have hfin := finiteDimensional_relative hR₂ hs₂ h₂ q
  set Z₁ := cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) (univ : Set M) p
  set Z₂ := cocyclesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) (univ : Set M) q
  set B₁ := (coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₁) univ p).comap Z₁.subtype
  set B₂ := (coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ q).comap Z₂.subtype
  have hE : p + q = finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
    hdim.trans finrank_euclideanSpace_fin.symm
  have hc : ∀ m, ∀ θ ∈ smoothFormsOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ m,
      θ ∈ compactFormsIn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ m :=
    fun m θ hθ => ⟨hθ, univ, isCompact_univ, subset_rfl, fun x hx => (hx (mem_univ x)).elim⟩
  -- the pairing
  let Φ : Z₁ →ₗ[ℝ] Dual ℝ Z₂ := LinearMap.mk₂ ℝ (fun η θ => pairing o η.1 θ.1)
    (fun η η' θ => pairing_add_left o hE isOpen_univ η.2.1 η'.2.1 (hc q _ θ.2.1))
    (fun t η θ => pairing_smul_left o hE t η.1 θ.1)
    (fun η θ θ' => pairing_add_right o hE isOpen_univ η.2.1 (hc q _ θ.2.1) (hc q _ θ'.2.1))
    fun t η θ => pairing_smul_right o hE t η.1 θ.1
  have hker : LinearMap.ker Φ ≤ B₁ := fun η hη =>
    mem_coboundariesOn_of_pairing_eq_zero_relative hR₁ hR₂ hd hb hdim η.2 fun θ hθ =>
      LinearMap.congr_fun (LinearMap.mem_ker.1 hη) ⟨θ, hθ⟩
  have hrange : LinearMap.range Φ ≤ B₂.dualAnnihilator := by
    rintro _ ⟨η, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).2 fun θ hθ => ?_
    refine pairing_coboundary_eq_zero (isStokesPair_tangentialZero o hb.subset) hE isOpen_univ
      η.2 ?_
    obtain ⟨θ, hθZ⟩ := θ
    change θ ∈ coboundariesOn (I := 𝓡∂ (k + 1)) (tangentialZero R₂) univ q at hθ
    cases q with
    | zero => exact (Submodule.mem_bot ℝ).2 (funext fun x => hθ x (mem_univ x))
    | succ m =>
      obtain ⟨α, hα, hαd⟩ := hθ
      exact ⟨α, hc m α hα, fun x => hαd x (mem_univ x)⟩
  have hfin' : FiniteDimensional ℝ B₂.dualAnnihilator :=
    Module.Finite.equiv B₂.dualQuotEquivDualAnnihilator
  have hfin'' : FiniteDimensional ℝ (LinearMap.range Φ) := Submodule.finiteDimensional_of_le hrange
  have : FiniteDimensional ℝ (Z₁ ⧸ LinearMap.ker Φ) :=
    Module.Finite.equiv Φ.quotKerEquivRange.symm
  calc finrank ℝ (Z₁ ⧸ B₁) ≤ finrank ℝ (Z₁ ⧸ LinearMap.ker Φ) :=
        LinearMap.finrank_le_finrank_of_surjective (Submodule.factor_surjective hker)
    _ = finrank ℝ (LinearMap.range Φ) := Φ.quotKerEquivRange.finrank_eq
    _ ≤ finrank ℝ B₂.dualAnnihilator := Submodule.finrank_mono hrange
    _ = finrank ℝ (Dual ℝ (Z₂ ⧸ B₂)) := B₂.dualQuotEquivDualAnnihilator.finrank_eq.symm
    _ = finrank ℝ (Z₂ ⧸ B₂) := Subspace.dual_finrank_eq

/-- **Poincaré–Lefschetz duality for dimensions.**  If the boundary of a compact oriented manifold
`M` of dimension `k + 1` is the disjoint union of two closed sets `R₁` and `R₂`, the cohomology of
`(M, R₁)` in degree `p` has the dimension of that of `(M, R₂)` in degree `k + 1 - p`. -/
theorem finrank_relativeCohomology_eq_of_add_eq (o : Orientation (𝓡∂ (k + 1)) M)
    (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂) (hd : Disjoint R₁ R₂)
    (hb : (𝓡∂ (k + 1)).boundary M = R₁ ∪ R₂) {p q : ℕ} (hdim : p + q = k + 1) :
    finrank ℝ (relativeCohomology ℝ M ℝ R₁ p) = finrank ℝ (relativeCohomology ℝ M ℝ R₂ q) :=
  le_antisymm (finrank_le o hR₁ hR₂ hd hb hdim)
    (finrank_le o hR₂ hR₁ hd.symm (hb.trans (union_comm _ _)) ((add_comm q p).trans hdim))

end Manifold
