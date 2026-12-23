/-
First cohomology of a 3-manifold group with coefficients in the division ring of its group algebra.
-/
import Canon.Bridge.Proofs.VirtualFibring.CoverHomology
import Canon.Lemmas.GroupTheory.VirtualFibring.ChainVanishing
import Canon.Bridge.Proofs.VirtualFibring.CoverFillings
import Canon.Lemmas.Triangulation.UniversalChains.RationalChains
import Canon.Manifold3.VirtualFibringCriterion.Proofs.EulerCount
import Canon.Manifold3.VirtualFibringCriterion.Proofs.SubgroupHeight
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# First cohomology over the division ring

For a compact irreducible orientable 3-manifold with toral or empty boundary whose infinite
fundamental group has a rational chain, crossed homomorphisms of the group into modules over a
division ring with independent cosets are principal.

The simply connected covering has no homology in degrees one and two, so the chains of a
triangulation are exact in degree two over the rational group algebra and, by the heights of
characters of subgroups of finite index, high one-cycles bound high chains.  As the Euler
characteristic is zero the algebra of `VirtualFibring.IsChain.exists_eq_smul_sub` applies.

* `Manifold3.exists_eq_smul_sub_fundamentalGroup`
-/

open Canon MonoidAlgebra
open VirtualFibring (rows CosetIndependent divClosure)
open scoped Manifold ContDiff Topology Matrix

universe u

namespace Manifold3

/-- **Crossed homomorphisms of the group of a 3-manifold are principal.** -/
theorem exists_eq_smul_sub_fundamentalGroup {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (hirr : IsIrreducible M)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hbd : HasToroidalBoundary M) {x₀ : M}
    [Infinite (FundamentalGroup M x₀)] (hchain : Group.HasRationalChain (FundamentalGroup M x₀))
    {D : Type u} [DivisionRing D] {ι : FundamentalGroup M x₀ →* D} (hι : CosetIndependent ι)
    (J : MonoidAlgebra ℚ (FundamentalGroup M x₀) →+* D)
    (hJ : ∀ g, J (of ℚ _ g) = ι g)
    (V : Type u) [AddCommGroup V] [Module D V] (d : FundamentalGroup M x₀ → V)
    (hd : ∀ g h, d (g * h) = d g + ι g • d h) :
    ∃ v : V, ∀ g, d g = ι g • v - v := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Group.FG (FundamentalGroup M x₀) := Canon.fundamentalGroup_fg (𝓡∂ 3)
  obtain ⟨E, _, p, hp, hps, _, _, hH1, hH2⟩ :=
    hirr.exists_simplyConnected_covering_acyclic hor
  obtain ⟨e₀, he₀⟩ := hps x₀
  obtain ⟨T⟩ := nonempty_triangulationB (M := M) TopManifold.IsTopologicalManifold.of_chartedSpace
  have γ : ∀ x, Path.Homotopic.Quotient x₀ x := fun x =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  obtain ⟨G, hG, hG0⟩ := VirtualFibring.exists_isChain
    (f := MonoidHom.id (FundamentalGroup M x₀)) Function.injective_id hchain
  rw [MonoidHom.range_eq_top_of_surjective _ Function.surjective_id] at hG0
  have hnv : Nonempty (T.Simplex 0) := by
    have : Nonempty M := ⟨x₀⟩
    obtain ⟨v⟩ := T.nonempty_fin_numVertices
    exact ⟨⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩⟩
  have hexact : ∀ z, z ᵥ* rows (T.universalBoundary γ 1) = 0 →
      ∃ u, u ᵥ* rows (T.universalBoundary γ 2) = z := fun z hz =>
    VirtualFibring.exists_vecMul_rows_eq
      (fun z hz => T.exists_mulVec_eq_of_cycles_bound γ hp he₀ hH2 hz) hz
  have hfill : ∀ N : Subgroup (FundamentalGroup M x₀), N.Normal → N.FiniteIndex →
      ∀ χ : N →* Multiplicative ℤ, Function.Surjective χ →
      ∀ φ : FundamentalGroup M x₀ → ℝ, (∀ (k : N) g, φ (k * g) = (χ k).toAdd + φ g) →
      ∀ r : ℝ, ∃ r' : ℝ, ∀ z, z ᵥ* rows (T.universalBoundary γ 0) = 0 →
        (∀ p, ∀ g ∈ (z p).coeff.support, r' ≤ φ g) →
        ∃ w, w ᵥ* rows (T.universalBoundary γ 1) = z ∧
          ∀ q, ∀ g ∈ (w q).coeff.support, r ≤ φ g := by
    intro N _ _ χ hχ φ hφ r
    obtain ⟨k₀, hk₀⟩ := hχ (Multiplicative.ofAdd 1)
    have hne : χ⁻¹ ≠ 1 := fun h0 => by
      have := DFunLike.congr_fun h0 k₀
      rw [MonoidHom.inv_apply, MonoidHom.one_apply, inv_eq_one, hk₀] at this
      exact one_ne_zero (Multiplicative.ofAdd.injective this : (1 : ℤ) = 0)
    obtain ⟨h, hequiv, hhigh⟩ := exists_height_of_subgroup N hne hp he₀
    let c : FundamentalGroup M x₀ → ℝ := fun g =>
      if hg : g ∈ N then (((χ⁻¹ : N →* Multiplicative ℤ) ⟨g, hg⟩).toAdd : ℝ) else 0
    have hcol : ∀ g, ∀ n ∈ N, φ (g * n)⁻¹ = φ g⁻¹ + c n := fun g n hn => by
      have := hφ (⟨n, hn⟩ : N)⁻¹ g⁻¹
      rw [Subgroup.coe_inv, map_inv] at this
      rw [mul_inv_rev, this]
      simp [c, hn, add_comm]
    obtain ⟨r', hr'⟩ := T.exists_high_filling γ hp he₀ N c (fun g => φ g⁻¹) hcol h
      (fun g hg x q => by simp [c, hg, hequiv ⟨g, hg⟩ x q]) hH1 hhigh r
    refine ⟨r', fun z hz hzr => ?_⟩
    exact VirtualFibring.exists_vecMul_rows_eq_of_support (P := fun _ g => r' ≤ φ g)
      (Q := fun _ g => r ≤ φ g) hr' hz hzr
  have hle := (card_simplex_add_eq_of_hasToroidalBoundary hbd T).ge
  let _ : Module (divClosure ι (G 0)) V := Module.compHom V (divClosure ι (G 0)).subtype
  obtain ⟨v, hv⟩ := hG.exists_eq_smul_sub hι hG0 J hJ (rows (T.universalBoundary γ 0))
    (rows (T.universalBoundary γ 1)) (rows (T.universalBoundary γ 2))
    (T.rows_universalBoundary_mul γ 0) (T.lift_sum_rows_universalBoundary γ)
    (T.exists_vecMul_rows_eq_single γ ⟨p, hp.continuous⟩ hp he₀) hexact hle hfill d
    fun g k => hd g k
  exact ⟨v, fun g => hv g⟩

end Manifold3
