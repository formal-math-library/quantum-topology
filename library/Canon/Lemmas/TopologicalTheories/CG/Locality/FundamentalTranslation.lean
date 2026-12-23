/-
Translates of the fundamental cycle of a closed oriented manifold.
-/
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Ptolemy.LocalClass
import Canon.Lemmas.TopologicalTheories.CG.Locality.CupTranslation
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality

/-!
# Translates of a fundamental cycle

A fundamental chain of a closed oriented manifold is a cycle which generates the local homology.
If an isometry keeps the orientation, then the small cycle of the chain and its image differ by
the boundary of a chain of simplices smaller than the scale of the nerve.

## Main results

* `FarTopology.CG.isLocallyGenerating_of_fundamental`.
* `FarTopology.CG.exists_small_boundary`.
-/

open Finsupp SingularSubdivision AlgebraicTopology TopologicalFour.LTwo TopologicalFour.Twisted
open FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.CG

variable {X : Type} [MetricSpace X] {m : ℕ} {O : singularChain X (m + 1) → X → Prop}
  {z : singularChain X (m + 1)}

/-- A fundamental chain of the whole space is a cycle. -/
theorem boundary_eq_zero_of_fundamental (hz : IsOrientedFundamentalChain O Set.univ z) :
    singularChainBoundary X (m + 1) z = 0 :=
  eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hz.1 hz.1

/-- A fundamental chain of the whole space generates the local homology. -/
theorem isLocallyGenerating_of_fundamental (hO : IsOrientation O)
    (hz : IsOrientedFundamentalChain O Set.univ z) : IsLocallyGenerating z :=
  ⟨boundary_eq_zero_of_fundamental hz, fun x c hc =>
    hO.exists_homologousRel_zsmul (Nat.succ_ne_zero m) (hz.2 x (Set.mem_univ x)) c hc⟩

variable {ε : ℝ} (N : Nerve X ε)
  {G : Type} [CommGroup G] [MulAction G X] [IsIsometricSMul G X]

/-- **Small boundaries for the translates of the small fundamental cycle.** -/
theorem exists_small_boundary [CompactSpace X] (hO : IsOrientation O)
    (hz : IsOrientedFundamentalChain O Set.univ z) {g : G}
    (hg : MapsOrientation (translation (X := X) g) O O) :
    ∃ b : singularChain X (m + 2), singularChainBoundary X (m + 2) b =
        singularChainPush (m + 1) (translation g) (smallCycle N z) - smallCycle N z ∧
      ∀ σ ∈ b.support, ∀ t u,
        dist (SingularSimplex.toMap σ t) (SingularSimplex.toMap σ u) ≤ ε := by
  have himg : ((translation (X := X) g : C(X, X)) : X → X) '' Set.univ = Set.univ :=
    Set.image_univ_of_surjective fun x => ⟨g⁻¹ • x, smul_inv_smul g x⟩
  have hz' : IsOrientedFundamentalChain O Set.univ
      (singularChainPush (m + 1) (translation g) z) := by
    have h := hz.singularChainPush (fun x y h => (MulAction.injective g) h) hg
    rwa [himg] at h
  obtain ⟨w, u, hu, hw⟩ := hz.homologousRel hO isCompact_univ hz'
  rw [eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) hu hu, sub_zero] at hw
  set e := chainEquiv (TopCat.of X)
  set f : ∀ n, SChain X n →ₗ[ℤ] SChain X n := fun n => push (translation g) n with hf
  set x := e (m + 1) z with hx
  have hx0 : sbdry X m x = 0 := by
    refine (chainEquiv_intBoundary _ m z).symm.trans ?_
    rw [← singularChainBoundary_succ_eq_intBoundary, boundary_eq_zero_of_fundamental hz, map_zero]
  have hw' : sbdry X (m + 1) (e (m + 2) w) = f (m + 1) x - x := by
    refine (chainEquiv_intBoundary _ (m + 1) w).symm.trans ?_
    rw [← singularChainBoundary_succ_eq_intBoundary]
    show e (m + 1) (singularChainBoundary X (m + 2) w) = _
    rw [hw, map_sub]
    exact congrArg (· - x) (chainEquiv_singularChainPush _ z)
  set 𝒰 := N.cover
  have hcyc : ∀ y : SChain X (m + 1), sbdry X m y = 0 →
      toSmall 𝒰 (m + 1) y = y - sbdry X (m + 1) (hop 𝒰 (m + 1) y) := fun y hy => by
    simp [toSmall, hy]
  have h𝒱 : ∀ {n : ℕ} (y : SChain X n), SingularSubdivision.SmallSupp (diamCover ε)
      (toSmall 𝒰 n y) := fun y τ hτ =>
    N.isSmall_diamCover le_rfl (smallSupp_toSmall N.cover_interior y τ hτ)
  classical
  have hfsmall : SingularSubdivision.SmallSupp (diamCover ε) (f (m + 1) (toSmall 𝒰 (m + 1) x)) := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτ)
    refine ⟨Set.range ((translation g).comp σ), ?_, subset_rfl⟩
    rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩
    exact (dist_smul g (σ t) (σ u)).trans_le (dist_le_of_isSmall (h𝒱 x σ hσ) t u)
  set b : SChain X (m + 2) := toSmall 𝒰 (m + 2) (e (m + 2) w) +
    hop 𝒰 (m + 1) (f (m + 1) (toSmall 𝒰 (m + 1) x)) -
    toSmall 𝒰 (m + 2) (f (m + 2) (hop 𝒰 (m + 1) x))
  have hbv : SingularSubdivision.SmallSupp (diamCover ε) b :=
    ((h𝒱 _).add hfsmall.map_hop).sub (h𝒱 _)
  have hbe : sbdry X (m + 1) b = f (m + 1) (toSmall 𝒰 (m + 1) x) - toSmall 𝒰 (m + 1) x := by
    have hgx : sbdry X m (f (m + 1) (toSmall 𝒰 (m + 1) x)) = 0 := by
      rw [hf, ← push_sbdry, sbdry_toSmall, hx0, map_zero, map_zero]
    have h1 := hcyc _ hgx
    have h2 : f (m + 1) (toSmall 𝒰 (m + 1) x) = f (m + 1) x -
        sbdry X (m + 1) (f (m + 2) (hop 𝒰 (m + 1) x)) := by
      rw [hcyc x hx0, map_sub]
      simp only [hf, push_sbdry]
    simp only [b, map_add, map_sub, sbdry_toSmall, hw']
    have h3 : toSmall 𝒰 (m + 1) (f (m + 1) (toSmall 𝒰 (m + 1) x)) =
        toSmall 𝒰 (m + 1) (f (m + 1) x) -
          toSmall 𝒰 (m + 1) (sbdry X (m + 1) (f (m + 2) (hop 𝒰 (m + 1) x))) := by
      conv_lhs => rw [h2]
      rw [map_sub]
    rw [h1] at h3
    linear_combination (norm := abel) -h3
  refine ⟨(e (m + 2)).symm b, ?_, fun σ hσ t u => ?_⟩
  · rw [singularChainBoundary_succ_eq_intBoundary]
    apply (e (m + 1)).injective
    rw [chainEquiv_intBoundary, LinearEquiv.apply_symm_apply, hbe, map_sub,
      chainEquiv_singularChainPush, smallCycle, LinearEquiv.apply_symm_apply]
  · rw [mem_support_chainEquiv, LinearEquiv.apply_symm_apply] at hσ
    exact dist_le_of_isSmall (hbv _ hσ) t u

end FarTopology.CG

end
