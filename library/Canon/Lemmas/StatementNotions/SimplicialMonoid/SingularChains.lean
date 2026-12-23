/-
Chains on classes of singular simplices of a space with a product.
-/
import Canon.Lemmas.SingularHomology.RelativeHomotopyEquivalence
import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Lemmas.StatementNotions.SimplicialMonoid.SingularSimplices
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# Classes of singular simplices that carry the homology

Let the simplicial monoid `A` consist of singular simplices of a space `G` with a product, among
them all points.  If every singular chain with boundary in `A` is homologous to a chain of `A`
relative to `A`, then the chains on `A` have the homology of `G`.

## Main results

* `StatementNotions.SimplicialMonoid.quasiIso_of_relative`: the inclusion is a quasi-isomorphism.
-/

open CategoryTheory Function Opposite Set Simplicial SingularSubdivision

universe w

noncomputable section

namespace StatementNotions.SimplicialMonoid

variable (G : Type) [TopologicalSpace G] [Monoid G] [HasCompactMul G]

/-- The simplices of the simplicial monoid are the singular simplices. -/
def singularSimplexEquiv (n : ℕ) :
    (simplices.{0, w}.obj (singularSimplices G)) _⦋n⦌ ≃ C(Splx n, G) :=
  Equiv.ulift.trans (TopCat.toSSetObjEquiv (.of G) (op ⦋n⦌))

/-- Its chains are the singular chains. -/
def singularChainEquiv (n : ℕ) :
    ((simplices.{0, w}.obj (singularSimplices G)) _⦋n⦌ →₀ ℤ) ≃ₗ[ℤ] SChain G n :=
  Finsupp.domLCongr (singularSimplexEquiv G n)

theorem singularChainEquiv_intBoundary (n : ℕ)
    (c : (simplices.{0, w}.obj (singularSimplices G)) _⦋n + 1⦌ →₀ ℤ) :
    singularChainEquiv G n (SingularHomology.intBoundary _ n c) =
      sbdry G n (singularChainEquiv G (n + 1) c) := by
  suffices h : (singularChainEquiv G n).toLinearMap ∘ₗ SingularHomology.intBoundary _ n =
      sbdry G n ∘ₗ (singularChainEquiv.{w} G (n + 1)).toLinearMap from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lsingle_apply, singularChainEquiv,
    SingularHomology.intBoundary_single, map_sum, map_smul, Finsupp.domLCongr_single, sbdry_single]
  rfl

variable {G}

/-- **Classes of singular simplices that carry the homology.**  Let the simplicial monoid `A`
consist of the singular simplices of a class that contains all points.  If every chain with boundary
in the class is homologous, relative to the class, to a chain of the class, then the chains on `A`
have the homology of `G`. -/
theorem quasiIso_of_relative {A : SimplicialObject MonCat.{0}} (j : A ⟶ singularSimplices G)
    (hj : ∀ i, Injective (j.app i)) {P : ∀ n, Set C(Splx n, G)}
    (hP : ∀ n σ, σ ∈ P n ↔ ∃ τ, TopCat.toSSetObjEquiv (.of G) (op ⦋n⦌) (j.app _ τ) = σ)
    (h0 : ∀ σ, σ ∈ P 0)
    (h : ∀ n, ∀ c : SChain G (n + 1), sbdry G n c ∈ Finsupp.supported ℤ ℤ (P n) →
      ∃ b, c - sbdry G (n + 1) b ∈ Finsupp.supported ℤ ℤ (P (n + 1)))
    (K : Type w) [CommRing K] : QuasiIso ((chainAlgebra.{0, w} K).map j).hom := by
  let i := simplices.{0, w}.map j
  have (n : SimplexCategoryᵒᵖ) : Mono (i.app n) := (mono_iff_injective _).2 fun _ _ h =>
    ULift.ext _ _ (hj n (congrArg ULift.down h))
  have : Mono i := NatTrans.mono_of_mono_app _
  have hi (n : ℕ) (σ) : singularSimplexEquiv G n σ ∈ P n ↔ σ ∈ range (i.app (op ⦋n⦌)) := by
    rw [hP]
    exact ⟨fun ⟨τ, h⟩ => ⟨⟨τ⟩, (singularSimplexEquiv G n).injective h⟩,
      fun ⟨τ, h⟩ => ⟨τ.down, congrArg (singularSimplexEquiv G n) h⟩⟩
  have hc {n : ℕ} (c : (simplices.{0, w}.obj (singularSimplices G)) _⦋n⦌ →₀ ℤ) :
      singularChainEquiv G n c ∈ Finsupp.supported ℤ ℤ (P n) ↔
        c ∈ Finsupp.supported ℤ ℤ (range (i.app (op ⦋n⦌))) := by
    have h : (singularChainEquiv G n c).support =
      c.support.map (singularSimplexEquiv G n).toEmbedding := rfl
    rw [Finsupp.mem_supported, Finsupp.mem_supported, h, Finset.coe_map, image_subset_iff]
    exact forall₂_congr fun σ _ => hi n σ
  refine SingularHomology.quasiIso_chainComplexMap_of_relative i (fun σ => (hi 0 σ).1 (h0 _))
    (fun n b hb => ?_) (ModuleCat.of K K)
  rw [← hc, singularChainEquiv_intBoundary] at hb
  obtain ⟨c, hbc⟩ := h n _ hb
  refine ⟨(singularChainEquiv G (n + 2)).symm c, ?_⟩
  rwa [← hc, map_sub, singularChainEquiv_intBoundary, LinearEquiv.apply_symm_apply]

end StatementNotions.SimplicialMonoid

end
