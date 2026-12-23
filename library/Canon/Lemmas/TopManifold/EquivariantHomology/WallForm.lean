/-
The Wall intersection numbers of a covering are the equivariant intersection numbers.
-/
import Canon.Lemmas.Knot.Solvable.WallForm
import Canon.Lemmas.TopManifold.EquivariantHomology.DualCocycle
import Canon.Lemmas.TopManifold.EquivariantHomology.IntersectionForm

/-!
# The Wall form and Poincaré duality

Let `p : E → W` be the regular covering of a compact oriented 4-manifold with the normal subgroup
`N` of `π₁(W)`.  The Wall intersection number of two classes `x` and `y` of `H₂(E; ℤ)` is the
element `∑ (x · gy) g` of the group ring of `π₁(W)/N`, with the intersection numbers of `E`.  Under
the identification of `H₂(E; ℤ)` with the homology of `W` with coefficients in this group ring it is
the value on `x` of the relative cocycle that is Poincaré dual to `y`.

## Main results

* `TopManifold.EquivariantHomology.isIntersectionNumber_of_wall`
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex CassonGordon
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant FarTopology.Rho TopologicalFour
open TopologicalFour.InfiniteRank MixedLemmas Topology SingularHomology

noncomputable section

namespace TopManifold.EquivariantHomology

variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E] {Γ : Type} [Group Γ]
  {a : singularCochain W Γ 1}

/-- Integral chains of a covering space, as complex ones. -/
theorem complexChain_coverMap {p : C(E, W)} {u : E → Γ} {n : ℕ} (c : singularChain E n) :
    complexChain (coverMap ℤ p u n c) = coverMap ℂ p u n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | single s m =>
    rw [coverMap_single, coverMap_single, map_zsmul, complexChain_single]
    simp

/-- **The Wall form is Poincaré duality followed by evaluation.**  Let `E` be the regular covering
of the compact oriented 4-manifold `W` with the group `N`, and let the cocycle `a` induce the
homomorphism `ψ` from `π₁(W)/N` to `Γ`.  If `f` is the Wall intersection number `∑ (x · gy) g` of
the classes of the cycles `c` and `d` of `E`, then its image in `ℂ[Γ]` is the value on `c` of the
relative cocycle of `W` that is dual to `d`. -/
theorem isIntersectionNumber_of_wall [CompactSpace W] [PathConnectedSpace W]
    (hW : IsTopologicalManifold (2 + 2) W) {z : singularChain W 4}
    (hz : IsRelativeFundamentalCycle z) {p : C(E, W)} {o : Orientation (2 + 2) E}
    {o' : Orientation (2 + 2) W} (ho : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U)
    (hzo : ∀ x : ↥(manifoldInterior (2 + 2) W), relChainClass {(x : W)}ᶜ (2 + 2) z =
      (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x (2 + 2)).hom
        (o'.toFun x).val)
    {e₀ : E} {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal] {c d : singularChain E 2}
    (hc : singularChainBoundary E 2 c = 0) (hd : singularChainBoundary E 2 d = 0)
    {f : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)}
    (hf : FurtherNotions.Wall.IsIntersectionNumber o p N (chainClass c) (chainClass d) f)
    (ha : IsGroupCocycle a) {ψ : FundamentalGroup.Concat W (p e₀) ⧸ N →* Γ}
    (hψ : ∀ γ : Path (p e₀) (p e₀), a (ofPath γ) = ψ (FundamentalGroup.Concat.mk γ)) {u : E → Γ}
    (hu₀ : u e₀ = 1) (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      a (singularSimplexMap 1 p e) =
        u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹) :
    IsIntersectionNumber a z (coverMap ℤ p u 2 c) (coverMap ℤ p u 2 d)
      (f.coeff.sum fun g m => MonoidAlgebra.single (ψ g) (m : ℂ)) := by
  obtain ⟨hp, hs, _, -, hN, hf⟩ := hf
  obtain ⟨Φ, hΦ, ⟨v, hv⟩, hval⟩ := exists_dualCocycle hW hz hp hs ho hzo ha hu e₀ hc
  obtain ⟨Ψ, hΨ, ⟨w, hw⟩, -⟩ := exists_dualCocycle hW hz hp hs ho hzo ha hu e₀ hd
  obtain ⟨θ, hθ⟩ := Supplements.exists_deckMulEquiv hp hN
  refine ⟨Ψ, hΨ, ⟨w, by rw [complexChain_coverMap, hw]⟩, ?_⟩
  obtain ⟨-, h⟩ := hval d hd (fun τ => f.coeff (θ τ)) fun τ => by
    rw [hθ τ (PathConnectedSpace.somePath _ _)]
    exact hf τ _
  rw [complexChain_coverMap, linearCombination_eq_of_sub_eq hΨ.2 hv.symm,
    equivariantPairing_symm ha hz.1 hΦ hΨ, ← linearCombination_eq_of_sub_eq hΦ.2 hw.symm, h]
  have hψθ (τ : deckTransformations p) : (u e₀)⁻¹ * u (τ.1 e₀) = (ψ (θ τ))⁻¹ := by
    let γ := PathConnectedSpace.somePath e₀ (τ.1 e₀)
    rw [hθ τ γ, ← hψ, show ofPath ((γ.map p.continuous).cast rfl (congrFun τ.2 e₀).symm) =
      ofPath (γ.map p.continuous) from rfl, value_path hu γ, hu₀]
    simp
  simp only [hψθ]
  rw [show ∑ᶠ τ, MonoidAlgebra.single (ψ (θ τ))⁻¹ (f.coeff (θ τ) : ℂ) = _ from finsum_comp_equiv
      θ.toEquiv (f := fun g => MonoidAlgebra.single (ψ g)⁻¹ (f.coeff g : ℂ)),
    finsum_eq_sum_of_support_subset (s := f.coeff.support) _ fun g hg => ?_,
    show adjointElement (∑ g ∈ f.coeff.support, _) = _ from map_sum adjointAddHom _ _]
  · exact Finset.sum_congr rfl fun g _ => by simp [adjointElement_single]
  · simpa using hg

end TopManifold.EquivariantHomology

end
