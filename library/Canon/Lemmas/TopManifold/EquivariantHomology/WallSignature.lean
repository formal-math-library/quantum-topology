/-
The L²-signature of a four-manifold over a group is that of its Wall form.
-/
import Canon.Lemmas.TopManifold.EquivariantHomology.CoverGenerating
import Canon.Lemmas.TopManifold.EquivariantHomology.Signature
import Canon.Lemmas.TopManifold.EquivariantHomology.WallForm

/-!
# The `L²`-signature and the Wall form

Let `E` be the regular covering of a compact oriented 4-manifold `W` with the normal subgroup `N` of
`π₁(W)`, and let `π₁(W)/N` embed into a PTFA group `Γ`.  The `L²`-signature of `W` over `Γ` is the
`L²`-signature of the matrix of Wall intersection numbers `∑ (x · gy) g` of classes of `H₂(E; ℤ)`
which generate this group over the fractions of the group ring.

## Main results

* `TopManifold.isEquivariantL2Signature_iff_wallForm`: the comparison.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology GroupRing SingularSimplex CassonGordon
open TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant FarTopology.Rho TopologicalFour
open TopologicalFour.InfiniteRank MixedLemmas Topology SingularHomology TopologicalFour.LTwo

noncomputable section

namespace TopManifold

open EquivariantHomology

variable {W E : Type} [TopologicalSpace W] [TopologicalSpace E] {Γ : Type} [Group Γ]
  {a : singularCochain W Γ 1} {z : singularChain W 4} {s : ℝ}

/-- **The `L²`-signature is that of the Wall form.**  Let `W` be a compact connected 4-manifold with
the orientation `o'` and the relative fundamental cycle `z`, let `p : E → W` be the covering with
the group `N`, and let the cocycle `a` induce an injective homomorphism `ψ` from `π₁(W)/N` to the
PTFA group `Γ`.  Then `s` is the `L²`-signature of `W` over `Γ` if and only if it is the number
`tr_Γ (p₊(h)) - tr_Γ (p₋(h))` for a matrix `h` of the following kind: its entries are the images in
`ℂ[Γ]` of the Wall intersection numbers `∑ (xᵢ · gxⱼ) g` of classes `xᵢ` of `H₂(E; ℤ)` which
generate this group over the fractions of the group ring of the covering transformations. -/
theorem isEquivariantL2Signature_iff_wallForm [CompactSpace W] [PathConnectedSpace E]
    (hW : IsTopologicalManifold (2 + 2) W) (hz : IsRelativeFundamentalCycle z)
    {o' : Orientation (2 + 2) W} (hzo : ∀ x : ↥(manifoldInterior (2 + 2) W),
      relChainClass {(x : W)}ᶜ (2 + 2) z =
        (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective x (2 + 2)).hom
          (o'.toFun x).val)
    {p : C(E, W)} (hp : IsNormalCovering p) (hs : Function.Surjective p) {o : Orientation (2 + 2) E}
    (ho : ∀ e, ∃ U ∈ 𝓝 e, o.PreservesOn o' p U) {e₀ : E}
    {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal]
    (hN : (FundamentalGroup.Concat.map p rfl).range = N) (hΓ : Group.IsPolyTorsionFreeAbelian Γ)
    (ha : IsGroupCocycle a) {ψ : FundamentalGroup.Concat W (p e₀) ⧸ N →* Γ}
    (hψ : Function.Injective ψ)
    (haψ : ∀ γ : Path (p e₀) (p e₀), a (ofPath γ) = ψ (FundamentalGroup.Concat.mk γ)) :
    IsEquivariantL2Signature a z s ↔
      ∃ (k : ℕ) (x : Fin k → integralH2 E) (h : Matrix (Fin k) (Fin k) (MonoidAlgebra ℂ Γ)),
        (∀ y : integralH2 E, ∃ r ≠ (0 : MonoidAlgebra ℤ (deckTransformations p)),
          (r.coeff.sum fun τ m => m • integralH2Map (τ.1 : C(E, E)) y) ∈ AddSubgroup.closure
            (Set.range fun q : deckTransformations p × Fin k =>
              integralH2Map (q.1.1 : C(E, E)) (x q.2))) ∧
        (∀ i j, ∃ f, FurtherNotions.Wall.IsIntersectionNumber o p N (x i) (x j) f ∧
          h i j = f.coeff.sum fun g m => MonoidAlgebra.single (ψ g) (m : ℂ)) ∧
        s = vonNeumannDimension (positiveSubspace (regularOperator h)) -
          vonNeumannDimension (positiveSubspace (-regularOperator h)) := by
  have := hs.pathConnectedSpace p.continuous
  have hE := HalfSolvable.isTopologicalManifold_of_isCoveringMap hW hp.isCoveringMap
  -- the trivialisation on the covering and the group of the covering transformations
  obtain ⟨u, hu₀, hu⟩ := exists_trivialisation_of_loops ha p e₀ fun γ => by
    rw [haψ, (QuotientGroup.eq_one_iff _).2 (hN ▸ ⟨FundamentalGroup.Concat.mk γ,
      congrArg MulOpposite.op (FundamentalGroup.mapOfEq_apply _ _ _)⟩), map_one]
  obtain ⟨θ, hθ⟩ := Supplements.exists_deckMulEquiv hp hN
  have hχ : ∀ τ e, u (τ.1 e) * (ψ.comp θ.toMonoidHom) τ = u e := fun τ e => by
    let γ := PathConnectedSpace.somePath e₀ (τ.1 e₀)
    have h1 : ψ (θ τ) = (u (τ.1 e₀))⁻¹ * u e₀ := by
      rw [hθ τ γ, ← haψ, hu₀, mul_one]
      exact (value_path hu γ).trans (by rw [hu₀, one_mul])
    refine (congrArg _ (h1.trans (inv_mul_deck_eq hu τ e₀ e))).trans (mul_inv_cancel_left _ _)
  have hχi : Function.Injective (ψ.comp θ.toMonoidHom) := hψ.comp θ.injective
  constructor
  · intro h
    obtain ⟨k, c, hc, hgen⟩ := exists_isGenerating_coverMap hW hΓ ha hp hs hχ hχi hu
    obtain ⟨Λ, hΛ, -⟩ := Supplements.exists_wallForm hE hW hp hs ⟨o', ho⟩ hN
    have hh := fun i j => isIntersectionNumber_of_wall hW hz ho hzo (hc i) (hc j)
      ((hΛ _ _ _).2 rfl) ha haψ hu₀ hu
    exact ⟨k, fun i => chainClass (c i), _,
      (isGenerating_coverMap_iff hΓ hp hs hχ hχi hu hc).1 hgen,
      fun i j => ⟨_, (hΛ _ _ _).2 rfl, rfl⟩, ((isL2Signature_iff_vonNeumannDimension _ _).1
        ((isEquivariantL2Signature_iff_isL2Signature hW ha hz hΓ hgen hh).2.1 h)).2⟩
  · rintro ⟨k, x, h, hx, hh, hsum⟩
    choose c hc hcx using fun i => exists_chainClass_eq (x i)
    choose f hf hfh using hh
    obtain rfl : (fun i => chainClass (c i)) = x := funext hcx
    refine (isEquivariantL2Signature_iff_intersectionForm hW hΓ ha hz).2 ⟨k, _, h,
      (isGenerating_coverMap_iff hΓ hp hs hχ hχi hu hc).2 hx, fun i j => ?_, hsum⟩
    rw [hfh]
    exact isIntersectionNumber_of_wall hW hz ho hzo (hc i) (hc j) (hf i j) ha haψ hu₀ hu

end TopManifold

end
