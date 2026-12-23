/-
The transfer of cochains along an infinite cyclic covering.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CohomologyWang
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Transfer
import Canon.Lemmas.MixedLemmas.HalfSolvable.Translates

/-!
# The transfer along an infinite cyclic covering

The transfer of a cochain of the covering space is the sum of its values over all lifts of a
simplex.  For cochains of bounded height it commutes with the coboundary, and it turns the
integration over the covering space, an oriented manifold, into one over the base.

## Main definitions

* `MixedLemmas.HalfSolvable.transfer`: the transfer.

## Main results

* `MixedLemmas.HalfSolvable.IsTurnHeight.singularCoboundary_transfer`: its coboundary.
* `MixedLemmas.HalfSolvable.transfer_singularCochainMap`: naturality.
* `MixedLemmas.HalfSolvable.transfer_cochainCupAux`: the projection formula.
* `MixedLemmas.HalfSolvable.cupPairing_eq_transfer`: the cup pairing of the covering space.
-/

open AlgebraicTopology CategoryTheory CyclicCovering Opposite Set Simplicial

noncomputable section

namespace MixedLemmas.HalfSolvable

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ) {n : ℕ}

/-- The transfer of a cochain: the sum of its values over the lifts. -/
def transfer (φ : singularCochain E ℚ n) : singularCochain X ℚ n := fun σ =>
  ∑ᶠ k : ℤ, φ (singularSimplexMap n (deck hp k)
    (Function.surjInv (CassonGordon.surjective_singularSimplexMap_proj hp) σ))

/-- The transfer as a sum over the translates of one lift. -/
theorem transfer_apply (φ : singularCochain E ℚ n) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) :
    transfer hp φ (singularSimplexMap n (proj hp) σ) =
      ∑ᶠ k : ℤ, φ (singularSimplexMap n (deck hp k) σ) := by
  obtain ⟨j, hj, -⟩ := CassonGordon.existsUnique_deck_of_proj_eq hp
    (Function.surjInv_eq (CassonGordon.surjective_singularSimplexMap_proj hp)
      (singularSimplexMap n (proj hp) σ))
  rw [transfer, ← hj]
  refine Eq.trans (finsum_congr fun k => ?_) (finsum_comp_equiv (Equiv.addRight j))
  rw [← CassonGordon.singularSimplexMap_deck_add, Equiv.coe_addRight]

/-- The transfer of a cochain which vanishes off a set vanishes off its image. -/
theorem isVanishingOn_transfer {φ : singularCochain E ℚ n} {K : Set E} (hφ : IsVanishingOn φ Kᶜ)
    {L : Set X} (hL : p '' K ⊆ L) : IsVanishingOn (transfer hp φ) Lᶜ := fun σ hσ => by
  obtain ⟨σ, rfl⟩ := CassonGordon.surjective_singularSimplexMap_proj hp σ
  rw [transfer_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun k => hφ _ fun t ht =>
    hσ t (hL ⟨_, ht, hp.map_vadd k⟩)

/-- The pull-back of the transfer is the sum of all translates. -/
theorem singularCochainMap_transfer (φ : singularCochain E ℚ n) :
    singularCochainMap ℚ ℚ n (proj hp) (transfer hp φ) = translateSum hp 1 φ :=
  funext fun σ => (transfer_apply hp φ σ).trans
    (finsum_congr fun k => by rw [Pi.one_apply, one_mul])

/-- The transfer for cochains of bounded height commutes with the coboundary. -/
theorem IsTurnHeight.singularCoboundary_transfer {θ : C(E, ℝ)} (hθ : IsTurnHeight θ) {K : Set E}
    (hK : Bornology.IsBounded (θ '' K)) {φ : singularCochain E ℚ n} (hφ : IsVanishingOn φ Kᶜ) :
    singularCoboundary ℚ X ℚ n (transfer hp φ) = transfer hp (singularCoboundary ℚ E ℚ n φ) :=
  CassonGordon.injective_singularCochainMap_proj hp (by
    rw [singularCochainMap_singularCoboundary, singularCochainMap_transfer,
      singularCochainMap_transfer, hθ.singularCoboundary_translateSum hp hK hφ])

/-- The transfer is natural for maps of coverings. -/
theorem transfer_singularCochainMap {D V : Type} [TopologicalSpace D] [TopologicalSpace V]
    [AddAction ℤ D] {q : D → V} (hq : IsAddQuotientCoveringMap q ℤ) {g : C(V, X)} {g' : C(D, E)}
    (hg : ∀ e, p (g' e) = g (q e)) (hg' : ∀ (k : ℤ) e, g' (k +ᵥ e) = k +ᵥ g' e)
    (φ : singularCochain E ℚ n) :
    transfer hq (singularCochainMap ℚ ℚ n g' φ) =
      singularCochainMap ℚ ℚ n g (transfer hp φ) := by
  funext σ
  obtain ⟨σ, rfl⟩ := CassonGordon.surjective_singularSimplexMap_proj hq σ
  have h : singularSimplexMap n g (singularSimplexMap n (proj hq) σ) =
      singularSimplexMap n (proj hp) (singularSimplexMap n g' σ) :=
    SingularSimplex.ext_toMap fun t => (hg _).symm
  refine (transfer_apply hq _ σ).trans (Eq.trans (finsum_congr fun k => ?_)
    ((congrArg (transfer hp φ) h).trans (transfer_apply hp φ _)).symm)
  exact congrArg φ (SingularSimplex.ext_toMap fun t => hg' k _)

/-- **The projection formula.** -/
theorem transfer_cochainCupAux {j q : ℕ} (ψ : singularCochain X ℚ j) (φ : singularCochain E ℚ q) :
    transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) j q n (singularCochainMap ℚ ℚ j (proj hp) ψ) φ) =
      cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ (transfer hp φ) := by
  funext σ
  obtain ⟨σ, rfl⟩ := CassonGordon.surjective_singularSimplexMap_proj hp σ
  have hb : (TopCat.toSSet.obj (TopCat.of X)).map (backFace q n).op
      (singularSimplexMap n (proj hp) σ) = singularSimplexMap q (proj hp)
        ((TopCat.toSSet.obj (TopCat.of E)).map (backFace q n).op σ) := rfl
  rw [transfer_apply, cochainCupAux_apply, hb, transfer_apply, LinearMap.mul_apply',
    ← smul_eq_mul, smul_finsum]
  refine finsum_congr fun k => ?_
  have hf : (TopCat.toSSet.obj (TopCat.of X)).map (frontFace j n).op
      (singularSimplexMap n (proj hp) (singularSimplexMap n (deck hp k) σ)) = _ :=
    congrArg _ (CassonGordon.singularSimplexMap_proj_deck hp k σ)
  exact congrArg (· * _) (congrArg ψ hf)

section Integration

omit [AddAction ℤ E] in
/-- The covering as one of the whole space, seen as a subset. -/
theorem isAddQuotientCoveringMap_univ {G : Type*} [AddGroup G] [AddAction G E]
    (hp : IsAddQuotientCoveringMap p G) :
    IsAddQuotientCoveringMap (fun e => (⟨p e, mem_univ _⟩ : ↥(univ : Set X))) G :=
  hp.homeomorph_comp (Homeomorph.Set.univ X).symm

variable [T2Space X]

/-- A cochain with compact support has on the lift of a chain the value of its transfer. -/
theorem linearCombination_liftChain {K : Set E} (hK : IsCompact K) {φ : singularCochain E ℚ n}
    (hφ : IsVanishingOn φ Kᶜ) (z : singularChain X n) :
    Finsupp.linearCombination ℤ φ
        (CassonGordon.liftChain (isAddQuotientCoveringMap_univ hp) K z) =
      Finsupp.linearCombination ℤ (transfer hp φ) z := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finsupp.smul_single_one σ (z σ), map_smul, map_smul, map_smul,
    CassonGordon.linearCombination_liftChain_single _ hK, Finsupp.linearCombination_single,
    one_smul]
  congr 1
  obtain ⟨σ, rfl⟩ := CassonGordon.surjective_singularSimplexMap_proj hp σ
  have hinj : Function.Injective fun k : ℤ => singularSimplexMap n (deck hp k) σ := fun i j h =>
    (CassonGordon.existsUnique_deck_of_proj_eq hp
      (CassonGordon.singularSimplexMap_proj_deck hp j σ)).unique h rfl
  rw [transfer_apply, ← finsum_mem_range hinj, CassonGordon.liftSum]
  refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun τ => ?_)
  simp only [mem_inter_iff, Function.mem_support]
  refine and_congr_left fun hne => ⟨fun h => ?_, ?_⟩
  · exact (CassonGordon.existsUnique_deck_of_proj_eq hp h.1).exists
  · rintro ⟨k, rfl⟩
    refine ⟨CassonGordon.singularSimplexMap_proj_deck hp k σ, ?_⟩
    by_contra hc
    exact hne (hφ _ fun t ht => hc ⟨t, ht⟩)

/-- **Integration over the covering space.**  The cup pairing of the covering space, for the
pulled back orientation, is the value of the transfer on a fundamental chain of the base. -/
theorem cupPairing_eq_transfer [T2Space E] {O : singularChain X n → X → Prop} (hO : IsOrientation O)
    {j q : ℕ} (hjq : j + q = n) {ψ : singularCochain E ℚ j}
    (hψ : singularCoboundary ℚ E ℚ j ψ = 0) {φ : singularCochain E ℚ q}
    (hφ : singularCoboundary ℚ E ℚ q φ = 0) {K : Set E} (hK : IsCompact K)
    (hφK : IsVanishingOn φ Kᶜ) {L : Set X} (hL : p '' K ⊆ L) {z : singularChain X n}
    (hz : IsOrientedFundamentalChain O L z) :
    Oriented.cupPairing (pullbackOrientation (proj hp) O) univ ψ φ =
      Finsupp.linearCombination ℤ
        (transfer hp (cochainCupAux (LinearMap.mul ℚ ℚ) j q n ψ φ)) z := by
  have hp' := isAddQuotientCoveringMap_univ hp
  have hmem : ∀ {Y : Type} [TopologicalSpace Y] (c : singularChain Y n),
      c ∈ singularChainsIn Y univ n := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  rw [← linearCombination_liftChain hp hK
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul ℚ ℚ) j n ψ hφK)]
  exact Oriented.cupPairing_eq (hO.pullback (p := proj hp) hp.isCoveringMap.isLocalHomeomorph)
    isOpen_univ hjq (by rw [cocyclesOn_univ]; exact hψ) hφ hK (subset_univ K) hφK (hmem _)
    (CassonGordon.isOrientedFundamentalChain_liftChain hp' hO isOpen_univ hK (hmem z) (hz.mono hL))

end Integration

end MixedLemmas.HalfSolvable
