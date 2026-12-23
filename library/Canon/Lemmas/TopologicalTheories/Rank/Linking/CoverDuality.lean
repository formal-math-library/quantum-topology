/-
Nondegeneracy of the pairing of degrees one and two at a character of finite order.
-/
import Canon.Lemmas.CassonGordon.Twisted.Nondegenerate
import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.Covering.FiniteCoveringManifold

/-!
# Twisted duality of a closed three-manifold at a character of finite order

Let `X` be a compact oriented manifold of dimension three with a cover `p : E → X` of a cocycle
with values in a finite group and `χ` a character of the group. A twisted cocycle of degree two
whose products with all twisted cocycles of degree one vanish on the fundamental chain is a twisted
coboundary: upstairs this is rational Poincaré duality on `E`.

## Main results

* `FarTopology.Rank.Linking.exists_twistedDifferential_eq_of_forall_characterCup`: the duality.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set
open Knot.CassonGordon
open scoped ComplexConjugate

noncomputable section

namespace FarTopology.Rank.Linking

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]

/-- The twisted product of a cochain of degree one with one of degree two on a chain, conjugate
linear in the first and linear in the second, for the multipliers `u` of the edges. -/
def characterCup (u : singularCochain X ℂ 1) (z : singularChain X 3) (φ : singularCochain X ℂ 1)
    (ψ : singularCochain X ℂ 2) : ℂ :=
  Finsupp.linearCombination ℤ (fun σ =>
    conj (φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ)) *
      (u ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ) *
        ψ ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 3).op σ))) z

variable {G : Type} [AddCommGroup G] [Fintype G] {a : singularCochain X G 1} {p : C(E, X)}
  {b : E → G}

/-- The product upstairs of a rational cochain with a weighted one, on the sum of the lifts, is
the twisted product with the lowered rational cochain. -/
theorem linearCombination_cup_liftChain (hp : IsCocycleCover a p b) (χ : AddChar G ℂ)
    (Ψ : singularCochain E ℚ 1) (ψ : singularCochain X ℂ 2) (z : singularChain X 3) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 1 2 3
        (fun τ => (Ψ τ : ℂ)) (coverCochain χ p b 2 ψ)) (hp.liftChain 3 z) =
      characterCup (charMultiplier χ a) z
        (hp.lowerCochain χ 1 fun τ => (Ψ τ : ℂ)) ψ := by
  induction z using Finsupp.induction_linear with
  | zero => simp [characterCup]
  | add f g hf hg =>
    simp only [characterCup] at hf hg ⊢
    rw [map_add, map_add, map_add, hf, hg]
  | single σ j =>
    simp only [characterCup, hp.liftChain_single, map_zsmul, map_sum,
      Finsupp.linearCombination_single, one_smul, cochainCupAux_apply, LinearMap.mul_apply']
    congr 1
    set e := (TopCat.toSSet.obj (TopCat.of X)).map (frontFace 1 3).op σ with he
    rw [hp.lowerCochain_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    obtain ⟨h1, h2⟩ := hp.liftSimplex_spec σ g
    set τ := hp.liftSimplex σ g
    have hf : (TopCat.toSSet.obj (TopCat.of E)).map (frontFace 1 3).op τ = hp.liftSimplex e g :=
      (hp.lift 1 _ g).choose_spec.2 _ ⟨by rw [he, ← h1]; rfl, by
        rw [map_eq_reindex, toMap_reindex_vertex]
        exact h2⟩
    have hb : (TopCat.toSSet.obj (TopCat.of E)).map (backFace 2 3).op τ =
        hp.liftSimplex ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 2 3).op σ) (g + a e) :=
      (hp.lift 2 _ _).choose_spec.2 _ ⟨by rw [← h1]; rfl, by
        have hedge := hp.edge ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace 1 3).op τ)
        rw [map_eq_reindex, toMap_reindex_vertex, toMap_reindex_vertex] at hedge
        rw [map_eq_reindex, toMap_reindex_vertex, ← h2]
        refine hedge.symm.trans (congrArg (b _ + ·) (congrArg a ?_))
        rw [he, ← h1, ← map_eq_reindex]
        rfl⟩
    rw [hf, hb, hp.coverCochain_liftSimplex, map_mul (starRingEnd ℂ), conj_addChar,
      AddChar.map_add_eq_mul, neg_neg, map_ratCast]
    ring

/-- **Twisted duality.** A twisted cocycle of degree two orthogonal to all twisted cocycles of
degree one of a closed oriented three-manifold is a twisted coboundary. -/
theorem exists_twistedDifferential_eq_of_forall_characterCup [T2Space X] [T2Space E]
    [CompactSpace E] (hp : IsCocycleCover a p b) (hc : IsCoveringMap p) (χ : AddChar G ℂ)
    {O : singularChain X 3 → X → Prop} (hO : IsOrientation O) {z : singularChain X 3}
    (hz : IsOrientedFundamentalChain O univ z) {ψ : singularCochain X ℂ 2}
    (hψ : twistedDifferential (charMultiplier χ a) 2 ψ = 0)
    (hpair : ∀ φ : singularCochain X ℂ 1, twistedDifferential (charMultiplier χ a) 1 φ = 0 →
      characterCup (charMultiplier χ a) z φ ψ = 0) :
    ∃ η, twistedDifferential (charMultiplier χ a) 1 η = ψ := by
  set Φ := coverCochain χ p b 2 ψ with hΦ
  have hΦd : singularCoboundary ℂ E ℂ 2 Φ = 0 := by
    rw [hΦ, hp.singularCoboundary_coverCochain, hψ, map_zero]
  have hOE := hO.pullback (p := p) hc.isLocalHomeomorph
  have hzE := hp.isOrientedFundamentalChain_liftChain hc hO hz
  rw [Set.preimage_univ] at hzE
  obtain ⟨η, hη⟩ := exists_singularCoboundary_eq_of_forall_cycles (φ := Φ) fun c hc' => by
    refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
    rw [show f (Finsupp.linearCombination ℤ Φ c) = f.toAddMonoidHom _ from rfl,
      ← linearCombination_comp_addMonoidHom]
    set ζ : singularCochain E ℚ 2 := f.toAddMonoidHom ∘ Φ with hζ
    have hζd : singularCoboundary ℚ E ℚ 2 ζ = 0 := by
      rw [hζ, singularCoboundary_comp_addMonoidHom_ringChange ℂ ℚ, hΦd]
      exact funext fun τ => map_zero f
    let l : singularCochain E ℚ 2 →ₗ[ℚ] ℚ :=
      { toFun := fun φ => Finsupp.linearCombination ℤ φ c
        map_add' := fun φ φ' => linearCombination_add_cochain φ φ' c
        map_smul' := fun r φ => linearCombination_smul_cochain r φ c }
    have hl : compactSupportCoboundaries (univ : Set E) 2 ≤ LinearMap.ker l := by
      rintro _ ⟨φ, -, rfl⟩
      rw [LinearMap.mem_ker]
      show Finsupp.linearCombination ℤ _ c = 0
      rw [linearCombination_singularCoboundary_eq, hc', map_zero]
    obtain ⟨Ψ, hΨ, hval⟩ :=
      (Oriented.isPoincareDualityOn_univ hOE (by norm_num)).exists_cupPairing_eq
        (j := 1) (q := 2) (by norm_num) l hl
    have hζK : IsVanishingOn ζ (univ : Set E)ᶜ := by
      rw [compl_univ]; exact isVanishingOn_empty ζ
    have hζc : ζ ∈ compactSupportCocycles (univ : Set E) 2 :=
      ⟨⟨univ, isCompact_univ, subset_univ _, hζK⟩, hζd⟩
    refine (hval ζ hζc).symm.trans ?_
    rw [Oriented.cupPairing_eq hOE isOpen_univ (by norm_num) hΨ hζd isCompact_univ
      (subset_univ _) hζK ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) hzE]
    rw [cocyclesOn_univ] at hΨ
    have hΨd : singularCoboundary ℚ E ℚ 1 Ψ = 0 := hΨ
    have hlow : twistedDifferential (charMultiplier χ a) 1
        (hp.lowerCochain χ 1 fun τ => (Ψ τ : ℂ)) = 0 := by
      rw [← hp.lowerCochain_singularCoboundary,
        show (fun τ => (Ψ τ : ℂ)) = ((algebraMap ℚ ℂ : ℚ →+* ℂ).toAddMonoidHom ∘ Ψ) from
          funext fun τ => rfl,
        singularCoboundary_comp_addMonoidHom_ringChange ℚ ℂ, hΨd]
      exact (congrArg _ (funext fun τ => map_zero (algebraMap ℚ ℂ))).trans (map_zero _)
    have hcup := linearCombination_cup_liftChain hp χ Ψ ψ z
    rw [hpair _ hlow] at hcup
    refine Eq.trans ?_ ((congrArg f hcup).trans (map_zero f))
    rw [show f (Finsupp.linearCombination ℤ _ (hp.liftChain 3 z)) = f.toAddMonoidHom _ from rfl,
      ← linearCombination_comp_addMonoidHom]
    congr 2
    funext τ
    simp only [Function.comp_apply, cochainCupAux_apply, LinearMap.mul_apply',
      LinearMap.toAddMonoidHom_coe, hζ]
    rw [← hΦ, ← Rat.smul_def, map_smul, smul_eq_mul]
  refine ⟨(Fintype.card G : ℂ)⁻¹ • hp.lowerCochain χ 1 η, ?_⟩
  rw [map_smul, ← hp.lowerCochain_singularCoboundary, hη, hp.lowerCochain_coverCochain,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

end FarTopology.Rank.Linking
