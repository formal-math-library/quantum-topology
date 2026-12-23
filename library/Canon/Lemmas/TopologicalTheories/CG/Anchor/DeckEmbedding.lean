/-
Equivariant open embeddings of infinite cyclic coverings and the pairings of translates.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Duality.Oriented.OpenEmbedding
import Canon.Lemmas.TopologicalTheories.CG.Anchor.DeckGram

/-!
# Pairings along equivariant open embeddings

An open embedding of a space into the base of an infinite cyclic covering lifts to an equivariant
open embedding of the covering of the pulled back cocycle.  Along such embeddings the pairing of
the translates is natural, and it vanishes on cocycles of disjoint invariant pieces.

## Main results

* `FarTopology.CG.Anchor.exists_equivariantLift`: the lift.
* `FarTopology.CG.Anchor.deckPairing_singularCochainMap`: naturality.
* `FarTopology.CG.Anchor.deckPairing_eq_zero_of_isVanishingOn`: disjoint pieces.
* `FarTopology.CG.Anchor.conjugate_deckPairing`: the pairing is hermitian.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology CassonGordon
  CyclicCovering
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix
open Knot.CassonGordon (IsCocycleCover)

noncomputable section

namespace FarTopology.CG.Anchor

/-- **The lift of an open embedding** to the coverings of cocycles that agree along it up to an
increase.  It carries pulled back orientations to pulled back orientations. -/
theorem exists_equivariantLift {W Y E E' : Type} [TopologicalSpace W] [TopologicalSpace Y]
    [LocallyPathConnectedSpace Y] [TopologicalSpace E] [TopologicalSpace E'] [AddAction ℤ E]
    [AddAction ℤ E'] {p : C(E, W)} (hp : IsAddQuotientCoveringMap p ℤ)
    {aW : singularCochain W ℤ 1} {f : E → ℤ} (hf : IsCocycleCover aW p f)
    (hft : ∀ (k : ℤ) (e : E), f (k +ᵥ e) = k + f e) {p' : C(E', Y)}
    (hp' : IsAddQuotientCoveringMap p' ℤ) {a : singularCochain Y ℤ 1} {f' : E' → ℤ}
    (hf' : IsCocycleCover a p' f') (hft' : ∀ (k : ℤ) (e : E'), f' (k +ᵥ e) = k + f' e)
    {j : C(W, Y)} (hj : IsOpenEmbedding j) (κ : W → ℤ)
    (hval : ∀ e, a (singularSimplexMap 1 j e) = aW e +
      (κ (toMap e (stdSimplex.vertex 1)) - κ (toMap e (stdSimplex.vertex 0)))) :
    ∃ h : C(E, E'), IsOpenEmbedding h ∧ (∀ e, p' (h e) = j (p e)) ∧
      (∀ (k : ℤ) (e : E), h (k +ᵥ e) = k +ᵥ h e) ∧
      ∀ (O : singularChain W 4 → W → Prop) (O' : singularChain Y 4 → Y → Prop),
        MapsOrientation j O O' →
          MapsOrientation h (pullbackOrientation p O) (pullbackOrientation p' O') := by
  have hpl : IsLocalHomeomorph p := IsCoveringMap.isLocalHomeomorph hp.isCoveringMap
  have hpl' : IsLocalHomeomorph p' := IsCoveringMap.isLocalHomeomorph hp'.isCoveringMap
  have : LocallyPathConnectedSpace W := hj.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hpl.locallyPathConnectedSpace
  have hinv : ∀ (k : ℤ) (e : E), p (k +ᵥ e) = p e := fun k e =>
    hp.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩
  obtain ⟨h, hph, hfh⟩ := hf'.exists_lift hpl' (j.comp p) (fun e => f e + κ (p e)) fun e => by
    rw [Knot.CassonGordon.singularSimplexMap_comp, hval, ← hf.edge e]
    simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
    abel
  have hinj : Function.Injective h := fun e e' he => by
    have h1 : p e = p e' := hj.injective (by
      rw [← ContinuousMap.comp_apply j p, ← hph, he, hph, ContinuousMap.comp_apply])
    have h2 := congrArg f' he
    rw [hfh, hfh, h1, add_left_inj] at h2
    exact hf.eq_of_eq h1 h2
  have hcomp : p'.comp h = j.comp p := ContinuousMap.ext hph
  have hloc : IsLocalHomeomorph h := by
    refine IsLocalHomeomorph.of_comp ?_ hpl' h.continuous
    rw [← ContinuousMap.coe_comp, hcomp]
    exact hj.isLocalHomeomorph.comp hpl
  refine ⟨h, hloc.isOpenEmbedding_of_injective hinj, hph, fun k e => ?_, fun O O' hO => ?_⟩
  · refine hf'.eq_of_eq ?_ ?_
    · rw [hph, ContinuousMap.comp_apply, hinv,
        (hp'.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩ : p' (k +ᵥ h e) = p' (h e)), hph]
      rfl
    · rw [hft', hfh, hfh, hft, hinv, add_assoc]
  · refine mapsOrientation_pullbackOrientation_of_forall hinj hloc.isOpenMap
      (fun e e' he => hj.injective ((hph e).symm.trans (he.trans (hph e')))) fun z e hz => ?_
    rw [← singularChainPush_comp, hcomp, singularChainPush_comp, hph]
    exact hO _ _ hz

variable {E E' Y Y' : Type} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace Y]
  [TopologicalSpace Y'] [AddAction ℤ E] [AddAction ℤ E'] [T2Space E'] {p : E → Y} {p' : E' → Y'}
  (hp : IsAddQuotientCoveringMap p ℤ) (hp' : IsAddQuotientCoveringMap p' ℤ) {ι : C(E, E')}
  (hι : IsOpenEmbedding ι) (hιt : ∀ (k : ℤ) (e : E), ι (k +ᵥ e) = k +ᵥ ι e)
  {O : singularChain E 4 → E → Prop} {O' : singularChain E' 4 → E' → Prop}
  (hO : IsOrientation O) (hO' : IsOrientation O') (hor : MapsOrientation ι O O')
  {φ ψ : singularCochain E' ℚ 2}

omit [T2Space E'] in
include hιt in
/-- The pull-back along an equivariant map commutes with the translations. -/
theorem singularCochainMap_deck_comm (k : ℤ) (φ : singularCochain E' ℚ 2) :
    singularCochainMap ℚ ℚ 2 (deck hp k) (singularCochainMap ℚ ℚ 2 ι φ) =
      singularCochainMap ℚ ℚ 2 ι (singularCochainMap ℚ ℚ 2 (deck hp' k) φ) := by
  rw [← LinearMap.comp_apply, ← singularCochainMap_comp, ← LinearMap.comp_apply,
    ← singularCochainMap_comp]
  exact congrArg (fun g => singularCochainMap ℚ ℚ 2 g φ) (ContinuousMap.ext (hιt k))

include hι hιt hO hO' hor in
/-- **Naturality of the pairing of translates.** -/
theorem deckPairing_singularCochainMap (hφ : singularCoboundary ℚ E' ℚ 2 φ = 0)
    (hψ : ψ ∈ compactSupportCocycles (range ι) 2) :
    deckPairing hp O (singularCochainMap ℚ ℚ 2 ι φ) (singularCochainMap ℚ ℚ 2 ι ψ) =
      deckPairing hp' O' φ ψ := by
  have : T2Space E := hι.isEmbedding.t2Space
  refine finsum_congr fun k => congrArg (fun x : ℚ => LaurentPolynomial.C (x : ℂ) * _) ?_
  rw [singularCochainMap_deck_comm hp hp' hιt]
  exact Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding hι hO hO' hor rfl
    (singularCocycleMap ℚ ℚ 2 (deck hp' k) ⟨φ, hφ⟩).2 hψ

include hp hι hιt hO hO' hor in
/-- **Cocycles of disjoint invariant pieces pair to zero.** -/
theorem deckPairing_eq_zero_of_isVanishingOn (hφ : singularCoboundary ℚ E' ℚ 2 φ = 0)
    (hφι : IsVanishingOn φ (range ι)) (hψ : ψ ∈ compactSupportCocycles (range ι) 2) :
    deckPairing hp' O' φ ψ = 0 := by
  have : T2Space E := hι.isEmbedding.t2Space
  have h0 : singularCochainMap ℚ ℚ 2 ι φ = 0 := funext fun σ =>
    hφι _ fun t => by rw [toMap_singularSimplexMap]; exact mem_range_self _
  rw [← deckPairing_singularCochainMap hp hp' hι hιt hO hO' hor hφ hψ, h0]
  refine finsum_eq_zero_of_forall_eq_zero fun k => ?_
  have hψ' := singularCochainMap_mem_compactSupportCocycles_of_subset hι hψ
  rw [map_zero, show Oriented.cupPairing O univ (0 : singularCochain E ℚ 2) _ = 0 from
    Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ rfl (zero_mem _) hψ',
    Rat.cast_zero, map_zero, zero_mul]

variable (hdeck : ∀ k : ℤ, MapsOrientation (deck hp' k) O' O')

include hO' hdeck in
/-- **The pairing of translates is hermitian.** -/
theorem conjugate_deckPairing (hφ : φ ∈ compactSupportCocycles (univ : Set E') 2)
    (hψ : ψ ∈ compactSupportCocycles (univ : Set E') 2) :
    conjugate (deckPairing hp' O' ψ φ) = deckPairing hp' O' φ ψ := by
  have := hp'.toContinuousConstVAdd
  rw [deckPairing, deckPairing]
  refine (conjugateHom.toAddMonoidHom.map_finsum_of_injective
    (Function.Involutive.injective conjugate_conjugate) _).trans ?_
  rw [← finsum_comp_equiv (Equiv.neg ℤ)]
  refine finsum_congr fun k => ?_
  show conjugate (_ * _) = _
  rw [conjugate_mul, conjugate_C, conjugate_T, map_ratCast, Equiv.neg_apply, neg_neg]
  refine congrArg (fun x : ℚ => LaurentPolynomial.C (x : ℂ) * _) ?_
  have hd : IsOpenEmbedding (deck hp' k) := (Homeomorph.vadd k).isOpenEmbedding
  have hr : φ ∈ compactSupportCocycles (range (deck hp' k)) 2 := by
    rwa [show range (deck hp' k) = univ from (Homeomorph.vadd k).surjective.range_eq]
  have hφ' := singularCochainMap_mem_compactSupportCocycles_of_subset hd hr
  rw [Oriented.cupPairing_comm hO' rfl even_two hφ' hψ]
  have h := Oriented.cupPairing_singularCochainMap_of_isOpenEmbedding hd hO' hO' (hdeck k)
    (j := 2) (q := 2) rfl (singularCocycleMap ℚ ℚ 2 (deck hp' (-k)) ⟨ψ, hψ.2⟩).2 hr
  refine Eq.trans h.symm (congrArg (fun x => Oriented.cupPairing O' univ x _) ?_)
  rw [coe_singularCocycleMap, ← LinearMap.comp_apply, ← singularCochainMap_comp,
    show (deck hp' (-k)).comp (deck hp' k) = ContinuousMap.id E' from
      ContinuousMap.ext fun x => neg_vadd_vadd k x, singularCochainMap_id, LinearMap.id_apply]

end FarTopology.CG.Anchor

end
