/-
The signature of a bounding pair from its two fillings.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.BranchedStep
import Canon.Lemmas.TopologicalTheories.CG.Assembly.CapAndAnchor
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Loops

/-!
# The signature of a bounding pair from two fillings

Let the zero surgery along the lift bound a piece with a flat surface, a cocycle reading the
character and a degree off the surface, silent off the zeros of a polynomial, and a cap with an
infinite cyclic covering whose Gram matrix of translates has constant signature.  Then in every
bounding pair of the character the twisted signature at generic roots of unity is the ordinary
one.

## Main results

* `FarTopology.CG.exists_signature_eq_of_fillings`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Function Topology AlgebraicTopology SingularSimplex SingularHomology CategoryTheory
open CyclicCovering Metric
open TopManifold TopManifold.IsRhoInvariant
open Knot.CassonGordon (IsCocycleCover evalUnit)
open Knot.IsZeroSurgeryOfLift (chainImage chainClass)
open Knot.IsCassonGordonSignature (hermitianSignature)
open FarTopology.CG.Anchor (deckGram)

noncomputable section

namespace FarTopology.CG

variable {M N W P C E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W]
  [TopologicalSpace P] [CompactSpace P] [TopologicalSpace C] [CompactSpace C] [T2Space C]
  [TopologicalSpace E] [AddAction ℤ E]

/-- **The signature of a bounding pair.** -/
theorem exists_signature_eq_of_fillings {n m B r : ℕ} [NeZero m] [NeZero B]
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : Knot.IsSmoothCyclicBranchedCover n K o p)
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m}
    {oN : Manifold.Orientation (𝓡 3) N} {f : C(↥((p ⁻¹' K.carrier)ᶜ), N)} {μ : integralH1 N}
    (hN : Knot.IsLiftMeridian K o p oN f μ) {d : integralH1 N →+ ℤ} {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z bW : singularChain W 4}
    (hbW : bW ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4) {zN : singularChain N 3}
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 bW)
    {a : singularCochain W (ZMod m × ℤ) 1}
    (hpair : Knot.IsCassonGordonBoundingPair K o p χ oW r z a)
    (hres : ∀ j : Fin r, Knot.IsCassonGordonBoundingPair.IsRestriction χ d
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M)) f (g j) a)
    {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]}
    (hA : Knot.IsTwistedIntersectionMatrix oW a z A) {sW : ℤ}
    (hsW : Manifold.IsSignature 1 oW sW)
    (hP : IsTopologicalManifold 4 P) {iP : C(N, P)} (hiP : IsEmbedding iP)
    (hibP : range iP = boundary 4 P) {zP bP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) (hbP : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 iP zN + singularChainBoundary P 4 bP)
    {S : Set P} (hS : IsClosed S) (hSi : Disjoint S (range iP))
    (hflat : ∀ x ∈ S, HasFlatChartAt 4 2 S x)
    {aA : singularCochain P (ZMod B) 1} (haA : aA ∈ singularCocyclesB ℤ P (ZMod B) 1)
    {aS : singularCochain ↥Sᶜ ℤ 1} (haS : aS ∈ singularCocyclesB ℤ ↥Sᶜ ℤ 1)
    (hmer : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ (y : ↥Sᶜ) (γ : Path y y),
      (∀ t, (γ t : P) ∈ U) ∧ aS (ofPath γ) = 1)
    {e : ZMod m →+ ZMod B} (hstd : ∀ x, ZMod.stdAddChar (e x) = ZMod.stdAddChar x)
    (hdA : ∀ c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 1, singularChainBoundary _ 1 c = 0 →
      Finsupp.linearCombination ℤ aA (chainImage (iP.comp f) c) =
        e (χ (chainClass (chainImage
          (⟨Subtype.val, continuous_subtype_val⟩ : C(↥((p ⁻¹' K.carrier)ᶜ), M)) c))))
    (iS : C(N, ↥Sᶜ)) (hiS : ∀ x, (iS x : P) = iP x)
    (hdS : ∀ (x : N) (γ : Path x x),
      d (chainClass (Finsupp.single (ofPath γ) 1)) = aS (singularSimplexMap 1 iS (ofPath γ)))
    {OP : singularChain ↥(range iP ∪ S)ᶜ 4 → ↥(range iP ∪ S)ᶜ → Prop}
    (hOPz : ∀ c w, OP c w → HomologousRel {(w : P)}ᶜ
      (singularChainPush 4 (subsetInclusion (range iP ∪ S)ᶜ) c) (-zP))
    {F : Polynomial ℂ} (hF : F ≠ 0)
    (hsilent : ∀ (L : ℕ) [NeZero L] (χc : Multiplicative (ZMod B × ZMod L) →* Circle),
      F.eval (χc (Multiplicative.ofAdd (0, 1)) : ℂ) ≠ 0 →
        IsSilentPiece iP S aA (fun σ => (aS σ : ZMod L)) OP χc)
    (hC : IsTopologicalManifold 4 C) {iC : C(N, C)} (hiC : IsEmbedding iC)
    (hibC : range iC = boundary 4 C) {zC bC : singularChain C 4}
    (hzC : IsRelativeFundamentalCycle zC) (hbC : bC ∈ singularChainsIn C (boundary 4 C) 4)
    (heC : singularChainBoundary C 4 zC =
      singularChainPush 3 iC zN + singularChainBoundary C 4 bC)
    {aC : singularCochain C ℤ 1} (haC : aC ∈ singularCocyclesB ℤ C ℤ 1)
    (hdC : ∀ (x : N) (γ : Path x x),
      d (chainClass (Finsupp.single (ofPath γ) 1)) = aC (singularSimplexMap 1 iC (ofPath γ)))
    {pC : C(E, ↥(range iC)ᶜ)} (hE : IsAddQuotientCoveringMap pC ℤ) {bE : E → ℤ}
    (hb : IsCocycleCover (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iC)ᶜ) e)) pC bE)
    (hbt : ∀ (j : ℤ) e, bE (j +ᵥ e) = j + bE e)
    {OC : singularChain ↥(range iC)ᶜ 4 → ↥(range iC)ᶜ → Prop} (hOC : IsOrientation OC)
    (hOCz : ∀ c w, OC c w →
      HomologousRel {(w : C)}ᶜ (singularChainPush 4 (subsetInclusion (range iC)ᶜ) c) (-zC))
    {nC : ℕ} {φ : Fin nC → singularCochain E ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2)
    (hdet : ((deckGram hE (pullbackOrientation pC OC) φ).map (evalUnit 1)).det ≠ 0)
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hE 1) k))
    (hC₁ : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hE))).hom x = 0)
    (hC₂ : ∀ y : Fin (nC + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range iC)ᶜ),
      ∃ c : Fin (nC + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0)
    (hanchor : ∃ F : ℂ[T;T⁻¹], F ≠ 0 ∧ ∀ ζ : Circle, evalUnit (Circle.toUnits ζ) F ≠ 0 →
      hermitianSignature
          ((deckGram hE (pullbackOrientation pC OC) φ).map (evalUnit (Circle.toUnits ζ))) =
        hermitianSignature ((deckGram hE (pullbackOrientation pC OC) φ).map (evalUnit 1))) :
    ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) = sW := by
  have hsurj := surjective_map_liftMeridian hc hN
  have hac : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1 := hpair.2.2.2.2.1
  obtain ⟨k₀, A₀, hA₀⟩ :=
    (isCassonGordonBoundingPair_degreePart hpair).exists_isTwistedIntersectionMatrix
  have hbranched := exists_signature_eq_degreePart hginj hgr hbW hzb hA hA₀ hsW hP hiP hibP hzP hbP
    heP hS hSi hflat haA haS hmer hstd iS hiS
    (fun j x γ => fst_apply_loop_eq hsurj hac (hres j) e haA hdA γ)
    (fun j x γ => (snd_apply_loop_eq hsurj hac (hres j) γ).trans (hdS x γ)) hOPz hF hsilent
  exact exists_signature_eq_of_cap_and_anchor hginj hgr hbW hzb hA₀ hsW hbranched hC hiC hibC hzC
    hbC heC haC (fun j x γ => (snd_apply_loop_eq hsurj hac (hres j) γ).trans (hdC x γ)) hE hb hbt
    hOC hOCz hφ hdet hfg hC₁ hC₂ hanchor

end FarTopology.CG

end
