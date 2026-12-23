/-
From the two cover comparisons and the anchor to the signature of a bounding pair.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.DegreePart
import Canon.Lemmas.TopologicalTheories.CG.Seam.CapStepDeck
import Canon.Lemmas.TopologicalTheories.CG.WittCircle.Chord

/-!
# The signature of a bounding pair

The twisted signature of a bounding pair at a generic root of unity is that of its degree part;
capped off by copies of a piece whose Gram matrix of translates has constant signature, this is
the ordinary signature.

## Main results

* `FarTopology.CG.exists_signature_eq_of_cap_and_anchor`.
* `FarTopology.CG.ev_zero_eq_evalUnit_one`: the two evaluations at one.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Function Topology AlgebraicTopology SingularSimplex CyclicCovering
open TopManifold TopManifold.IsRhoInvariant
open Knot.CassonGordon (IsCocycleCover evalUnit)
open Knot.IsCassonGordonSignature (hermitianSignature)
open FarTopology.CG.Anchor (deckGram)

noncomputable section

namespace FarTopology.CG

/-- The value at the angle zero is the value at one. -/
theorem ev_zero_eq_evalUnit_one : WittCircle.ev 0 = evalUnit 1 := by
  rw [WittCircle.ev, Circle.exp_zero, map_one]

variable {W N C E : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] [CompactSpace W] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [CompactSpace N] [TopologicalSpace C]
  [CompactSpace C] [T2Space C] [TopologicalSpace E] [AddAction ℤ E]

/-- **The signature from the three comparisons.** -/
theorem exists_signature_eq_of_cap_and_anchor {r : ℕ} {g : Fin r → C(N, W)}
    (hginj : Injective fun x : Fin r × N => g x.1 x.2)
    (hgr : range (fun x : Fin r × N => g x.1 x.2) = (𝓡∂ 4).boundary W)
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z bW : singularChain W 4}
    (hbW : bW ∈ singularChainsIn W ((𝓡∂ 4).boundary W) 4) {zN : singularChain N 3}
    (hzb : singularChainBoundary W 4 z =
      ∑ j, singularChainPush 3 (g j) zN + singularChainBoundary W 4 bW)
    {m : ℕ} {a : singularCochain W (ZMod m × ℤ) 1} {k k₀ : ℕ}
    {A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]} {A₀ : Matrix (Fin k₀) (Fin k₀) ℂ[T;T⁻¹]}
    (hA₀ : Knot.IsTwistedIntersectionMatrix oW (degreePart a) z A₀)
    {sW : ℤ} (hsW : Manifold.IsSignature 1 oW sW)
    (hbranched : ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) =
          hermitianSignature (A₀.map (evalUnit (Circle.toUnits ζ))))
    (hC : IsTopologicalManifold 4 C) {iN : C(N, C)} (hi : IsEmbedding iN)
    (hib : range iN = boundary 4 C) {zC bC : singularChain C 4}
    (hzC : IsRelativeFundamentalCycle zC) (hbC : bC ∈ singularChainsIn C (boundary 4 C) 4)
    (heC : singularChainBoundary C 4 zC =
      singularChainPush 3 iN zN + singularChainBoundary C 4 bC)
    {aC : singularCochain C ℤ 1} (haC : aC ∈ singularCocyclesB ℤ C ℤ 1)
    (hagree : ∀ j (x : N) (γ : Path x x),
      (a (singularSimplexMap 1 (g j) (ofPath γ))).2 = aC (singularSimplexMap 1 iN (ofPath γ)))
    {p : C(E, ↥(range iN)ᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ℤ}
    (hb : IsCocycleCover (fun e => aC (singularSimplexMap 1 (subsetInclusion (range iN)ᶜ) e)) p b)
    (hbt : ∀ (j : ℤ) e, b (j +ᵥ e) = j + b e)
    {OP : singularChain ↥(range iN)ᶜ 4 → ↥(range iN)ᶜ → Prop} (hOP : IsOrientation OP)
    (hOPz : ∀ c w, OP c w →
      HomologousRel {(w : C)}ᶜ (singularChainPush 4 (subsetInclusion (range iN)ᶜ) c) (-zC))
    {d : ℕ} {φ : Fin d → singularCochain E ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2)
    (hdet : ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit 1)).det ≠ 0)
    (hfg : ∀ k, (⊤ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E))).IsShiftFG (shiftHom (deck hp 1) k))
    (h₁ : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of E), ∃ m : ℤ, m ≠ 0 ∧ m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (proj hp))).hom x = 0)
    (h₂ : ∀ y : Fin (d + 1) → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(range iN)ᶜ),
      ∃ c : Fin (d + 1) → ℤ, c ≠ 0 ∧ ∑ i, c i • y i = 0)
    (hanchor : ∃ F : ℂ[T;T⁻¹], F ≠ 0 ∧ ∀ ζ : Circle, evalUnit (Circle.toUnits ζ) F ≠ 0 →
      hermitianSignature
          ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit (Circle.toUnits ζ))) =
        hermitianSignature ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit 1))) :
    ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
      evalUnit (Circle.toUnits ζ) q ≠ 0 →
        hermitianSignature (A.map (evalUnit (Circle.toUnits ζ))) = sW := by
  obtain ⟨q₁, h₁q, hX⟩ := hbranched
  obtain ⟨q₃, h₃q, hG⟩ := hanchor
  obtain ⟨q₂, h₂q, hcap⟩ := exists_forall_signature_eq_of_deckGram hginj hgr hbW hzb
    (a := degreePart a) (fun _ => rfl) hA₀ hsW hC hi hib hzC hbC heC haC hagree hp hb hbt hOP hOPz
    hφ hdet hfg h₁ h₂
  exact exists_signature_eq_of_steps (r := r)
    (σ₀ := fun ζ => hermitianSignature (A₀.map (evalUnit (Circle.toUnits ζ))))
    (sG := fun ζ => -hermitianSignature
      ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit (Circle.toUnits ζ))))
    (s₁ := -hermitianSignature ((deckGram hp (pullbackOrientation p OP) φ).map (evalUnit 1)))
    h₁q h₂q h₃q hX (fun L ζ hL hζ hne => by linear_combination hcap L ζ hL hζ hne)
    fun ζ hne => by rw [hG ζ hne]

end FarTopology.CG
