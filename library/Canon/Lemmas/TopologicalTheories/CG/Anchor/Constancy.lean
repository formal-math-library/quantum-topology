/-
The signature of the translates over the complement of a flat closed set does not jump.
-/
import Canon.Lemmas.TopologicalTheories.CG.Anchor.DeckGram
import Canon.Lemmas.TopologicalTheories.CG.Anchor.Germ

/-!
# The anchor

Let `S` be closed in a compact space, its complement an oriented 4-manifold with an infinite
cyclic covering of degree one, in which `t - 1` is nilpotent near `S`.  If `d` cocycles with compact
support upstairs have a nonsingular Gram matrix of translates at `t = 1` and any `d + 1` twisted
classes of degree two are dependent (see `exists_dependent_twistedHomology_glued`), the signature of
this matrix at a unit number is the one at `t = 1` unless it is singular.

Route: twisted homology is spanned by caps (Poincaré duality), `(T - 1) ^ l` kills its end, and
its rank is at most `d`, so the matrix is congruent to a unimodular one off `t = 1`.

## Main results

* `FarTopology.CG.Anchor.hermitianSignature_deckGram_eq`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set CassonGordon
  CyclicCovering
open scoped LaurentPolynomial
open Knot.IsTwistedIntersectionMatrix
open Knot.IsCassonGordonSignature (hermitianSignature)
open Knot.CassonGordon (IsCocycleCover)

noncomputable section

namespace FarTopology.CG.Anchor

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [TopologicalSpace E]
  [AddAction ℤ E] {S : Set M} {a : singularCochain ↥Sᶜ (ZMod 1 × ℤ) 1}
  {p : E → ↥(univ : Set ↥Sᶜ)} (hp : IsAddQuotientCoveringMap p ℤ) {b : E → ZMod 1 × ℤ}
  {O : singularChain ↥Sᶜ 4 → ↥Sᶜ → Prop}

/-- **The anchor**: the signature of the Gram matrix of translates is constant on the circle,
where this matrix is nonsingular. -/
theorem hermitianSignature_deckGram_eq (hO : IsOrientation O)
    (ha : a ∈ singularCocyclesB ℤ ↥Sᶜ (ZMod 1 × ℤ) 1) (hb : IsCocycleCover a (coverProj hp) b)
    (hbt : ∀ (j : ℤ) (e : E), b (j +ᵥ e) = (0, j) + b e) {l : ℕ}
    (hgerm : IsShiftNilpotentNear hp (fun y => ((y : ↥Sᶜ) : M)) S l)
    {d : ℕ} (hrank : ∀ v : Fin (d + 1) → TwistedHomology a,
      ∃ c : Fin (d + 1) → ℂ[T;T⁻¹], c ≠ 0 ∧ ∑ i, c i • v i = 0)
    {φ : Fin d → singularCochain E ℚ 2}
    (hφ : ∀ i, φ i ∈ compactSupportCocycles (univ : Set E) 2)
    (h1 : ((deckGram hp (pullbackOrientation (coverProj hp) O) φ).map (WittCircle.ev 0)).det ≠ 0)
    (ζ : Circle) (hζ : LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ)
      (deckGram hp (pullbackOrientation (coverProj hp) O) φ).det ≠ 0) :
    hermitianSignature ((deckGram hp (pullbackOrientation (coverProj hp) O) φ).map
        (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits ζ))) =
      hermitianSignature
        ((deckGram hp (pullbackOrientation (coverProj hp) O) φ).map (WittCircle.ev 0)) := by
  classical
  have : T2Space E := IsCoveringMap.t2Space (p := p) hp.isCoveringMap
  choose K hKc _ hφK using fun i => (hφ i).1
  have hπK : ∀ i, IsCompact (coverProj hp '' K i) := fun i =>
    (hKc i).image (coverProj hp).continuous
  choose z hz using fun i => exists_isOrientedFundamentalChain hO (hπK i)
  let y : Fin d → CompactCocycle O a := fun i =>
    { toCochain := pushCochain hp (K i) b (φ i)
      carrier := coverProj hp '' K i
      chain := z i
      isCompact := hπK i
      vanishes := pushCochain_mem_relativeCochains hp (K i) (φ i)
      cocycle := twistedCoboundary_pushCochain hp hb (hKc i) (hφK i) (hφ i).2
      isFundamental := hz i }
  have hG : (Matrix.of fun i j =>
      twistedPairing a (y j).chain (y i).toCochain (y j).toCochain) =
      deckGram hp (pullbackOrientation (coverProj hp) O) φ := Matrix.ext fun i j =>
    twistedPairing_pushCochain hp hO hb hbt (hKc i) (hKc j) (hφK i) (hφK j) (hφ i).2 (hφ j).2
      (hz j)
  rw [← hG] at h1 hζ ⊢
  refine hermitianSignature_gram_eq hO ha (isKilledAtEnd_of_isShiftNilpotentNear hp hb hbt hgerm)
    (fun x hx => ?_) (span_capClass_eq_top hp hO ha hb)
    hrank y h1 ζ hζ
  rw [map_pow, map_sub, map_one, WittCircle.ev_T]
  refine pow_ne_zero _ (sub_ne_zero.2 fun h => ?_)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have hx' : x = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  obtain ⟨hx0, hx2⟩ := hx
  have h0 : (0 : ℝ) < n := by
    by_contra hle
    nlinarith [Real.pi_pos]
  have hlt : (n : ℝ) < 1 := by
    by_contra hge
    nlinarith [Real.pi_pos]
  have : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h0, by exact_mod_cast hlt⟩
  omega

end FarTopology.CG.Anchor
