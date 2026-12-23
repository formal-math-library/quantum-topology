/-
Agreement of two quantum trace families on an arc system after the exchange of two heights,
consecutive on one edge: the swap lemma.
-/
import Canon.Lemmas.QuantumTrace.Unique.ArcIsotopy
import Canon.Lemmas.QuantumTrace.Unique.ArcSwap
import Canon.Lemmas.QuantumTrace.Unique.SwapIdentity

/-!
# Agreement of quantum traces after an exchange of two heights

Two quantum trace families which agree on the stated tangles of an arc system with one system of
heights, for all states, agree on it with the heights in which two ends of one edge, consecutive
in height on that edge, are exchanged.  The reduction of `ArcSwap.lean` is applied to the isotopy
of arc systems with the same orders of heights and to the swap identity.

## Main statements

* `Skein.IsQuantumTrace.agree_swap`: the swap lemma.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set

universe u v t

noncomputable section

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E} {m : ℕ}

/-- **The swap lemma.**  If two quantum trace families agree on an arc system with the heights
`η` for all states, they agree on it with the heights `η'` for all states, when `η'` orders the
ends as `η` does except that the two ends `a`, `b` on one edge, consecutive in `η`-height among
the ends on that edge, are exchanged. -/
theorem agree_swap (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x) {η η' : Fin m → ℝ → ℝ} {r r' : ℝ}
    (hη : IsArcParam lam f x η r) (hη' : IsArcParam lam f x η' r') (a b : Fin m × Bool) (e : E)
    (ha : EndOn lam f x a e) (hb : EndOn lam f x b e) (hab : arcEndHeight η a < arcEndHeight η b)
    (hcons : ∀ c, EndOn lam f x c e → ¬(arcEndHeight η a < arcEndHeight η c ∧
      arcEndHeight η c < arcEndHeight η b))
    (hord : ∀ (p q : Fin m × Bool) (e' : E), EndOn lam f x p e' → EndOn lam f x q e' →
      (arcEndHeight η p < arcEndHeight η q ↔
        arcEndHeight η' (Equiv.swap a b p) < arcEndHeight η' (Equiv.swap a b q)))
    (hagree : ∀ σ : Fin m → Bool → ℤˣ,
      Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))) =
        Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))))
    (σ : Fin m → Bool → ℤˣ) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) :=
  agree_swap_of_exists_swap_identity hTr hTr' h hside hx
    (fun hη hη' hord σ => isotopicB_arcSystemTangle h hside hx hη hη' hord σ)
    (fun hη hη' e _ ends hends hrange hmono i₀ hi₀ hη'e hflat hother =>
      exists_swap_identity h hside hx hη hη' e ends hends hrange hmono i₀ hi₀ hη'e hflat hother)
    hη hη' a b e ha hb hab hcons hord hagree σ

end IsQuantumTrace

end Skein
