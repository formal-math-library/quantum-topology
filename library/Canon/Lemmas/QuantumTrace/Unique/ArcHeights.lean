/-
Agreement of two trace families on an arc system does not depend on the heights.
-/
import Canon.Lemmas.QuantumTrace.Unique.AgreeSwap
import Canon.Lemmas.QuantumTrace.Unique.ArcOrders
import Canon.Lemmas.QuantumTrace.CornerStack
import Canon.Lemmas.Skein.TangleDisjointSum

/-!
# Agreement on an arc system for all heights

Two families of algebra maps on the coarse stated skein algebras that agree on the stated
tangles of an arc system with one admissible system of heights, for all states, agree on them
with every admissible system of heights, provided that agreement passes across the exchange of
two ends of one edge that are consecutive in height.  The orders of the ends on the edges
determine the stated tangle up to isotopy, and any two families of orders are joined by such
exchanges.

## Main results

* `Skein.agree_of_agree_heights_of_agree_swap`: the statement, with the exchange as a hypothesis.
* `Skein.IsQuantumTrace.agree_of_agree_heights`: two quantum trace families that agree on an arc
  system with one admissible system of heights agree on it with every admissible system of
  heights.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set

universe u v t

noncomputable section

namespace Skein

variable {R : Type*} [CommRing R] {w : Rˣ}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : Surface.IdealTriangulation S F E} {m : ℕ}

/-- **Agreement for one system of heights gives agreement for all.**  Let `φ`, `φ'` be maps on
the coarse stated skein algebra of a smoothly triangulated surface whose agreement on the stated
tangles of an arc system, for all states, passes from admissible heights `η` to admissible
heights `η'` that order the ends as `η` does after the exchange of two ends of one edge,
consecutive in `η`-height.  If `φ` and `φ'` agree on the arc system with one admissible system
of heights for all states, they agree on it with every admissible system of heights. -/
theorem agree_of_agree_heights_of_agree_swap {B : Type*}
    (φ φ' : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ → B) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x)
    (hswap : ∀ {η η' : Fin m → ℝ → ℝ} {r r' : ℝ} (hη : IsArcParam lam f x η r)
      (hη' : IsArcParam lam f x η' r') (a b : Fin m × Bool) (e : E), EndOn lam f x a e →
      EndOn lam f x b e → arcEndHeight η a < arcEndHeight η b →
      (∀ c, EndOn lam f x c e →
        ¬(arcEndHeight η a < arcEndHeight η c ∧ arcEndHeight η c < arcEndHeight η b)) →
      (∀ (p q : Fin m × Bool) (e' : E), EndOn lam f x p e' → EndOn lam f x q e' →
        (arcEndHeight η p < arcEndHeight η q ↔
          arcEndHeight η' (Equiv.swap a b p) < arcEndHeight η' (Equiv.swap a b q))) →
      (∀ σ : Fin m → Bool → ℤˣ,
        φ (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))) =
          φ' (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ)))) →
      ∀ σ : Fin m → Bool → ℤˣ,
        φ (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) =
          φ' (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))))
    {η η' : Fin m → ℝ → ℝ} {r r' : ℝ} (hη : IsArcParam lam f x η r)
    (hη' : IsArcParam lam f x η' r')
    (hagree : ∀ σ : Fin m → Bool → ℤˣ,
      φ (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))) =
        φ' (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))))
    (σ : Fin m → Bool → ℤˣ) :
    φ (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) =
      φ' (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) := by
  refine forall_isArcParam_of_exchange (fun p => hx.existsUnique_endOn p)
    (fun η r hη p q e hpq hp hq => hη.arcEndHeight_ne hside hx hpq hp hq)
    (fun η r hs hr hsep => hx.isArcParam h hside hs hr hsep)
    (fun η r hη => ∀ σ : Fin m → Bool → ℤˣ,
      φ (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))) =
        φ' (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))))
    (fun η₁ η₂ r₁ r₂ h₁ h₂ hord hA σ => ?_)
    (fun η₁ η₂ r₁ r₂ h₁ h₂ a b e ha hb hab hcons hord hA σ =>
      hswap h₁ h₂ a b e ha hb hab hcons hord hA σ) hη hη' hagree σ
  have hiso := TangleSkein.mk_eq_of_isotopicB o ((𝓡∂ 2).boundary S) ℤˣ R (w⁻¹ ^ 2)
    (IsQuantumTrace.isotopicB_arcSystemTangle h hside hx h₁ h₂ hord σ)
  have h3 := hA σ
  rw [show CoarseStatedSkein.mk o R (w⁻¹ ^ 2) (arcSystemTangle h₁ σ) =
    CoarseStatedSkein.mk o R (w⁻¹ ^ 2) (arcSystemTangle h₂ σ) from hiso] at h3
  exact h3

namespace IsQuantumTrace

variable {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  [Fintype F]

/-- **Agreement of quantum traces does not depend on the heights.**  Two quantum trace families
that agree on the stated tangles of an arc system with one admissible system of heights, for all
states, agree on them with every admissible system of heights. -/
theorem agree_of_agree_heights (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2) {f : Fin m → F}
    {x : Fin m → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x) {η η' : Fin m → ℝ → ℝ} {r r' : ℝ}
    (hη : IsArcParam lam f x η r) (hη' : IsArcParam lam f x η' r')
    (hagree : ∀ σ : Fin m → Bool → ℤˣ,
      Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))) =
        Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))))
    (σ : Fin m → Bool → ℤˣ) :
    Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) =
      Tr' S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη' σ))) :=
  agree_of_agree_heights_of_agree_swap _ _ h hside hx (agree_swap hTr hTr' h hside hx) hη hη'
    hagree σ

end IsQuantumTrace

end Skein
