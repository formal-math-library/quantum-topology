/-
The bound for negative definite fillings from its pieces.
-/
import Canon.Bordism.Morse
import Canon.FloerAnalysis.SpinCFour
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.ChernSquare
import Canon.Manifold3.RationalHomologySphere

/-!
# The bound for negative definite fillings from its pieces

A connected negative definite filling less a ball is, up to cobordisms with the same lattice, a
negative definite cobordism of one- and two-handles from the three-sphere to a rational homology
sphere followed by a rational homology cobordism of two- and three-handles.  The first raises the
correction term by at least `(c₁² + b₂) / 4` and the second does not lower it.

## Main definitions

* `FloerAnalysis.HasHandlesIn W I`: an adapted Morse function has only indices in `I`.
* `FloerAnalysis.RaisesCorrectionTerm W`: the inequality between the ends of a cobordism.

## Main results

* `FloerAnalysis.chernSquare_add_le_of_cobordisms`: the bound from the two cobordisms.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace FloerAnalysis

variable {M N : BordismB.ClosedOrientedManifold 3}

/-- The bordism has an adapted Morse function all of whose indices lie in `I`: it is made of the
product of the incoming end and handles of these indices. -/
def HasHandlesIn (W : BordismB M N) (I : Set ℕ) : Prop :=
  ∃ F : BordismB.AdaptedMorseFunction W, ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
    Manifold.morseIndexB (𝓡∂ 4) F.toFun x ∈ I

/-- For every `Spin^c` structure of the bordism the correction term of its restriction to the
outgoing end is at least that of the incoming one plus `(c₁² + b₂) / 4`. -/
def RaisesCorrectionTerm (W : BordismB M N) : Prop :=
  ∀ (s : SpinCStructure W.orientation) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier),
    RestrictsTo M.orientation (fun x => W.inCollar (0, x)) s t →
    RestrictsTo N.orientation (fun x => W.outCollar (0, x)) s t' →
      ∀ d d' q, IsCorrectionTermModTwo M.orientation t d →
        IsCorrectionTermModTwo N.orientation t' d' → IsChernSquare W.orientation s q →
          4 * d + q + Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) ≤ 4 * d'

/-- **The bound from the pieces.**  Let `W₁` from `S` to `N₀` and `W₂` from `N₀` to `N` be
cobordisms that raise correction terms, with `Spin^c` structures restricting to one class of
`N₀`, the second of square zero and second Betti number zero.  If `S` has correction term zero,
that of `N` is at least `(c₁² + b₂) / 4` of the first. -/
theorem chernSquare_add_le_of_cobordisms {S N₀ : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB S N₀}
    {W₂ : BordismB N₀ N} (h₁ : RaisesCorrectionTerm W₁) (h₂ : RaisesCorrectionTerm W₂)
    {s₁ : SpinCStructure W₁.orientation} {s₂ : SpinCStructure W₂.orientation}
    {t : Manifold.VectorFieldClass (𝓡 3) S.carrier}
    {t₀ : Manifold.VectorFieldClass (𝓡 3) N₀.carrier}
    {t' : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    (hin : RestrictsTo S.orientation (fun x => W₁.inCollar (0, x)) s₁ t)
    (hmid₁ : RestrictsTo N₀.orientation (fun x => W₁.outCollar (0, x)) s₁ t₀)
    (hmid₂ : RestrictsTo N₀.orientation (fun x => W₂.inCollar (0, x)) s₂ t₀)
    (hout : RestrictsTo N.orientation (fun x => W₂.outCollar (0, x)) s₂ t')
    (hS : IsCorrectionTermModTwo S.orientation t 0)
    (hN₀ : ∃ d, IsCorrectionTermModTwo N₀.orientation t₀ d) {q : ℚ}
    (hq : IsChernSquare W₁.orientation s₁ q) (hz : IsChernSquare W₂.orientation s₂ 0)
    (hb : Module.finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) = 0) {d : ℚ}
    (hd : IsCorrectionTermModTwo N.orientation t' d) :
    q + Module.finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2) ≤ 4 * d := by
  obtain ⟨d₀, hd₀⟩ := hN₀
  have h := h₁ s₁ t t₀ hin hmid₁ 0 d₀ q hS hd₀ hq
  have h' := h₂ s₂ t₀ t' hmid₂ hout d₀ d 0 hd₀ hd hz
  rw [hb] at h'
  push_cast at h'
  linarith

/-- **The reduction of the bound.**  Given existence and uniqueness of correction terms, the value
zero on the three-sphere, the inequality for negative definite cobordisms with handles of index
one and two and for rational cobordisms with handles of index two and three, and for the filling
`X` its decomposition into two such cobordisms with no smaller `c₁² + b₂`, the conclusion of the
bound holds. -/
theorem chernSquare_add_le_of_inputs {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {t : Manifold.VectorFieldClass (𝓡 3) Y}
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X} (hj : o.IsBoundary j oX)
    (hX : IsNegativeDefinite oX) (s : SpinCStructure oX)
    (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
        ∃! d, IsCorrectionTermModTwo M.orientation t d)
    (hsphere : ∀ (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Nonempty (M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
          IsCorrectionTermModTwo M.orientation t 0)
    (honeTwo : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} → RaisesCorrectionTerm W)
    (htwoThree : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      Module.finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) = 0 → HasHandlesIn W {2, 3} →
        RaisesCorrectionTerm W)
    (hsplit : ∀ q, IsChernSquare oX s q →
      ∃ (S N₀ : BordismB.ClosedOrientedManifold 3) (W₁ : BordismB S N₀) (W₂ : BordismB N₀ ⟨Y, o⟩)
        (s₁ : SpinCStructure W₁.orientation) (s₂ : SpinCStructure W₂.orientation)
        (tS : Manifold.VectorFieldClass (𝓡 3) S.carrier)
        (t₀ : Manifold.VectorFieldClass (𝓡 3) N₀.carrier) (q₁ : ℚ),
        Nonempty (S.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        Manifold3.IsRationalHomologySphere (𝓡 3) S.carrier ∧
        Manifold3.IsRationalHomologySphere (𝓡 3) N₀.carrier ∧
        IsNegativeDefinite W₁.orientation ∧ HasHandlesIn W₁ {1, 2} ∧ HasHandlesIn W₂ {2, 3} ∧
        Module.finrank ℤ (singularCohomologyB ℤ W₂.carrier ℤ 2) = 0 ∧
        RestrictsTo S.orientation (fun x => W₁.inCollar (0, x)) s₁ tS ∧
        RestrictsTo N₀.orientation (fun x => W₁.outCollar (0, x)) s₁ t₀ ∧
        RestrictsTo N₀.orientation (fun x => W₂.inCollar (0, x)) s₂ t₀ ∧
        RestrictsTo o (fun x => W₂.outCollar (0, x)) s₂ t ∧
        IsChernSquare W₁.orientation s₁ q₁ ∧ IsChernSquare W₂.orientation s₂ 0 ∧
        q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤
          q₁ + Module.finrank ℤ (singularCohomologyB ℤ W₁.carrier ℤ 2)) :
    (∃! d, IsCorrectionTermModTwo o t d) ∧ (∃! q, IsChernSquare oX s q) ∧
      ∀ d q, IsCorrectionTermModTwo o t d → IsChernSquare oX s q →
        q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d := by
  refine ⟨hdef ⟨Y, o⟩ t hY, (existsUnique_isChernSquare_of_isBoundary hY hj hX s).2,
    fun d q hd hq => ?_⟩
  obtain ⟨S, N₀, W₁, W₂, s₁, s₂, tS, t₀, q₁, hdiff, hSY, hN₀, hdef₁, hI₁, hI₂, hb, hin, hm₁, hm₂,
    hout, hq₁, hz, hle⟩ := hsplit q hq
  exact hle.trans (chernSquare_add_le_of_cobordisms (honeTwo S N₀ W₁ hSY hN₀ hdef₁ hI₁)
    (htwoThree N₀ ⟨Y, o⟩ W₂ hN₀ hY hb hI₂) hin hm₁ hm₂ hout (hsphere S tS hdiff)
    (hdef N₀ t₀ hN₀).exists hq₁ hz hb hd)

end FloerAnalysis
