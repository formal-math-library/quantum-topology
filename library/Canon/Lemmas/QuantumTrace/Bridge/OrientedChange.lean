/-
Hiatt's coordinate changes on an oriented surface never use a mirror image.
-/
import Canon.Lemmas.QuantumTrace.Bridge.OrientedIsotopy
import Canon.Lemmas.QuantumTrace.Components.Unique
import Canon.Lemmas.QuantumTrace.FareyHiatt.Uniqueness
import Canon.Lemmas.QuantumTrace.HiattChange.Connected

/-!
# Hiatt's coordinate changes on an oriented surface

`Skein.IsHiattChange` composes coordinate changes along sequences of ideal triangulations of one
surface, and nothing asks the triangulations on the way to be compatible with an orientation.  If
the first and the last one are compatible with an orientation of the surface, then the same
coordinate change is composed along a sequence in which all of them are, so that every isotopy on
the way carries faces to faces, with the cyclic order of their sides, and keeps the edge form.

## Main result

* `Skein.IsHiattChange.induction_of_isSmooth`: an induction principle for the coordinate changes
  between triangulations that are compatible with an orientation.
-/

open scoped Manifold ContDiff
open Surface Surface.IdealTriangulation

namespace Skein

open ChekhovFock QuantumTorus

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*} [Fintype F]
  [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R] {w : Rˣ}

/-- **Hiatt's coordinate changes on an oriented surface are composed along triangulations that are
compatible with the orientation.**  A property of isomorphisms between square root fraction
algebras holds for all coordinate changes of Hiatt between triangulations compatible with an
orientation `o` if it is kept by composition and holds for the coordinate changes of

* a diagonal exchange between two triangulations compatible with `o`,
* an isotopy `T.IsIsotopic T' σ` between two triangulations compatible with `o` which carries the
  faces to the faces, with the cyclic order of their sides; the two then have the same edge form.

So no triangulation on the way is replaced by its mirror image, which has the same edges. -/
theorem IsHiattChange.induction_of_isSmooth
    {P : ∀ T T' : IdealTriangulation S F E,
      (balancedFraction w T'.side ≃ₐ[R] balancedFraction w T.side) → Prop}
    (exchange : ∀ (T T' : IdealTriangulation S F E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
      (θ : balancedFraction w T'.side ≃ₐ[R] balancedFraction w T.side),
      T.IsSmooth (𝓡∂ 2) o → T'.IsSmooth (𝓡∂ 2) o → T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
      IsHiattFlip w T.side T'.side f₁ k₁ f₂ k₂ θ → P T T' θ)
    (isotopy : ∀ (T T' : IdealTriangulation S F E) (σ : E ≃ E) (τ : F ≃ F)
      (θ : balancedFraction w T'.side ≃ₐ[R] balancedFraction w T.side),
      T.IsSmooth (𝓡∂ 2) o → T'.IsSmooth (𝓡∂ 2) o → T.IsIsotopic T' σ →
      Published3.IdealTriangulation.IsFaceIsotopic T T' σ τ →
      (∀ a b, edgeForm T'.side a b = edgeForm T.side (a ∘ σ) (b ∘ σ)) →
      (∀ k ∈ balancedExponents T'.side, ∀ x : balancedFraction w T'.side,
        (x : FractionField R w (edgeForm T'.side)) =
          toFractionField w (edgeForm T'.side) (monomial w T'.side k) →
        (θ x : FractionField R w (edgeForm T.side)) =
          toFractionField w (edgeForm T.side) (monomial w T.side (k ∘ σ))) → P T T' θ)
    (trans : ∀ (T T' T'' : IdealTriangulation S F E)
      (θ : balancedFraction w T'.side ≃ₐ[R] balancedFraction w T.side)
      (θ' : balancedFraction w T''.side ≃ₐ[R] balancedFraction w T'.side),
      P T T' θ → P T' T'' θ' → P T T'' (θ'.trans θ))
    {T T' : IdealTriangulation S F E} (h : T.IsSmooth (𝓡∂ 2) o) (h' : T'.IsSmooth (𝓡∂ 2) o)
    {θ : balancedFraction w T'.side ≃ₐ[R] balancedFraction w T.side}
    (hθ : IsHiattChange w T T' θ) : P T T' θ := by
  have := T.finite_edges
  have key {A B : IdealTriangulation S F E}
      (hc : Surface.IdealTriangulation.IsFaceMoveChain (IsSmooth (𝓡∂ 2) o) A B) :
      ∃ θ₀, IsHiattChange w A B θ₀ ∧ P A B θ₀ := by
    induction hc with
    | exchange A f₁ k₁ f₂ k₂ hf hd hA hB =>
      have hex := A.isDiagonalExchange_diagonalExchange hf hd
      obtain ⟨θ₀, hθ₀⟩ := exists_isHiattFlip (R := R) w hf hd
        (fun f k hfk => hex.side_eq_diag hf f k hfk) hex.2.2.1
      exact ⟨θ₀, .exchange A _ f₁ k₁ f₂ k₂ θ₀ hex hθ₀, exchange A _ f₁ k₁ f₂ k₂ θ₀ hA hB hex hθ₀⟩
    | reindex A B σ τ r hA hB hiso =>
      have hm := coe_reindexEquiv A.side B.side σ τ r hiso.1 w
      obtain ⟨τ', hτ'⟩ := (hA.isIsotopic_iff hB).1 hiso.isIsotopic
      exact ⟨reindexEquiv A.side B.side σ τ r hiso.1 w,
        .reindex A B σ τ r _ hiso.isIsotopic hiso.1 hm,
        isotopy A B σ τ' _ hA hB hiso.isIsotopic hτ'
          (hA.edgeForm_eq_of_isIsotopic hB hiso.isIsotopic) hm⟩
    | trans A B C _ _ ih ih' =>
      obtain ⟨θ₁, hθ₁, hP₁⟩ := ih
      obtain ⟨θ₂, hθ₂, hP₂⟩ := ih'
      exact ⟨θ₂.trans θ₁, .trans A B C θ₁ θ₂ hθ₁ hθ₂, trans A B C θ₁ θ₂ hP₁ hP₂⟩
  obtain ⟨θ₀, hθ₀, hP⟩ := key (isFaceMoveChain_isSmooth_of_connected
    (fun _ _ _ _ _ _ _ _ _ _ _ hlam hlam' => hlam.isFaceMoveChain_of_connectedSpace hlam')
    o h h')
  rwa [IsHiattChange.eq_of_forall_isConnected (fun C _ hC _ _ _ _ _ _ _ _ _ h₁ h₂ => by
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hC
    exact h₁.eq_of_connectedSpace h₂) hθ hθ₀]

end Skein
