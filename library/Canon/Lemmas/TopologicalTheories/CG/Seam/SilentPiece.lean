/-
Pieces of branched covers which a weight does not see.
-/
import Canon.Lemmas.CassonGordon.Signature.EigenSignature
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.CassonGordon.Signature.Cut
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.TopManifold.FlatChart

/-!
# Silent pieces

Let a four-manifold with boundary carry a flat surface, a cocycle with values in a finite group
`A` and, off the surface, one modulo `L`.  The piece is silent at a character of `A × ℤ/L` if in
every closed oriented manifold with the group action which contains the branched cover of the
interior of the piece a weight at this character does not see the piece.

## Main definitions

* `FarTopology.CG.IsSilentPiece`.
-/

open Set Function Topology AlgebraicTopology SingularSimplex TopManifold
open Knot.CassonGordon (IsCocycleCover)
open scoped Pointwise

noncomputable section

namespace FarTopology.CG

variable {N P A : Type} [TopologicalSpace N] [TopologicalSpace P] [AddCommGroup A] [Fintype A]
  {L : ℕ} [NeZero L]

/-- The interior of a piece off a set, included in the complement of the set. -/
def offInclusion (i : C(N, P)) (S : Set P) : C(↥(range i ∪ S)ᶜ, ↥Sᶜ) :=
  ⟨fun w => ⟨w, fun h => w.2 (Or.inr h)⟩, by fun_prop⟩

/-- The piece is silent at the character: in every closed oriented manifold `Y` with an invariant
open set `U` which is a branched cover of the interior of the piece, a weight at the character
sees on the classes supported in `U` the signature of the plain form. -/
def IsSilentPiece (i : C(N, P)) (S : Set P) (aA : singularCochain P A 1)
    (dP : singularCochain ↥Sᶜ (ZMod L) 1)
    (OP : singularChain ↥(range i ∪ S)ᶜ 4 → ↥(range i ∪ S)ᶜ → Prop)
    (χc : Multiplicative (A × ZMod L) →* Circle) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MulAction (Multiplicative (A × ZMod L)) Y]
    [ContinuousConstSMul (Multiplicative (A × ZMod L)) Y]
    (OY : singularChain Y 4 → Y → Prop) (hOY : IsOrientation OY),
    (∀ c : Multiplicative (A × ZMod L),
      MapsOrientation ((Homeomorph.smul c : Y ≃ₜ Y) : C(Y, Y)) OY OY) →
  ∀ (U : Set Y), IsOpen U → (∀ c : Multiplicative (A × ZMod L), c • U = U) →
  ∀ (π : C(↥U, P)), (∀ y, π y ∉ range i) →
    (∀ (c : Multiplicative (A × ZMod L)) (y : ↥U) (h : c • (y : Y) ∈ U), π ⟨_, h⟩ = π y) →
    (∀ y y' : ↥U, π y = π y' → ∃ c : Multiplicative (A × ZMod L), c • (y : Y) = y') →
    (∀ K : Set P, IsCompact K → K ⊆ (range i)ᶜ → IsCompact (π ⁻¹' K)) →
    (∀ (c : Multiplicative (A × ZMod L)) (y : ↥U),
      c • (y : Y) = y ↔ c = 1 ∨ π y ∈ S ∧ (Multiplicative.toAdd c).1 = 0) →
    (∀ y : ↥U, π y ∈ S → HasFlatChartAt 4 2 (Subtype.val '' (π ⁻¹' S)) (y : Y)) →
  ∀ (E : Type) [TopologicalSpace E] [T2Space E] [MulAction (Multiplicative (A × ZMod L)) E]
    [ContinuousConstSMul (Multiplicative (A × ZMod L)) E]
    (q : C(E, ↥(range i ∪ S)ᶜ)) (b : E → A × ZMod L),
    IsCocycleCover (fun e => (aA (singularSimplexMap 1 (subsetInclusion (range i ∪ S)ᶜ) e),
      dP (singularSimplexMap 1 (offInclusion i S) e))) q b →
    IsCoveringMap q → (∀ (c : Multiplicative (A × ZMod L)) (y : E), q (c • y) = q y) →
    (∀ (c : Multiplicative (A × ZMod L)) (y : E),
      b (c • y) = Multiplicative.toAdd c + b y) →
  ∀ (ι : C(E, Y)), IsOpenEmbedding ι →
    (∀ (c : Multiplicative (A × ZMod L)) (y : E), ι (c • y) = c • ι y) →
    MapsOrientation ι (pullbackOrientation q OP) OY →
    range ι = Subtype.val '' (π ⁻¹' Sᶜ) →
    (∀ (y : E) (h : ι y ∈ U), π ⟨_, h⟩ = q y) →
  ∀ w : MonoidAlgebra ℚ (Multiplicative (A × ZMod L)), w.mapDomain (·⁻¹) = w →
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (C : LinearMap.BilinForm ℝ V) (τ : Representation ℝ (Multiplicative (A × ZMod L)) V),
      C.IsSymm → (∀ c x y, C (τ c x) (τ c y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative (A × ZMod L)) (Rat.castHom ℝ) w))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 1)) →
    let B := Oriented.selfPairing hOY (k := 2) rfl
    (B.weighted (cohomologyRep (Multiplicative (A × ZMod L)) Y 2) w).signatureOn (classesIn U 2) =
      B.signatureOn (classesIn U 2)

end FarTopology.CG

end
