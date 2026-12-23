import Canon.Lemmas.Links3.Proofs.StrandChord.LieWeight

/-!
# State sums of chords on strands

The proofs take state sums of chords whose end points are places at any heights on the strands. For
an orthonormal basis of a Lie algebra this is the official weight of the chord diagram in which the
heights are renumbered in their order.

## Main result

* `Published3.Links.LieWeight.stateSum_eq`
-/

open StrandChord
open scoped TensorProduct

namespace Published3.Links.LieWeight

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L] {n : ℕ}
  (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L) (b : Module.Basis (Fin n) K L)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  {A : Type*} [Ring A] [Algebra K A] (φ : UniversalEnvelopingAlgebra K L →ₐ[K] A)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The state sum** of the chords with the distinct end points `e (a, false)` and `e (a, true)`
comes from the official weight of their diagram. -/
theorem stateSum_eq {α : Type*} [Fintype α] [DecidableEq α] {e : α × Bool → ι × ℕ}
    (he : Function.Injective e) {H : ℕ} (hH : ∀ p, (e p).2 < H) :
    Raw.stateSum K H e (family b φ) =
      PiTensorProduct.map (fun _ => φ.toLinearMap) (strandLieWeight B hB b hb ι
        (ChordAlgebra.of K ι
          (Diagram.ofRaw (Finset.univ.image fun a => s(e (a, false), e (a, true)))))) :=
  (Diagram.lieValue_ofRaw _ he (by simp) hH).symm.trans (lieValue_eq B hB b hb φ _)

end Published3.Links.LieWeight
