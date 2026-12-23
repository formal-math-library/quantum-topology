import Canon.Lemmas.QuantumMatrix.GlPairing

/-!
# Tensor powers of the vector representation on words

`QuantumGroup.GlPairing.wordRep` is the published tensor power `Hopf.tensorPowerRep` of the vector
representation of the quantum group of `𝔤𝔩ₙ`, written in the basis of words.

## Main results

* `Published3.Links.WordRepresentation.wordRep_wordEquiv`
-/

namespace Published3.Links.WordRepresentation

open QuantumGroup QuantumSchurWeyl
open scoped TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ} (hq : q ^ 2 ≠ 1)

/-- The isomorphism from the tensor power of `kⁿ` to the space on the words takes the tensor power
of the vector representation to the representation on the words. -/
theorem wordRep_wordEquiv (m : ℕ) (u : Uq k q (glLattice n)) (t : ⨂[k]^m (Fin n → k)) :
    GlPairing.wordRep hq m u (wordEquiv k n m t) =
      wordEquiv k n m (Hopf.tensorPowerRep (glVectorRep q n hq) m u t) :=
  congrArg (fun s => wordEquiv k n m (Hopf.tensorPowerRep (glVectorRep q n hq) m u s))
    ((wordEquiv k n m).symm_apply_apply t)

end Published3.Links.WordRepresentation
