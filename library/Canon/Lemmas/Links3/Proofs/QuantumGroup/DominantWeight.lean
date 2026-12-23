import Canon.Other.Proofs.QuantumGroup.RepresentationRingSL
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum

/-!
# Dominant weights of SL(n)

`Canon.DominantWeightSL n` consists of the dominant weights of `SL(n)`, written in the basis of
fundamental weights. The official dominant weights `Matrix.RootDatum.dominantWeights` are those of a
root datum of any generalized Cartan matrix. `slRootDatum` is the root datum of `SL(n)`, with the
simple coroots as the coordinates of a weight, and its official dominant weights are the elements of
`Canon.DominantWeightSL n`.

## Main definitions and results

* `simplyConnected`: the root datum whose weights are written in fundamental weights, for any Cartan
  datum with finitely many simple roots; `mem_dominantWeights_simplyConnected` is the comparison
  for it.
* `slRootDatum`, `mem_dominantWeights_iff`: the case of `SL(n)`.
-/

noncomputable section

namespace Published3.Links.DominantWeight

variable {I : Type*} [Finite I]

/-- The root datum of a Cartan datum in which a weight is written in fundamental weights, and the
coweights are the dual of the weights. -/
def simplyConnected (D : Canon.CartanDatum I) :
    (Matrix.of D.a).RootDatum (I → ℤ) (Module.Dual ℤ (I → ℤ)) where
  isGeneralizedCartan :=
    ⟨D.a_self, fun _ _ h => D.a_nonpos h, fun _ _ => ⟨D.a_eq_zero_symm, D.a_eq_zero_symm⟩⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := LinearMap.id
  isPerfPair := inferInstance
  simpleRoot := D.weightLattice.root
  simpleCoroot := D.weightLattice.coroot
  injective_simpleRoot j k h := by
    by_contra hjk
    have h1 : D.a j j = D.a j k := congrFun h j
    have h2 := D.a_nonpos hjk
    rw [← h1, D.a_self] at h2
    omega
  injective_simpleCoroot j k h := by
    by_contra hjk
    have h1 : D.a j j = D.a k j := LinearMap.congr_fun h (D.weightLattice.root j)
    have h2 := D.a_nonpos (Ne.symm hjk)
    rw [← h1, D.a_self] at h2
    omega
  pairing_simpleCoroot_simpleRoot := D.weightLattice.coroot_root

/-- The dominant weights of a Cartan datum are the official ones of its root datum. -/
theorem mem_dominantWeights_simplyConnected (D : Canon.CartanDatum I) (l : I → ℤ) :
    l ∈ (simplyConnected D).dominantWeights ↔ D.weightLattice.IsDominant l :=
  Iff.rfl

/-- The root datum of `SL(n)`. -/
def slRootDatum (n : ℕ) :
    (CartanMatrix.A (n - 1)).RootDatum (Fin (n - 1) → ℤ) (Module.Dual ℤ (Fin (n - 1) → ℤ)) :=
  simplyConnected (Canon.CartanDatum.typeA (n - 1))

/-- **Dominant weights of `SL(n)`.** The elements of `Canon.DominantWeightSL n` are the official
dominant weights of the root datum of `SL(n)`. -/
theorem mem_dominantWeights_iff (n : ℕ) (l : Fin (n - 1) → ℤ) :
    l ∈ (slRootDatum n).dominantWeights ↔ ∃ w : Canon.DominantWeightSL n, w.1 = l :=
  ⟨fun h => ⟨⟨l, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩

end Published3.Links.DominantWeight
