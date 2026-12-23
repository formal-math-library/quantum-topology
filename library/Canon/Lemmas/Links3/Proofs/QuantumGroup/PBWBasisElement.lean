import Canon.Lemmas.Links2.Proofs.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.CartanProduct
import Canon.Published3.QuantumGroup.PBWBasisElement

/-!
# The members of the Poincaré–Birkhoff–Witt bases: two versions that agree

A proof in the library has the products `F^(m) K_m K_γ E^(n)` and `F^(m) K_m K_γ² E^(n)` in its
quantum group of any root datum, for any element `γ` of the lattice of the root datum.  The official
elements `Published3.PBW.basisElement` and `Published3.PBW.evenBasisElement` belong to the quantum
group of the root lattice, and `γ` to the root lattice, as in the source.  Each version determines
the other, for every Cartan datum, every word, every field and every parameter:

* For the root lattice the two are equal, under the isomorphism `QuantumGroup.Uq.otherEquiv` of the
  two quantum groups.
* For any root datum and any `γ` in its lattice, the proof's element is the product of the official
  element `F^(m) K_m`, of `K_γ` or `K_γ²`, and of the official element `E^(n)`.  The official
  elements are taken to the quantum group of the root datum by the map `toRootDatum` that matches
  the generators.

Every Cartan datum of the proofs is `C.toOther` for one official Cartan datum `C`
(`Published2.Links.RootVector.toOther_bijective`).

## Main results

In the namespace `Published3.Links.PBWBasisElement`:

* `otherEquiv_basisElement`, `otherEquiv_evenBasisElement`: the root lattice.
* `pbwDividedMonomial_eq`, `pbwEvenMonomial_eq`: any root datum and any `γ` in its lattice.
* `toRootDatum_basisElement`, `toRootDatum_evenBasisElement`: any root datum and `γ` in the root
  lattice.
-/

open Published2.Links.RootVector
open QuantumGroup (CartanDatum Uq)

namespace Published3.Links.PBWBasisElement

variable {I : Type*} (C : CartanDatum I) {k : Type*} [Field k] (q : kˣ)

section Lattice

variable {C} {X : Type*} [AddCommGroup X] (R : Canon.RootDatum C.toOther X)

/-- The element `K_m` of a word, for any root datum, is the image of the official one. -/
theorem pbwCartan_eq (w : List I) (m : Fin w.length → ℕ) :
    Canon.QuantumGroup.pbwCartan R q w m = toRootDatum C R q (Uq.pbwCartan k q C w m) := by
  rw [Uq.pbwCartan, Uq.prod_ofFn_K_pow, toRootDatum_K, Canon.QuantumGroup.pbwCartan, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [map_nsmul, Canon.CartanDatum.wordRoot, CartanDatum.wordRoot,
    CartanDatum.wordProd_toOther_apply]

variable [DecidableEq I] (w : List I) (m n : Fin w.length → ℕ)

/-- For any root datum and any `γ` in its lattice, the proof's element `F^(m) K_m K_γ E^(n)` is the
product of three factors: the official element `F^(m) K_m`, the generator `K_γ`, and the official
element `E^(n)`. -/
theorem pbwDividedMonomial_eq (γ : X) :
    Canon.QuantumGroup.pbwDividedMonomial R q w m γ n =
      toRootDatum C R q (PBW.basisElement k q C w m 0 0) * Canon.QuantumGroup.K γ *
        toRootDatum C R q (PBW.basisElement k q C w 0 n 0) := by
  simp [Canon.QuantumGroup.pbwDividedMonomial, PBW.basisElement, pbwDividedE_eq, pbwDividedF_eq,
    pbwCartan_eq, Uq.posDividedMonomial, Uq.negDividedMonomial, Uq.pbwCartan,
    QuantumGroup.dividedPower_zero]

/-- For any root datum and any `γ` in its lattice, the proof's element `F^(m) K_m K_γ² E^(n)` is the
product of three factors: the official element `F^(m) K_m`, the square of the generator `K_γ`, and
the official element `E^(n)`. -/
theorem pbwEvenMonomial_eq (γ : X) :
    Canon.QuantumGroup.pbwEvenMonomial R q w m γ n =
      toRootDatum C R q (PBW.evenBasisElement k q C w m 0 0) * Canon.QuantumGroup.K γ ^ 2 *
        toRootDatum C R q (PBW.evenBasisElement k q C w 0 n 0) := by
  simp [Canon.QuantumGroup.pbwEvenMonomial, PBW.evenBasisElement, pbwDividedE_eq, pbwDividedF_eq,
    pbwCartan_eq, Uq.posDividedMonomial, Uq.negDividedMonomial, Uq.pbwCartan,
    QuantumGroup.dividedPower_zero]

/-- For any root datum, the proof's element `F^(m) K_m K_γ E^(n)` with `γ` in the root lattice is
the image of the official one. -/
theorem toRootDatum_basisElement (γ : I →₀ ℤ) :
    toRootDatum C R q (PBW.basisElement k q C w m n γ) =
      Canon.QuantumGroup.pbwDividedMonomial R q w m (R.rootHom γ) n := by
  simp [Canon.QuantumGroup.pbwDividedMonomial, PBW.basisElement, pbwDividedE_eq, pbwDividedF_eq,
    pbwCartan_eq]

/-- For any root datum, the proof's element `F^(m) K_m K_γ² E^(n)` with `γ` in the root lattice is
the image of the official one. -/
theorem toRootDatum_evenBasisElement (γ : I →₀ ℤ) :
    toRootDatum C R q (PBW.evenBasisElement k q C w m n γ) =
      Canon.QuantumGroup.pbwEvenMonomial R q w m (R.rootHom γ) n := by
  simp [Canon.QuantumGroup.pbwEvenMonomial, PBW.evenBasisElement, pbwDividedE_eq, pbwDividedF_eq,
    pbwCartan_eq]

end Lattice

section RootLattice

/-- The map of the root lattice to the lattice of a root datum, for the root lattice itself. -/
theorem rootHom_rootLattice (γ : I →₀ ℤ) : C.toOther.rootLattice.rootHom γ = γ := by
  simp [Canon.RootDatum.rootHom, Canon.CartanDatum.rootLattice, Finsupp.linearCombination_apply]

variable [DecidableEq I] (w : List I) (m n : Fin w.length → ℕ) (γ : I →₀ ℤ)

/-- The isomorphism of the two quantum groups of the root lattice carries the official element
`F^(m) K_m K_γ E^(n)` to the proof's one. -/
theorem otherEquiv_basisElement :
    Uq.otherEquiv C q (PBW.basisElement k q C w m n γ) =
      Canon.QuantumGroup.pbwDividedMonomial C.toOther.rootLattice q w m γ n := by
  rw [← toRootDatum_rootLattice, toRootDatum_basisElement, rootHom_rootLattice]

/-- The isomorphism of the two quantum groups of the root lattice carries the official element
`F^(m) K_m K_γ² E^(n)` to the proof's one. -/
theorem otherEquiv_evenBasisElement :
    Uq.otherEquiv C q (PBW.evenBasisElement k q C w m n γ) =
      Canon.QuantumGroup.pbwEvenMonomial C.toOther.rootLattice q w m γ n := by
  rw [← toRootDatum_rootLattice, toRootDatum_evenBasisElement, rootHom_rootLattice]

end RootLattice

end Published3.Links.PBWBasisElement
