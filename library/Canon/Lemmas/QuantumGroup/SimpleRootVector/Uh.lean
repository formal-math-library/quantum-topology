/-
The root vector of a simple root is the generator: the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Generic
import Canon.Lemmas.QuantumGroup.UhBraid.Operator

/-!
# The root vectors of a simple root in `U_h(𝔤)`

Let `k` be a field of characteristic zero, `C` a Cartan datum of finite type and
`U_h = UhB k C t` the `h`-adic quantum group at `q = e^{t h}`, where the constant coefficient of
`t` is not zero.  If the root `γ_r = s_{w_0} ⋯ s_{w_{r-1}} (α_{w_r})` of a position `r` of a
reduced word `w` is a simple root `α_j`, then the root vectors of that position are the
generators:

* `UhB.posRootVector_eq_E`, `UhB.negRootVector_eq_F`: `E_γ = E_j` and `F_γ = F_j`;
* `UhB.posRootVectorInv_eq_E`, `UhB.negRootVectorInv_eq_F`: the same for the root vectors of
  the inverse parameter, those of the universal R-matrix.

The parameter `q` is transcendental over `ℚ` in the field of fractions of `k⟦X⟧`, so the
statement over `ℚ(q)` (`Uq.posRootVector_eq_E_of_ringHom`) holds in the quantum group over that
field; the comparison map `UhB.ofUq` carries it to the extension of scalars of `U_h`, into
which `U_h` embeds (`UhB.fracMk_injective`).  The root vectors of the inverse parameter are the
images of the root vectors of the algebra at `-t` under the isomorphism `UhB.negHomSymm`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k]
  {C : CartanDatum I} {t : k⟦X⟧}

/-- **The root vector `E_γ` of a simple root in `U_h(𝔤)`.**  For a Cartan datum of finite type
and a parameter `t` with nonzero constant coefficient, if the root of a position `r` of a
reduced word `w` is the simple root `α_j`, the root vector `E_γ` of that position is the
generator `E_j`. -/
theorem posRootVector_eq_E (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I}
    (hj : C.wordRoot w r = Finsupp.single j 1) : posRootVector k C t w r = E k C t j := by
  apply fracMk_injective hC ht
  rw [← ofUq_rootVectorE ht w r, ← ofUq_E ht j]
  exact congrArg (ofUq k C t ht) (Uq.posRootVector_eq_E_of_ringHom (genericHom k t ht)
    (map_genericHom_vParameter ht) hC hw r hj)

/-- **The root vector `F_γ` of a simple root in `U_h(𝔤)`.**  For a Cartan datum of finite type
and a parameter `t` with nonzero constant coefficient, if the root of a position `r` of a
reduced word `w` is the simple root `α_j`, the root vector `F_γ` of that position is the
generator `F_j`. -/
theorem negRootVector_eq_F (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I}
    (hj : C.wordRoot w r = Finsupp.single j 1) : negRootVector k C t w r = F k C t j := by
  apply fracMk_injective hC ht
  rw [← ofUq_rootVectorF ht w r, ← ofUq_F ht j]
  exact congrArg (ofUq k C t ht) (Uq.negRootVector_eq_F_of_ringHom (genericHom k t ht)
    (map_genericHom_vParameter ht) hC hw r hj)

/-- **The root vector `E_β` of a simple root for the inverse parameter.**  For a Cartan datum
of finite type and a parameter `t` with nonzero constant coefficient, if the root of a position
`r` of a reduced word `w` is the simple root `α_j`, the root vector `E_β` of that position
formed with the braid operators at `e^{-t h}` is the generator `E_j`. -/
theorem posRootVectorInv_eq_E (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I}
    (hj : C.wordRoot w r = Finsupp.single j 1) : posRootVectorInv k C t w r = E k C t j := by
  rw [posRootVectorInv_eq_negHomSymm,
    posRootVector_eq_E hC (by rwa [map_neg, neg_ne_zero]) hw r hj, negHomSymm_E]

/-- **The root vector `F_β` of a simple root for the inverse parameter.**  For a Cartan datum
of finite type and a parameter `t` with nonzero constant coefficient, if the root of a position
`r` of a reduced word `w` is the simple root `α_j`, the root vector `F_β` of that position
formed with the braid operators at `e^{-t h}` is the generator `F_j`. -/
theorem negRootVectorInv_eq_F (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) {j : I}
    (hj : C.wordRoot w r = Finsupp.single j 1) : negRootVectorInv k C t w r = F k C t j := by
  rw [negRootVectorInv_eq_negHomSymm,
    negRootVector_eq_F hC (by rwa [map_neg, neg_ne_zero]) hw r hj, negHomSymm_F]

end UhB

end QuantumGroup
