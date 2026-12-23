import Canon.Lemmas.Links3.Proofs.QuantumGroup.BraidWord
import Canon.QuantumGroup.PBWElement

/-!
# Braid operators on the free algebra, and the monomials `f^n K_j e^m`

The proofs write Lusztig's braid automorphisms as endomorphisms of the free algebra on the symbols
`E_i`, `F_i`, `K_γ`, for one index (`Canon.RootDatum.braidLift`) and along a word
(`Canon.RootDatum.braidWord`).  For the root lattice of a Cartan datum of finite type and `q` not a
root of unity they induce the official automorphisms of the quantum group.  The monomials
`f^n K_j e^m` in the root vectors of a word are the official ones over `ℚ(v)`.

## Main results

In the namespace `Published3.Links.PBWMonomial`:

* `mk_braidLift`, `mk_braidWord`: the braid automorphisms of an index and of a word.
* `otherEquiv_pbwElement`: the monomials `f^n K_j e^m`.
-/

open Published3.QuantumGroup
open QuantumGroup (CartanDatum Uq)

namespace Published3.Links.PBWMonomial

variable {I : Type*}

section Braid

variable [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) {k : Type*} [Field k] {q : kˣ}
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- **The braid automorphism of a word.** The endomorphism of the free algebra induces the official
automorphism of the quantum group. -/
theorem mk_braidWord (w : List I) (x : C.toOther.rootLattice.QuantumGroupFree k) :
    Canon.QuantumGroup.mk C.toOther.rootLattice q (C.toOther.rootLattice.braidWord q w x) =
      Uq.otherEquiv C q (braidWordAut k q hC hq w
        ((Uq.otherEquiv C q).symm (Canon.QuantumGroup.mk C.toOther.rootLattice q x))) := by
  rw [BraidWord.otherEquiv_braidWordAut, AlgEquiv.apply_symm_apply,
    Canon.QuantumGroup.braidWordEquiv_mk]

/-- **The braid automorphism of an index.** The endomorphism of the free algebra induces the
official automorphism of the quantum group. -/
theorem mk_braidLift (i : I) (x : C.toOther.rootLattice.QuantumGroupFree k) :
    Canon.QuantumGroup.mk C.toOther.rootLattice q (C.toOther.rootLattice.braidLift q i x) =
      Uq.otherEquiv C q (braidAut k q hC hq i
        ((Uq.otherEquiv C q).symm (Canon.QuantumGroup.mk C.toOther.rootLattice q x))) :=
  mk_braidWord hC hq [i] x

end Braid

variable [DecidableEq I] (C : CartanDatum I)

/-- **The monomials `f^n K_j e^m`** of a word agree, over the field `ℚ(v)` at the parameter `v`. -/
theorem otherEquiv_pbwElement (w : List I) (n m : Fin w.length → ℕ) (j : I →₀ ℤ) :
    Uq.otherEquiv C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (Uq.pbwElement C w (n, j, m)) =
      Canon.QuantumGroup.pbwMonomial C.toOther.rootLattice
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) w n j m := by
  rw [Uq.pbwElement, map_mul, map_mul, Uq.otherEquiv_K, Uq.negPBWMonomial, Uq.posPBWMonomial,
    map_list_prod, map_list_prod, List.map_reverse, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, map_pow, RootVector.otherEquiv_negRootVector,
    RootVector.otherEquiv_posRootVector]
  rfl

end Published3.Links.PBWMonomial
