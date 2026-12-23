/-
The decreasing monomials in the root vectors, at a value of the parameter.
-/
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationChevalley
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Exists

/-!
# The decreasing monomials in the root vectors

The components of the quasi-R-matrix are sums of tensors of the monomials
`E_t ^ (n_t) ⋯ E_1 ^ (n_1)` in the root vectors of a longest word.  With one leg in Lusztig's form
and the other in the De Concini–Kac form the first leg has divided powers.

* `Uq.specE`, `Uq.specF`: the monomials in the De Concini–Kac form at `ζ`.
* `RestrictedUq.dividedE`, `RestrictedUq.dividedF`: those in the divided powers in Lusztig's form.
-/

noncomputable section

namespace QuantumGroup

variable {I k : Type*} [DecidableEq I] [Field k] {C : CartanDatum I} {w : List I}

namespace Uq

/-- The product of the powers of the root vectors `E_β` of a word, in decreasing order. -/
def specE (C : CartanDatum I) (ζ : kˣ) (w : List I) (n : Fin w.length → ℕ) :
    deConciniKacSpecialization k C ζ :=
  (List.ofFn fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ n r).reverse.prod

/-- The image of `specE` under the Chevalley involution. -/
def specF (C : CartanDatum I) (ζ : kˣ) (w : List I) (n : Fin w.length → ℕ) :
    deConciniKacSpecialization k C ζ :=
  chevalleySpec k C ζ (specE C ζ w n)

/-- The product of the divided powers of the root vectors `E_β`, in decreasing order, in the
integral form of the generic quantum group. -/
def integralE [Fintype I] (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (n : Fin w.length → ℕ) : lusztigFormPos ℤ ℚ (RootDatum.rootLattice C) :=
  ⟨_, pbwDividedE_mem_lusztigFormPos hC hw.1 n⟩

end Uq

namespace RestrictedUq

variable [Fintype I] (hC : C.IsFiniteType) (hw : C.IsLongestWord w)

/-- The product of the divided powers of the root vectors `E_β`, in decreasing order. -/
def dividedE (ζ : kˣ) (n : Fin w.length → ℕ) : RestrictedUq (RootDatum.rootLattice C) k ζ :=
  ofLusztigForm _ k ζ ⟨Uq.integralE hC hw n,
    Algebra.adjoin_mono (fun _ hx => Or.inl (Or.inl hx)) (Uq.integralE hC hw n).2⟩

/-- The image of `dividedE` under the Chevalley involution. -/
def dividedF (ζ : kˣ) (n : Fin w.length → ℕ) : RestrictedUq (RootDatum.rootLattice C) k ζ :=
  ofLusztigForm _ k ζ ⟨Uq.chevalleyHom _ _ _ (Uq.integralE hC hw n),
    Uq.chevalleyHom_mem_lusztigForm (laurentSubalgebra ℤ ℚ)
      (Algebra.adjoin_mono (fun _ hx => Or.inl (Or.inl hx)) (Uq.integralE hC hw n).2)⟩

end RestrictedUq

end QuantumGroup

end
