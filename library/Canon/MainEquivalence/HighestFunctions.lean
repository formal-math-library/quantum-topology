import Canon.MainEquivalence.ParabolicComodules

/-!
# Highest parts of spaces of functions on a group

Let `P` be the attractor of a one-parameter group `l` of an affine group `G`, let `M` be the
subgroup of its fixed points and `N` the opposite subgroup of points with limit `1`.  The functions
on `N \ G` have a left and a right weight under `l`.  The right weight is at most the left one, and
where they are equal the functions come from `M`.

## Main definitions

* `MainEquivalence.HasLeftWeight φ l n f`, `MainEquivalence.HasRightWeight φ l n f`: the weights.
* `MainEquivalence.IsHighestPart φ l π ι ρ d E C`: the functions `C` on `M` are the highest part of
  the space `E` of functions on `N \ G`, divided by `d`.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace MainEquivalence

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  (φ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ)

/-- The function `f` has the weight `n` under left translations by the one-parameter group `l`. -/
def HasLeftWeight (n : ℤ) (f : H) : Prop :=
  ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ : H →ₗ[k] AddMonoidAlgebra k ℤ).rTensor H
    (Coalgebra.comul f) = AddMonoidAlgebra.single n 1 ⊗ₜ f

/-- The function `f` has the weight `n` under right translations by the one-parameter group `l`. -/
def HasRightWeight (n : ℤ) (f : H) : Prop :=
  ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ : H →ₗ[k] AddMonoidAlgebra k ℤ).lTensor H
    (Coalgebra.comul f) = f ⊗ₜ AddMonoidAlgebra.single n 1

/-- The functions in `E` do not change under left translations by the opposite subgroup of points
with limit `1`; left translations by `M` and all right translations keep `E`; and `C` consists of
the functions `c` on `M` for which the product of `d` and `c` on `P` is the restriction of a
function in `E`.  Here `π` and `ι` are the inclusions `P → G` and `M → P`, and `ρ` is the quotient
`P → M`. -/
structure IsHighestPart (π : H →ₐc[k] A) (ι : A →ₐc[k] B) (ρ : B →ₐc[k] A) (d : H)
    (E : Submodule k H) (C : Submodule k B) : Prop where
  pointHom_mul {f : H} (hf : f ∈ E) {R : Type u} [CommRing R] [Algebra k R] {u p : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) :
    pointHom (u * p) f = pointHom p f
  rTensor_comul_mem {f : H} (hf : f ∈ E) :
    (ι.comp π : H →ₗ[k] B).rTensor H (Coalgebra.comul f) ∈ LinearMap.range (E.subtype.lTensor B)
  comul_mem {f : H} (hf : f ∈ E) : Coalgebra.comul f ∈ LinearMap.range (E.subtype.rTensor H)
  mem_iff {c : B} : c ∈ C ↔ ∃ f ∈ E, π f = π d * ρ c

end MainEquivalence

end
