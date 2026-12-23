/-
Objects of `Rep_q(G)`: characters and the Weyl modules in rank one.
-/
import Canon.QuantumGroup.LusztigRep
import Canon.Lemmas.QuantumGroup.ReductiveModels

/-!
# Objects of `Rep_q(G)`

Let `G` be the root datum of a connected reductive group with weight lattice `Λ`, `k` a
commutative ring and `q` a unit of `k`.

* `QuantumGroup.LusztigRep.ofCharacter G k q hx M`: for a weight `x` that pairs to `0` with
  every simple coroot (a character of `G`) and a `k`-module `M`, the object on `M`, in the
  degree `x`, on which the quantum group acts through the character of `x`; for `x = 0` and
  `M = k` it is the trivial object.
* `QuantumGroup.LusztigRep.weyl G k q lam n hn`: in rank one, for a weight `lam` with
  `⟨lam, α^∨⟩ = n ≥ 0`, the Weyl module of highest weight `lam`, free of rank `n + 1`; for
  `SL₂` and `lam = 1` this is the vector representation `V(1)`.
-/

universe u

namespace QuantumGroup

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type u) [CommRing k] (q : kˣ)

/-- The object of `Rep_q(G)` on a `k`-module `M` placed in the degree `x`, for a weight `x`
that pairs to `0` with every simple coroot: `K_μ` acts by `q ^ ⟨x, μ⟩` and the divided powers
`E_i^(r)`, `F_i^(r)`, `r ≠ 0`, act by zero. -/
noncomputable def ofCharacter {x : Λ} (hx : ∀ i, G.coroot i x = 0) (M : Type u)
    [AddCommGroup M] [Module k M] : LusztigRep G k q where
  V := M
  ρ := G.characterRep k q hx M
  weight := singleDegree k M x
  iSupIndep_weight := iSupIndep_singleDegree k M x
  iSup_weight := iSup_singleDegree k M x
  K_apply := G.characterRep_K_apply k q hx M
  kBinomial_apply := G.characterRep_kBinomial_apply k q hx M
  E_mem := G.characterRep_E_mem k q hx M
  F_mem := G.characterRep_F_mem k q hx M
  finite_E := G.characterRep_finite_E k q hx M
  finite_F := G.characterRep_finite_F k q hx M

/-- In rank one, the Weyl module of `Rep_q(G)` with highest weight `lam`, where
`⟨lam, α^∨⟩ = n`: the free module `k ^ (n + 1)` with basis `e_0, …, e_n`, where `e_j` has the
degree `lam - j α`, `E^(r) e_j = [n - j + r choose r] e_(j - r)` and
`F^(r) e_j = [j + r choose r] e_(j + r)`, the Gaussian binomial coefficients taken at
`q ^ d`. -/
noncomputable abbrev weyl [Unique I] (lam : Λ) (n : ℕ) (hn : G.coroot default lam = (n : ℤ)) :
    LusztigRep G k q where
  V := Fin (n + 1) → k
  ρ := G.weylRep k q lam n hn
  weight := G.weylDegree k lam n
  iSupIndep_weight := iSupIndep_coordDegree k _
  iSup_weight := iSup_coordDegree k _
  K_apply := G.weylRep_K_apply k q lam n hn
  kBinomial_apply := G.weylRep_kBinomial_apply k q lam n hn
  E_mem := G.weylRep_E_mem k q lam n hn
  F_mem := G.weylRep_F_mem k q lam n hn
  finite_E := G.weylRep_finite_E k q lam n hn
  finite_F := G.weylRep_finite_F k q lam n hn

end LusztigRep

end QuantumGroup
