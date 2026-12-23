/-
The generators on the other side of the quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.Basic
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution

/-!
# The elements `B̄_i`

The quasi-K-matrix `Υ` of Balagović and Kolb carries the generators `B̄_i` to the generators
`B_i` of a quantum symmetric pair, `B_i Υ = Υ B̄_i`.  In their construction `B̄_i` is the image of
`B_i` under a bar involution, which puts a condition on the parameters.  Here it is written
directly: for `i` outside `X`

  `B̄_i = F_i + a_i Y_i K_i + t_i K_i`, `a_i = q ^ (-(α_i, Θ α_i)) c_(τ i)`,

with `Y_i = σ (T_(w⁻¹) E_(τ i))`, which is `T_w⁻¹ E_(τ i)`; for `i` in `X`, `B̄_i = F_i`.

## Main definitions

* `Uq.coidealBarCoeff`: the scalar `a_i`.
* `Uq.coidealBarRoot`: the element `Y_i`.
* `Uq.coidealGenBar`: the element `B̄_i`.
-/

namespace QuantumGroup.Uq

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] (q : kˣ) (C : CartanDatum I)
  (X : Set I) (τ : Equiv.Perm I) (w : List I) (c t : {i // i ∉ X} → k)

open Classical in
/-- The scalar `a_i = q ^ (-(α_i, Θ α_i)) c_(τ i)`, which is zero when `τ i` lies in `X`. -/
noncomputable def coidealBarCoeff (i : I) : k :=
  if h : τ i ∈ X then 0 else
    ((q ^ (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (Finsupp.single i 1))) : kˣ) :
      k) * c ⟨τ i, h⟩

/-- The element `Y_i = σ (T_(w⁻¹) E_(τ i))`. -/
noncomputable def coidealBarRoot (i : I) : Uq k q (RootDatum.rootLattice C) :=
  sigma k q _ (braidImageE k q C w.reverse (τ i))

open Classical in
/-- The element `B̄_i`: it is `F_i + a_i Y_i K_i + t_i K_i` for `i` outside `X`, and `F_i` for `i`
in `X`. -/
noncomputable def coidealGenBar (i : I) : Uq k q (RootDatum.rootLattice C) :=
  if h : i ∈ X then F k q (RootDatum.rootLattice C) i
  else F k q (RootDatum.rootLattice C) i +
    coidealBarCoeff k q C X τ w c i •
      (coidealBarRoot k q C τ w i * K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) +
    t ⟨i, h⟩ • K k q (RootDatum.rootLattice C) (Finsupp.single i 1)

variable {k q C X τ w c t}

omit [DecidableEq I] in
theorem coidealBarCoeff_of_notMem {i : I} (h : τ i ∉ X) :
    coidealBarCoeff k q C X τ w c i =
      ((q ^ (-(RootDatum.rootLattice C).pairing i (C.thetaWord τ w (Finsupp.single i 1))) :
        kˣ) : k) * c ⟨τ i, h⟩ :=
  dif_neg h

theorem coidealGenBar_of_mem {i : I} (h : i ∈ X) :
    coidealGenBar k q C X τ w c t i = F k q (RootDatum.rootLattice C) i :=
  dif_pos h

theorem coidealGenBar_of_notMem {i : I} (h : i ∉ X) :
    coidealGenBar k q C X τ w c t i = F k q (RootDatum.rootLattice C) i +
      coidealBarCoeff k q C X τ w c i •
        (coidealBarRoot k q C τ w i * K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) +
      t ⟨i, h⟩ • K k q (RootDatum.rootLattice C) (Finsupp.single i 1) :=
  dif_neg h

end QuantumGroup.Uq
