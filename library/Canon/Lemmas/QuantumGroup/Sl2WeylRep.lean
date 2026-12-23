/-
The Weyl modules of a quantum group of rank one, as representations of `QuantumGroup.Uq`.
-/
import Canon.Lemmas.QuantumGroup.Sl2Weyl
import Canon.Lemmas.QuantumGroup.Presentation

/-!
# Weyl modules of a quantum group of rank one

Let `C` be a Cartan datum on an index type with a single element `i₀` (so `C` is of type `A₁`,
with symmetrizer `d = C.d i₀`), `R` a root datum for `C` with values in `Λ`, `q` a unit of a
field `k` and `v = q ^ d`.  Let `wt : Λ →+ ℤ` be a weight with `wt (R.root i₀) = d * n`.

* `Sl2Weyl.torus q R wt n μ`: the diagonal matrix by which `K μ` acts on the Weyl module of
  highest weight `wt`: `K μ e_j = q ^ (wt μ - j * pairing i₀ μ) e_j`.
* `Sl2Weyl.rep q R wt n hv hwt`: the algebra map `Uq k q R → Matrix (Fin (n + 1)) (Fin (n + 1)) k`
  with `E i₀ ↦ Sl2Weyl.E v n`, `F i₀ ↦ Sl2Weyl.F v n`, `K μ ↦ torus q R wt n μ`; it exists as
  soon as `v - v⁻¹ ≠ 0`.
-/

namespace QuantumGroup

namespace Sl2Weyl

open Matrix

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (wt : Λ →+ ℤ) (n : ℕ)

/-- The diagonal matrix by which `K μ` acts on the Weyl module of highest weight `wt` of a
quantum group of rank one: `K μ e_j = q ^ (wt μ - j * pairing μ) e_j`, where `pairing` is the
pairing with the unique simple root. -/
def torus (μ : Λ) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Matrix.diagonal fun j => ((q ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k)

/-- `torus 0 = 1`. -/
theorem torus_zero : torus q R wt n 0 = 1 := by
  rw [torus, ← Matrix.diagonal_one]
  congr 1
  funext j
  simp

/-- `torus μ * torus ν = torus (μ + ν)`. -/
theorem torus_mul_torus (μ ν : Λ) :
    torus q R wt n μ * torus q R wt n ν = torus q R wt n (μ + ν) := by
  rw [torus, torus, torus, Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  rw [← val_zpow_add]
  refine val_zpow_congr q ?_
  rw [map_add, map_add]
  ring

/-- `torus μ` commutes with a matrix of type `up` with shift `1` up to the factor
`q ^ (pairing μ)`. -/
theorem torus_mul_up (μ : Λ) (c : ℕ → k) :
    torus q R wt n μ * up n 1 c =
      ((q ^ R.pairing default μ : kˣ) : k) • (up n 1 c * torus q R wt n μ) := by
  ext i j
  rw [torus, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, up_apply, smul_eq_mul]
  by_cases h : (i : ℕ) + 1 = (j : ℕ)
  · rw [if_pos h]
    have e : ((q ^ (wt μ - ((i : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k) =
        ((q ^ R.pairing default μ : kˣ) : k) *
          ((q ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k) := by
      rw [← val_zpow_add]
      refine val_zpow_congr q ?_
      rw [← h]
      push_cast
      ring
    rw [e]
    ring
  · rw [if_neg h]
    ring

/-- `torus μ` commutes with a matrix of type `down` with shift `1` up to the factor
`q ^ (-pairing μ)`. -/
theorem torus_mul_down (μ : Λ) (c : ℕ → k) :
    torus q R wt n μ * down n 1 c =
      ((q ^ (-R.pairing default μ) : kˣ) : k) • (down n 1 c * torus q R wt n μ) := by
  ext i j
  rw [torus, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, down_apply, smul_eq_mul]
  by_cases h : (i : ℕ) = (j : ℕ) + 1
  · rw [if_pos h]
    have e : ((q ^ (wt μ - ((i : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k) =
        ((q ^ (-R.pairing default μ) : kˣ) : k) *
          ((q ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : kˣ) : k) := by
      rw [← val_zpow_add]
      refine val_zpow_congr q ?_
      rw [h]
      push_cast
      ring
    rw [e]
    ring
  · rw [if_neg h]
    ring

/-- On the simple root, `torus` is the matrix `K` at the parameter `v = q ^ d`. -/
theorem torus_root (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)) :
    torus q R wt n (R.root default) = K (q ^ C.d default) n := by
  rw [torus, K]
  congr 1
  funext j
  rw [hwt, R.pairing_root, C.cartan_diag, ← zpow_natCast q (C.d default), ← zpow_mul]
  refine val_zpow_congr q ?_
  ring

/-- On minus the simple root, `torus` is the matrix `Kinv` at the parameter `v = q ^ d`. -/
theorem torus_neg_root (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)) :
    torus q R wt n (-R.root default) = Kinv (q ^ C.d default) n := by
  rw [torus, Kinv]
  congr 1
  funext j
  rw [map_neg, map_neg, hwt, R.pairing_root, C.cartan_diag, ← zpow_natCast q (C.d default),
    ← zpow_mul]
  refine val_zpow_congr q ?_
  ring

/-- The commutator relation in the form used in the presentation of `Uq`:
`E F - F E = (v - v⁻¹)⁻¹ (K - K⁻¹)`, valid over a field when `v - v⁻¹ ≠ 0`. -/
theorem E_mul_F_sub (v : kˣ) (hv : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0) :
    E v n * F v n - F v n * E v n = ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ • (K v n - Kinv v n) := by
  rw [← commutator, smul_smul, inv_mul_cancel₀ hv, one_smul]

/-- The Weyl module of highest weight `wt` of a quantum group of rank one, as an algebra map from
`Uq k q R` to matrices: `E ↦ Sl2Weyl.E v n`, `F ↦ Sl2Weyl.F v n`, `K μ ↦ torus q R wt n μ`, where
`v = q ^ d` and `wt` takes the value `d * n` on the simple root.  It needs `v - v⁻¹ ≠ 0`. -/
noncomputable def rep
    (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ)) :
    Uq k q R →ₐ[k] Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Uq.lift (fun _ => E (q ^ C.d default) n) (fun _ => F (q ^ C.d default) n) (torus q R wt n)
    (torus_zero q R wt n) (torus_mul_torus q R wt n)
    (fun μ i => by
      rw [Subsingleton.elim i default]
      exact torus_mul_up q R wt n μ _)
    (fun μ i => by
      rw [Subsingleton.elim i default]
      exact torus_mul_down q R wt n μ _)
    (fun i => by
      rw [Subsingleton.elim i default, torus_root q R wt n hwt, torus_neg_root q R wt n hwt]
      exact E_mul_F_sub n _ hv)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
  (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ))

/-- The Weyl representation sends `E` to the matrix `Sl2Weyl.E`. -/
@[simp]
theorem rep_E (i : I) : rep q R wt n hv hwt (Uq.E k q R i) = E (q ^ C.d default) n :=
  Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i

/-- The Weyl representation sends `F` to the matrix `Sl2Weyl.F`. -/
@[simp]
theorem rep_F (i : I) : rep q R wt n hv hwt (Uq.F k q R i) = F (q ^ C.d default) n :=
  Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i

/-- The Weyl representation sends `K μ` to the diagonal matrix `torus μ`. -/
@[simp]
theorem rep_K (μ : Λ) : rep q R wt n hv hwt (Uq.K k q R μ) = torus q R wt n μ :=
  Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

/-- The Weyl representation sends the powers of `E` to the quantum factorial multiples of the
matrices `Sl2Weyl.EDiv`. -/
theorem rep_E_pow (i : I) (r : ℕ) :
    rep q R wt n hv hwt (Uq.E k q R i ^ r) =
      qFactorial (q ^ C.d default) r • EDiv (q ^ C.d default) n r := by
  rw [map_pow, rep_E, E_pow]

/-- The Weyl representation sends the powers of `F` to the quantum factorial multiples of the
matrices `Sl2Weyl.FDiv`. -/
theorem rep_F_pow (i : I) (r : ℕ) :
    rep q R wt n hv hwt (Uq.F k q R i ^ r) =
      qFactorial (q ^ C.d default) r • FDiv (q ^ C.d default) n r := by
  rw [map_pow, rep_F, F_pow]

/-- The Weyl representation sends the divided power `E ^ r / [r]!` to the matrix `Sl2Weyl.EDiv`,
when `[r]!` does not vanish. -/
theorem rep_inv_qFactorial_smul_E_pow (i : I) (r : ℕ)
    (hr : qFactorial (q ^ C.d default) r ≠ 0) :
    rep q R wt n hv hwt ((qFactorial (q ^ C.d default) r)⁻¹ • Uq.E k q R i ^ r) =
      EDiv (q ^ C.d default) n r := by
  rw [map_smul, rep_E_pow, smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- The Weyl representation sends the divided power `F ^ r / [r]!` to the matrix `Sl2Weyl.FDiv`,
when `[r]!` does not vanish. -/
theorem rep_inv_qFactorial_smul_F_pow (i : I) (r : ℕ)
    (hr : qFactorial (q ^ C.d default) r ≠ 0) :
    rep q R wt n hv hwt ((qFactorial (q ^ C.d default) r)⁻¹ • Uq.F k q R i ^ r) =
      FDiv (q ^ C.d default) n r := by
  rw [map_smul, rep_F_pow, smul_smul, inv_mul_cancel₀ hr, one_smul]

section RootLattice

variable (C)

/-- The weight on the root lattice of a Cartan datum of rank one that takes the value `d * n` on
the simple root: the highest weight of the Weyl module of dimension `n + 1`. -/
noncomputable def rootLatticeWeight : (I →₀ ℤ) →+ ℤ :=
  ((C.d default : ℤ) * (n : ℤ)) • Finsupp.applyAddHom (default : I)

/-- The value of `rootLatticeWeight` on the simple root is `d * n`. -/
theorem rootLatticeWeight_root :
    rootLatticeWeight C n ((RootDatum.rootLattice C).root default) =
      (C.d default : ℤ) * (n : ℤ) := by
  simp [rootLatticeWeight, RootDatum.rootLattice]

variable {C}

/-- The Weyl module of dimension `n + 1` of the quantum group of rank one with torus the root
lattice (generated by `K_i^{±1}`), as an algebra map to matrices. -/
noncomputable def rootLatticeRep : Uq k q (RootDatum.rootLattice C) →ₐ[k]
    Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  rep q (RootDatum.rootLattice C) (rootLatticeWeight C n) n hv (rootLatticeWeight_root C n)

/-- `rootLatticeRep` sends `E` to the matrix `Sl2Weyl.E`. -/
@[simp]
theorem rootLatticeRep_E (i : I) :
    rootLatticeRep q n hv (Uq.E k q (RootDatum.rootLattice C) i) = E (q ^ C.d default) n :=
  rep_E q _ _ n hv _ i

/-- `rootLatticeRep` sends `F` to the matrix `Sl2Weyl.F`. -/
@[simp]
theorem rootLatticeRep_F (i : I) :
    rootLatticeRep q n hv (Uq.F k q (RootDatum.rootLattice C) i) = F (q ^ C.d default) n :=
  rep_F q _ _ n hv _ i

/-- `rootLatticeRep` sends `K_i` to the matrix `Sl2Weyl.K`. -/
@[simp]
theorem rootLatticeRep_K_root :
    rootLatticeRep q n hv (Uq.K k q (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root default)) = K (q ^ C.d default) n := by
  rw [rootLatticeRep, rep_K, torus_root q _ _ n (rootLatticeWeight_root C n)]

/-- `rootLatticeRep` sends `K_i⁻¹` to the matrix `Sl2Weyl.Kinv`. -/
@[simp]
theorem rootLatticeRep_K_neg_root :
    rootLatticeRep q n hv (Uq.K k q (RootDatum.rootLattice C)
      (-(RootDatum.rootLattice C).root default)) = Kinv (q ^ C.d default) n := by
  rw [rootLatticeRep, rep_K, torus_neg_root q _ _ n (rootLatticeWeight_root C n)]

end RootLattice

end Sl2Weyl

end QuantumGroup
