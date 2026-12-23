/-
The lattice spanned over Lusztig's integral form in the Weyl module of a quantum group of rank
one.
-/
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.QuantumGroup.IntegralForm
import Canon.Lemmas.QuantumGroup.KBinomial

/-!
# The integral lattice in the Weyl module of a quantum group of rank one

Let `V_n` be the Weyl module `Sl2Weyl.WeylModule` of dimension `n + 1` of a quantum group of
rank one over a field `k`, with basis `e_0, …, e_n`, and let `A` be a commutative ring mapping
to `k` with a unit `qA` that maps to the parameter `q`.  When no quantum factorial vanishes:

* `Sl2Weyl.exists_rep_eq_map`: Lusztig's integral form over `A` acts on `V_n` by matrices with
  entries in `A`;
* `Sl2Weyl.rep_kBinom`: the binomial element `[K; c choose t]` acts on `e_j` as the Gaussian
  binomial coefficient `[n - 2 j + c choose t]`;
* `Sl2Weyl.of_mem_span_basisVec_zero_iff`: the span of `e_0` over the integral form consists
  of the vectors with coordinates in `A`;
* `Sl2Weyl.latticeCoord`: for a module `L` with an equivalence to `V_n` sending `v` to `e_0`,
  the coordinates in `A` on the lattice spanned by `v` over the integral form, with the
  matrices of the divided powers, of the `K μ` and of the binomial elements.
-/

namespace QuantumGroup

namespace Sl2Weyl

open Matrix

variable {I : Type*} [Unique I] {Λ : Type*} [AddCommGroup Λ]
variable {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)
variable (wt : Λ →+ ℤ) (n : ℕ)
variable (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
  (hwt : wt (R.root default) = (C.d default : ℤ) * (n : ℤ))
variable (A : Type*) [CommRing A] [Algebra A k]

/-- The Weyl representation sends the divided powers of `E`, as defined in the quantum group,
to the matrices `Sl2Weyl.EDiv`, when the quantum factorials do not vanish. -/
theorem rep_dividedPower_E (i : I) (r : ℕ) (hr : qFactorial (q ^ C.d default) r ≠ 0) :
    rep q R wt n hv hwt (dividedPowerB (q ^ C.d i) (Uq.E k q R i) r) =
      EDiv (q ^ C.d default) n r := by
  rw [Subsingleton.elim i default, dividedPowerB, Ring.inverse_eq_inv',
    rep_inv_qFactorial_smul_E_pow q R wt n hv hwt default r hr]

/-- The Weyl representation sends the divided powers of `F`, as defined in the quantum group,
to the matrices `Sl2Weyl.FDiv`, when the quantum factorials do not vanish. -/
theorem rep_dividedPower_F (i : I) (r : ℕ) (hr : qFactorial (q ^ C.d default) r ≠ 0) :
    rep q R wt n hv hwt (dividedPowerB (q ^ C.d i) (Uq.F k q R i) r) =
      FDiv (q ^ C.d default) n r := by
  rw [Subsingleton.elim i default, dividedPowerB, Ring.inverse_eq_inv',
    rep_inv_qFactorial_smul_F_pow q R wt n hv hwt default r hr]

section Columns

variable {S : Type*} [CommRing S] (v : Sˣ) (n : ℕ)

/-- The matrix of the divided power `F ^ r / [r]!` sends the basis vector `e_j` to
`[j + r choose r] e_(j + r)`, or to `0` when `j + r > n`: its `j`-th column. -/
theorem FDiv_mulVec_single (r : ℕ) (j : Fin (n + 1)) :
    (FDiv v n r).mulVec (Pi.single j 1) =
      fun l : Fin (n + 1) => if (l : ℕ) = (j : ℕ) + r then qBinomial v (l : ℕ) r else 0 := by
  rw [Matrix.mulVec_single_one]
  funext l
  rw [Matrix.col_apply, FDiv_apply]

/-- The matrix of the divided power `E ^ r / [r]!` sends the basis vector `e_j` to
`[n - j + r choose r] e_(j - r)`, or to `0` when `r > j`: its `j`-th column. -/
theorem EDiv_mulVec_single (r : ℕ) (j : Fin (n + 1)) :
    (EDiv v n r).mulVec (Pi.single j 1) =
      fun l : Fin (n + 1) => if (l : ℕ) + r = (j : ℕ) then qBinomial v (n - (l : ℕ)) r else 0 := by
  rw [Matrix.mulVec_single_one]
  funext l
  rw [Matrix.col_apply, EDiv_apply]

/-- The first column of the matrix of the divided power `F ^ r / [r]!` is the basis vector
`e_r`. -/
theorem FDiv_mulVec_single_zero (r : ℕ) (hr : r < n + 1) :
    (FDiv v n r).mulVec (Pi.single 0 1) = Pi.single (⟨r, hr⟩ : Fin (n + 1)) 1 := by
  rw [FDiv_mulVec_single]
  funext l
  rw [Pi.single_apply]
  by_cases h : l = ⟨r, hr⟩
  · subst h
    simp [qBinomial_self]
  · have h' : (l : ℕ) ≠ r := fun e => h (Fin.ext e)
    simp [h, h']

/-- The matrix of the divided power `E ^ r / [r]!` sends `e_r` to `[n choose r] e_0`. -/
theorem EDiv_mulVec_single_self (r : ℕ) (hr : r < n + 1) :
    (EDiv v n r).mulVec (Pi.single (⟨r, hr⟩ : Fin (n + 1)) 1) =
      qBinomial v n r • Pi.single (0 : Fin (n + 1)) 1 := by
  rw [EDiv_mulVec_single]
  funext l
  rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h : l = 0
  · subst h
    simp
  · have h' : (l : ℕ) ≠ 0 := fun e => h (Fin.ext e)
    simp [h]

/-- The matrix of the divided power `F ^ r / [r]!` acts on coordinates by
`(F^(r) f) l = [l choose r] f (l - r)`, and `0` when `l < r`. -/
theorem FDiv_mulVec_apply (r : ℕ) (f : Fin (n + 1) → S) (l : Fin (n + 1)) :
    (FDiv v n r).mulVec f l =
      if r ≤ (l : ℕ) then qBinomial v (l : ℕ) r *
        f ⟨(l : ℕ) - r, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨(l : ℕ) - r, lt_of_le_of_lt (Nat.sub_le _ _) l.2⟩ : Fin (n + 1))]
    · rw [FDiv_apply, if_pos (Nat.sub_add_cancel h).symm]
    · intro j _ hj
      rw [FDiv_apply, if_neg, zero_mul]
      intro e
      exact hj (Fin.ext (by simp only [e, Nat.add_sub_cancel]))
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [FDiv_apply, if_neg, zero_mul]
    intro e
    exact h (by rw [e]; exact Nat.le_add_left _ _)

/-- The matrix of the divided power `E ^ r / [r]!` acts on coordinates by
`(E^(r) f) l = [n - l choose r] f (l + r)`, and `0` when `l + r > n`. -/
theorem EDiv_mulVec_apply (r : ℕ) (f : Fin (n + 1) → S) (l : Fin (n + 1)) :
    (EDiv v n r).mulVec f l =
      if h : (l : ℕ) + r < n + 1 then qBinomial v (n - (l : ℕ)) r * f ⟨(l : ℕ) + r, h⟩
        else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨(l : ℕ) + r, h⟩ : Fin (n + 1))]
    · rw [EDiv_apply, if_pos rfl]
    · intro j _ hj
      rw [EDiv_apply, if_neg, zero_mul]
      intro e
      exact hj (Fin.ext e.symm)
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [EDiv_apply, if_neg, zero_mul]
    intro e
    exact h (by rw [e]; exact j.2)

end Columns

variable {q R wt n hv hwt} in
/-- In the Weyl module, the divided power `F ^ r / [r]!` sends `e_0` to `e_r`. -/
theorem dividedPower_F_smul_basisVec_zero (i : I) (r : ℕ) (hr : r < n + 1)
    (hfact : qFactorial (q ^ C.d default) r ≠ 0) :
    dividedPowerB (q ^ C.d i) (Uq.F k q R i) r • basisVec q R wt n hv hwt 0 =
      basisVec q R wt n hv hwt ⟨r, hr⟩ := by
  rw [basisVec, RepModule.smul_of, columnRep_apply, rep_dividedPower_F q R wt n hv hwt i r hfact,
    FDiv_mulVec_single_zero _ n r hr, basisVec]

variable {A} in
/-- The diagonal matrix `torus μ` is the image of the diagonal matrix over `A` with the same
powers of a unit `qA` of `A` that maps to `q`. -/
theorem torus_eq_map (qA : Aˣ) (hqA : Units.map (algebraMap A k : A →* k) qA = q) (μ : Λ) :
    torus q R wt n μ =
      (Matrix.diagonal fun j : Fin (n + 1) =>
        ((qA ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : Aˣ) : A)).map (algebraMap A k) := by
  rw [torus, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  rw [← hqA]
  exact (map_val_zpow qA (algebraMap A k) _).symm

variable {A} in
/-- The Weyl representation sends Lusztig's integral form over `A` to matrices with entries in
`A`, when `q` comes from a unit of `A` and the quantum factorials do not vanish. -/
theorem exists_rep_eq_map (qA : Aˣ) (hqA : Units.map (algebraMap A k : A →* k) qA = q)
    (hfact : ∀ r : ℕ, qFactorial (q ^ C.d default) r ≠ 0) {u : Uq k q R}
    (hu : u ∈ Uq.lusztigFormOver A q R) :
    ∃ N : Matrix (Fin (n + 1)) (Fin (n + 1)) A,
      rep q R wt n hv hwt u = N.map (algebraMap A k) := by
  have hqd : Units.map (algebraMap A k : A →* k) (qA ^ C.d default) = q ^ C.d default := by
    rw [map_pow, hqA]
  refine Algebra.adjoin_induction (p := fun u _ => ∃ N : Matrix (Fin (n + 1)) (Fin (n + 1)) A,
      rep q R wt n hv hwt u = N.map (algebraMap A k)) ?_ ?_ ?_ ?_ hu
  · rintro x ((⟨i, r, rfl⟩ | ⟨i, r, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨EDiv (qA ^ C.d default) n r, by
        rw [rep_dividedPower_E q R wt n hv hwt i r (hfact r), map_EDiv, hqd]⟩
    · exact ⟨FDiv (qA ^ C.d default) n r, by
        rw [rep_dividedPower_F q R wt n hv hwt i r (hfact r), map_FDiv, hqd]⟩
    · exact ⟨_, by rw [rep_K]; exact torus_eq_map q R wt n qA hqA μ⟩
  · intro a
    refine ⟨algebraMap A _ a, ?_⟩
    rw [IsScalarTower.algebraMap_apply A k (Uq k q R), AlgHom.commutes]
    ext i j
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  · rintro x y _ _ ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨N + N', by rw [map_add, hN, hN', Matrix.map_add (algebraMap A k) (map_add _)]⟩
  · rintro x y _ _ ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨N * N', by rw [map_mul, hN, hN', Matrix.map_mul]⟩


variable {A q R wt n hv hwt} in
/-- A vector of the Weyl module lies in the span of `e_0` over Lusztig's integral form exactly
when its coordinates come from `A`. -/
theorem of_mem_span_basisVec_zero_iff (qA : Aˣ)
    (hqA : Units.map (algebraMap A k : A →* k) qA = q)
    (hfact : ∀ r : ℕ, qFactorial (q ^ C.d default) r ≠ 0) (x : Fin (n + 1) → k) :
    RepModule.of (columnRep (rep q R wt n hv hwt)) x ∈
        Submodule.span (Uq.lusztigFormOver A q R) {basisVec q R wt n hv hwt 0} ↔
      ∀ j, x j ∈ (algebraMap A k).range := by
  constructor
  · intro h j
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨N, hN⟩ := exists_rep_eq_map q R wt n hv hwt qA hqA hfact u.2
    have h1 : (u : Uq k q R) • basisVec q R wt n hv hwt 0 =
        RepModule.of (columnRep (rep q R wt n hv hwt)) x := hu
    rw [basisVec, RepModule.smul_of, columnRep_apply, hN, Matrix.mulVec_single_one,
      (RepModule.of _).injective.eq_iff] at h1
    exact ⟨N j 0, by rw [← h1]; rfl⟩
  · intro h
    rw [of_eq_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨a, ha⟩ := h j
    have hF : dividedPowerB (q ^ C.d default) (Uq.F k q R default) (j : ℕ) ∈
        Uq.lusztigFormOver A q R := Uq.dividedPower_F_mem_lusztigForm default j
    have h1 : (a • (⟨_, hF⟩ : Uq.lusztigFormOver A q R)) • basisVec q R wt n hv hwt 0 =
        x j • basisVec q R wt n hv hwt j := by
      change (a • dividedPowerB (q ^ C.d default) (Uq.F k q R default) (j : ℕ)) •
        basisVec q R wt n hv hwt 0 = _
      rw [← ha, ← algebraMap_smul k a (dividedPowerB (q ^ C.d default) (Uq.F k q R default)
        (j : ℕ)), smul_assoc, dividedPower_F_smul_basisVec_zero default j j.isLt (hfact j)]
    rw [← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)


section KBinom

variable {q R wt n hv hwt}

/-- A matrix that multiplies every basis vector `e_j` by a scalar `c j` is the diagonal matrix
with entries `c j`. -/
theorem eq_diagonal_of_mulVec_single {m : Type*} [Fintype m] [DecidableEq m]
    (N : Matrix m m k) (c : m → k)
    (h : ∀ j, N.mulVec (Pi.single j 1) = c j • Pi.single j 1) : N = Matrix.diagonal c := by
  ext i j
  have h1 := congrFun (h j) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h1
  rw [h1, Matrix.diagonal_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

/-- On the basis vector `e_j` of the Weyl module, `K_i` acts as `v ^ (n - 2 j)`, `v = q ^ d`. -/
theorem K_root_smul_basisVec (j : Fin (n + 1)) :
    Uq.K k q R (R.root default) • basisVec q R wt n hv hwt j =
      ((q ^ C.d default : kˣ) : k) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ)) •
        basisVec q R wt n hv hwt j := by
  rw [K_smul_basisVec, hwt, R.pairing_root, C.cartan_diag, ← Units.val_zpow_eq_zpow_val,
    ← zpow_natCast q (C.d default), ← zpow_mul]
  congr 3
  ring

/-- On the basis vector `e_j` of the Weyl module, `K_i⁻¹` acts as `v ^ (2 j - n)`,
`v = q ^ d`. -/
theorem K_neg_root_smul_basisVec (j : Fin (n + 1)) :
    Uq.K k q R (-R.root default) • basisVec q R wt n hv hwt j =
      ((q ^ C.d default : kˣ) : k) ^ (-((n : ℤ) - 2 * ((j : ℕ) : ℤ))) •
        basisVec q R wt n hv hwt j := by
  rw [K_smul_basisVec, map_neg, map_neg, hwt, R.pairing_root, C.cartan_diag,
    ← Units.val_zpow_eq_zpow_val, ← zpow_natCast q (C.d default), ← zpow_mul]
  congr 3
  ring

/-- The Weyl representation sends the binomial element `[K_i; c choose t]` to the diagonal
matrix of the Gaussian binomial coefficients `[n - 2 j + c choose t]`, with integer upper
argument, when `q` is not a root of unity. -/
theorem rep_kBinom (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : ℤ) (t : ℕ) :
    rep q R wt n hv hwt (kBinom (q ^ C.d default) (Uq.K k q R (R.root default))
        (Uq.K k q R (-R.root default)) c t) =
      Matrix.diagonal fun j : Fin (n + 1) =>
        if 0 ≤ (n : ℤ) - 2 * ((j : ℕ) : ℤ) + c then
          qBinomial (q ^ C.d default) ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c).toNat t
        else (-1) ^ t *
          qBinomial (q ^ C.d default) ((-((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)).toNat + t - 1) t := by
  have hqd : ∀ m : ℕ, m ≠ 0 → (q ^ C.d default) ^ m ≠ 1 := by
    intro m hm
    rw [← pow_mul]
    exact hq _ (Nat.mul_ne_zero (C.d_pos default).ne' hm)
  refine eq_diagonal_of_mulVec_single _ _ fun j => ?_
  have h1 := KBinomial.kBinom_smul_eq hqd ((n : ℤ) - 2 * ((j : ℕ) : ℤ))
    (K_root_smul_basisVec (q := q) (R := R) (wt := wt) (hv := hv) (hwt := hwt) j)
    (K_neg_root_smul_basisVec (q := q) (R := R) (wt := wt) (hv := hv) (hwt := hwt) j) c t
  rw [basisVec, RepModule.smul_of, columnRep_apply, ← map_smul,
    (RepModule.of _).injective.eq_iff] at h1
  rw [h1, ← KBinomial.prod_qInt_eq_ite hqd]

end KBinom

section Lattice

variable {A q R wt n hv hwt}
variable {L : Type*} [AddCommGroup L] [Module (Uq k q R) L]

/-- The vector with coordinates `a` in `A` of the Weyl module, transported to a module `L`
along an equivalence of `L` with the Weyl module. -/
noncomputable def ofCoord (φ : L ≃ₗ[Uq k q R] WeylModule q R wt n hv hwt) :
    (Fin (n + 1) → A) →+ L where
  toFun a := φ.symm (RepModule.of (columnRep (rep q R wt n hv hwt)) fun j => algebraMap A k (a j))
  map_zero' := by
    have : (fun j : Fin (n + 1) => algebraMap A k ((0 : Fin (n + 1) → A) j)) = 0 := by
      funext j; simp
    rw [this, map_zero, map_zero]
  map_add' a b := by
    have : (fun j : Fin (n + 1) => algebraMap A k ((a + b) j)) =
        (fun j => algebraMap A k (a j)) + fun j => algebraMap A k (b j) := by
      funext j; simp
    rw [this, map_add, map_add]

theorem ofCoord_injective (hinj : Function.Injective (algebraMap A k))
    (φ : L ≃ₗ[Uq k q R] WeylModule q R wt n hv hwt) :
    Function.Injective (ofCoord (A := A) φ) := by
  intro a b h
  have h1 := (RepModule.of (columnRep (rep q R wt n hv hwt))).injective (φ.symm.injective h)
  funext j
  exact hinj (congrFun h1 j)

theorem ofCoord_mem (qA : Aˣ) (hqA : Units.map (algebraMap A k : A →* k) qA = q)
    (hfact : ∀ r : ℕ, qFactorial (q ^ C.d default) r ≠ 0)
    (φ : L ≃ₗ[Uq k q R] WeylModule q R wt n hv hwt) {v : L}
    (hφ : φ v = basisVec q R wt n hv hwt 0) (a : Fin (n + 1) → A) :
    ofCoord φ a ∈ Submodule.span (Uq.lusztigFormOver A q R) {v} := by
  have h1 : RepModule.of (columnRep (rep q R wt n hv hwt)) (fun j => algebraMap A k (a j)) ∈
      Submodule.span (Uq.lusztigFormOver A q R) {basisVec q R wt n hv hwt 0} :=
    (of_mem_span_basisVec_zero_iff qA hqA hfact _).mpr fun j => ⟨a j, rfl⟩
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h1
  refine Submodule.mem_span_singleton.mpr ⟨u, ?_⟩
  change (u : Uq k q R) • v = φ.symm _
  rw [LinearEquiv.eq_symm_apply, map_smul, hφ]
  exact hu

theorem exists_ofCoord_eq (qA : Aˣ) (hqA : Units.map (algebraMap A k : A →* k) qA = q)
    (hfact : ∀ r : ℕ, qFactorial (q ^ C.d default) r ≠ 0)
    (φ : L ≃ₗ[Uq k q R] WeylModule q R wt n hv hwt) {v : L}
    (hφ : φ v = basisVec q R wt n hv hwt 0) {w : L}
    (hw : w ∈ Submodule.span (Uq.lusztigFormOver A q R) {v}) :
    ∃ a : Fin (n + 1) → A, ofCoord φ a = w := by
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hw
  have h1 : (u : Uq k q R) • v = w := hu
  obtain ⟨x, hx⟩ := (RepModule.of (columnRep (rep q R wt n hv hwt))).surjective (φ w)
  have h2 : RepModule.of (columnRep (rep q R wt n hv hwt)) x ∈
      Submodule.span (Uq.lusztigFormOver A q R) {basisVec q R wt n hv hwt 0} := by
    rw [hx, ← h1, map_smul, hφ]
    exact Submodule.smul_mem _ u (Submodule.subset_span rfl)
  have h3 := (of_mem_span_basisVec_zero_iff qA hqA hfact x).mp h2
  choose a ha using h3
  refine ⟨a, ?_⟩
  change φ.symm _ = w
  rw [LinearEquiv.symm_apply_eq, ← hx]
  congr 1
  funext j
  exact ha j

/-- Coordinates in `A` on the lattice spanned over Lusztig's integral form by a vector `v` of
a module `L`, given an equivalence of `L` with the Weyl module of a quantum group of rank one
that sends `v` to `e_0`. -/
noncomputable def latticeCoord (hinj : Function.Injective (algebraMap A k)) (qA : Aˣ)
    (hqA : Units.map (algebraMap A k : A →* k) qA = q)
    (hfact : ∀ r : ℕ, qFactorial (q ^ C.d default) r ≠ 0)
    (φ : L ≃ₗ[Uq k q R] WeylModule q R wt n hv hwt) {v : L}
    (hφ : φ v = basisVec q R wt n hv hwt 0) :
    ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}) ≃+ (Fin (n + 1) → A) :=
  (AddEquiv.ofBijective
    ((ofCoord (A := A) φ).codRestrict (Submodule.span (Uq.lusztigFormOver A q R) {v})
      (ofCoord_mem qA hqA hfact φ hφ))
    ⟨fun a b h => ofCoord_injective hinj φ (congrArg Subtype.val h),
      fun w => by
        obtain ⟨a, ha⟩ := exists_ofCoord_eq qA hqA hfact φ hφ w.2
        exact ⟨a, Subtype.ext ha⟩⟩).symm

end Lattice


section LatticeCoord

variable {A q R wt n hv hwt}
variable {L : Type*} [AddCommGroup L] [Module (Uq k q R) L]
variable (hinj : Function.Injective (algebraMap A k)) (qA : Aˣ)
  (hqA : Units.map (algebraMap A k : A →* k) qA = q)
  (hfact : ∀ r : ℕ, qFactorial (q ^ C.d default) r ≠ 0)
  (φ : L ≃ₗ[Uq k q R] WeylModule q R wt n hv hwt) {v : L}
  (hφ : φ v = basisVec q R wt n hv hwt 0)

/-- The equivalence with the Weyl module sends a vector of the lattice to the vector with the
same coordinates. -/
theorem apply_eq_of_latticeCoord (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    φ (w : L) = RepModule.of (columnRep (rep q R wt n hv hwt))
      fun j => algebraMap A k (latticeCoord hinj qA hqA hfact φ hφ w j) := by
  obtain ⟨a, rfl⟩ := (latticeCoord hinj qA hqA hfact φ hφ).symm.surjective w
  rw [AddEquiv.apply_symm_apply]
  change φ (φ.symm _) = _
  rw [LinearEquiv.apply_symm_apply]

/-- Two vectors of the lattice with the same image in the Weyl module have the same
coordinates. -/
theorem latticeCoord_eq_of_apply_eq (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v}))
    (a : Fin (n + 1) → A)
    (h : φ (w : L) = RepModule.of (columnRep (rep q R wt n hv hwt))
      fun j => algebraMap A k (a j)) :
    latticeCoord hinj qA hqA hfact φ hφ w = a := by
  rw [apply_eq_of_latticeCoord hinj qA hqA hfact φ hφ w, (RepModule.of _).injective.eq_iff] at h
  funext j
  exact hinj (congrFun h j)

/-- The generator `v` of the lattice has coordinates `(1, 0, …, 0)`. -/
theorem latticeCoord_generator :
    latticeCoord hinj qA hqA hfact φ hφ ⟨v, Submodule.subset_span rfl⟩ = Pi.single 0 1 := by
  refine latticeCoord_eq_of_apply_eq hinj qA hqA hfact φ hφ _ _ ?_
  change φ v = _
  rw [hφ, basisVec]
  congr 1
  funext j
  by_cases h : j = 0
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- An element `u` of the integral form whose matrix in the Weyl representation is the image
of a matrix `N` over `A` acts on the coordinates of the lattice by `N`. -/
theorem latticeCoord_smul (u : Uq.lusztigFormOver A q R) (N : Matrix (Fin (n + 1)) (Fin (n + 1)) A)
    (hN : rep q R wt n hv hwt (u : Uq k q R) = N.map (algebraMap A k))
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    latticeCoord hinj qA hqA hfact φ hφ (u • w) =
      N.mulVec (latticeCoord hinj qA hqA hfact φ hφ w) := by
  refine latticeCoord_eq_of_apply_eq hinj qA hqA hfact φ hφ _ _ ?_
  change φ ((u : Uq k q R) • (w : L)) = _
  rw [map_smul, apply_eq_of_latticeCoord hinj qA hqA hfact φ hφ w, RepModule.smul_of,
    columnRep_apply, hN]
  congr 1
  funext j
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply, map_mul]

/-- A scalar of `A` acts on the coordinates of the lattice by multiplication. -/
theorem latticeCoord_algebraMap_smul (a : A)
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    latticeCoord hinj qA hqA hfact φ hφ (algebraMap A (Uq.lusztigFormOver A q R) a • w) =
      a • latticeCoord hinj qA hqA hfact φ hφ w := by
  rw [latticeCoord_smul hinj qA hqA hfact φ hφ _ (a • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A)),
    Matrix.smul_mulVec, Matrix.one_mulVec]
  change rep q R wt n hv hwt (algebraMap A (Uq k q R) a) = _
  rw [IsScalarTower.algebraMap_apply A k (Uq k q R), AlgHom.commutes]
  ext i j
  simp [Matrix.algebraMap_matrix_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- The divided power `E ^ r / [r]!` acts on the coordinates of the lattice by the matrix
`Sl2Weyl.EDiv`. -/
theorem latticeCoord_dividedPower_E_smul (i : I) (r : ℕ)
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    latticeCoord hinj qA hqA hfact φ hφ
        ((⟨dividedPowerB (q ^ C.d i) (Uq.E k q R i) r,
          Uq.dividedPower_E_mem_lusztigForm i r⟩ : Uq.lusztigFormOver A q R) • w) =
      (EDiv (qA ^ C.d default) n r).mulVec (latticeCoord hinj qA hqA hfact φ hφ w) := by
  refine latticeCoord_smul hinj qA hqA hfact φ hφ _ _ ?_ w
  rw [rep_dividedPower_E q R wt n hv hwt i r (hfact r), map_EDiv, map_pow, hqA]

/-- The divided power `F ^ r / [r]!` acts on the coordinates of the lattice by the matrix
`Sl2Weyl.FDiv`. -/
theorem latticeCoord_dividedPower_F_smul (i : I) (r : ℕ)
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    latticeCoord hinj qA hqA hfact φ hφ
        ((⟨dividedPowerB (q ^ C.d i) (Uq.F k q R i) r,
          Uq.dividedPower_F_mem_lusztigForm i r⟩ : Uq.lusztigFormOver A q R) • w) =
      (FDiv (qA ^ C.d default) n r).mulVec (latticeCoord hinj qA hqA hfact φ hφ w) := by
  refine latticeCoord_smul hinj qA hqA hfact φ hφ _ _ ?_ w
  rw [rep_dividedPower_F q R wt n hv hwt i r (hfact r), map_FDiv, map_pow, hqA]

/-- The element `K μ` acts on the coordinates of the lattice by the diagonal matrix with
entries `qA ^ (wt μ - j * pairing μ)`. -/
theorem latticeCoord_K_smul (μ : Λ)
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    latticeCoord hinj qA hqA hfact φ hφ
        ((⟨Uq.K k q R μ, Uq.K_mem_lusztigForm μ⟩ : Uq.lusztigFormOver A q R) • w) =
      (Matrix.diagonal fun j : Fin (n + 1) =>
        ((qA ^ (wt μ - ((j : ℕ) : ℤ) * R.pairing default μ) : Aˣ) : A)).mulVec
          (latticeCoord hinj qA hqA hfact φ hφ w) := by
  refine latticeCoord_smul hinj qA hqA hfact φ hφ _ _ ?_ w
  rw [rep_K]
  exact torus_eq_map q R wt n qA hqA μ

/-- The binomial element `[K_i; c choose t]` acts on the coordinates of the lattice by the
diagonal matrix of the Gaussian binomial coefficients `[n - 2 j + c choose t]` at `qA ^ d`,
with integer upper argument. -/
theorem latticeCoord_kBinom_smul (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (c : ℤ) (t : ℕ)
    (hmem : kBinom (q ^ C.d default) (Uq.K k q R (R.root default))
      (Uq.K k q R (-R.root default)) c t ∈ Uq.lusztigFormOver A q R)
    (w : ↥(Submodule.span (Uq.lusztigFormOver A q R) {v})) :
    latticeCoord hinj qA hqA hfact φ hφ ((⟨_, hmem⟩ : Uq.lusztigFormOver A q R) • w) =
      (Matrix.diagonal fun j : Fin (n + 1) =>
        if 0 ≤ (n : ℤ) - 2 * ((j : ℕ) : ℤ) + c then
          qBinomial (qA ^ C.d default) ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c).toNat t
        else (-1) ^ t *
          qBinomial (qA ^ C.d default)
            ((-((n : ℤ) - 2 * ((j : ℕ) : ℤ) + c)).toNat + t - 1) t).mulVec
        (latticeCoord hinj qA hqA hfact φ hφ w) := by
  refine latticeCoord_smul hinj qA hqA hfact φ hφ _ _ ?_ w
  rw [rep_kBinom hq, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext j
  have hqd : Units.map (algebraMap A k : A →* k) (qA ^ C.d default) = q ^ C.d default := by
    rw [map_pow, hqA]
  split_ifs
  · rw [map_qBinomial, hqd]
  · rw [map_mul, map_pow, map_neg, map_one, map_qBinomial, hqd]

end LatticeCoord

end Sl2Weyl

end QuantumGroup
