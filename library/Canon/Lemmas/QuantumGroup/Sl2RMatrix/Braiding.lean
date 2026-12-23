import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Algebra
import Mathlib.GroupTheory.Perm.Support
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Fin.Basic

section

/-
The braiding of quantum `sl₂` on tensor powers of a Weyl module: braid relations.
-/

/-!
# The braiding on tensor powers of a Weyl module of quantum `sl₂`

The braiding on two tensor factors `i`, `j` of a tensor power of the Weyl module of highest
weight `n` is the `R`-matrix followed by the exchange of the two factors.  This file proves that
the braidings satisfy the relations of the braid group: the braid relation (from the
Yang–Baxter equation), the commutation of braidings on disjoint pairs of factors, and
invertibility, with an explicit inverse.  It also gives the matrix entries.

## Main definitions

* `QuantumGroup.Sl2RMatrix.braiding v n i j`, `QuantumGroup.Sl2RMatrix.braidingInv v n i j`:
  the braiding on the sites `i`, `j` and its inverse.
* `QuantumGroup.Sl2RMatrix.braidingPair v n`, `QuantumGroup.Sl2RMatrix.braidingPairInv v n`:
  their matrices on the tensor square.

## Main results

* `QuantumGroup.Sl2RMatrix.braiding_braid`: the braid relation.
* `QuantumGroup.Sl2RMatrix.braiding_commute`: braidings on disjoint pairs of sites commute.
* `QuantumGroup.Sl2RMatrix.braiding_mul_braidingInv`,
  `QuantumGroup.Sl2RMatrix.braidingInv_mul_braiding`: the two are inverse to each other.
* `QuantumGroup.Sl2RMatrix.braiding_apply`, `QuantumGroup.Sl2RMatrix.braidingInv_apply`: the
  entries.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open SiteMatrix

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entries of the quasi-`R`-matrix on two different sites. -/
theorem thetaSite_apply {i j : ι} (hij : i ≠ j) (b a : ι → Fin (n + 1)) :
    thetaSite v n i j b a =
      if ∀ l, l ≠ i → l ≠ j → b l = a l then
        ∑ m ∈ Finset.range (n + 1),
          dcoeff v m * (Sl2Weyl.EDiv v n m (b i) (a i) * Sl2Weyl.FDiv v n m (b j) (a j))
      else 0 := by
  unfold thetaSite
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, single_mul_single_apply hij]
  split_ifs with h
  · rfl
  · simp

/-- The entries of the `R`-matrix on two different sites. -/
theorem rSite_apply {i j : ι} (hij : i ≠ j) (b a : ι → Fin (n + 1)) :
    rSite v n i j b a =
      if ∀ l, l ≠ i → l ≠ j → b l = a l then
        (∑ m ∈ Finset.range (n + 1),
          dcoeff v m * (Sl2Weyl.EDiv v n m (b i) (a i) * Sl2Weyl.FDiv v n m (b j) (a j))) *
          cartanFun v n (a i) (a j)
      else 0 := by
  unfold rSite cartan
  rw [Matrix.mul_diagonal, thetaSite_apply v n hij]
  split_ifs with h
  · rfl
  · rw [zero_mul]

/-- The entries of the inverse `R`-matrix on two different sites. -/
theorem rSiteInv_apply {i j : ι} (hij : i ≠ j) (b a : ι → Fin (n + 1)) :
    rSiteInv v n i j b a =
      if ∀ l, l ≠ i → l ≠ j → b l = a l then
        cartanFun v⁻¹ n (b i) (b j) *
          ∑ m ∈ Finset.range (n + 1),
            dcoeff v⁻¹ m *
              (Sl2Weyl.EDiv v⁻¹ n m (b i) (a i) * Sl2Weyl.FDiv v⁻¹ n m (b j) (a j))
      else 0 := by
  unfold rSiteInv cartan
  rw [Matrix.diagonal_mul, thetaSite_apply v⁻¹ n hij]
  split_ifs with h
  · rfl
  · rw [mul_zero]

/-- Conjugation by a permutation of the sites moves the `R`-matrix to the images of its two
sites. -/
theorem permConj_rSite (σ : Equiv.Perm ι) {i j : ι} (hij : i ≠ j) :
    permConj σ (rSite v n i j) = rSite v n (σ.symm i) (σ.symm j) := by
  ext b a
  rw [permConj_apply, rSite_apply v n hij,
    rSite_apply v n (fun h => hij (σ.symm.injective h))]
  simp only [Function.comp_apply]
  refine if_congr ⟨fun h l hli hlj => ?_, fun h l hli hlj => ?_⟩ rfl rfl
  · have := h (σ l) (fun hh => hli (by rw [← hh, Equiv.symm_apply_apply]))
      (fun hh => hlj (by rw [← hh, Equiv.symm_apply_apply]))
    rwa [Equiv.symm_apply_apply] at this
  · exact h (σ.symm l) (fun hh => hli (σ.symm.injective hh)) fun hh => hlj (σ.symm.injective hh)

/-- Conjugation by a permutation of the sites moves the inverse `R`-matrix to the images of its
two sites. -/
theorem permConj_rSiteInv (σ : Equiv.Perm ι) {i j : ι} (hij : i ≠ j) :
    permConj σ (rSiteInv v n i j) = rSiteInv v n (σ.symm i) (σ.symm j) := by
  ext b a
  rw [permConj_apply, rSiteInv_apply v n hij,
    rSiteInv_apply v n (fun h => hij (σ.symm.injective h))]
  simp only [Function.comp_apply]
  refine if_congr ⟨fun h l hli hlj => ?_, fun h l hli hlj => ?_⟩ rfl rfl
  · have := h (σ l) (fun hh => hli (by rw [← hh, Equiv.symm_apply_apply]))
      (fun hh => hlj (by rw [← hh, Equiv.symm_apply_apply]))
    rwa [Equiv.symm_apply_apply] at this
  · exact h (σ.symm l) (fun hh => hli (σ.symm.injective hh)) fun hh => hlj (σ.symm.injective hh)

/-- The `R`-matrices on two disjoint pairs of sites commute. -/
theorem rSite_commute {i j l m : ι} (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    Commute (rSite v n i j) (rSite v n l m) := by
  have hD := cartanRel_weyl (ι := ι) v n
  have h1 : ∀ (X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) k),
      Commute (thetaSite v n i j) (single l X * single m Y) := by
    intro X Y
    unfold thetaSite
    refine Commute.sum_left _ _ _ fun a _ => Commute.smul_left ?_ _
    exact ((single_commute hil _ X).mul_right (single_commute him _ Y)).mul_left
      ((single_commute hjl _ X).mul_right (single_commute hjm _ Y))
  have h2 : Commute (thetaSite v n i j) (thetaSite v n l m) := by
    unfold thetaSite
    exact Commute.sum_right _ _ _ fun a _ => Commute.smul_right (h1 _ _) _
  have h3 : Commute (thetaSite v n i j) (cartan v n l m) := by
    unfold thetaSite
    refine Commute.sum_left _ _ _ fun a _ => Commute.smul_left ?_ _
    exact ((hD.comm_far l m i hil him _).symm).mul_left (hD.comm_far l m j hjl hjm _).symm
  have h4 : Commute (cartan v n i j) (thetaSite v n l m) := by
    unfold thetaSite
    refine Commute.sum_right _ _ _ fun a _ => Commute.smul_right ?_ _
    exact (hD.comm_far i j l hil.symm hjl.symm _).mul_right
      (hD.comm_far i j m him.symm hjm.symm _)
  have h5 : Commute (cartan v n i j) (cartan v n l m) := hD.comm_D i j l m
  exact (h2.mul_right h3).mul_left (h4.mul_right h5)

/-- The braiding on the sites `i` and `j`: the `R`-matrix followed by the exchange of the two
tensor factors. -/
def braiding (i j : ι) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k :=
  permRows (Equiv.swap i j) (rSite v n i j)

/-- The inverse of the braiding on the sites `i` and `j`. -/
def braidingInv (i j : ι) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k :=
  permRows (Equiv.swap i j) (rSiteInv v n j i)

/-- The braiding times its inverse is `1`. -/
theorem braiding_mul_braidingInv {i j : ι} (hij : i ≠ j) :
    braiding v n i j * braidingInv v n i j = 1 := by
  unfold braiding braidingInv
  rw [permRows_mul, mul_permRows, permConj_rSite v n _ hij, Equiv.symm_swap,
    Equiv.swap_apply_left, Equiv.swap_apply_right, rSite_mul_rSiteInv v n hij.symm,
    permRows_permRows, Equiv.swap_mul_self]
  rfl

/-- The inverse of the braiding times the braiding is `1`. -/
theorem braidingInv_mul_braiding {i j : ι} (hij : i ≠ j) :
    braidingInv v n i j * braiding v n i j = 1 :=
  mul_eq_one_comm.mp (braiding_mul_braidingInv v n hij)

/-- **The braid relation** for the braidings on three different sites. -/
theorem braiding_braid {i j l : ι} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    braiding v n i j * braiding v n j l * braiding v n i j =
      braiding v n j l * braiding v n i j * braiding v n j l := by
  have e1 : (Equiv.swap j l).symm i = i := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hij hil]
  have e2 : (Equiv.swap j l).symm j = l := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have e3 : (Equiv.swap j l).symm l = j := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
  have e4 : (Equiv.swap i j).symm i = j := by rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have e5 : (Equiv.swap i j).symm j = i := by rw [Equiv.symm_swap, Equiv.swap_apply_right]
  have e6 : (Equiv.swap i j).symm l = l := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  have hperm : Equiv.swap i j * Equiv.swap j l * Equiv.swap i j =
      Equiv.swap j l * Equiv.swap i j * Equiv.swap j l := by
    rw [Equiv.swap_mul_swap_mul_swap hij hil, Equiv.swap_comm i j, Equiv.swap_comm j l,
      Equiv.swap_mul_swap_mul_swap hjl.symm hil.symm, Equiv.swap_comm i l]
  have a1 : rSite v n i j * permRows (Equiv.swap j l) (rSite v n j l) =
      permRows (Equiv.swap j l) (rSite v n i l * rSite v n j l) := by
    rw [mul_permRows, permConj_rSite v n _ hij, e1, e2]
  have a2 : rSite v n i l * rSite v n j l * permRows (Equiv.swap i j) (rSite v n i j) =
      permRows (Equiv.swap i j) (rSite v n j l * rSite v n i l * rSite v n i j) := by
    rw [mul_permRows, permConj_mul, permConj_rSite v n _ hil, permConj_rSite v n _ hjl, e4, e5,
      e6]
  have b1 : rSite v n j l * permRows (Equiv.swap i j) (rSite v n i j) =
      permRows (Equiv.swap i j) (rSite v n i l * rSite v n i j) := by
    rw [mul_permRows, permConj_rSite v n _ hjl, e5, e6]
  have b2 : rSite v n i l * rSite v n i j * permRows (Equiv.swap j l) (rSite v n j l) =
      permRows (Equiv.swap j l) (rSite v n i j * rSite v n i l * rSite v n j l) := by
    rw [mul_permRows, permConj_mul, permConj_rSite v n _ hil, permConj_rSite v n _ hij, e1, e2,
      e3]
  unfold braiding
  calc permRows (Equiv.swap i j) (rSite v n i j) * permRows (Equiv.swap j l) (rSite v n j l) *
        permRows (Equiv.swap i j) (rSite v n i j)
      = permRows (Equiv.swap i j * Equiv.swap j l)
          (rSite v n i l * rSite v n j l * permRows (Equiv.swap i j) (rSite v n i j)) := by
        rw [permRows_mul, a1, permRows_permRows, permRows_mul]
    _ = permRows (Equiv.swap i j * Equiv.swap j l * Equiv.swap i j)
          (rSite v n j l * rSite v n i l * rSite v n i j) := by
        rw [a2, permRows_permRows]
    _ = permRows (Equiv.swap j l * Equiv.swap i j * Equiv.swap j l)
          (rSite v n i j * rSite v n i l * rSite v n j l) := by
        rw [hperm, rSite_yangBaxter v n hij hil hjl]
    _ = permRows (Equiv.swap j l * Equiv.swap i j)
          (rSite v n i l * rSite v n i j * permRows (Equiv.swap j l) (rSite v n j l)) := by
        rw [b2, permRows_permRows]
    _ = permRows (Equiv.swap j l) (rSite v n j l) * permRows (Equiv.swap i j) (rSite v n i j) *
          permRows (Equiv.swap j l) (rSite v n j l) := by
        rw [permRows_mul, b1, permRows_permRows, permRows_mul]

/-- Braidings on two disjoint pairs of sites commute. -/
theorem braiding_commute {i j l m : ι} (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m)
    (hjl : j ≠ l) (hjm : j ≠ m) :
    Commute (braiding v n i j) (braiding v n l m) := by
  have e1 : (Equiv.swap l m).symm i = i := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hil him]
  have e2 : (Equiv.swap l m).symm j = j := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hjl hjm]
  have e3 : (Equiv.swap i j).symm l = l := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  have e4 : (Equiv.swap i j).symm m = m := by
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne him.symm hjm.symm]
  have hperm : Equiv.swap i j * Equiv.swap l m = Equiv.swap l m * Equiv.swap i j :=
    (Equiv.Perm.disjoint_swap_swap (by simp [hij, hil, him, hjl, hjm, hlm])).commute.eq
  unfold braiding
  change permRows (Equiv.swap i j) (rSite v n i j) * permRows (Equiv.swap l m) (rSite v n l m) =
    permRows (Equiv.swap l m) (rSite v n l m) * permRows (Equiv.swap i j) (rSite v n i j)
  rw [permRows_mul, mul_permRows, permConj_rSite v n _ hij, e1, e2, permRows_permRows,
    permRows_mul, mul_permRows, permConj_rSite v n _ hlm, e3, e4, permRows_permRows, hperm,
    (rSite_commute v n hil him hjl hjm).eq]

/-- The matrix of the braiding on the tensor square of the Weyl module: the entry in row
`(c, d)` and column `(a, b)` is the coefficient of `e_c ⊗ e_d` in the image of `e_a ⊗ e_b`. -/
def braidingPair :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) k :=
  Matrix.of fun cd ab =>
    (∑ m ∈ Finset.range (n + 1),
      dcoeff v m * (Sl2Weyl.EDiv v n m cd.2 ab.1 * Sl2Weyl.FDiv v n m cd.1 ab.2)) *
      cartanFun v n ab.1 ab.2

/-- The matrix of the inverse braiding on the tensor square of the Weyl module, with the same
convention for rows and columns as `braidingPair`. -/
def braidingPairInv :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) k :=
  Matrix.of fun cd ab =>
    cartanFun v⁻¹ n cd.1 cd.2 *
      ∑ m ∈ Finset.range (n + 1),
        dcoeff v⁻¹ m * (Sl2Weyl.EDiv v⁻¹ n m cd.1 ab.2 * Sl2Weyl.FDiv v⁻¹ n m cd.2 ab.1)

/-- The entries of the braiding on two different sites: it acts by `braidingPair` on the two
tensor factors and by the identity on the others. -/
theorem braiding_apply {i j : ι} (hij : i ≠ j) (b a : ι → Fin (n + 1)) :
    braiding v n i j b a =
      if ∀ l, l ≠ i → l ≠ j → b l = a l then braidingPair v n (b i, b j) (a i, a j) else 0 := by
  unfold braiding
  rw [permRows_apply, rSite_apply v n hij]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  refine if_congr ⟨fun h l hli hlj => ?_, fun h l hli hlj => ?_⟩ rfl rfl
  · rw [← h l hli hlj, Equiv.swap_apply_of_ne_of_ne hli hlj]
  · rw [Equiv.swap_apply_of_ne_of_ne hli hlj, h l hli hlj]

/-- The entries of the inverse braiding on two different sites: it acts by `braidingPairInv`
on the two tensor factors and by the identity on the others. -/
theorem braidingInv_apply {i j : ι} (hij : i ≠ j) (b a : ι → Fin (n + 1)) :
    braidingInv v n i j b a =
      if ∀ l, l ≠ i → l ≠ j → b l = a l then braidingPairInv v n (b i, b j) (a i, a j)
      else 0 := by
  unfold braidingInv
  rw [permRows_apply, rSiteInv_apply v n hij.symm]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  refine if_congr ⟨fun h l hli hlj => ?_, fun h l hli hlj => ?_⟩ rfl rfl
  · rw [← h l hlj hli, Equiv.swap_apply_of_ne_of_ne hli hlj]
  · rw [Equiv.swap_apply_of_ne_of_ne hlj hli, h l hlj hli]

end Sl2RMatrix

end QuantumGroup


end

section

/-
The braiding of quantum `sl₂` on tensor powers of a Weyl module commutes with the quantum group.
-/

/-!
# The braiding of quantum `sl₂` is an intertwiner

The braiding on two tensor factors `i`, `j` of a tensor power of a Weyl module commutes with the
action of `K` and of `F` on these two factors through the coproduct, and with every operator on
the other factors.  This file proves these commutation relations in the form needed to show
that partial quantum traces of braids are scalar operators.

## Main definitions

* `QuantumGroup.Sl2RMatrix.kSet v n S`: the operator `K` on all the sites of a set `S`.

## Main results

* `QuantumGroup.Sl2RMatrix.braiding_ne_zero`: the braiding preserves the sum of the labels.
* `QuantumGroup.Sl2RMatrix.braiding_commute_kSet`: it commutes with `K` on every set of sites
  that contains both or none of its two sites.
* `QuantumGroup.Sl2RMatrix.braiding_commute_coprodF`: it commutes with the coproduct
  `F ⊗ K⁻¹ + 1 ⊗ F` on its two sites.
* `QuantumGroup.Sl2RMatrix.braiding_commute_single`: it commutes with the operators on the
  other sites.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open SiteMatrix

section Weight

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A non-zero entry of the matrix of the braiding on the tensor square sits at two pairs of
labels with the same sum. -/
theorem braidingPair_ne_zero {cd ab : Fin (n + 1) × Fin (n + 1)}
    (h : braidingPair v n cd ab ≠ 0) :
    (cd.1 : ℕ) + (cd.2 : ℕ) = (ab.1 : ℕ) + (ab.2 : ℕ) := by
  by_contra hne
  refine h ?_
  unfold braidingPair
  rw [Matrix.of_apply, Finset.sum_eq_zero, zero_mul]
  intro m _
  rw [Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply]
  by_cases h1 : (cd.2 : ℕ) + m = (ab.1 : ℕ)
  · have h2 : ¬ ((cd.1 : ℕ) = (ab.2 : ℕ) + m) := fun h2 => hne (by omega)
    rw [if_neg h2, mul_zero, mul_zero]
  · rw [if_neg h1, zero_mul, mul_zero]

/-- A non-zero entry of the braiding on the sites `i`, `j` sits at two labellings that agree
away from `i` and `j` and have the same sum of labels at `i` and `j`. -/
theorem braiding_ne_zero {i j : ι} (hij : i ≠ j) {b a : ι → Fin (n + 1)}
    (h : braiding v n i j b a ≠ 0) :
    (∀ l, l ≠ i → l ≠ j → b l = a l) ∧
      ((b i : Fin (n + 1)) : ℕ) + ((b j : Fin (n + 1)) : ℕ) =
        ((a i : Fin (n + 1)) : ℕ) + ((a j : Fin (n + 1)) : ℕ) := by
  rw [braiding_apply v n hij] at h
  by_cases hc : ∀ l, l ≠ i → l ≠ j → b l = a l
  · rw [if_pos hc] at h
    exact ⟨hc, braidingPair_ne_zero v n h⟩
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- The operator `K` on all the sites of a set `S`: the diagonal matrix with the entry
`v ^ ∑ l ∈ S, (n - 2 a l)` at the labelling `a`. -/
def kSet (S : Finset ι) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k :=
  Matrix.diagonal fun a =>
    ((v ^ (∑ l ∈ S, ((n : ℤ) - 2 * (((a l : Fin (n + 1)) : ℕ) : ℤ))) : kˣ) : k)

/-- The operators `K` on a set of sites for `v` and for `v⁻¹` are inverse to each other. -/
theorem kSet_mul_kSet_inv (S : Finset ι) : kSet v n S * kSet v⁻¹ n S = 1 := by
  unfold kSet
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [inv_zpow, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The operators `K` on a set of sites for `v⁻¹` and for `v` are inverse to each other. -/
theorem kSet_inv_mul_kSet (S : Finset ι) : kSet v⁻¹ n S * kSet v n S = 1 := by
  have h := kSet_mul_kSet_inv v⁻¹ n S
  rwa [inv_inv] at h

omit [DecidableEq ι] in
/-- The operator `K` on the empty set of sites is `1`. -/
theorem kSet_empty : kSet v n (∅ : Finset ι) = 1 := by
  unfold kSet
  simp

/-- The matrix of `K` for `v⁻¹` is the matrix of `K⁻¹` for `v`. -/
theorem K_inv : Sl2Weyl.K v⁻¹ n = Sl2Weyl.Kinv v n := by
  unfold Sl2Weyl.K Sl2Weyl.Kinv
  congr 1
  funext i
  rw [inv_zpow, ← zpow_neg]
  exact val_zpow_congr v (by ring)

/-- Adding a site to a set of sites multiplies the operator `K` on the set by `K` at the
site. -/
theorem kSet_insert {i : ι} {S : Finset ι} (hi : i ∉ S) :
    kSet v n (insert i S) = single i (Sl2Weyl.K v n) * kSet v n S := by
  unfold kSet Sl2Weyl.K
  rw [single_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rw [Finset.sum_insert hi, zpow_add, Units.val_mul]

/-- The operator `K` on a set of sites commutes with every operator at a site outside the
set. -/
theorem kSet_commute_single {i : ι} {S : Finset ι} (hi : i ∉ S)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : Commute (kSet v n S) (single i G) := by
  refine diagonal_mul_eq_mul_diagonal _ _ _ fun b a hba => ?_
  obtain ⟨h1, -⟩ := single_ne_zero hba
  have h2 : ∑ l ∈ S, ((n : ℤ) - 2 * (((b l : Fin (n + 1)) : ℕ) : ℤ)) =
      ∑ l ∈ S, ((n : ℤ) - 2 * (((a l : Fin (n + 1)) : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun l hl => by rw [h1 l fun hli => hi (hli ▸ hl)]
  rw [h2]

/-- The operators `K` on two sets of sites commute. -/
theorem kSet_commute_kSet (w : kˣ) (S S' : Finset ι) : Commute (kSet v n S) (kSet w n S') :=
  Matrix.commute_diagonal _ _

/-- The braiding on the sites `i`, `j` commutes with the operator `K` on every set of sites
that contains both or none of `i` and `j`. -/
theorem braiding_commute_kSet (w : kˣ) {i j : ι} (hij : i ≠ j) {S : Finset ι}
    (hS : i ∈ S ↔ j ∈ S) : Commute (braiding v n i j) (kSet w n S) := by
  refine (diagonal_mul_eq_mul_diagonal _ _ _ fun b a hba => ?_).symm
  obtain ⟨h1, h2⟩ := braiding_ne_zero v n hij hba
  congr 2
  have h3 : (((b i : Fin (n + 1)) : ℕ) : ℤ) + (((b j : Fin (n + 1)) : ℕ) : ℤ) =
      (((a i : Fin (n + 1)) : ℕ) : ℤ) + (((a j : Fin (n + 1)) : ℕ) : ℤ) := by
    exact_mod_cast h2
  by_cases hi : i ∈ S
  · have hj : j ∈ Finset.erase S i := Finset.mem_erase.mpr ⟨hij.symm, hS.mp hi⟩
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase _ _ hj,
      ← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase _ _ hj]
    have h4 : ∑ l ∈ (S.erase i).erase j, ((n : ℤ) - 2 * (((b l : Fin (n + 1)) : ℕ) : ℤ)) =
        ∑ l ∈ (S.erase i).erase j, ((n : ℤ) - 2 * (((a l : Fin (n + 1)) : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun l hl => by
        rw [h1 l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
          (Finset.ne_of_mem_erase hl)]
    rw [h4]
    linarith
  · have hj : j ∉ S := fun hj => hi (hS.mpr hj)
    exact Finset.sum_congr rfl fun l hl => by
      rw [h1 l (fun hli => hi (hli ▸ hl)) fun hlj => hj (hlj ▸ hl)]

end Weight

section FieldCoprod

variable {K : Type*} [Field K] (v : Kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over a field in which the quantum factorials and `v - v⁻¹` do not vanish, the `R`-matrix
intertwines the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` with the opposite coproduct. -/
theorem rSite_mul_coprodF_field (hfac : ∀ m, qFactorial v m ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {i j : ι} (hij : i ≠ j) :
    rSite v n i j *
        (single i (Sl2Weyl.F v n) * single j (Sl2Weyl.Kinv v n) + single j (Sl2Weyl.F v n)) =
      (single j (Sl2Weyl.F v n) * single i (Sl2Weyl.Kinv v n) + single i (Sl2Weyl.F v n)) *
        rSite v n i j := by
  rw [rSite_eq_rmat v n hfac]
  exact rmat_mul_coprod_F (rel_weyl v n (inv_mul_cancel₀ hd))
    (fun i j hij x y => single_commute hij x y) (cartanRel_weyl v n) (coeff_succ v hfac hd)
    (Sl2Weyl.F_pow_succ v n) hij

end FieldCoprod

section MapCoprod

variable {k : Type*} [CommRing k] {S : Type*} [CommRing S] (f : k →+* S) (v : kˣ) (n : ℕ)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ring homomorphisms carry the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` on two sites to the coproduct for
the image of the unit. -/
theorem map_coprodF (i j : ι) :
    (single i (Sl2Weyl.F v n) * single j (Sl2Weyl.Kinv v n) + single j (Sl2Weyl.F v n)).map f =
      single i (Sl2Weyl.F (Units.map (f : k →* S) v) n) *
          single j (Sl2Weyl.Kinv (Units.map (f : k →* S) v) n) +
        single j (Sl2Weyl.F (Units.map (f : k →* S) v) n) := by
  have h : ∀ M : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k, M.map f = f.mapMatrix M :=
    fun M => rfl
  rw [h, map_add, map_mul, ← h, ← h, ← h, map_single, map_single, map_single, Sl2Weyl.map_F,
    Sl2Weyl.map_Kinv]

end MapCoprod

section Coprod

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `R`-matrix intertwines the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` with the opposite coproduct,
over any commutative ring. -/
theorem rSite_mul_coprodF {i j : ι} (hij : i ≠ j) :
    rSite v n i j *
        (single i (Sl2Weyl.F v n) * single j (Sl2Weyl.Kinv v n) + single j (Sl2Weyl.F v n)) =
      (single j (Sl2Weyl.F v n) * single i (Sl2Weyl.Kinv v n) + single i (Sl2Weyl.F v n)) *
        rSite v n i j := by
  have hF := rSite_mul_coprodF_field fieldUnit n qFactorial_fieldUnit_ne_zero
    fieldUnit_sub_inv_ne_zero hij
  have hL : rSite genericUnit n i j *
        (single i (Sl2Weyl.F genericUnit n) * single j (Sl2Weyl.Kinv genericUnit n) +
          single j (Sl2Weyl.F genericUnit n)) =
      (single j (Sl2Weyl.F genericUnit n) * single i (Sl2Weyl.Kinv genericUnit n) +
        single i (Sl2Weyl.F genericUnit n)) * rSite genericUnit n i j := by
    apply Matrix.map_injective
      (IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)))
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_mul, map_rSite, map_coprodF, map_coprodF]
    exact hF
  have hk := congrArg (fun M => M.map (evalHom v)) hL
  beta_reduce at hk
  rw [Matrix.map_mul, Matrix.map_mul, map_rSite, map_coprodF, map_coprodF,
    map_evalHom_genericUnit] at hk
  exact hk

omit [Fintype ι] [DecidableEq ι] in
/-- Conjugation by a permutation of the sites is additive. -/
theorem permConj_add {I : Type*} (σ : Equiv.Perm ι) (M N : Matrix (ι → I) (ι → I) k) :
    permConj σ (M + N) = permConj σ M + permConj σ N :=
  rfl

/-- The braiding on the sites `i`, `j` commutes with the coproduct `F ⊗ K⁻¹ + 1 ⊗ F` on these
two sites. -/
theorem braiding_commute_coprodF {i j : ι} (hij : i ≠ j) :
    Commute (braiding v n i j)
      (single i (Sl2Weyl.F v n) * single j (Sl2Weyl.Kinv v n) + single j (Sl2Weyl.F v n)) := by
  unfold braiding
  change permRows (Equiv.swap i j) (rSite v n i j) * _ = _ * permRows (Equiv.swap i j) _
  rw [permRows_mul, mul_permRows, permConj_add, permConj_mul, permConj_single, permConj_single,
    permConj_single, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    rSite_mul_coprodF v n hij]

/-- The `R`-matrix on the sites `i`, `j` commutes with every operator at another site. -/
theorem rSite_commute_single {i j l : ι} (hli : l ≠ i) (hlj : l ≠ j)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : Commute (rSite v n i j) (single l G) := by
  have hD := cartanRel_weyl (ι := ι) v n
  have h1 : Commute (thetaSite v n i j) (single l G) := by
    unfold thetaSite
    refine Commute.sum_left _ _ _ fun a _ => Commute.smul_left ?_ _
    exact (single_commute hli.symm _ G).mul_left (single_commute hlj.symm _ G)
  exact h1.mul_left (hD.comm_far i j l hli hlj G)

/-- The braiding on the sites `i`, `j` commutes with every operator at another site. -/
theorem braiding_commute_single {i j l : ι} (hli : l ≠ i) (hlj : l ≠ j)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : Commute (braiding v n i j) (single l G) := by
  unfold braiding
  change permRows (Equiv.swap i j) (rSite v n i j) * _ = _ * permRows (Equiv.swap i j) _
  rw [permRows_mul, mul_permRows, permConj_single, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne hli hlj, (rSite_commute_single v n hli hlj G).eq]

end Coprod

end Sl2RMatrix

end QuantumGroup


end

section

/-
Partial quantum traces of intertwiners of quantum `sl₂` are scalar operators.
-/

/-!
# Partial quantum traces on tensor powers of a Weyl module

Let `X` be an operator on a tensor power of the Weyl module of highest weight `n` of quantum
`sl₂` that commutes with the action of `K` and `F`.  Closing up all tensor factors but one
through `K⁻¹` gives an operator on the Weyl module that again commutes with `K` and `F`, and
such an operator is a scalar by Schur's lemma.  This is the reason why the quantum trace of a
braid can be read off with one strand cut open.

## Main definitions

* `QuantumGroup.Sl2RMatrix.ptrace i Y`: the partial trace of `Y` over all sites but `i`.

## Main results

* `QuantumGroup.Sl2RMatrix.trace_mul_single`: `tr (Y G) = tr (ptrace i Y * G)` for an operator
  `G` at the site `i`.
* `QuantumGroup.Sl2RMatrix.eq_smul_one_of_commute`: Schur's lemma for the Weyl module.
* `QuantumGroup.Sl2RMatrix.ptrace_eq_smul_one`: partial quantum traces of intertwiners are
  scalar.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open SiteMatrix

section Abstract

variable {k : Type*} [CommRing k] {m : Type*} [Fintype m] [DecidableEq m]

/-- A trace identity behind the invariance of partial quantum traces under `F`: if `X` commutes
with the coproduct `F₀ h + F_W`, where `h` is invertible with inverse `K_W` and `G₀` commutes
with `K_W` and `F_W`, then the functional `G ↦ tr (X h G)` does not see the order of `G₀` and
`F₀`. -/
theorem trace_mul_comm_of_coprodF {X F0 FW h KW G0 : Matrix m m k} (h1 : h * KW = 1)
    (h2 : KW * h = 1) (hF0h : Commute F0 h) (hG0K : Commute G0 KW) (hG0F : Commute G0 FW)
    (hX : Commute X (F0 * h + FW)) :
    Matrix.trace (X * h * (G0 * F0)) = Matrix.trace (X * h * (F0 * G0)) := by
  have e1 : F0 = KW * (F0 * h + FW) - KW * FW := by
    rw [mul_add, add_sub_cancel_right, hF0h.eq, ← mul_assoc, h2, one_mul]
  have e2 : Matrix.trace (KW * (F0 * h + FW) * (X * h * G0)) =
      Matrix.trace (X * (F0 * h + FW) * G0) := by
    calc Matrix.trace (KW * (F0 * h + FW) * (X * h * G0))
        = Matrix.trace (KW * ((F0 * h + FW) * X * h * G0)) := by simp only [mul_assoc]
      _ = Matrix.trace ((F0 * h + FW) * X * h * G0 * KW) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (X * (F0 * h + FW) * (h * KW) * G0) := by
          rw [← hX.eq]
          simp only [mul_assoc]
          rw [hG0K.eq]
      _ = Matrix.trace (X * (F0 * h + FW) * G0) := by rw [h1, mul_one]
  have e3 : Matrix.trace (KW * FW * (X * h * G0)) = Matrix.trace (X * FW * G0) := by
    calc Matrix.trace (KW * FW * (X * h * G0))
        = Matrix.trace (X * h * G0 * (KW * FW)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (X * (h * KW) * (G0 * FW)) := by
          simp only [mul_assoc]
          rw [← mul_assoc G0 KW, hG0K.eq]
          simp only [mul_assoc]
      _ = Matrix.trace (X * FW * G0) := by rw [h1, mul_one, hG0F.eq, mul_assoc]
  have e4 : X * h * (F0 * G0) = X * (F0 * h + FW) * G0 - X * FW * G0 := by
    rw [mul_add, add_mul, add_sub_cancel_right, hF0h.eq]
    simp only [mul_assoc]
  calc Matrix.trace (X * h * (G0 * F0))
      = Matrix.trace (F0 * (X * h * G0)) := by
        rw [← mul_assoc (X * h)]
        exact Matrix.trace_mul_comm _ _
    _ = Matrix.trace (KW * (F0 * h + FW) * (X * h * G0)) -
          Matrix.trace (KW * FW * (X * h * G0)) := by
        rw [← Matrix.trace_sub, ← sub_mul, ← e1]
    _ = Matrix.trace (X * h * (F0 * G0)) := by rw [e2, e3, e4, Matrix.trace_sub]

/-- A trace identity behind the invariance of partial quantum traces under `K`: if `X` commutes
with `K₀ K_W`, where `K_W` is invertible with inverse `h` and `h` commutes with `K₀` and `G₀`,
then the functional `G ↦ tr (X h G)` does not see the order of `G₀` and `K₀`. -/
theorem trace_mul_comm_of_coprodK {X K0 h KW G0 : Matrix m m k} (h1 : h * KW = 1)
    (h2 : KW * h = 1) (hK0h : Commute K0 h) (hG0h : Commute G0 h)
    (hX : Commute X (K0 * KW)) :
    Matrix.trace (X * h * (G0 * K0)) = Matrix.trace (X * h * (K0 * G0)) := by
  have e1 : K0 = h * (K0 * KW) := by
    rw [← mul_assoc, ← hK0h.eq, mul_assoc, h1, mul_one]
  calc Matrix.trace (X * h * (G0 * K0))
      = Matrix.trace (K0 * (X * h * G0)) := by
        rw [← mul_assoc (X * h)]
        exact Matrix.trace_mul_comm _ _
    _ = Matrix.trace (h * ((K0 * KW) * X * h * G0)) := by
        have e2 : K0 * (X * h * G0) = h * ((K0 * KW) * X * h * G0) := by
          calc K0 * (X * h * G0) = (h * (K0 * KW)) * (X * h * G0) := by rw [← e1]
            _ = h * ((K0 * KW) * X * h * G0) := by simp only [mul_assoc]
        rw [e2]
    _ = Matrix.trace ((K0 * KW) * X * h * G0 * h) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (X * K0 * (KW * h) * (h * G0)) := by
        rw [← hX.eq]
        simp only [mul_assoc]
        rw [hG0h.eq]
    _ = Matrix.trace (X * h * (K0 * G0)) := by
        rw [h2, mul_one, mul_assoc X K0, ← mul_assoc K0 h, hK0h.eq]
        simp only [mul_assoc]

end Abstract

section PTrace

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Type*}
  [Fintype I] [DecidableEq I]

/-- The partial trace, over all the tensor factors but the factor `i`, of an operator on a
tensor power: the entry in row `c` and column `c'` is the sum of the entries `Y a a'` over the
labellings `a`, `a'` that agree away from `i` and have the labels `c`, `c'` at `i`. -/
def ptrace (i : ι) (Y : Matrix (ι → I) (ι → I) k) : Matrix I I k :=
  Matrix.of fun c c' => ∑ a : ι → I, if a i = c then Y a (Function.update a i c') else 0

/-- Entries of the partial trace. -/
theorem ptrace_apply (i : ι) (Y : Matrix (ι → I) (ι → I) k) (c c' : I) :
    ptrace i Y c c' = ∑ a : ι → I, if a i = c then Y a (Function.update a i c') else 0 :=
  rfl

/-- The trace of an operator on a tensor power times an operator at the site `i` is the trace of
its partial trace times the operator. -/
theorem trace_mul_single (i : ι) (Y : Matrix (ι → I) (ι → I) k) (G : Matrix I I k) :
    Matrix.trace (Y * single i G) = Matrix.trace (ptrace i Y * G) := by
  have hL : Matrix.trace (Y * single i G) =
      ∑ a : ι → I, ∑ x : I, Y a (Function.update a i x) * G x (a i) := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    have h1 : ∀ b : ι → I, Y a b * single i G b a =
        if ∀ l, l ≠ i → a l = b l then Y a b * G (b i) (a i) else 0 := by
      intro b
      rw [single_apply]
      by_cases h : ∀ l, l ≠ i → b l = a l
      · rw [if_pos h, if_pos fun l hl => (h l hl).symm]
      · rw [if_neg h, if_neg fun h' => h fun l hl => (h' l hl).symm, mul_zero]
    rw [Finset.sum_congr rfl fun b _ => h1 b,
      sum_agree_eq_sum_update i a fun b => Y a b * G (b i) (a i)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Function.update_self]
  have hR : Matrix.trace (ptrace i Y * G) =
      ∑ a : ι → I, ∑ x : I, Y a (Function.update a i x) * G x (a i) := by
    unfold Matrix.trace
    calc ∑ c : I, (ptrace i Y * G).diag c
        = ∑ c : I, ∑ x : I, ∑ a : ι → I,
            if a i = c then Y a (Function.update a i x) * G x c else 0 := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.diag_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [ptrace_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [ite_mul, zero_mul]
      _ = ∑ x : I, ∑ c : I, ∑ a : ι → I,
            if a i = c then Y a (Function.update a i x) * G x c else 0 := Finset.sum_comm
      _ = ∑ x : I, ∑ a : ι → I, ∑ c : I,
            if a i = c then Y a (Function.update a i x) * G x c else 0 :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a : ι → I, ∑ x : I, ∑ c : I,
            if a i = c then Y a (Function.update a i x) * G x c else 0 := Finset.sum_comm
      _ = ∑ a : ι → I, ∑ x : I, Y a (Function.update a i x) * G x (a i) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [hL, hR]

/-- If the functional `G ↦ tr (Y G)`, with `G` placed at the site `i`, does not see the order of
`G` and `A`, then the partial trace of `Y` commutes with `A`. -/
theorem ptrace_commute {i : ι} {Y : Matrix (ι → I) (ι → I) k} {A : Matrix I I k}
    (h : ∀ G : Matrix I I k,
      Matrix.trace (Y * single i (G * A)) = Matrix.trace (Y * single i (A * G))) :
    Commute (ptrace i Y) A := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun G => ?_
  rw [mul_assoc, ← trace_mul_single, ← h G, trace_mul_single, ← mul_assoc, mul_assoc A,
    Matrix.trace_mul_comm A]

end PTrace

section Schur

variable {k : Type*} [CommRing k] [IsDomain k] (v : kˣ) (n : ℕ)

/-- **Schur's lemma** for the Weyl module of highest weight `n` of quantum `sl₂`, over a domain
in which the quantum integers `[1], …, [n]` do not vanish and the eigenvalues of `K` are
pairwise different: a matrix that commutes with `K` and `F` is a scalar matrix. -/
theorem eq_smul_one_of_commute (hq : ∀ j : ℕ, j < n → qInt v ((j : ℤ) + 1) ≠ 0)
    (hK : ∀ c d : Fin (n + 1), c ≠ d →
      ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : kˣ) : k) ≠
        ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : kˣ) : k))
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) k} (hPK : Commute P (Sl2Weyl.K v n))
    (hPF : Commute P (Sl2Weyl.F v n)) (c : Fin (n + 1)) :
    P = P c c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := by
  have hoff : ∀ a b : Fin (n + 1), a ≠ b → P a b = 0 := by
    intro a b hab
    have h1 := congrFun (congrFun hPK.eq a) b
    rw [Sl2Weyl.K, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have h2 : P a b * (((v ^ ((n : ℤ) - 2 * ((b : ℕ) : ℤ)) : kˣ) : k) -
        ((v ^ ((n : ℤ) - 2 * ((a : ℕ) : ℤ)) : kˣ) : k)) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) (hK b a hab.symm)
  have hdiag : ∀ (j : ℕ) (hj : j < n + 1), P ⟨j, hj⟩ ⟨j, hj⟩ = P 0 0 := by
    intro j
    induction j with
    | zero => intro hj; rfl
    | succ j ih =>
      intro hj
      have hj' : j < n + 1 := by omega
      have h1 := congrFun (congrFun hPF.eq ⟨j + 1, hj⟩) ⟨j, hj'⟩
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨j + 1, hj⟩,
        Finset.sum_eq_single ⟨j, hj'⟩, Sl2Weyl.F_apply, if_pos rfl] at h1
      · have h2 : (P ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ - P ⟨j, hj'⟩ ⟨j, hj'⟩) *
            qInt v ((j : ℤ) + 1) = 0 := by
          push_cast at h1
          linear_combination h1
        rcases mul_eq_zero.mp h2 with h | h
        · rw [sub_eq_zero.mp h, ih hj']
        · exact absurd h (hq j (by omega))
      · intro x _ hx
        rw [Sl2Weyl.F_apply, if_neg, zero_mul]
        intro h
        exact hx (Fin.ext (by simpa using h.symm))
      · intro h
        exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        rw [Sl2Weyl.F_apply, if_neg, mul_zero]
        intro h
        exact hx (Fin.ext (by simpa using h))
      · intro h
        exact absurd (Finset.mem_univ _) h
  ext a b
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, mul_one]
    have h1 := hdiag a.1 a.2
    have h2 := hdiag c.1 c.2
    rw [Fin.eta] at h1 h2
    rw [h1, h2]
  · rw [if_neg hab, mul_zero, hoff a b hab]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Partial quantum traces of intertwiners are scalar.**  Let `X` be an operator on a tensor
power of the Weyl module that commutes with `K` on the site `i₀` times `K` on a set `S` of
other sites, and with `F ⊗ K⁻¹ + 1 ⊗ F_W`, where `F` sits at `i₀`, `K⁻¹` on `S` and `F_W` does
not involve `i₀`.  Then the partial trace of `X K⁻¹`, with `K⁻¹` on `S`, over all the sites but
`i₀` is a scalar matrix. -/
theorem ptrace_eq_smul_one (hq : ∀ j : ℕ, j < n → qInt v ((j : ℤ) + 1) ≠ 0)
    (hK : ∀ c d : Fin (n + 1), c ≠ d →
      ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : kˣ) : k) ≠
        ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : kˣ) : k))
    {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S)
    {X FW : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k}
    (hFW : ∀ G : Matrix (Fin (n + 1)) (Fin (n + 1)) k, Commute (single i₀ G) FW)
    (hXK : Commute X (single i₀ (Sl2Weyl.K v n) * kSet v n S))
    (hXF : Commute X (single i₀ (Sl2Weyl.F v n) * kSet v⁻¹ n S + FW)) (c : Fin (n + 1)) :
    ptrace i₀ (X * kSet v⁻¹ n S) =
      ptrace i₀ (X * kSet v⁻¹ n S) c c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := by
  refine eq_smul_one_of_commute v n hq hK (ptrace_commute fun G => ?_)
    (ptrace_commute fun G => ?_) c
  · rw [single_mul, single_mul]
    exact trace_mul_comm_of_coprodK (kSet_inv_mul_kSet v n S) (kSet_mul_kSet_inv v n S)
      (kSet_commute_single v⁻¹ n hS _).symm (kSet_commute_single v⁻¹ n hS _).symm hXK
  · rw [single_mul, single_mul]
    exact trace_mul_comm_of_coprodF (kSet_inv_mul_kSet v n S) (kSet_mul_kSet_inv v n S)
      (kSet_commute_single v⁻¹ n hS _).symm (kSet_commute_single v n hS _).symm (hFW G) hXF

/-- In the situation of `ptrace_eq_smul_one`, the quantum trace of `X` against an operator `G`
at the open site is the scalar of the partial trace times the trace of `G`. -/
theorem trace_mul_kSet_mul_single (hq : ∀ j : ℕ, j < n → qInt v ((j : ℤ) + 1) ≠ 0)
    (hK : ∀ c d : Fin (n + 1), c ≠ d →
      ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : kˣ) : k) ≠
        ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : kˣ) : k))
    {i₀ : ι} {S : Finset ι} (hS : i₀ ∉ S)
    {X FW : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) k}
    (hFW : ∀ G : Matrix (Fin (n + 1)) (Fin (n + 1)) k, Commute (single i₀ G) FW)
    (hXK : Commute X (single i₀ (Sl2Weyl.K v n) * kSet v n S))
    (hXF : Commute X (single i₀ (Sl2Weyl.F v n) * kSet v⁻¹ n S + FW)) (c : Fin (n + 1))
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) k) :
    Matrix.trace (X * kSet v⁻¹ n S * single i₀ G) =
      ptrace i₀ (X * kSet v⁻¹ n S) c c * Matrix.trace G := by
  rw [trace_mul_single, ptrace_eq_smul_one v n hq hK hS hFW hXK hXF c, Matrix.smul_mul, one_mul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [← ptrace_eq_smul_one v n hq hK hS hFW hXK hXF c]

end Schur

end Sl2RMatrix

end QuantumGroup


end

section

/-
The action of `F` on a tensor power of a Weyl module commutes with the braidings.
-/

/-!
# The action of quantum `sl₂` on tensor powers of a Weyl module

The generator `F` acts on the `m`-th tensor power of a Weyl module through the iterated
coproduct.  This file writes that action down, proves that it commutes with the braidings on
neighbouring tensor factors, and splits it into the part at the first site and the rest, which
is the form needed to apply `QuantumGroup.Sl2RMatrix.ptrace_eq_smul_one` to a braid with its
first strand cut open.

## Main definitions

* `QuantumGroup.Sl2RMatrix.fAll v n m`: the action of `F` on the `m`-th tensor power.

## Main results

* `QuantumGroup.Sl2RMatrix.braiding_commute_fAll`: the braidings on neighbouring sites commute
  with `fAll`.
* `QuantumGroup.Sl2RMatrix.fAll_succ`, `QuantumGroup.Sl2RMatrix.single_commute_fRest`: the
  splitting of `fAll` at the first site.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open SiteMatrix

variable {k : Type*} [CommRing k] (v : kˣ) (n m : ℕ)

/-- The action of `F` on the `m`-th tensor power of the Weyl module through the iterated
coproduct `F ⊗ K⁻¹ ⊗ ⋯ ⊗ K⁻¹ + 1 ⊗ F ⊗ K⁻¹ ⊗ ⋯ ⊗ K⁻¹ + ⋯ + 1 ⊗ ⋯ ⊗ 1 ⊗ F`: the sum over the
sites `j` of `F` at `j` times `K⁻¹` at all the later sites. -/
def fAll : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) k :=
  ∑ j : Fin m, single j (Sl2Weyl.F v n) * kSet v⁻¹ n (Finset.Ioi j)

/-- The braiding on two neighbouring sites commutes with the action of `F` on the tensor
power. -/
theorem braiding_commute_fAll {i j : Fin m} (hij : (i : ℕ) + 1 = (j : ℕ)) :
    Commute (braiding v n i j) (fAll v n m) := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  have hIoi : Finset.Ioi i = insert j (Finset.Ioi j) := by
    ext l
    simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hj : j ∉ Finset.Ioi j := by simp
  have hi : i ∉ Finset.Ioi j := by
    simp only [Finset.mem_Ioi, Fin.lt_def]
    omega
  have hmem : j ∈ (Finset.univ : Finset (Fin m)).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  unfold fAll
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hmem,
    ← add_assoc]
  refine Commute.add_right ?_ (Commute.sum_right _ _ _ fun l hl => ?_)
  · have h1 : single i (Sl2Weyl.F v n) * kSet v⁻¹ n (Finset.Ioi i) +
        single j (Sl2Weyl.F v n) * kSet v⁻¹ n (Finset.Ioi j) =
        (single i (Sl2Weyl.F v n) * single j (Sl2Weyl.Kinv v n) + single j (Sl2Weyl.F v n)) *
          kSet v⁻¹ n (Finset.Ioi j) := by
      rw [hIoi, kSet_insert v⁻¹ n hj, K_inv, add_mul, mul_assoc]
    rw [h1]
    exact (braiding_commute_coprodF v n hne).mul_right
      (braiding_commute_kSet v n v⁻¹ hne ⟨fun h => absurd h hi, fun h => absurd h hj⟩)
  · have hlj : l ≠ j := Finset.ne_of_mem_erase hl
    have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
    refine (braiding_commute_single v n hli hlj _).mul_right
      (braiding_commute_kSet v n v⁻¹ hne ?_)
    simp only [Finset.mem_Ioi, Fin.lt_def]
    have h1 : (l : ℕ) ≠ (i : ℕ) := fun h => hli (Fin.ext h)
    have h2 : (l : ℕ) ≠ (j : ℕ) := fun h => hlj (Fin.ext h)
    omega

/-- The braiding on two different sites commutes with `K` on all the sites. -/
theorem braiding_commute_kSet_univ (w : kˣ) {i j : Fin m} (hij : i ≠ j) :
    Commute (braiding v n i j) (kSet w n Finset.univ) :=
  braiding_commute_kSet v n w hij ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩

/-- The part of the action of `F` on the tensor power that does not involve the first site. -/
def fRest : Matrix (Fin (m + 1) → Fin (n + 1)) (Fin (m + 1) → Fin (n + 1)) k :=
  ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0,
    single j (Sl2Weyl.F v n) * kSet v⁻¹ n (Finset.Ioi j)

/-- The action of `F` on the tensor power is `F ⊗ K⁻¹ ⊗ ⋯ ⊗ K⁻¹` plus a part that does not
involve the first site. -/
theorem fAll_succ :
    fAll v n (m + 1) =
      single 0 (Sl2Weyl.F v n) * kSet v⁻¹ n (Finset.Ioi (0 : Fin (m + 1))) + fRest v n m := by
  unfold fAll fRest
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))).symm

/-- The part `fRest` of the action of `F` commutes with every operator at the first site. -/
theorem single_commute_fRest (G : Matrix (Fin (n + 1)) (Fin (n + 1)) k) :
    Commute (single (0 : Fin (m + 1)) G) (fRest v n m) := by
  unfold fRest
  refine Commute.sum_right _ _ _ fun j hj => ?_
  have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
  refine (single_commute hj0.symm G _).mul_right (kSet_commute_single v⁻¹ n ?_ G).symm
  simp

/-- `K` on all the sites is `K` at the first site times `K` on the later sites. -/
theorem kSet_univ_succ (w : kˣ) :
    kSet w n (Finset.univ : Finset (Fin (m + 1))) =
      single 0 (Sl2Weyl.K w n) * kSet w n (Finset.Ioi (0 : Fin (m + 1))) := by
  have h : (Finset.univ : Finset (Fin (m + 1))) = insert 0 (Finset.Ioi (0 : Fin (m + 1))) := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, true_iff, Fin.lt_def,
      Fin.ext_iff, Fin.val_zero]
    omega
  rw [h, kSet_insert w n (by simp)]

end Sl2RMatrix

end QuantumGroup


end

section

/-
The partial quantum traces of the braiding of quantum `sl₂` and of its inverse.
-/

/-!
# The partial quantum trace of the braiding

The braiding of quantum `sl₂` on the tensor square of the Weyl module of highest weight `n`
commutes with the quantum group, so its partial quantum trace over the second tensor factor is
a scalar: `v⁻ⁿ` for the braiding and `vⁿ` for its inverse, up to the normalisation of the
braiding.  This is the identity behind the invariance of the coloured Jones polynomial under
stabilisation of braids.

## Main results

* `QuantumGroup.Sl2RMatrix.sum_braidingPair`: the partial quantum trace of the braiding.
* `QuantumGroup.Sl2RMatrix.sum_braidingPairInv`: the partial quantum trace of its inverse.
-/

namespace QuantumGroup

namespace Sl2RMatrix

open SiteMatrix

section PairTrace

variable {k : Type*} [CommRing k] (v : kˣ) (n : ℕ)

/-- The braiding on two different sites acts on them by the matrix `braidingPair`. -/
theorem braiding_eq_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    braiding v n i j = pair i j (braidingPair v n) := by
  ext b a
  rw [braiding_apply v n hij, pair_apply]

/-- The inverse braiding on two different sites acts on them by the matrix `braidingPairInv`. -/
theorem braidingInv_eq_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    braidingInv v n i j = pair i j (braidingPairInv v n) := by
  ext b a
  rw [braidingInv_apply v n hij, pair_apply]

/-- A sum over the labellings of two sites with a fixed label at the first site is a sum over
the labels of the second site. -/
theorem sum_fin_two_fst {I M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M] (c : I)
    (g : I → M) : ∑ a : Fin 2 → I, (if a 0 = c then g (a 1) else 0) = ∑ x : I, g x := by
  rw [← (finTwoArrowEquiv I).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [finTwoArrowEquiv]
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [finTwoArrowEquiv, hy]
  · intro hc
    exact absurd (Finset.mem_univ _) hc

/-- The partial trace over the second of two sites of an operator on the two sites times a
diagonal operator at the second site, in terms of the matrix on the tensor square. -/
theorem ptrace_pair_mul_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix (I × I) (I × I) k) (e : I → k) (c c' : I) :
    ptrace (0 : Fin 2) (pair 0 1 M * Matrix.diagonal fun a : Fin 2 → I => e (a 1)) c c' =
      ∑ x : I, M (c, x) (c', x) * e x := by
  rw [ptrace_apply, ← sum_fin_two_fst c fun x => M (c, x) (c', x) * e x]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a 0 = c
  · rw [if_pos h, if_pos h, Matrix.mul_diagonal, pair_apply, if_pos]
    · rw [Function.update_self, Function.update_of_ne (by decide), h]
    · intro l hl0 hl1
      exfalso
      fin_cases l
      · exact hl0 rfl
      · exact hl1 rfl
  · rw [if_neg h, if_neg h]

end PairTrace

section PairScalar

variable {k : Type*} [CommRing k] [IsDomain k] (v : kˣ) (n : ℕ)

/-- An operator that has a two-sided inverse commuting with `Z` commutes with `Z`. -/
theorem commute_of_mul_eq_one {A : Type*} [Monoid A] {a b z : A} (h1 : a * b = 1)
    (h2 : b * a = 1) (h : Commute a z) : Commute b z := by
  calc b * z = b * (z * a) * b := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = b * a * z * b := by rw [← h.eq, ← mul_assoc]
    _ = z * b := by rw [h2, one_mul]

omit [IsDomain k] in
/-- `K` on the one-element set of sites `{1}` of the tensor square. -/
theorem kSet_singleton_one (w : kˣ) :
    kSet w n ({1} : Finset (Fin 2)) =
      Matrix.diagonal fun a : Fin 2 → Fin (n + 1) =>
        ((w ^ ((n : ℤ) - 2 * (((a 1 : Fin (n + 1)) : ℕ) : ℤ)) : kˣ) : k) := by
  unfold kSet
  simp

/-- On the tensor square, with the sites `0` and `1`, the partial quantum trace over the site `1`
of an operator that commutes with `K ⊗ K` and with `F ⊗ K⁻¹ + 1 ⊗ F` is a scalar matrix. -/
theorem ptrace_eq_smul_one_two (hq : ∀ j : ℕ, j < n → qInt v ((j : ℤ) + 1) ≠ 0)
    (hK : ∀ c d : Fin (n + 1), c ≠ d →
      ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : kˣ) : k) ≠
        ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : kˣ) : k))
    {X : Matrix (Fin 2 → Fin (n + 1)) (Fin 2 → Fin (n + 1)) k}
    (hXK : Commute X (kSet v n Finset.univ))
    (hXF : Commute X
      (single 0 (Sl2Weyl.F v n) * single 1 (Sl2Weyl.Kinv v n) + single 1 (Sl2Weyl.F v n)))
    (c : Fin (n + 1)) :
    ptrace (0 : Fin 2) (X * kSet v⁻¹ n {1}) =
      ptrace (0 : Fin 2) (X * kSet v⁻¹ n {1}) c c •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := by
  have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  have hone : ∀ w : kˣ, kSet w n ({1} : Finset (Fin 2)) = single 1 (Sl2Weyl.K w n) := by
    intro w
    have h := kSet_insert w n (i := (1 : Fin 2)) (S := ∅) (by simp)
    rw [kSet_empty, mul_one] at h
    exact h
  refine ptrace_eq_smul_one v n hq hK h01 (FW := single 1 (Sl2Weyl.F v n))
    (fun G => single_commute (by decide) G _) ?_ ?_ c
  · rw [← kSet_insert v n h01, ← huniv]
    exact hXK
  · rw [hone, K_inv]
    exact hXF

/-- **The partial quantum trace of the braiding** over the second tensor factor is the scalar
`v⁻ⁿ`. -/
theorem sum_braidingPair (hq : ∀ j : ℕ, j < n → qInt v ((j : ℤ) + 1) ≠ 0)
    (hK : ∀ c d : Fin (n + 1), c ≠ d →
      ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : kˣ) : k) ≠
        ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : kˣ) : k))
    (c c' : Fin (n + 1)) :
    ∑ x : Fin (n + 1), braidingPair v n (c, x) (c', x) *
        ((v⁻¹ ^ ((n : ℤ) - 2 * ((x : ℕ) : ℤ)) : kˣ) : k) =
      if c = c' then ((v⁻¹ ^ (n : ℤ) : kˣ) : k) else 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have key := ptrace_eq_smul_one_two v n hq hK
    (braiding_commute_kSet v n v h01 ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩)
    (braiding_commute_coprodF v n h01) 0
  rw [kSet_singleton_one, braiding_eq_pair v n h01] at key
  have hp := ptrace_pair_mul_diagonal (braidingPair v n)
    fun x : Fin (n + 1) => ((v⁻¹ ^ ((n : ℤ) - 2 * ((x : ℕ) : ℤ)) : kˣ) : k)
  have h1 := congrFun (congrFun key c) c'
  rw [hp, Matrix.smul_apply, hp, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h1
  rw [h1]
  refine if_congr Iff.rfl ?_ rfl
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · have h2 : braidingPair v n ((0 : Fin (n + 1)), (0 : Fin (n + 1))) (0, 0) = 1 := by
      unfold braidingPair
      rw [Matrix.of_apply, Finset.sum_eq_single 0]
      · simp [dcoeff, Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply, cartanFun]
      · intro m _ hm
        rw [Sl2Weyl.EDiv_apply, if_neg (by simpa using hm), zero_mul, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    rw [h2, one_mul]
    exact val_zpow_congr v⁻¹ (by simp)
  · intro x _ hx
    have h2 : braidingPair v n ((0 : Fin (n + 1)), x) (0, x) = 0 := by
      unfold braidingPair
      rw [Matrix.of_apply, Finset.sum_eq_zero, zero_mul]
      intro m _
      have hx' : ¬ ((x : ℕ) + m = ((0 : Fin (n + 1)) : ℕ)) := by
        have : (x : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
        simp only [Fin.val_zero]
        omega
      rw [Sl2Weyl.EDiv_apply, if_neg hx', zero_mul, mul_zero]
    rw [h2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The partial quantum trace of the inverse braiding** over the second tensor factor is the
scalar `vⁿ`. -/
theorem sum_braidingPairInv (hq : ∀ j : ℕ, j < n → qInt v ((j : ℤ) + 1) ≠ 0)
    (hK : ∀ c d : Fin (n + 1), c ≠ d →
      ((v ^ ((n : ℤ) - 2 * ((c : ℕ) : ℤ)) : kˣ) : k) ≠
        ((v ^ ((n : ℤ) - 2 * ((d : ℕ) : ℤ)) : kˣ) : k))
    (c c' : Fin (n + 1)) :
    ∑ x : Fin (n + 1), braidingPairInv v n (c, x) (c', x) *
        ((v⁻¹ ^ ((n : ℤ) - 2 * ((x : ℕ) : ℤ)) : kˣ) : k) =
      if c = c' then ((v ^ (n : ℤ) : kˣ) : k) else 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hinv1 := braiding_mul_braidingInv v n h01
  have hinv2 := braidingInv_mul_braiding v n h01
  have key := ptrace_eq_smul_one_two v n hq hK
    (commute_of_mul_eq_one hinv1 hinv2 (braiding_commute_kSet v n v h01
      ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _⟩))
    (commute_of_mul_eq_one hinv1 hinv2 (braiding_commute_coprodF v n h01)) (Fin.last n)
  rw [kSet_singleton_one, braidingInv_eq_pair v n h01] at key
  have hp := ptrace_pair_mul_diagonal (braidingPairInv v n)
    fun x : Fin (n + 1) => ((v⁻¹ ^ ((n : ℤ) - 2 * ((x : ℕ) : ℤ)) : kˣ) : k)
  have h1 := congrFun (congrFun key c) c'
  rw [hp, Matrix.smul_apply, hp, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero] at h1
  rw [h1]
  refine if_congr Iff.rfl ?_ rfl
  rw [Finset.sum_eq_single (Fin.last n)]
  · have h2 : braidingPairInv v n (Fin.last n, Fin.last n) (Fin.last n, Fin.last n) = 1 := by
      unfold braidingPairInv
      rw [Matrix.of_apply, Finset.sum_eq_single 0]
      · have hc : cartanFun v⁻¹ n (Fin.last n) (Fin.last n) = 1 := by
          unfold cartanFun
          rw [Fin.val_last, show (n : ℤ) * ((n : ℤ) + (n : ℤ)) - 2 * (n : ℤ) * (n : ℤ) = 0 by ring,
            zpow_zero, Units.val_one]
        have hd : dcoeff v⁻¹ 0 = 1 := by simp [dcoeff]
        rw [hd, Sl2Weyl.EDiv_zero, Sl2Weyl.FDiv_zero, Matrix.one_apply_eq, hc, one_mul, one_mul,
          one_mul]
      · intro m _ hm
        rw [Sl2Weyl.EDiv_apply, if_neg (by simpa using hm), zero_mul, mul_zero]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    rw [h2, one_mul, inv_zpow, ← zpow_neg]
    exact val_zpow_congr v (by rw [Fin.val_last]; ring)
  · intro x _ hx
    have h2 : braidingPairInv v n (Fin.last n, x) (Fin.last n, x) = 0 := by
      unfold braidingPairInv
      rw [Matrix.of_apply, Finset.sum_eq_zero, mul_zero]
      intro m _
      have hx' : ¬ (((Fin.last n : Fin (n + 1)) : ℕ) + m = (x : ℕ)) := by
        have h3 : (x : ℕ) ≠ n := fun h => hx (Fin.ext h)
        have h4 := x.isLt
        simp only [Fin.val_last]
        omega
      rw [Sl2Weyl.EDiv_apply, if_neg hx', zero_mul, mul_zero]
    rw [h2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

end PairScalar

end Sl2RMatrix

end QuantumGroup


end
