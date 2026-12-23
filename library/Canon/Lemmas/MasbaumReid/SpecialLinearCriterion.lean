/-
A criterion for a subgroup of SL(n, F_q) to be the whole group.
-/
import Canon.Lemmas.MasbaumReid.DominantImage
import Canon.Lemmas.MasbaumReid.JordanBound
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Subgroups of `SL(n, F_q)` which are everything

For large primes `q`, a subgroup of `SL(n, F_q)` which acts irreducibly by conjugation on the
matrices of trace zero and contains many elements pairwise not proportional is the whole group.

If `q` does not divide the order, the group embeds in `GL(n, ℂ)` and Jordan's theorem gives a
contradiction.  Otherwise it contains a unipotent `u`; the products of conjugates of the one
parameter group through `u` fill a positive proportion of `SL(n, F_q)`, so the index is less
than `q` and every element of order `q`, in particular every transvection, lies in the subgroup.
The embedding of groups of order prime to `q` is an input of the criterion.

## Main results

* `MasbaumReid.exists_le_mul_card`: a positive proportion from one unipotent.
* `MasbaumReid.exists_specialLinear_criterion`: the criterion.
-/

noncomputable section

open Matrix Finset

open scoped MatrixGroups

namespace MasbaumReid

variable {n q : ℕ} [hq : Fact q.Prime]

/-- An element of order `q` lies in every subgroup of index less than `q`. -/
theorem mem_of_pow_eq_one {G : Type*} [Group G] {H : Subgroup G} (h0 : H.index ≠ 0)
    (hlt : H.index < q) {x : G} (hx : x ^ q = 1) : x ∈ H := by
  obtain ⟨m, hm0, hmi, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero h0 x
  have hcop : Nat.Coprime m q := ((Nat.Prime.coprime_iff_not_dvd hq.out).2 fun hd =>
    absurd (Nat.le_of_dvd hm0 hd) (by omega)).symm
  have hgcd : x ^ Nat.gcd m q ∈ H := by
    rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, _root_.zpow_add, _root_.zpow_mul, _root_.zpow_mul, zpow_natCast,
      zpow_natCast, hx, _root_.one_zpow, mul_one]
    exact zpow_mem hm _
  rwa [hcop.gcd_eq_one, pow_one] at hgcd

/-- A diagonal generator is a product of transvections. -/
theorem diag2n_eq_mul_transvection {i j : Fin n} (hij : i ≠ j) (a : ZMod q) (ha : a ≠ 0) :
    SpecialLinearGroup.diag2n hij a ha = SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij.symm (-a⁻¹) * SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij (-1) * SpecialLinearGroup.transvection hij.symm 1 *
      SpecialLinearGroup.transvection hij (-1) := by
  refine Subtype.ext ?_
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.diag2n_coe,
    SpecialLinearGroup.transvection_coe]
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ hij, Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    add_zero]
  ext k l
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, diagonal_apply]
  rcases eq_or_ne k i with rfl | hki <;> rcases eq_or_ne l k with rfl | hlk <;>
    simp_all [eq_comm] <;> split_ifs <;> grind

/-- A subgroup of index less than `q` is everything. -/
theorem eq_top_of_index_lt (hn : 2 ≤ n) {G : Subgroup (SpecialLinearGroup (Fin n) (ZMod q))}
    (hG : G.index < q) : G = ⊤ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h0 : G.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have ht : ∀ (i j : Fin n) (hij : i ≠ j) (c : ZMod q),
      SpecialLinearGroup.transvection hij c ∈ G := by
    intro i j hij c
    refine mem_of_pow_eq_one (q := q) h0 hG ?_
    have hp : ∀ m : ℕ, SpecialLinearGroup.transvection hij c ^ m =
        SpecialLinearGroup.transvection hij ((m : ZMod q) * c) := fun m => by
      induction m with
      | zero => simp [SpecialLinearGroup.transvection_coeff_zero]
      | succ m ih =>
        rw [pow_succ, ih, ← SpecialLinearGroup.transvection_add]
        congr 1
        push_cast
        ring
    rw [hp, ZMod.natCast_self, zero_mul, SpecialLinearGroup.transvection_coeff_zero]
  refine eq_top_iff.2 fun M _ => ?_
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun A => A ∈ G) M ?_ ht
    fun A B => mul_mem
  intro i j hij c hc
  rw [diag2n_eq_mul_transvection hij c hc]
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (ht _ _ _ _) (ht _ _ _ _)) (ht _ _ _ _))
    (ht _ _ _ _)) (ht _ _ _ _)) (ht _ _ _ _)

/-- The special linear group is small. -/
theorem card_specialLinearGroup_mul_le (hn : 1 ≤ n) :
    Nat.card (SpecialLinearGroup (Fin n) (ZMod q)) * (q - 1) ≤ q ^ (n * n) := by
  let i0 : Fin n := ⟨0, hn⟩
  let f : SpecialLinearGroup (Fin n) (ZMod q) × (ZMod q)ˣ → Matrix (Fin n) (Fin n) (ZMod q) :=
    fun x => diagonal (Function.update 1 i0 (x.2 : ZMod q)) * (x.1 : Matrix (Fin n) (Fin n) (ZMod q))
  have hdet : ∀ c : ZMod q, (diagonal (Function.update (1 : Fin n → ZMod q) i0 c)).det = c :=
    fun c => by
      rw [det_diagonal, prod_update_of_mem (mem_univ _)]
      simp
  have hinj : Function.Injective f := by
    rintro ⟨g, c⟩ ⟨h, e⟩ hgh
    have hc : c = e := by
      have := congrArg Matrix.det hgh
      simp only [f, det_mul, hdet, SpecialLinearGroup.det_coe, mul_one] at this
      exact Units.ext this
    subst hc
    have hu : IsUnit (diagonal (Function.update (1 : Fin n → ZMod q) i0 (c : ZMod q))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hdet]; exact c.isUnit)
    exact Prod.ext (Subtype.ext (hu.mul_left_cancel hgh)) rfl
  have := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := (ZMod q)ˣ), ZMod.card_units] at this
  refine this.trans (le_of_eq ?_)
  simp [Nat.card_eq_fintype_card, Matrix, pow_mul]

/-- The polynomial which interpolates binomial coefficients. -/
def binomPoly (q k : ℕ) [Fact q.Prime] : Polynomial (ZMod q) :=
  Polynomial.C ((k.factorial : ZMod q))⁻¹ * descPochhammer (ZMod q) k

/-- The interpolation. -/
theorem eval_binomPoly {k : ℕ} (hk : k < q) (m : ℕ) :
    (binomPoly q k).eval (m : ZMod q) = (m.choose k : ZMod q) := by
  have hf : (k.factorial : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hq.out.dvd_factorial]
    omega
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hf,
    one_mul]

/-- The degree of the interpolation. -/
theorem natDegree_binomPoly_le (k : ℕ) : (binomPoly q k).natDegree ≤ k := by
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]

/-- The powers of a unipotent are polynomial in the exponent. -/
theorem sum_binomPoly_smul_pow {N : Matrix (Fin n) (Fin n) (ZMod q)} (hN : N ^ n = 0) (hn : n ≤ q)
    (m : ℕ) : ∑ k ∈ range n, (binomPoly q k).eval (m : ZMod q) • N ^ k = (N + 1) ^ m := by
  rw [(Commute.one_right N).add_pow]
  simp only [one_pow, mul_one]
  have h1 : ∀ k ∈ range n, (binomPoly q k).eval (m : ZMod q) • N ^ k =
      N ^ k * (m.choose k : Matrix (Fin n) (Fin n) (ZMod q)) := fun k hk => by
    rw [eval_binomPoly (lt_of_lt_of_le (mem_range.1 hk) hn), Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  rw [sum_congr rfl h1]
  refine (sum_subset (s₁ := range n) (s₂ := range (max n (m + 1))) (by simp) ?_).trans
    (sum_subset (s₁ := range (m + 1)) (s₂ := range (max n (m + 1))) (by simp) ?_).symm
  · intro k _ hk
    rw [pow_eq_zero_of_le (by simpa using hk) hN, zero_mul]
  · intro k _ hk
    rw [Nat.choose_eq_zero_of_lt (by simpa using hk), Nat.cast_zero, mul_zero]

/-- The map sending a polynomial to its value and derivative at the origin in one direction. -/
def linearise {σ : Type*} [DecidableEq σ] (F : Type*) [CommRing F] (j : σ) :
    MvPolynomial σ F →ₐ[F] DualNumber F :=
  MvPolynomial.aeval fun k => if k = j then DualNumber.eps else 0

/-- The first component is the constant term. -/
theorem fst_linearise {σ : Type*} [DecidableEq σ] {F : Type*} [CommRing F] (j : σ)
    (p : MvPolynomial σ F) : (linearise F j p).fst = MvPolynomial.coeff 0 p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linearise]; rfl
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, TrivSqZeroExt.fst_mul]
    simp [linearise, MvPolynomial.coeff_mul_X', apply_ite TrivSqZeroExt.fst]

/-- The second component is the coefficient of the variable. -/
theorem snd_linearise {σ : Type*} [DecidableEq σ] {F : Type*} [CommRing F] (j : σ)
    (p : MvPolynomial σ F) :
    (linearise F j p).snd = MvPolynomial.coeff (Finsupp.single j 1) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [linearise, MvPolynomial.coeff_C, eq_comm (a := (0 : σ →₀ ℕ))]
    rfl
  | add a b ha hb => simp [map_add, ha, hb]
  | mul_X a k ha =>
    rw [map_mul, TrivSqZeroExt.snd_mul, fst_linearise, MvPolynomial.coeff_mul_X']
    by_cases h : k = j
    · subst h
      simp [linearise]
    · simp [linearise, h]

/-- The entries of a product have degree at most the sum. -/
theorem totalDegree_list_prod_le {σ : Type*} {F : Type*} [CommRing F] {d : ℕ}
    (l : List (Matrix (Fin n) (Fin n) (MvPolynomial σ F)))
    (hl : ∀ M ∈ l, ∀ a b, (M a b).totalDegree ≤ d) (a b : Fin n) :
    (l.prod a b).totalDegree ≤ l.length * d := by
  induction l generalizing a b with
  | nil => by_cases h : a = b <;> simp [h]
  | cons M l ih =>
    rw [List.prod_cons, Matrix.mul_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun c _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := hl M (List.mem_cons_self ..) a c
    have h2 := ih (fun M' hM' => hl M' (List.mem_cons_of_mem _ hM')) c b
    rw [List.length_cons, add_one_mul]
    omega

/-- **A positive proportion from one unipotent.** -/
theorem exists_le_mul_card (n : ℕ) (hn : 2 ≤ n) :
    ∃ B : ℕ, ∀ (q : ℕ) [Fact q.Prime], B < q →
      ∀ G : Subgroup (SpecialLinearGroup (Fin n) (ZMod q)),
        (∀ X : Matrix (Fin n) (Fin n) (ZMod q), X.trace = 0 → X ≠ 0 → ∀ Y, Matrix.trace Y = 0 →
          Y ∈ Submodule.span (ZMod q) {Z | ∃ g ∈ G, Z = (g : Matrix (Fin n) (Fin n) (ZMod q)) *
            X * ((g⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q))}) →
        q ∣ Nat.card G → q ^ (n * n - 1) ≤ B * Nat.card G := by
  obtain ⟨B, hB⟩ := exists_le_mul_card_image (n * n - 1) ((n * n - 1) * n)
  refine ⟨max B n, fun q _ hBq G hspan hdvd => ?_⟩
  classical
  have hnq : n < q := lt_of_le_of_lt (le_max_right _ _) hBq
  -- a unipotent element of the subgroup
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := G) q hdvd
  set U : Matrix (Fin n) (Fin n) (ZMod q) :=
    ((u : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) with hU
  set N : Matrix (Fin n) (Fin n) (ZMod q) := U - 1 with hNdef
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hUpow : ∀ m : ℕ, U ^ m = (((u ^ m : G) : SpecialLinearGroup (Fin n) (ZMod q)) :
      Matrix (Fin n) (Fin n) (ZMod q)) := fun m => by
    rw [SubmonoidClass.coe_pow, SpecialLinearGroup.coe_pow]
  have hNq : IsNilpotent N := by
    refine ⟨q, ?_⟩
    have : u ^ q = 1 := orderOf_dvd_iff_pow_eq_one.1 hu.dvd
    rw [hNdef, sub_pow_char_of_commute (p := q) (Commute.one_right U), hUpow, one_pow]
    simp [this]
  have hN : N ^ n = 0 := by
    have h := (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hNq).eq_zero
    rw [Fintype.card_fin, sub_eq_zero] at h
    have := N.aeval_self_charpoly
    rwa [h, map_pow, Polynomial.aeval_X] at this
  have hNne : N ≠ 0 := fun h => by
    have h1 : u = 1 := Subtype.ext (Subtype.ext (sub_eq_zero.1 h))
    rw [h1, orderOf_one] at hu
    exact (Fact.out : q.Prime).ne_one hu.symm
  -- the tangent vector
  set L : Matrix (Fin n) (Fin n) (ZMod q) := ∑ k ∈ range n, (binomPoly q k).coeff 1 • N ^ k
    with hL
  have hcoeff0 : (binomPoly q 0).coeff 1 = 0 := by simp [binomPoly, Polynomial.coeff_one]
  have hcoeff1 : (binomPoly q 1).coeff 1 = 1 := by simp [binomPoly]
  obtain ⟨R, hR, hLR⟩ : ∃ R, Commute N R ∧ L = N + N * (N * R) := by
    refine ⟨∑ k ∈ range (n - 2), (binomPoly q (k + 2)).coeff 1 • N ^ k,
      Commute.sum_right _ _ _ fun k _ => ((Commute.refl N).pow_right k).smul_right _, ?_⟩
    rw [hL, mul_sum, mul_sum]
    obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show range n = range (m + 1 + 1) by rw [hm], show range (n - 2) = range m by simp [hm],
      sum_range_succ', sum_range_succ']
    rw [hcoeff0, zero_smul, add_zero, zero_add, hcoeff1, one_smul, pow_one, add_comm]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← pow_succ', ← pow_succ']
  have hLne : L ≠ 0 := by
    intro h
    have hu1 : IsUnit (1 + N * R) := (hR.isNilpotent_mul_right hNq).isUnit_one_add
    refine hNne (hu1.mul_left_eq_zero.1 ?_)
    rw [mul_add, mul_one, ← hLR, h]
  have hLtr : L.trace = 0 := by
    refine (Matrix.isNilpotent_trace_of_isNilpotent ?_).eq_zero
    have hc : Commute N (1 + N * R) := (Commute.one_right N).add_right ((Commute.refl N).mul_right hR)
    have := hc.isNilpotent_mul_right hNq
    rwa [mul_add, mul_one, ← hLR] at this
  -- coordinates on the matrices of trace zero
  set i0 : Fin n := ⟨0, by omega⟩
  let ι := {x : Fin n × Fin n // x ≠ (i0, i0)}
  have hι : Fintype.card ι = n * n - 1 := by
    simp [ι, Fintype.card_subtype_compl]
  let e : Fin (n * n - 1) ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  let π : Matrix (Fin n) (Fin n) (ZMod q) →ₗ[ZMod q] (Fin (n * n - 1) → ZMod q) :=
    LinearMap.pi fun i => Matrix.entryLinearMap (ZMod q) (ZMod q) (e i).1.1 (e i).1.2
  set S : Set (Matrix (Fin n) (Fin n) (ZMod q)) := {Z | ∃ g ∈ G,
    Z = (g : Matrix (Fin n) (Fin n) (ZMod q)) * L *
      ((g⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q))} with hS
  have htop : Submodule.span (ZMod q) (π '' S) = ⊤ := by
    rw [eq_top_iff, Submodule.span_image]
    intro v _
    let Z : Matrix (Fin n) (Fin n) (ZMod q) := Matrix.of fun a b =>
      if h : (a, b) ≠ (i0, i0) then v (e.symm ⟨(a, b), h⟩) else 0
    let Y : Matrix (Fin n) (Fin n) (ZMod q) := Z - Matrix.single i0 i0 Z.trace
    refine ⟨Y, hspan L hLtr hLne Y ?_, ?_⟩
    · simp [Y, Matrix.trace_sub]
    · funext i
      have hne : ((e i).1.1, (e i).1.2) ≠ (i0, i0) := by simpa using (e i).2
      simp only [π, LinearMap.pi_apply, Matrix.entryLinearMap_apply, Y, Matrix.sub_apply, Z,
        Matrix.of_apply, dif_pos hne]
      rw [Matrix.single_apply, if_neg (by rintro ⟨h1, h2⟩; exact hne (Prod.ext h1.symm h2.symm)),
        sub_zero]
      congr 1
      exact (Equiv.symm_apply_eq e).2 (Subtype.ext rfl)
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent (ZMod q) (π '' S)
  let bb : Module.Basis b (ZMod q) (Fin (n * n - 1) → ZMod q) :=
    Module.Basis.mk hbli (by rw [Subtype.range_coe, hbspan, htop])
  let β : Fin (n * n - 1) ≃ b := (bb.indexEquiv (Pi.basisFun (ZMod q) (Fin (n * n - 1)))).symm
  have hmem : ∀ j, ∃ g ∈ G, ((β j : b) : Fin (n * n - 1) → ZMod q) =
      π ((g : Matrix (Fin n) (Fin n) (ZMod q)) * L *
        ((g⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q))) := fun j => by
    obtain ⟨Z, ⟨g, hg, rfl⟩, hZ⟩ := hbS (β j).2
    exact ⟨g, hg, hZ.symm⟩
  choose g hgG hgβ using hmem
  -- the polynomial map
  let A : Fin (n * n - 1) → ℕ → Matrix (Fin n) (Fin n) (ZMod q) := fun i k =>
    (g i : Matrix (Fin n) (Fin n) (ZMod q)) * N ^ k *
      ((g i)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q))
  let P : Fin (n * n - 1) → Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n - 1)) (ZMod q)) :=
    fun i => Matrix.of fun a b => ∑ k ∈ range n,
      MvPolynomial.C (A i k a b) * Polynomial.aeval (MvPolynomial.X i) (binomPoly q k)
  let Φ := ((List.finRange (n * n - 1)).map P).prod
  let f : Fin (n * n - 1) → MvPolynomial (Fin (n * n - 1)) (ZMod q) := fun i =>
    Φ (e i).1.1 (e i).1.2 -
      MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) (ZMod q)) (e i).1.1 (e i).1.2)
  have hconj : ∀ (i : Fin (n * n - 1)) (c : ℕ → ZMod q), ∑ k ∈ range n, c k • A i k =
      (g i : Matrix (Fin n) (Fin n) (ZMod q)) * (∑ k ∈ range n, c k • N ^ k) *
        ((g i)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) := fun i c => by
    simp only [A, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  -- the values
  let w : (Fin (n * n - 1) → ZMod q) → G := fun t =>
    ((List.finRange (n * n - 1)).map fun i =>
      (⟨g i, hgG i⟩ : G) * u ^ (t i).val * ⟨g i, hgG i⟩⁻¹).prod
  have hval : ∀ t, Φ.map (MvPolynomial.eval t) =
      ((w t : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) := fun t => by
    have h1 : ∀ i, (P i).map (MvPolynomial.eval t) =
        (g i : Matrix (Fin n) (Fin n) (ZMod q)) * U ^ (t i).val *
          ((g i)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) := fun i => by
      have : U ^ (t i).val = ∑ k ∈ range n, (binomPoly q k).eval (t i) • N ^ k := by
        conv_rhs => rw [← ZMod.natCast_zmod_val (t i)]
        rw [sum_binomPoly_smul_pow hN hnq.le, hNdef, sub_add_cancel]
      rw [this, ← hconj]
      ext a b
      simp only [Matrix.map_apply, Matrix.of_apply, P, map_sum, map_mul, MvPolynomial.eval_C, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm]
      congr 1
      rw [← MvPolynomial.aeval_eq_eval (f := t), ← Polynomial.aeval_algHom_apply,
        MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]
    have h2 : ((w t : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) =
        ((List.finRange (n * n - 1)).map fun i => (g i : Matrix (Fin n) (Fin n) (ZMod q)) *
          U ^ (t i).val * ((g i)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q))).prod := by
      change (SpecialLinearGroup.coeMonoidHom.comp G.subtype) (w t) = _
      rw [map_list_prod, List.map_map]
      congr 2
    rw [← RingHom.mapMatrix_apply, map_list_prod, List.map_map, h2]
    congr 2
    funext i
    exact h1 i
  have hev : ∀ t i, MvPolynomial.eval t (f i) =
      π (((w t : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) - 1) i :=
    fun t i => by
      simp only [f, map_sub, MvPolynomial.eval_C, ← hval, π, LinearMap.pi_apply,
        Matrix.entryLinearMap_apply, Matrix.map_apply]
  have hf0 : ∀ i, MvPolynomial.coeff 0 (f i) = 0 := fun i => by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, hev 0 i]
    have : w 0 = 1 := by simp [w]
    simp [this]
  have hlin : ∀ i j, linearPart f i j = π ((g j : Matrix (Fin n) (Fin n) (ZMod q)) * L *
      ((g j)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q))) i := fun i j => by
    let δ : DualNumber (ZMod q) := DualNumber.eps
    let T : Matrix (Fin n) (Fin n) (DualNumber (ZMod q)) := fun a b =>
      TrivSqZeroExt.inl ((1 : Matrix (Fin n) (Fin n) (ZMod q)) a b) +
        TrivSqZeroExt.inr (((g j : Matrix (Fin n) (Fin n) (ZMod q)) * L *
          ((g j)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q))) a b)
    have hA0 : ∀ i, A i 0 = 1 := fun i => by
      simp only [A, pow_zero, mul_one, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
        SpecialLinearGroup.coe_one]
    have hP0 : ∀ i a b, (linearise (ZMod q) j (P i a b)).fst = (1 : Matrix (Fin n) (Fin n) (ZMod q)) a b := by
      intro i a b
      rw [fst_linearise, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      simp only [P, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C]
      rw [sum_eq_single 0]
      · simp [binomPoly, hA0]
      · intro k hk hk0
        rw [← MvPolynomial.aeval_eq_eval (f := (0 : Fin (n * n - 1) → ZMod q)),
          ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval,
          Pi.zero_apply, ← Nat.cast_zero, eval_binomPoly (lt_trans (mem_range.1 hk) hnq),
          Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk0), Nat.cast_zero, mul_zero]
      · intro h
        exact absurd (mem_range.2 (by omega)) h
    have hP1 : ∀ i a b, (linearise (ZMod q) j (P i a b)).snd = if i = j then
        ((g j : Matrix (Fin n) (Fin n) (ZMod q)) * L *
          ((g j)⁻¹ : SpecialLinearGroup (Fin n) (ZMod q))) a b else 0 := by
      intro i a b
      rw [hL, ← hconj, snd_linearise]
      simp only [P, Matrix.of_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_comm]
        congr 1
        induction binomPoly q k using Polynomial.induction_on' with
        | add p r hp hr => simp [map_add, hp, hr]
        | monomial m c =>
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X_pow, Polynomial.coeff_monomial]
          by_cases hm : m = 1
          · subst hm; simp
          · rw [if_neg hm, if_neg, mul_zero]
            intro hc
            exact hm (by simpa using DFunLike.congr_fun hc i)
      · rw [if_neg hij]
        refine sum_eq_zero fun k _ => ?_
        refine mul_eq_zero_of_right _ ?_
        induction binomPoly q k using Polynomial.induction_on' with
        | add p r hp hr => simp [map_add, hp, hr]
        | monomial m c =>
          rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_X_pow, if_neg, mul_zero]
          intro hc
          have := DFunLike.congr_fun hc j
          simp [hij] at this
    have hPhi : (linearise (ZMod q) j).mapMatrix Φ = T := by
      rw [map_list_prod, List.map_map,
        List.prod_map_eq_pow_single j _ fun i hi _ => ?_]
      · rw [List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange j), pow_one]
        refine Matrix.ext fun a b => TrivSqZeroExt.ext ?_ ?_
        · simp [T, hP0]
        · simp [T, hP1]
      · refine Matrix.ext fun a b => TrivSqZeroExt.ext ?_ ?_
        · by_cases h : a = b <;> simp [hP0, h, Matrix.one_apply]
        · by_cases h : a = b <;> simp [hP1, hi, h, Matrix.one_apply]
    have hPhi' := congrArg (fun M => TrivSqZeroExt.snd (M (e i).1.1 (e i).1.2)) hPhi
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, T, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at hPhi'
    simp only [linearPart, f, MvPolynomial.coeff_sub, MvPolynomial.coeff_C, π, LinearMap.pi_apply,
      Matrix.entryLinearMap_apply, ← snd_linearise, hPhi']
    simp [eq_comm (a := (0 : Fin (n * n - 1) →₀ ℕ))]
  have hdet : (linearPart f).det ≠ 0 := by
    have hcols : LinearIndependent (ZMod q) (linearPart f).col := by
      have : (linearPart f).col = fun j => ((β j : b) : Fin (n * n - 1) → ZMod q) := by
        funext j i
        rw [Matrix.col_apply, hlin, hgβ]
      rw [this]
      exact hbli.comp β β.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero
  have hdeg : ∀ i, (f i).totalDegree ≤ (n * n - 1) * n := fun i => by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_list_prod_le (d := n) _ ?_ _ _).trans (by simp)
    intro M hM a b
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hM
    simp only [P, Matrix.of_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Polynomial.aeval_eq_sum_range]
    refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    rw [MvPolynomial.totalDegree_X_pow]
    have := natDegree_binomPoly_le (q := q) k
    have := mem_range.1 hk
    have := mem_range.1 hm
    omega
  have himg := hB (ZMod q) f hdeg hf0 hdet (by rw [ZMod.card]; omega)
  rw [ZMod.card] at himg
  refine himg.trans (Nat.mul_le_mul (le_max_left _ _) ?_)
  rw [Nat.card_eq_fintype_card, ← card_univ (α := G)]
  refine card_le_card_of_surjOn
    (fun x : G => π (((x : SpecialLinearGroup (Fin n) (ZMod q)) :
      Matrix (Fin n) (Fin n) (ZMod q)) - 1)) ?_
  intro y hy
  obtain ⟨t, _, rfl⟩ := mem_image.1 hy
  exact ⟨w t, by simp, funext fun i => (hev t i).symm⟩

/-- **The criterion.** -/
theorem exists_specialLinear_criterion (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℕ, ∀ (q : ℕ) [Fact q.Prime], C < q →
      ∀ G : Subgroup (SpecialLinearGroup (Fin n) (ZMod q)),
        (¬ q ∣ Nat.card G → ∃ F : G →* Matrix (Fin n) (Fin n) ℂ, Function.Injective F) →
        (∀ X : Matrix (Fin n) (Fin n) (ZMod q), X.trace = 0 → X ≠ 0 → ∀ Y, Matrix.trace Y = 0 →
          Y ∈ Submodule.span (ZMod q) {Z | ∃ g ∈ G, Z = (g : Matrix (Fin n) (Fin n) (ZMod q)) *
            X * ((g⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q))}) →
        (∃ s : Finset G, C < s.card ∧ ∀ g ∈ s, ∀ h ∈ s, ∀ c : ZMod q,
          ((g : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) =
            c • ((h : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) →
              g = h) →
        G = ⊤ := by
  obtain ⟨B, hB⟩ := exists_le_mul_card n hn
  obtain ⟨J, hJ⟩ := exists_jordan_bound n
  refine ⟨max (max J (2 * B)) n, fun q _ hCq G hlift hspan hs => ?_⟩
  obtain ⟨s, hs, hsep⟩ := hs
  classical
  by_cases hdvd : q ∣ Nat.card G
  · have hqB : B < q := by omega
    refine eq_top_of_index_lt hn ?_
    have h1 := hB q hqB G hspan hdvd
    have h2 := card_specialLinearGroup_mul_le (n := n) (q := q) (by omega)
    have h3 := G.index_mul_card
    have hD : n * n = (n * n - 1) + 1 := by
      have : 0 < n * n := by positivity
      omega
    rw [hD, pow_succ, ← h3] at h2
    have hG0 : 0 < Nat.card G := Nat.card_pos
    by_contra hge
    push Not at hge
    have h4 : q * (q - 1) * Nat.card G ≤ B * q * Nat.card G := by
      calc q * (q - 1) * Nat.card G ≤ G.index * Nat.card G * (q - 1) := by
            rw [mul_right_comm]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hge)
        _ ≤ q ^ (n * n - 1) * q := h2
        _ ≤ B * Nat.card G * q := Nat.mul_le_mul_right _ h1
        _ = B * q * Nat.card G := mul_right_comm _ _ _
    have h5 := Nat.le_of_mul_le_mul_right h4 hG0
    rw [mul_comm B q] at h5
    have h6 := Nat.le_of_mul_le_mul_left h5 (by omega)
    omega
  · exfalso
    obtain ⟨F, hF⟩ := hlift hdvd
    obtain ⟨K, hKn, hKc, hKJ⟩ := hJ G F hF
    have hnz : (n : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    -- every element of the abelian subgroup is scalar
    have hsc : ∀ a ∈ K, ∃ c : ZMod q,
        ((a : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) = c • 1 := by
      intro a ha
      set M := ((a : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q))
      set c : ZMod q := M.trace * (n : ZMod q)⁻¹
      by_contra hne
      have hX : M - c • 1 ≠ 0 := fun h => hne ⟨c, sub_eq_zero.1 h⟩
      have hXtr : (M - c • 1).trace = 0 := by
        simp [c, Matrix.trace_sub, Matrix.trace_smul, hnz]
      let T : Set (Matrix (Fin n) (Fin n) (ZMod q)) := insert 1
        ((fun b : G => ((b : SpecialLinearGroup (Fin n) (ZMod q)) :
          Matrix (Fin n) (Fin n) (ZMod q))) '' (K : Set G))
      have hT : ∀ x ∈ T, ∀ y ∈ T, Commute x y := by
        rintro x (rfl | ⟨b, hb, rfl⟩) y (rfl | ⟨b', hb', rfl⟩)
        · exact Commute.refl 1
        · exact Commute.one_left _
        · exact Commute.one_right _
        · exact congrArg (fun z : G => ((z : SpecialLinearGroup (Fin n) (ZMod q)) :
            Matrix (Fin n) (Fin n) (ZMod q))) (hKc b hb b' hb')
      have hmem : ∀ Y : Matrix (Fin n) (Fin n) (ZMod q), Y.trace = 0 →
          Y ∈ Submodule.span (ZMod q) T := by
        intro Y hY
        refine Submodule.span_le.2 ?_ (hspan _ hXtr hX Y hY)
        rintro Z ⟨g, hg, rfl⟩
        have hgag := hKn.conj_mem a ha ⟨g, hg⟩
        have e : (g : Matrix (Fin n) (Fin n) (ZMod q)) * (M - c • 1) *
            ((g⁻¹ : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) =
            (((⟨g, hg⟩ * a * ⟨g, hg⟩⁻¹ : G) : SpecialLinearGroup (Fin n) (ZMod q)) :
              Matrix (Fin n) (Fin n) (ZMod q)) - c • 1 := by
          rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
            ← SpecialLinearGroup.coe_mul g g⁻¹, mul_inv_cancel, SpecialLinearGroup.coe_one]
          rfl
        rw [e]
        exact sub_mem (Submodule.subset_span (Or.inr ⟨_, hgag, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      let i0 : Fin n := ⟨0, by omega⟩
      let i1 : Fin n := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1]
      have hx := hmem (Matrix.single i0 i1 1) (by simp [h01])
      have hy := hmem (Matrix.single i1 i0 1) (by simp [h01.symm])
      have hcomm' : ∀ x ∈ Submodule.span (ZMod q) T, ∀ y ∈ Submodule.span (ZMod q) T,
          Commute x y := fun x hx y hy => by
        induction hx using Submodule.span_induction with
        | mem x hx =>
          induction hy using Submodule.span_induction with
          | mem y hy => exact hT x hx y hy
          | zero => exact Commute.zero_right x
          | add y z _ _ h1 h2 => exact h1.add_right h2
          | smul r y _ h1 => exact h1.smul_right r
        | zero => exact Commute.zero_left _
        | add x z _ _ h1 h2 => exact h1.add_left h2
        | smul r x _ h1 => exact h1.smul_left r
      have hcomm := hcomm' _ hx _ hy
      have := congrFun (congrFun hcomm.eq i0) i0
      simp [h01] at this
    have hinj : Set.InjOn (fun x : G => (x : G ⧸ K)) s := by
      intro g hg h hh hgh
      obtain ⟨c, hc⟩ := hsc _ (QuotientGroup.eq.1 hgh)
      refine (hsep h hh g hg c ?_).symm
      have e : ((h : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) =
          ((g : SpecialLinearGroup (Fin n) (ZMod q)) : Matrix (Fin n) (Fin n) (ZMod q)) *
            (((g⁻¹ * h : G) : SpecialLinearGroup (Fin n) (ZMod q)) :
              Matrix (Fin n) (Fin n) (ZMod q)) := by
        rw [← SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, mul_inv_cancel_left]
      rw [e, hc, mul_smul_comm, mul_one]
    have : s.card ≤ K.index := by
      rw [Subgroup.index, Nat.card_eq_fintype_card, ← card_univ (α := G ⧸ K)]
      exact card_le_card_of_injOn _ (fun x _ => mem_univ _) hinj
    omega

end MasbaumReid
