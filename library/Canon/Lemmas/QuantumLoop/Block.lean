/-
Combinations of products of lowering currents that kill a detecting module.
-/
import Canon.Lemmas.QuantumLoop.Relations
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.TakeWhile
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# The block criterion

Let operators `xp i a`, `xm i a`, `φp i m`, `φm i m` satisfy the commutator and exchange relations
of a quantum loop algebra on a space whose vectors are detected by a linear form after strings of
the `xp`, the form vanishing on the images of the `xm`.  A combination `∑ c σ` of orders `σ` of a
set of coloured labels, with Laurent polynomial coefficients read as mode shifts, then kills the
space as soon as `∑ c σ W σ = 0`, where `W σ` is the product of `± (B z a - z b)` over the pairs
`a` before `b`: taking a label out by `xp` turns the identity into the same identity for fewer
labels, the expansions at zero and infinity both cancelling a unit of Laurent series.

The quadratic and Serre relations are polynomial identities of this kind.

## Main statement

* `QuantumLoop.IsDetecting.blockSum_eq_zero`.
-/

namespace QuantumLoop

open Finset AddMonoidAlgebra

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The mode `k` of a series of operators indexed by natural numbers and running in the direction
`δ`: `φ (δ k)` for `δ k ≥ 0`, and `0` otherwise. -/
def oneSided (δ : ℤ) (φ : ℕ → Module.End K V) (k : ℤ) : Module.End K V :=
  if 0 ≤ δ * k then φ (δ * k).toNat else 0

/-- A string of raising modes, the head of the list applied last. -/
def raisingString (xp : I → ℤ → Module.End K V) (s : List (I × ℤ)) : Module.End K V :=
  (s.map fun x => xp x.1 x.2).prod

/-- The relations and the detection that the block criterion needs. -/
structure IsDetecting [DecidableEq I] (B : I → I → K) (c : I → K) (xp xm : I → ℤ → Module.End K V)
    (φp φm : I → ℕ → Module.End K V) (θ : V →ₗ[K] K) : Prop where
  B_symm : ∀ i j, B i j = B j i
  B_ne_zero : ∀ i j, B i j ≠ 0
  commutator : ∀ i j a b, xp i a * xm j b - xm j b * xp i a =
    if i = j then c i • (oneSided 1 (φp i) (a + b) - oneSided (-1) (φm i) (a + b)) else 0
  plus_move : ∀ i j m l, φp i m * xm j l =
    ∑ e ∈ range (m + 1), shiftCoeff (B i j) e • (xm j (l + e) * φp i (m - e))
  minus_move : ∀ i j m l, φm i m * xm j l =
    ∑ e ∈ range (m + 1), shiftCoeff (B i j)⁻¹ e • (xm j (l - e) * φm i (m - e))
  θ_xm : ∀ j l y, θ (xm j l y) = 0
  detect : ∀ y, (∀ s, θ (raisingString xp s y) = 0) → y = 0

section Labels

variable {n : ℕ} (col : Fin n → I) (B : I → I → K)

/-- The variable of a label, to an integral power. -/
noncomputable def varPow (a : Fin n) (k : ℤ) : AddMonoidAlgebra K (Fin n → ℤ) :=
  single (Pi.single a k) 1

/-- The factor of an ordered pair of labels. -/
noncomputable def pairFactor (a b : Fin n) : AddMonoidAlgebra K (Fin n → ℤ) :=
  (if a < b then 1 else -1 : ℤ) •
    (B (col a) (col b) • varPow a 1 - varPow b 1)

/-- The product of the factors of the ordered pairs of a list of labels. -/
noncomputable def orderWeight : List (Fin n) → AddMonoidAlgebra K (Fin n → ℤ)
  | [] => 1
  | a :: l => (l.map (pairFactor col B a)).prod * orderWeight l

/-- Taking one label out of an order. -/
theorem orderWeight_insert (bef aft : List (Fin n)) (u : Fin n) :
    orderWeight col B (bef ++ u :: aft) =
      orderWeight col B (bef ++ aft) * ((bef.map fun b => pairFactor col B b u).prod *
        (aft.map (pairFactor col B u)).prod) := by
  induction bef with
  | nil => simp [orderWeight, mul_comm]
  | cons a bef ih =>
    simp only [List.cons_append, orderWeight, ih, List.map_append, List.map_cons,
      List.prod_append, List.prod_cons]
    ring

/-- The Laurent polynomials that do not involve the label `s`. -/
def freeAt (s : Fin n) : Subalgebra K (AddMonoidAlgebra K (Fin n → ℤ)) where
  carrier := {P | ∀ e ∈ P.coeff.support, e s = 0}
  zero_mem' := by simp
  one_mem' e he := by
    classical
    have := support_coeff_one_subset he
    simp_all
  add_mem' {P Q} hP hQ e he := by
    classical
    rcases Finset.mem_union.1 (Finsupp.support_add (by simpa using he)) with h | h
    exacts [hP e h, hQ e h]
  mul_mem' {P Q} hP hQ e he := by
    classical
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset P Q he)
    simp [hP x hx, hQ y hy]
  algebraMap_mem' r e he := by
    classical
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, coeff_single] at he
    simp_all [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]

omit col B in
/-- A power of another variable does not involve `s`. -/
theorem varPow_mem_freeAt {a s : Fin n} (h : a ≠ s) (k : ℤ) :
    varPow (K := K) a k ∈ freeAt s := fun e he => by
  classical
  rw [varPow, coeff_single] at he
  simp [Finset.mem_singleton.1 (Finsupp.support_single_subset he), h.symm]

/-- The weight of an order does not involve a label outside it. -/
theorem orderWeight_mem_freeAt {l : List (Fin n)} {s : Fin n} (h : s ∉ l) :
    orderWeight col B l ∈ freeAt s := by
  induction l with
  | nil => exact one_mem _
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    refine mul_mem (Subalgebra.list_prod_mem _ fun x hx => ?_) (ih h.2)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    have hbs : b ≠ s := fun he => h.2 (he ▸ hb)
    exact zsmul_mem (sub_mem (Subalgebra.smul_mem _ (varPow_mem_freeAt (Ne.symm h.1) 1) _)
      (varPow_mem_freeAt hbs 1)) _

/-- Expanding in one variable: `z u ↦ v^(-δ)`, Laurent series in `v` over the other variables. -/
noncomputable def expandAt (δ : ℤ) (u : Fin n) :
    AddMonoidAlgebra K (Fin n → ℤ) →+* LaurentSeries (AddMonoidAlgebra K (Fin n → ℤ)) :=
  AddMonoidAlgebra.liftNCRingHom (HahnSeries.C.comp (algebraMap K _))
    { toFun := fun e =>
        HahnSeries.single (-δ * e.toAdd u) (single (Function.update e.toAdd u 0) 1)
      map_one' := by
        rw [toAdd_one, show Function.update (0 : Fin n → ℤ) u 0 = 0 from
          Function.update_eq_self u 0, Pi.zero_apply, mul_zero, ← one_def]
        exact HahnSeries.single_zero_one
      map_mul' := fun e f => by
        rw [HahnSeries.single_mul_single, single_mul_single, mul_one]
        congr 1
        · simp [mul_add]
        · congr 1
          ext a
          rcases eq_or_ne a u with rfl | h <;> simp [*] }
    fun _ _ => Commute.all _ _

omit col B in
/-- The expansion of a monomial. -/
theorem expandAt_single (δ : ℤ) (u : Fin n) (e : Fin n → ℤ) (r : K) :
    expandAt δ u (single e r) =
      HahnSeries.single (-δ * e u) (single (Function.update e u 0) r) := by
  simp [expandAt, liftNCRingHom, HahnSeries.C_apply, HahnSeries.single_mul_single,
    AddMonoidAlgebra.coe_algebraMap, single_mul_single]

omit col B in
/-- Polynomials without `z u` expand to constants. -/
theorem expandAt_of_mem_freeAt (δ : ℤ) {u : Fin n} {P : AddMonoidAlgebra K (Fin n → ℤ)}
    (hP : P ∈ freeAt u) : expandAt δ u P = HahnSeries.C P := by
  classical
  have hsum : P = ∑ e ∈ P.coeff.support, single e (P.coeff e) := by
    conv_lhs => rw [← sum_coeff_single P]
    rfl
  rw [hsum, map_sum, map_sum]
  refine sum_congr rfl fun e he => ?_
  rw [expandAt_single, hP e he, mul_zero, HahnSeries.C_apply,
    show Function.update e u 0 = e by rw [← hP e he, Function.update_eq_self]]

/-- The series `t + (t² - 1) ∑ t^(e-1) Z^e v^e` of the passage through the label `s`. -/
noncomputable def passSeries (δ : ℤ) (t : K) (s : Fin n) :
    PowerSeries (AddMonoidAlgebra K (Fin n → ℤ)) :=
  .mk fun e => shiftCoeff t e • varPow s (δ * e)

omit col B in
/-- The passage series is `(t - Z v) / (1 - t Z v)`. -/
theorem passSeries_mul (δ : ℤ) (t : K) (s : Fin n) :
    passSeries δ t s * (1 - PowerSeries.C (t • varPow s δ) * PowerSeries.X) =
      PowerSeries.C (algebraMap K _ t) - PowerSeries.C (varPow s δ) * PowerSeries.X := by
  ext1 e
  rcases e with _ | e
  · simp [passSeries, shiftCoeff, mul_sub, varPow, one_def, Algebra.algebraMap_eq_smul_one]
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, map_sub, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C,
    if_neg e.succ_ne_zero, zero_sub, passSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_C]
  have hpow : varPow (K := K) s (δ * e) * varPow s δ = varPow s (δ * (e + 1 : ℕ)) := by
    rw [varPow, varPow, varPow, single_mul_single, mul_one, ← Pi.single_add]
    congr 2
    push_cast
    ring
  rw [mul_smul_comm, smul_mul_assoc, hpow, smul_smul]
  rcases e with _ | e
  · simp only [shiftCoeff, if_true]
    rw [← sub_smul, show ((t ^ 2 - 1) * t ^ 0 - t * t) = (-1 : K) by ring, neg_one_smul]
    simp
  · simp only [shiftCoeff, if_neg (Nat.succ_ne_zero e), neg_zero]
    rw [← sub_smul, show (t ^ 2 - 1) * t ^ (e + 1) - t * ((t ^ 2 - 1) * t ^ e) = 0 by ring,
      zero_smul]

/-- The product of the passage series along a list. -/
noncomputable def passProduct (δ : ℤ) (t : Fin n → K) (l : List (Fin n)) :
    PowerSeries (AddMonoidAlgebra K (Fin n → ℤ)) :=
  (l.map fun s => passSeries δ (t s) s).prod

omit col B in
/-- The coefficients of a passage product do not involve the labels outside the list. -/
theorem coeff_passProduct_mem_freeAt (δ : ℤ) (t : Fin n → K) {l : List (Fin n)} {s : Fin n}
    (h : s ∉ l) (j : ℕ) : PowerSeries.coeff j (passProduct δ t l) ∈ freeAt s := by
  induction l generalizing j with
  | nil =>
    rw [passProduct, List.map_nil, List.prod_nil, PowerSeries.coeff_one]
    split_ifs <;> simp
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [passProduct, List.map_cons, List.prod_cons, PowerSeries.coeff_mul]
    refine sum_mem fun x _ => mul_mem ?_ (ih h.2 x.2)
    rw [passSeries, PowerSeries.coeff_mk]
    exact Subalgebra.smul_mem _ (varPow_mem_freeAt (Ne.symm h.1) _) _

end Labels

section Blocks

variable {n : ℕ} (col : Fin n → I)

/-- The product of the modes of a list of labels with the exponents `e`. -/
def modeProduct (xm : I → ℤ → Module.End K V) (l : List (Fin n)) (e : Fin n → ℤ) :
    Module.End K V :=
  (l.map fun s => xm (col s) (e s)).prod

/-- An order of labels with Laurent polynomial mode shifts, as an operator. -/
noncomputable def blockMap (xm : I → ℤ → Module.End K V) (l : List (Fin n)) :
    AddMonoidAlgebra K (Fin n → ℤ) →ₗ[K] Module.End K V :=
  Finsupp.linearCombination K (modeProduct col xm l) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

variable {xm : I → ℤ → Module.End K V}

/-- An order on a monomial. -/
theorem blockMap_single (l : List (Fin n)) (e : Fin n → ℤ) (r : K) :
    blockMap col xm l (single e r) = r • modeProduct col xm l e := by
  simp [blockMap]

/-- An order only sees the exponents of its labels. -/
theorem blockMap_mul_single {l : List (Fin n)} {e f : Fin n → ℤ} (h : ∀ s ∈ l, e s = f s)
    (P : AddMonoidAlgebra K (Fin n → ℤ)) :
    blockMap col xm l (P * single e 1) = blockMap col xm l (P * single f 1) := by
  induction P using AddMonoidAlgebra.induction_on with
  | of g =>
    simp only [of_apply, toAdd_ofAdd, single_mul_single, blockMap_single, modeProduct]
    refine congrArg _ (congrArg List.prod (List.map_congr_left fun s hs => ?_))
    rw [Pi.add_apply, Pi.add_apply, h s hs]
  | add P Q hP hQ => simp only [add_mul, map_add, hP, hQ]
  | smul r P hP => simp only [smul_mul_assoc, map_smul, hP]

/-- Labels outside the coefficients come out of an order. -/
theorem blockMap_append {bef aft : List (Fin n)} {P : AddMonoidAlgebra K (Fin n → ℤ)}
    (hP : ∀ s ∈ bef, P ∈ freeAt s) (e : Fin n → ℤ) :
    blockMap col xm (bef ++ aft) (P * single e 1) =
      modeProduct col xm bef e * blockMap col xm aft (P * single e 1) := by
  classical
  have hsum : P * single e 1 = ∑ f ∈ P.coeff.support, single (f + e) (P.coeff f) := by
    conv_lhs => rw [← sum_coeff_single P, Finsupp.sum, Finset.sum_mul]
    simp [single_mul_single]
  rw [hsum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [blockMap_single, blockMap_single, mul_smul_comm, modeProduct, List.map_append,
    List.prod_append]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun s hs => by simp [hP s hs f hf])

/-- Moving a Cartan mode to the right through an order. -/
theorem move_modeProduct (δ : ℤ) (t : I → K) (φ : ℕ → Module.End K V)
    (hmove : ∀ j m l, φ m * xm j l =
      ∑ e ∈ range (m + 1), shiftCoeff (t j) e • (xm j (l + δ * e) * φ (m - e)))
    {l : List (Fin n)} (hl : l.Nodup) (e : Fin n → ℤ) (m : ℕ) :
    φ m * modeProduct col xm l e = ∑ j ∈ range (m + 1), blockMap col xm l
      (PowerSeries.coeff j (passProduct δ (fun s => t (col s)) l) * single e 1) * φ (m - j) := by
  induction l generalizing e m with
  | nil =>
    rw [sum_range_succ' _ m, sum_eq_zero fun j _ => ?_, zero_add]
    · simp [passProduct, modeProduct, blockMap_single]
    · simp [passProduct, PowerSeries.coeff_one]
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    set G := passProduct δ (fun s => t (col s)) l
    rw [modeProduct, List.map_cons, List.prod_cons, ← mul_assoc, hmove, sum_mul]
    simp only [smul_mul_assoc, mul_assoc, ← modeProduct.eq_1, ih hl.2, mul_sum, smul_sum]
    have key : ∀ x y : ℕ, blockMap col xm (s :: l)
        (PowerSeries.coeff x (passSeries δ (t (col s)) s) * PowerSeries.coeff y G * single e 1) =
        shiftCoeff (t (col s)) x •
          (xm (col s) (e s + δ * x) * blockMap col xm l (PowerSeries.coeff y G * single e 1)) := by
      intro x y
      rw [passSeries, PowerSeries.coeff_mk, smul_mul_assoc, smul_mul_assoc, map_smul,
        mul_comm (varPow s _), mul_assoc, varPow, single_mul_single, one_mul]
      rw [← List.singleton_append, blockMap_append col fun a ha => by
        rw [List.mem_singleton] at ha
        exact ha ▸ coeff_passProduct_mem_freeAt δ _ hl.1 y]
      congr 2
      · simp [modeProduct, add_comm]
      · refine blockMap_mul_single col (fun a ha => ?_) _
        simp [show a ≠ s from fun he => hl.1 (he ▸ ha)]
    calc ∑ x ∈ range (m + 1), ∑ y ∈ range (m - x + 1), shiftCoeff (t (col s)) x •
          (xm (col s) (e s + δ * x) *
            (blockMap col xm l (PowerSeries.coeff y G * single e 1) * φ (m - x - y)))
        = ∑ x ∈ range (m + 1), ∑ y ∈ range (m + 1 - x), blockMap col xm (s :: l)
            (PowerSeries.coeff x (passSeries δ (t (col s)) s) * PowerSeries.coeff y G *
              single e 1) * φ (m - (x + y)) := by
          refine sum_congr rfl fun x hx => ?_
          rw [mem_range] at hx
          rw [show m - x + 1 = m + 1 - x by omega]
          refine sum_congr rfl fun y _ => ?_
          rw [key, smul_mul_assoc, mul_assoc, Nat.sub_sub]
      _ = ∑ j ∈ range (m + 1), blockMap col xm (s :: l)
            (PowerSeries.coeff j (passProduct δ (fun s => t (col s)) (s :: l)) * single e 1) *
              φ (m - j) := by
          rw [← sum_range_diag_flip (m + 1) fun x y => blockMap col xm (s :: l)
            (PowerSeries.coeff x (passSeries δ (t (col s)) s) * PowerSeries.coeff y G *
              single e 1) * φ (m - (x + y))]
          refine sum_congr rfl fun j _ => ?_
          rw [passProduct, List.map_cons, List.prod_cons, PowerSeries.coeff_mul, sum_mul, map_sum,
            sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine sum_congr rfl fun x hx => ?_
          rw [mem_range] at hx
          rw [show x + (j - x) = j by omega]
          rfl

/-- The coefficient left after taking the label `u` out of an order, for the Cartan mode `n'`. -/
noncomputable def takenOut (δ : ℤ) (t : I → K) (u : Fin n) (aft : List (Fin n)) (a : ℤ) (n' : ℕ) :
    AddMonoidAlgebra K (Fin n → ℤ) →ₗ[K] AddMonoidAlgebra K (Fin n → ℤ) where
  toFun P := (expandAt δ u P *
    HahnSeries.ofPowerSeries ℤ _ (passProduct δ (fun s => t (col s)) aft)).coeff (δ * a - n')
  map_add' P Q := by simp [add_mul]
  map_smul' r P := by
    rw [RingHom.id_apply, Algebra.smul_def, map_mul,
      expandAt_of_mem_freeAt δ (Subalgebra.algebraMap_mem (freeAt u) r), HahnSeries.C_apply,
      mul_assoc, HahnSeries.coeff_single_zero_mul, ← Algebra.smul_def]

/-- One side of the commutator pushed through the part of an order after the label taken out. -/
theorem oneSided_mul_modeProduct (δ : ℤ) (t : I → K) (φ : ℕ → Module.End K V)
    (hmove : ∀ j m l, φ m * xm j l =
      ∑ e ∈ range (m + 1), shiftCoeff (t j) e • (xm j (l + δ * e) * φ (m - e)))
    {bef aft : List (Fin n)} {u : Fin n} (hl : (bef ++ u :: aft).Nodup) (e : Fin n → ℤ) (a : ℤ)
    {N : ℕ} (hN : δ * (a + e u) < N) :
    modeProduct col xm bef e * (oneSided δ φ (a + e u) * modeProduct col xm aft e) =
      ∑ n' ∈ range N, blockMap col xm (bef ++ aft) (takenOut col δ t u aft a n' (single e 1)) *
        φ n' := by
  classical
  have hd : ∀ s ∈ bef ++ aft, s ≠ u := fun s hs hsu => by
    rw [List.nodup_middle, List.nodup_cons] at hl
    exact hl.1 (hsu ▸ hs)
  have haft : aft.Nodup := (List.nodup_append.1 hl).2.1.of_cons
  have hdisj : ∀ s ∈ bef, s ∉ aft := fun s hs hs' =>
    (List.nodup_append.1 hl).2.2 s hs s (List.mem_cons_of_mem _ hs') rfl
  have hterm : ∀ n' : ℕ, takenOut col δ t u aft a n' (single e 1) =
      if 0 ≤ δ * (a + e u) - n' then PowerSeries.coeff (δ * (a + e u) - n').toNat
        (passProduct δ (fun s => t (col s)) aft) * single (Function.update e u 0) 1 else 0 := by
    intro n'
    change (expandAt δ u _ * _).coeff _ = _
    rw [expandAt_single, show δ * a - n' = (δ * (a + e u) - n') + -δ * e u by ring,
      HahnSeries.coeff_single_mul_add]
    split_ifs with h
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h
      rw [hj, HahnSeries.ofPowerSeries_apply_coeff, mul_comm]
      simp
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range, mul_zero]
      rintro ⟨j, hj⟩
      exact h (hj ▸ Int.natCast_nonneg j)
  by_cases hm : 0 ≤ δ * (a + e u)
  · obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le hm
    rw [hm'] at hN hterm
    have hmN : m < N := by omega
    rw [oneSided, if_pos hm, hm', Int.toNat_natCast, move_modeProduct col δ t φ hmove haft,
      mul_sum, ← sum_subset (range_subset_range.2 (show m + 1 ≤ N by omega)),
      ← sum_range_reflect _ (m + 1)]
    · refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [hterm, if_pos (by omega), show ((m : ℤ) - j).toNat = m - j by omega,
        show m - (m + 1 - 1 - j) = j by omega, show m + 1 - 1 - j = m - j by omega, ← mul_assoc]
      congr 1
      rw [blockMap_mul_single col (l := bef ++ aft) (e := Function.update e u 0) (f := e)
        fun s hs => Function.update_of_ne (hd s hs) _ _]
      rw [blockMap_append col fun s hs => coeff_passProduct_mem_freeAt δ _ (hdisj s hs) _]
    · intro n' _ hn'
      rw [mem_range, not_lt] at hn'
      rw [hterm, if_neg (by omega), map_zero, zero_mul]
  · rw [oneSided, if_neg hm, zero_mul, mul_zero]
    refine (sum_eq_zero fun n' _ => ?_).symm
    rw [hterm, if_neg (by omega), map_zero, zero_mul]

variable (B : I → I → K)

/-- **The criterion survives taking a label out.** -/
theorem takenOut_crit {ι : Type*} [Fintype ι] (lst : ι → List (Fin n))
    (c : ι → AddMonoidAlgebra K (Fin n → ℤ)) (δ : ℤ) (t : I → K) {u : Fin n}
    (hB : ∀ i j, B i j = B j i)
    (hδ : δ = 1 ∧ t = B (col u) ∨ δ = -1 ∧ t = fun j => (B (col u) j)⁻¹)
    (hB0 : ∀ i j, B i j ≠ 0) {S : Finset (Fin n)} (bef aft : ι → List (Fin n))
    (hlst : ∀ i, lst i = bef i ++ u :: aft i) (hnd : ∀ i, (lst i).Nodup)
    (hS : ∀ i, (bef i ++ aft i).toFinset = S) (hcrit : ∑ i, c i * orderWeight col B (lst i) = 0)
    (a : ℤ) (n' : ℕ) :
    ∑ i, takenOut col δ t u (aft i) a n' (c i) * orderWeight col B (bef i ++ aft i) = 0 := by
  classical
  let R := AddMonoidAlgebra K (Fin n → ℤ)
  let ser := HahnSeries.ofPowerSeries ℤ R
  let unitPart : Fin n → LaurentSeries R := fun s =>
    1 - ser (PowerSeries.C (t (col s) • varPow s δ) * PowerSeries.X)
  let monPart : Fin n → LaurentSeries R := fun s => if δ = 1 then HahnSeries.single (-1) 1
    else HahnSeries.C (-(B (col u) (col s) • varPow s 1))
  let sign : Fin n → LaurentSeries R := fun s => if u < s then 1 else -1
  have hex : ∀ s, s ≠ u → expandAt δ u (varPow s 1) = HahnSeries.C (varPow (K := K) s 1) :=
    fun s hs => expandAt_of_mem_freeAt δ (varPow_mem_freeAt hs 1)
  have hexu : expandAt δ u (varPow u 1) = HahnSeries.single (-δ) (1 : R) := by
    rw [varPow, expandAt_single, Pi.single_eq_same, mul_one, Pi.single, Function.update_idem,
      show Function.update (0 : Fin n → ℤ) u 0 = 0 from Function.update_eq_self u 0, ← one_def]
  have hexs : ∀ (r : K) (P : R), expandAt δ u (r • P) = HahnSeries.C (algebraMap K R r) *
      expandAt δ u P := fun r P => by
    rw [Algebra.smul_def, map_mul,
      expandAt_of_mem_freeAt δ (Subalgebra.algebraMap_mem (freeAt u) r)]
  have hser : ∀ (P : R), ser (PowerSeries.C P * PowerSeries.X) = HahnSeries.single 1 P := fun P => by
    simp [ser, HahnSeries.C_apply, HahnSeries.single_mul_single]
  -- the factors of the pairs with `u`
  let β : Fin n → R := fun s => algebraMap K R (B (col u) (col s))
  let β' : Fin n → R := fun s => algebraMap K R (B (col u) (col s))⁻¹
  have hβ : ∀ s, β s * β' s = 1 := fun s => by
    rw [← map_mul, mul_inv_cancel₀ (hB0 _ _), map_one]
  have hZ : ∀ s : Fin n, varPow (K := K) s 1 * varPow s (-1) = 1 := fun s => by
    rw [varPow, varPow, single_mul_single, mul_one, ← Pi.single_add, add_neg_cancel,
      Pi.single_zero, ← one_def]
  have hC : ∀ (r : R) (k : ℤ) (r' : R),
      HahnSeries.C r * HahnSeries.single k r' = HahnSeries.single k (r * r') := fun r k r' => by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
  have h1 : ∀ r : R, (HahnSeries.single (-1) (1 : R) : LaurentSeries R) * HahnSeries.single 1 r =
      HahnSeries.C r := fun r => by
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.C_apply]
  have hsmul : ∀ (r : K) (P : R), expandAt δ u (r • P) =
      HahnSeries.C (algebraMap K R r) * expandAt δ u P := hexs
  have haftF : ∀ s, s ≠ u → expandAt δ u (pairFactor col B u s) = sign s * monPart s *
      (ser (passSeries δ (t (col s)) s) * unitPart s) := by
    intro s hs
    have hpm : ser (passSeries δ (t (col s)) s) * unitPart s =
        HahnSeries.C (algebraMap K R (t (col s))) - HahnSeries.single 1 (varPow s δ) := by
      rw [show unitPart s = ser (1 - PowerSeries.C (t (col s) • varPow s δ) * PowerSeries.X) by
        simp [unitPart], ← map_mul, passSeries_mul, map_sub, hser, HahnSeries.ofPowerSeries_C]
    rw [hpm, pairFactor, map_zsmul, map_sub, hsmul, hexu, hex s hs, zsmul_eq_mul, mul_assoc]
    congr 1
    · by_cases h : u < s <;> simp [sign, h]
    rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [monPart, if_true]
      rw [mul_sub, h1, mul_comm]
    · simp only [monPart, show ((-1 : ℤ) = 1) = False by simp, if_false, neg_neg]
      rw [map_neg]
      have e1 : HahnSeries.C (B (col u) (col s) • varPow (K := K) s 1) * HahnSeries.C (β' s) =
          HahnSeries.C (Γ := ℤ) (varPow s 1) := by
        rw [← map_mul, Algebra.smul_def, mul_right_comm, hβ, one_mul]
      have e2 : HahnSeries.C (B (col u) (col s) • varPow (K := K) s 1) *
          HahnSeries.single (1 : ℤ) (varPow s (-1)) =
            HahnSeries.C (β s) * HahnSeries.single 1 1 := by
        rw [hC, hC, Algebra.smul_def, mul_assoc, hZ]
      linear_combination e1 - e2
  have hbefF : ∀ s, s ≠ u → expandAt δ u (pairFactor col B s u) = sign s * monPart s *
      unitPart s := by
    intro s hs
    have hu' : unitPart s = 1 - HahnSeries.single 1 (t (col s) • varPow s δ) := by
      simp [unitPart, hser]
    rw [hu', pairFactor, map_zsmul, map_sub, hsmul, hexu, hex s hs, hB (col s) (col u),
      mul_assoc, ← neg_sub (HahnSeries.single (-δ) (1 : R) : LaurentSeries R), smul_neg,
      ← neg_smul, zsmul_eq_mul]
    congr 1
    · by_cases h : u < s
      · simp [sign, h, not_lt.2 h.le]
      · simp [sign, h, lt_of_le_of_ne (not_lt.1 h) hs]
    rcases hδ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [monPart, if_true]
      rw [mul_sub, mul_one, h1, Algebra.smul_def, map_mul]
    · simp only [monPart, show ((-1 : ℤ) = 1) = False by simp, if_false, neg_neg]
      rw [map_neg]
      have e1 : HahnSeries.C (B (col u) (col s) • varPow (K := K) s 1) *
          HahnSeries.single (1 : ℤ) ((B (col u) (col s))⁻¹ • varPow s (-1)) =
            HahnSeries.single 1 (1 : R) := by
        rw [hC, Algebra.smul_def, Algebra.smul_def, mul_mul_mul_comm, hZ, mul_one, hβ]
      have e2 : HahnSeries.C (B (col u) (col s) • varPow (K := K) s 1) =
          HahnSeries.C (β s) * HahnSeries.C (Γ := ℤ) (varPow s 1) := by
        rw [← map_mul, Algebra.smul_def]
      linear_combination e2 - e1
  -- every factor that the orders share is a unit
  have hunit : IsUnit (∏ s ∈ S, sign s * monPart s * unitPart s) := by
    refine IsUnit.prod_iff.2 fun s _ => (IsUnit.mul ?_ ?_).mul ?_
    · simp only [sign]
      split_ifs
      exacts [isUnit_one, (isUnit_one (M := LaurentSeries R)).neg]
    · rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact IsUnit.of_mul_eq_one (HahnSeries.single 1 1) (by simp [monPart])
      · refine IsUnit.of_mul_eq_one (HahnSeries.C (-(β' s * varPow s (-1)))) ?_
        simp only [monPart, show ((-1 : ℤ) = 1) = False by simp, if_false]
        rw [← map_mul, neg_mul_neg, Algebra.smul_def, mul_mul_mul_comm, hZ, mul_one, hβ, map_one]
    · rw [show unitPart s = ser (1 - PowerSeries.C (t (col s) • varPow s δ) * PowerSeries.X) by
        simp [unitPart]]
      exact (PowerSeries.isUnit_iff_constantCoeff.2 (by simp)).map ser
  have hterm : ∀ i, expandAt δ u (c i) *
      ser (passProduct δ (fun s => t (col s)) (aft i)) *
        HahnSeries.C (orderWeight col B (bef i ++ aft i)) *
      ∏ s ∈ S, sign s * monPart s * unitPart s =
        expandAt δ u (c i * orderWeight col B (lst i)) := by
    intro i
    have hd : (bef i ++ aft i).Nodup ∧ u ∉ bef i ++ aft i := by
      have h := hnd i
      rw [hlst, List.nodup_middle, List.nodup_cons] at h
      exact ⟨h.2, h.1⟩
    have hne : ∀ s ∈ bef i ++ aft i, s ≠ u := fun s hs he => hd.2 (he ▸ hs)
    have hb : (bef i).map (expandAt δ u ∘ fun b => pairFactor col B b u) =
        (bef i).map fun s => sign s * monPart s * unitPart s :=
      List.map_congr_left fun s hs => hbefF s (hne s (List.mem_append_left _ hs))
    have ha : (aft i).map (expandAt δ u ∘ pairFactor col B u) =
        (aft i).map fun s => sign s * monPart s *
          (ser (passSeries δ (t (col s)) s) * unitPart s) :=
      List.map_congr_left fun s hs => haftF s (hne s (List.mem_append_right _ hs))
    rw [hlst, orderWeight_insert, map_mul, map_mul, map_mul,
      expandAt_of_mem_freeAt δ (orderWeight_mem_freeAt col B hd.2), ← hS i,
      List.prod_toFinset _ hd.1, map_list_prod, map_list_prod, List.map_map, List.map_map, hb, ha,
      List.map_append, List.prod_append, passProduct, map_list_prod, List.map_map]
    simp only [List.prod_map_mul, Function.comp_def]
    ring
  have hzero : ∑ i, expandAt δ u (c i) * ser (passProduct δ (fun s => t (col s)) (aft i)) *
      HahnSeries.C (orderWeight col B (bef i ++ aft i)) = 0 := by
    refine (IsUnit.mul_left_eq_zero hunit).1 ?_
    rw [sum_mul, sum_congr rfl fun i _ => hterm i, ← map_sum, hcrit, map_zero]
  have h := congrArg (fun F : LaurentSeries R => F.coeff (δ * a - n')) hzero
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero]
  rfl

end Blocks

namespace IsDetecting

variable [DecidableEq I] {B : I → I → K} {c : I → K} {xp xm : I → ℤ → Module.End K V}
  {φp φm : I → ℕ → Module.End K V} {θ : V →ₗ[K] K}
  (A : IsDetecting B c xp xm φp φm θ) {n : ℕ} (col : Fin n → I)
include A

/-- A raising mode through the modes of an order. -/
theorem commutator_modeProduct (p : I) (a : ℤ) {l : List (Fin n)} (hl : l.Nodup)
    (e : Fin n → ℤ) :
    xp p a * modeProduct col xm l e - modeProduct col xm l e * xp p a =
      ∑ u ∈ l.toFinset, if p = col u then
        c p • (modeProduct col xm (l.takeWhile (· ≠ u)) e *
          ((oneSided 1 (φp p) (a + e u) - oneSided (-1) (φm p) (a + e u)) *
            modeProduct col xm (l.dropWhile (· ≠ u)).tail e)) else 0 := by
  induction l with
  | nil => simp [modeProduct]
  | cons s l ih =>
    rw [List.nodup_cons] at hl
    have hsplit : xp p a * modeProduct col xm (s :: l) e - modeProduct col xm (s :: l) e * xp p a =
        (xp p a * xm (col s) (e s) - xm (col s) (e s) * xp p a) * modeProduct col xm l e +
          xm (col s) (e s) *
            (xp p a * modeProduct col xm l e - modeProduct col xm l e * xp p a) := by
      simp only [modeProduct, List.map_cons, List.prod_cons]
      noncomm_ring
    rw [hsplit, A.commutator, ih hl.2, List.toFinset_cons,
      sum_insert (by simpa using hl.1), mul_sum]
    congr 1
    · split_ifs <;> simp [modeProduct]
    · refine sum_congr rfl fun u hu => ?_
      have hsu : s ≠ u := fun h => hl.1 (by simpa [h] using hu)
      split_ifs <;> simp [modeProduct, hsu, mul_assoc]

/-- **Block criterion.**  A family of orders of the nonempty label set `S`, with coefficients whose
sum weighted by `orderWeight` vanishes, acts as zero. -/
theorem blockSum_eq_zero {ι : Type*} [Fintype ι] {S : Finset (Fin n)} (hS : S.Nonempty)
    (lst : ι → List (Fin n)) (hnd : ∀ i, (lst i).Nodup) (hset : ∀ i, (lst i).toFinset = S)
    (co : ι → AddMonoidAlgebra K (Fin n → ℤ))
    (hcrit : ∑ i, co i * orderWeight col B (lst i) = 0) :
    ∑ i, blockMap col xm (lst i) (co i) = 0 := by
  classical
  induction hk : S.card using Nat.strong_induction_on generalizing S lst co with
  | _ k ih =>
  subst hk
  -- without labels the criterion says that the coefficients cancel
  have ih' : ∀ u ∈ S, ∀ (lst' : ι → List (Fin n)), (∀ i, (lst' i).Nodup) →
      (∀ i, (lst' i).toFinset = S.erase u) → ∀ co' : ι → AddMonoidAlgebra K (Fin n → ℤ),
      ∑ i, co' i * orderWeight col B (lst' i) = 0 →
        ∑ i, blockMap col xm (lst' i) (co' i) = 0 := by
    intro u hu lst' h1 h2 co' h3
    rcases (S.erase u).eq_empty_or_nonempty with he | he
    · have hnil : ∀ i, lst' i = [] := fun i => by
        have := h2 i
        rw [he, List.toFinset_eq_empty_iff] at this
        exact this
      simp only [hnil, orderWeight, mul_one] at h3 ⊢
      rw [← map_sum, h3, map_zero]
    · exact ih _ (card_erase_lt_of_mem hu) he lst' h1 h2 co' h3 rfl
  set E := ∑ i, blockMap col xm (lst i) (co i) with hE
  suffices hcomm : ∀ p a, xp p a * E = E * xp p a by
    refine LinearMap.ext fun y => A.detect _ fun s => ?_
    induction s using List.reverseRecOn generalizing y with
    | nil =>
      obtain ⟨u, hu⟩ := hS
      rw [raisingString, List.map_nil, List.prod_nil, Module.End.one_apply, hE,
        LinearMap.sum_apply, map_sum]
      refine sum_eq_zero fun i _ => ?_
      obtain ⟨s, l, hl⟩ : ∃ s l, lst i = s :: l := List.exists_cons_of_ne_nil fun h => by
        have := hset i
        rw [h, List.toFinset_nil] at this
        exact absurd hu (this ▸ notMem_empty u)
      induction co i using AddMonoidAlgebra.induction_on with
      | of g => simp [hl, of_apply, blockMap_single, modeProduct, A.θ_xm]
      | add P Q hP hQ => simp [hP, hQ]
      | smul r P hP => simp [hP]
    | append_singleton s x ih2 =>
      rw [raisingString, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Module.End.mul_apply, ← Module.End.mul_apply (xp x.1 x.2), hcomm,
        Module.End.mul_apply]
      exact ih2 _
  intro p a
  rw [← sub_eq_zero, hE, mul_sum, sum_mul, ← sum_sub_distrib]
  set bef : Fin n → ι → List (Fin n) := fun u i => (lst i).takeWhile (· ≠ u)
  set aft : Fin n → ι → List (Fin n) := fun u i => ((lst i).dropWhile (· ≠ u)).tail
  have hsplit : ∀ u ∈ S, ∀ i, lst i = bef u i ++ u :: aft u i := by
    intro u hu i
    rw [← hset i, List.mem_toFinset] at hu
    conv_lhs => rw [← List.takeWhile_append_dropWhile (p := (· ≠ u)) (l := lst i)]
    congr 1
    have hne : (lst i).dropWhile (· ≠ u) ≠ [] := fun h => by
      have := List.dropWhile_eq_nil_iff.1 h u hu
      simp at this
    conv_lhs => rw [← List.cons_head_tail hne]
    have := List.head_dropWhile_not (fun x => decide (x ≠ u)) (w := hne)
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at this
    simp [this, aft]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ u i, ∀ e ∈ (co i).coeff.support,
      (1 : ℤ) * (a + e u) < N ∧ (-1 : ℤ) * (a + e u) < N := by
    obtain ⟨N, hN⟩ := (((univ : Finset (Fin n)) ×ˢ (univ : Finset ι).biUnion
      fun i => (co i).coeff.support).image fun x => (a + x.2 x.1).natAbs).exists_nat_subset_range
    exact ⟨N, fun u i e he => by
      have : (a + e u).natAbs < N :=
        mem_range.1 (hN (mem_image.2 ⟨(u, e), by simp; exact ⟨i, by simpa using he⟩, rfl⟩))
      omega⟩
  calc ∑ i, (xp p a * blockMap col xm (lst i) (co i) - blockMap col xm (lst i) (co i) * xp p a)
      = ∑ i, ∑ u ∈ S, (if p = col u then c p •
          ∑ n' ∈ range N, (blockMap col xm (bef u i ++ aft u i)
              (takenOut col 1 (B p) u (aft u i) a n' (co i)) * φp p n' -
            blockMap col xm (bef u i ++ aft u i)
              (takenOut col (-1) (fun j => (B p j)⁻¹) u (aft u i) a n' (co i)) * φm p n')
          else 0) := by
        refine sum_congr rfl fun i _ => ?_
        have hsum : co i = ∑ e ∈ (co i).coeff.support, (co i).coeff e • single e 1 := by
          conv_lhs => rw [← sum_coeff_single (co i)]
          simp [Finsupp.sum, smul_single]
        rw [hsum]
        simp only [map_sum, map_smul, blockMap_single, one_smul, mul_sum, sum_mul, smul_sum,
          mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub,
          A.commutator_modeProduct col p a (hnd i), hset i]
        rw [sum_comm]
        refine sum_congr rfl fun u hu => ?_
        split_ifs with hp
        · have hl : (bef u i ++ u :: aft u i).Nodup := hsplit u hu i ▸ hnd i
          rw [sum_comm]
          refine sum_congr rfl fun e he => ?_
          rw [sub_mul, mul_sub,
            oneSided_mul_modeProduct col 1 (B p) (φp p) (fun j m l => by
              rw [A.plus_move]; simp) hl e a (hN u i e he).1,
            oneSided_mul_modeProduct col (-1) (fun j => (B p j)⁻¹) (φm p) (fun j m l => by
              rw [A.minus_move]; simp [sub_eq_add_neg]) hl e a (hN u i e he).2]
          simp only [← sum_sub_distrib, smul_sum, smul_comm ((co i).coeff e)]
        · simp
    _ = 0 := by
        rw [sum_comm]
        refine sum_eq_zero fun u hu => ?_
        split_ifs with hp
        · have hnd' : ∀ i, (bef u i ++ aft u i).Nodup ∧ (bef u i ++ aft u i).toFinset = S.erase u :=
            fun i => by
              have h := hnd i
              rw [hsplit u hu i, List.nodup_middle, List.nodup_cons] at h
              refine ⟨h.2, ?_⟩
              ext s
              rw [← hset i, hsplit u hu i]
              simp only [List.toFinset_append, List.toFinset_cons, mem_union, mem_insert,
                List.mem_toFinset, mem_erase, List.mem_append, not_or] at h ⊢
              grind
          rw [← smul_sum, sum_comm]
          refine smul_eq_zero_of_right _ (sum_eq_zero fun n' _ => ?_)
          rw [sum_sub_distrib, ← sum_mul, ← sum_mul]
          have hc := fun (δ : ℤ) (t : I → K) (hδ : δ = 1 ∧ t = B (col u) ∨
              δ = -1 ∧ t = fun j => (B (col u) j)⁻¹) =>
            ih' u hu _ (fun i => (hnd' i).1) (fun i => (hnd' i).2) _
              (takenOut_crit col B lst co δ t A.B_symm hδ A.B_ne_zero _ _
                (hsplit u hu) hnd (fun i => (hnd' i).2) hcrit a n')
          rw [hc 1 (B p) (Or.inl ⟨rfl, by rw [hp]⟩),
            hc (-1) (fun j => (B p j)⁻¹) (Or.inr ⟨rfl, by rw [hp]⟩), zero_mul, zero_mul, sub_zero]
        · simp

end IsDetecting

end QuantumLoop
