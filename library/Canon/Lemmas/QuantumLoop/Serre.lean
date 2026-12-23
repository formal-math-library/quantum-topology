/-
The Drinfeld–Serre relations from the block criterion.
-/
import Canon.Lemmas.QuantumLoop.Block
import Canon.Lemmas.QuantumLoop.SerreIdentity
import Mathlib.GroupTheory.Perm.Fin

/-!
# The Drinfeld–Serre relations

Operators with the relations `IsDetecting` satisfy the Drinfeld–Serre relation of colours `i`, `j`
when `B i i = v⁻²` and `B i j = v ^ n`: the orders of `n + 1` labels of colour `i` with one of
colour `j` inserted have weights whose signed sum is the Serre identity.

## Main statements

* `QuantumLoop.orderWeight_ofFn`.
* `QuantumLoop.IsDetecting.serre_eq_zero`.
-/

namespace QuantumLoop

open Finset AddMonoidAlgebra QuantumGroup

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The weight of an order given by a tuple is the product over its pairs of places. -/
theorem orderWeight_ofFn {n m : ℕ} (col : Fin n → I) (B : I → I → K) (f : Fin m → Fin n) :
    orderWeight col B (List.ofFn f) = ∏ p, ∏ p' ∈ Ioi p, pairFactor col B (f p) (f p') := by
  induction m with
  | zero => simp [orderWeight]
  | succ m ih =>
    rw [List.ofFn_succ, orderWeight, ih, Fin.prod_univ_succ, Fin.prod_Ioi_zero, List.map_ofFn,
      List.prod_ofFn]
    simp only [Function.comp_apply, Fin.prod_Ioi_succ]

/-- The product of the first places of one tuple and the last places of another. -/
theorem prod_take_mul_prod_drop {M : Type*} [CommMonoid M] {m : ℕ} (f g : Fin m → M) (t : ℕ) :
    ((List.ofFn f).take t).prod * ((List.ofFn g).drop t).prod =
      ∏ p : Fin m, if (p : ℕ) < t then f p else g p := by
  set h := fun p : Fin m => if (p : ℕ) < t then f p else g p
  have h1 : (List.ofFn f).take t = (List.ofFn h).take t :=
    List.ext_getElem (by simp) fun a ha _ => by
      simp only [List.length_take, List.length_ofFn, lt_min_iff] at ha
      simp [h, ha.1]
  have h2 : (List.ofFn g).drop t = (List.ofFn h).drop t :=
    List.ext_getElem (by simp) fun a _ _ => by simp [h, show ¬ t + a < t by omega]
  rw [h1, h2, ← List.prod_append, List.take_append_drop, List.prod_ofFn]

variable [DecidableEq I] {B : I → I → K} {c : I → K} {xp xm : I → ℤ → Module.End K V}
  {φp φm : I → ℕ → Module.End K V} {θ : V →ₗ[K] K}

/-- **The Drinfeld–Serre relation.** -/
theorem IsDetecting.serre_eq_zero (A : IsDetecting B c xp xm φp φm θ) {v : Kˣ} {i j : I} (n : ℕ)
    (hii : B i i = ((v⁻¹ : Kˣ) : K) ^ 2) (hBij : B i j = (v : K) ^ n) (r : Fin (n + 1) → ℤ)
    (l : ℤ) :
    ∑ π : Equiv.Perm (Fin (n + 1)), ∑ t ∈ range (n + 2),
      ((-1 : K) ^ t * qBinomial v (n + 1) t) •
        (((List.ofFn fun p => xm i (r (π p))).take t).prod * xm j l *
          ((List.ofFn fun p => xm i (r (π p))).drop t).prod) = 0 := by
  classical
  let R := AddMonoidAlgebra K (Fin (n + 2) → ℤ)
  let col : Fin (n + 2) → I := Fin.lastCases j fun _ => i
  let e₀ : Fin (n + 2) → ℤ := Fin.lastCases l r
  let u : Fin (n + 2) := Fin.last (n + 1)
  let lab : Equiv.Perm (Fin (n + 1)) → List (Fin (n + 2)) := fun π =>
    List.ofFn fun p => Fin.castSucc (π p)
  let lst : Equiv.Perm (Fin (n + 1)) × Fin (n + 2) → List (Fin (n + 2)) := fun x =>
    (lab x.1).take x.2 ++ u :: (lab x.1).drop x.2
  let co : Equiv.Perm (Fin (n + 1)) × Fin (n + 2) → R := fun x =>
    single e₀ ((-1 : K) ^ (x.2 : ℕ) * qBinomial v (n + 1) x.2)
  have hcolp : ∀ p : Fin (n + 1), col p.castSucc = i := fun p => by simp [col]
  have hcolu : col u = j := by simp [col, u]
  have hlab : ∀ π (t : ℕ), (lab π).take t ++ (lab π).drop t = lab π := fun π t =>
    List.take_append_drop t _
  have hnd : ∀ x, (lst x).Nodup := fun x => by
    rw [List.nodup_middle, List.nodup_cons, hlab]
    refine ⟨fun h => ?_, List.nodup_ofFn.2 fun a b h => x.1.injective (Fin.castSucc_injective _ h)⟩
    obtain ⟨p, hp⟩ := List.mem_ofFn.1 h
    exact Fin.castSucc_ne_last _ hp
  have hset : ∀ x, (lst x).toFinset = univ := fun x => by
    refine eq_univ_of_forall fun a => List.mem_toFinset.2 ?_
    simp only [lst, List.mem_append, List.mem_cons]
    induction a using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast p =>
      have : p.castSucc ∈ lab x.1 := List.mem_ofFn.2 ⟨x.1.symm p, by simp⟩
      rw [← hlab x.1 x.2, List.mem_append] at this
      tauto
  -- the weight of an order
  let v' : Rˣ := Units.map (algebraMap K R).toMonoidHom v
  let y : Fin (n + 1) → R := fun p => varPow p.castSucc 1
  let w : R := varPow u 1
  have hv : ((v' : Rˣ) : R) = algebraMap K R v := rfl
  have hv' : ((v'⁻¹ : Rˣ) : R) = algebraMap K R ((v⁻¹ : Kˣ) : K) := rfl
  have hpair : ∀ π, orderWeight col B (lab π) = ((Equiv.Perm.sign π : ℤ) : R) *
      pairsProduct (((v'⁻¹ : Rˣ) : R) ^ 2) (y ∘ π) := fun π => by
    have hprod : pairsProduct (((v'⁻¹ : Rˣ) : R) ^ 2) (y ∘ π) =
        ∏ p, ∏ p' ∈ Ioi p, (((v'⁻¹ : Rˣ) : R) ^ 2 * y (π p) - y (π p')) := by
      rw [prod_sigma', pairsProduct]
      exact prod_nbij' (fun x => ⟨x.1, x.2⟩) (fun x => (x.1, x.2)) (by simp) (by simp) (by simp)
        (by simp) (fun _ _ => rfl)
    rw [show orderWeight col B (lab π) = _ from orderWeight_ofFn col B _, hprod,
      Equiv.Perm.sign_eq_prod_prod_Ioi, Units.coe_prod, Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [Units.coe_prod, Int.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p' _ => ?_
    rw [pairFactor, hcolp, hcolp, hii, zsmul_eq_mul, Algebra.smul_def, map_pow, hv']
    simp only [Fin.castSucc_lt_castSucc_iff, y]
    congr 1
    split_ifs <;> simp
  have hweight : ∀ π (t : Fin (n + 2)), orderWeight col B (lst (π, t)) =
      ((Equiv.Perm.sign π : ℤ) : R) * (pairsProduct (((v'⁻¹ : Rˣ) : R) ^ 2) (y ∘ π) *
        ((-1) ^ (n + 1 - (t : ℕ)) * ∏ p : Fin (n + 1), if (p : ℕ) < t then
          (v' : R) ^ n * y (π p) - w else (v' : R) ^ n * w - y (π p))) := fun π t => by
    simp only [lst, orderWeight_insert, hlab, hpair, List.map_take, List.map_drop, lab,
      List.map_ofFn, Function.comp_def]
    rw [prod_take_mul_prod_drop, mul_assoc]
    congr 2
    have hcard : (univ.filter fun p : Fin (n + 1) => ¬ (p : ℕ) < t).card = n + 1 - (t : ℕ) := by
      rw [filter_not, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
      congr 1
      have h := card_bij (s := univ.filter fun p : Fin (n + 1) => (p : ℕ) < t) (t := range t)
        (fun p _ => (p : ℕ)) (fun p hp => by simpa using hp)
        (fun p _ q _ e => by simpa [Fin.ext_iff] using e)
        (fun k hk => ⟨⟨k, by have := mem_range.1 hk; omega⟩, by simpa using hk, rfl⟩)
      rw [h, card_range]
    rw [← hcard, ← prod_const, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [pairFactor, pairFactor, hcolp, hcolu, A.B_symm j i, hBij, zsmul_eq_mul, zsmul_eq_mul,
      Algebra.smul_def, Algebra.smul_def, map_pow, ← hv]
    simp only [u, Fin.castSucc_lt_last, not_lt.2 (Fin.le_last _), if_true, if_false, y, w]
    split_ifs <;> simp
  have hcrit : ∑ x, co x * orderWeight col B (lst x) = 0 := by
    have h := sum_sign_serre_eq_zero v' n w y
    have hco : ∀ x, co x = algebraMap K R ((-1 : K) ^ (x.2 : ℕ) * qBinomial v (n + 1) x.2) *
        single e₀ 1 := fun x => by
      simp [co, R, AddMonoidAlgebra.coe_algebraMap, single_mul_single]
    have hterm : ∀ x, co x * orderWeight col B (lst x) = single e₀ 1 * (-1) ^ (n + 1) *
        (((Equiv.Perm.sign x.1 : ℤ) : R) * (pairsProduct (((v'⁻¹ : Rˣ) : R) ^ 2) (y ∘ x.1) *
          (qBinomial v' (n + 1) x.2 * ∏ p : Fin (n + 1), if (p : ℕ) < x.2 then
            (v' : R) ^ n * y (x.1 p) - w else (v' : R) ^ n * w - y (x.1 p)))) := fun x => by
      rw [hco, hweight, show qBinomial v' (n + 1) (x.2 : ℕ) =
        algebraMap K R (qBinomial v (n + 1) x.2) from (map_qBinomial v (algebraMap K R) _ _).symm,
        map_mul, map_pow, map_neg, map_one,
        show (-1 : R) ^ (n + 1) = (-1) ^ (x.2 : ℕ) * (-1) ^ (n + 1 - (x.2 : ℕ)) by
          rw [← pow_add]; congr 1; omega]
      ring
    simp only [Fintype.sum_prod_type, hterm, ← mul_sum]
    rw [sum_congr rfl fun π _ => congrArg _ (congrArg _ (Fin.sum_univ_eq_sum_range
      (fun t => qBinomial v' (n + 1) t * ∏ p : Fin (n + 1), if (p : ℕ) < t then
        (v' : R) ^ n * y (π p) - w else (v' : R) ^ n * w - y (π p)) (n + 2)))]
    rw [h, mul_zero]
  have hblock := A.blockSum_eq_zero col univ_nonempty lst hnd hset co hcrit
  rw [Fintype.sum_prod_type] at hblock
  refine (sum_congr rfl fun π _ => ?_).trans hblock
  rw [← Fin.sum_univ_eq_sum_range (fun t => ((-1 : K) ^ t * qBinomial v (n + 1) t) •
    (((List.ofFn fun p => xm i (r (π p))).take t).prod * xm j l *
      ((List.ofFn fun p => xm i (r (π p))).drop t).prod)) (n + 2)]
  refine sum_congr rfl fun t _ => ?_
  simp [co, lst, lab, blockMap_single, modeProduct, List.map_take, List.map_drop, List.map_ofFn,
    Function.comp_def, col, e₀, u, mul_assoc]

end QuantumLoop
