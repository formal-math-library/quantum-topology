/-
Growth of the x-orders of the summands of the 3D index.
-/
import Canon.Lemmas.ThreeDIndex.Farkas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# When the orders of the summands of the 3D index tend to infinity

The incidence data of an ideal triangulation is a function `E : ι → κ → Fin 3 → ℤ`, the number of
edges of type `t` of the tetrahedron `j` in the edge class `i`.  For edge weights `k` the three
arguments of the tetrahedron `j` are `edgeSum E k j t`, shifted by the turning numbers `w j t` of
the peripheral curve.  The order in `x = q^(1/2)` of the summand is then `summandOrder E w k`.

`HasObstruction E` says that there are integer edge weights with which, for some choice of one
type in each tetrahedron, the two other values agree and are at most the chosen one, somewhere
less, and `2 ∑ k` is at most the sum of the smaller values.  Its negation is equivalent to the
existence of an index structure, and to properness of the order modulo the weights that change no
difference of two arguments.
-/

namespace ThreeDIndex

variable {ι κ : Type*} [Fintype ι]

/-- The value of the edge weights `k` on the pair of edges of type `t` of the tetrahedron `j`. -/
def edgeSum (E : ι → κ → Fin 3 → ℤ) (k : ι → ℤ) (j : κ) (t : Fin 3) : ℤ :=
  ∑ i, k i * E i j t

/-- The sum of the pairwise products of the three arguments less their minimum `μ`, less `μ`:
the order in `q^(1/2)` of the symmetrised tetrahedron index at these arguments. -/
def argsOrder (v : Fin 3 → ℤ) : ℤ :=
  let μ := min (v 0) (min (v 1) (v 2))
  (v 0 - μ) * (v 1 - μ) + (v 1 - μ) * (v 2 - μ) + (v 2 - μ) * (v 0 - μ) - μ

/-- The order in `q^(1/2)` of the summand with edge weights `k` and turning numbers `w`. -/
def summandOrder [Fintype κ] (E : ι → κ → Fin 3 → ℤ) (w : κ → Fin 3 → ℤ) (k : ι → ℤ) : ℤ :=
  2 * ∑ i, k i + ∑ j, argsOrder (fun t => edgeSum E k j t + w j t)

/-- The integer dual solution that obstructs an index structure. -/
def HasObstruction [Fintype κ] (E : ι → κ → Fin 3 → ℤ) : Prop :=
  ∃ (k : ι → ℤ) (Q : κ → Fin 3) (ω : κ → ℤ),
    (∀ j t, t ≠ Q j → edgeSum E k j t = ω j) ∧ (∀ j, ω j ≤ edgeSum E k j (Q j)) ∧
      (∃ j, ω j < edgeSum E k j (Q j)) ∧ 2 * ∑ i, k i ≤ ∑ j, ω j

/-- Edge values are additive in the weights. -/
theorem edgeSum_add (E : ι → κ → Fin 3 → ℤ) (k l : ι → ℤ) (j : κ) (t : Fin 3) :
    edgeSum E (k + l) j t = edgeSum E k j t + edgeSum E l j t := by
  simp [edgeSum, add_mul, Finset.sum_add_distrib]

/-- Edge values are homogeneous in the weights. -/
theorem edgeSum_smul (E : ι → κ → Fin 3 → ℤ) (c : ℤ) (k : ι → ℤ) (j : κ) (t : Fin 3) :
    edgeSum E (c • k) j t = c * edgeSum E k j t := by
  simp [edgeSum, Finset.mul_sum, mul_assoc]

/-- If two arguments are equal and at most the third, the order is the negative of their common
value. -/
theorem argsOrder_eq_neg_of_two_eq (v : Fin 3 → ℤ) (Q : Fin 3) (ω : ℤ)
    (h : ∀ t, t ≠ Q → v t = ω) (hQ : ω ≤ v Q) : argsOrder v = -ω := by
  fin_cases Q <;>
    simp_all [argsOrder, Fin.forall_fin_succ]

variable [Fintype κ]

/-- With an obstruction the orders at turning numbers zero stay at most `0` along an infinite set
of edge weights whose differences of arguments are distinct. -/
theorem exists_bounded_family_of_hasObstruction {E : ι → κ → Fin 3 → ℤ} (h : HasObstruction E) :
    ∃ k : ℕ → ι → ℤ, (∀ n, summandOrder E 0 (k n) ≤ 0) ∧
      Function.Injective fun n j t => edgeSum E (k n) j t - edgeSum E (k n) j 0 := by
  obtain ⟨k, Q, ω, hω, hQ, ⟨j₀, hj₀⟩, hsum⟩ := h
  refine ⟨fun n => (n : ℤ) • k, fun n => ?_, fun m n hmn => ?_⟩
  · have hj (j : κ) : argsOrder (fun t => edgeSum E ((n : ℤ) • k) j t + (0 : κ → Fin 3 → ℤ) j t) =
        -((n : ℤ) * ω j) := by
      refine argsOrder_eq_neg_of_two_eq _ (Q j) _ (fun t ht => ?_) ?_
      · simp only [edgeSum_smul, Pi.zero_apply, add_zero, hω j t ht]
      · simp only [edgeSum_smul, Pi.zero_apply, add_zero]
        exact mul_le_mul_of_nonneg_left (hQ j) (Int.natCast_nonneg n)
    simp only [summandOrder, hj, Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    nlinarith [Int.natCast_nonneg n]
  · obtain ⟨t, ht⟩ : ∃ t, t ≠ Q j₀ := exists_ne _
    have h1 := congrFun (congrFun hmn j₀) (Q j₀)
    have h2 := congrFun (congrFun hmn j₀) t
    simp only [edgeSum_smul, hω j₀ t ht] at h1 h2
    have : ((m : ℤ) - n) * (edgeSum E k j₀ (Q j₀) - ω j₀) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h <;> omega

/-- A rational dual solution has a positive integer multiple that is integral. -/
theorem exists_pos_mul_intCast (z : ι → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = n * z i := by
  refine ⟨∏ i, (z i).den, Finset.prod_pos fun i _ => (z i).pos, fun i =>
    (z i).num * (((∏ l, (z l).den) / (z i).den : ℕ) : ℤ), fun i => ?_⟩
  obtain ⟨d, hd⟩ : (z i).den ∣ ∏ l, (z l).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  simp only [hd, Nat.mul_div_cancel_left _ (z i).pos]
  push_cast
  linear_combination (d : ℚ) * (Rat.mul_den_eq_num (z i)).symm

/-- Without an obstruction, for every choice of one type in each tetrahedron some generalised
angle structure, in units of `π`, is positive at the chosen types.  The hypothesis `hker` is the
relation between edge weights that change no difference of arguments and their total. -/
theorem exists_angles_pos {E : ι → κ → Fin 3 → ℤ}
    (hker : ∀ k : ι → ℤ, (∀ j t, edgeSum E k j t = edgeSum E k j 0) →
      2 * ∑ i, k i = ∑ j, edgeSum E k j 0)
    (h : ¬HasObstruction E) (Q : κ → Fin 3) :
    ∃ α : κ → Fin 3 → ℚ, (∀ j, ∑ t, α j t = 1) ∧ (∀ i, ∑ j, ∑ t, (E i j t : ℚ) * α j t = 2) ∧
      ∀ j, 0 < α j (Q j) := by
  classical
  let col (p : κ × Fin 3) : (ι → ℚ) × (κ → ℚ) := (fun i => E i p.1 p.2, Pi.single p.1 1)
  let b : (ι → ℚ) × (κ → ℚ) := (fun _ => 2, fun _ => 1)
  let gen : (κ × Fin 3) ⊕ (κ × Fin 3) ⊕ Unit → (ι → ℚ) × (κ → ℚ) :=
    Sum.elim col (Sum.elim (fun p => if p.2 = Q p.1 then 0 else -col p) fun _ => -b)
  rcases mem_cone_or_exists_neg (K := ℚ) Finset.univ gen (b - ∑ j, col (j, Q j)) with
    ⟨c, hc, hv⟩ | ⟨φ, hφ, hφv⟩
  · let s : ℚ := 1 + c (.inr (.inr ()))
    have hs : 0 < s := by linarith [hc (.inr (.inr ())) (Finset.mem_univ _)]
    let x (j : κ) (t : Fin 3) : ℚ :=
      c (.inl (j, t)) + if t = Q j then 1 else -c (.inr (.inl (j, t)))
    have key : ∑ j, ∑ t, x j t • col (j, t) = s • b := by
      have hx (j : κ) : ∑ t, x j t • col (j, t) =
          ∑ t, c (.inl (j, t)) • col (j, t) + col (j, Q j) +
            ∑ t, c (.inr (.inl (j, t))) • (if t = Q j then 0 else -col (j, t)) := by
        rw [show col (j, Q j) = ∑ t, (if t = Q j then col (j, t) else 0) by simp,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : t = Q j <;> simp [x, ht, add_smul]
      simp only [Fintype.sum_sum_type, gen, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
        Finset.univ_unique, Finset.sum_singleton] at hv
      simp only [hx, Finset.sum_add_distrib, s, add_smul, one_smul]
      linear_combination (norm := module) hv
    refine ⟨fun j t => x j t / s, fun j => ?_, fun i => ?_, fun j => ?_⟩
    · have := congrFun (congrArg Prod.snd key) j
      simp only [Prod.snd_sum, Finset.sum_apply, col, b, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero] at this
      rw [Finset.sum_comm] at this
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      rw [← Finset.sum_div, this, div_self hs.ne']
    · have := congrFun (congrArg Prod.fst key) i
      simp only [Prod.fst_sum, Finset.sum_apply, col, b, Prod.smul_fst, Pi.smul_apply,
        smul_eq_mul] at this
      rw [← mul_div_cancel_left₀ (2 : ℚ) hs.ne', ← this, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by ring
    · exact div_pos (by simp [x]; linarith [hc (.inl (j, Q j)) (Finset.mem_univ _)]) hs
  · exfalso
    apply h
    let z (i : ι) : ℚ := φ (Pi.single i 1, 0)
    let w (j : κ) : ℚ := φ (0, Pi.single j 1)
    have hφ_apply (f : ι → ℚ) (g : κ → ℚ) : φ (f, g) = ∑ i, f i * z i + ∑ j, g j * w j := by
      conv_lhs => rw [show (f, g) = ((f, 0) : (ι → ℚ) × (κ → ℚ)) + (0, g) by simp,
        pi_eq_sum_univ' f, pi_eq_sum_univ' g]
      simp only [map_add, z, w]
      congr 1
      · rw [show ((∑ i, f i • Pi.single i 1, 0) : (ι → ℚ) × (κ → ℚ)) =
          ∑ i, f i • (Pi.single i 1, 0) by
            ext <;> simp [Prod.fst_sum, Prod.snd_sum], map_sum]
        simp only [map_smul, smul_eq_mul]
      · rw [show ((0, ∑ j, g j • Pi.single j 1) : (ι → ℚ) × (κ → ℚ)) =
          ∑ j, g j • (0, Pi.single j 1) by
            ext <;> simp [Prod.fst_sum, Prod.snd_sum], map_sum]
        simp only [map_smul, smul_eq_mul]
    obtain ⟨n, hn, k, hk⟩ := exists_pos_mul_intCast z
    have hL (j : κ) (t : Fin 3) :
        (edgeSum E k j t : ℚ) = n * (φ (col (j, t)) - w j) := by
      simp only [col, hφ_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, add_sub_cancel_right, Finset.mul_sum]
      simp only [edgeSum, Int.cast_sum, Int.cast_mul, hk]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hn' : (0 : ℚ) < n := Nat.cast_pos.2 hn
    have hle (j : κ) (t : Fin 3) : 0 ≤ φ (col (j, t)) := by
      simpa [gen] using hφ (.inl (j, t)) (Finset.mem_univ _)
    have heq (j : κ) (t : Fin 3) (ht : t ≠ Q j) : φ (col (j, t)) = 0 := by
      have := hφ (.inr (.inl (j, t))) (Finset.mem_univ _)
      simp only [gen, Sum.elim_inr, Sum.elim_inl, ht, if_false, map_neg] at this
      linarith [hle j t]
    have hb : φ b ≤ 0 := by simpa [gen] using hφ (.inr (.inr ())) (Finset.mem_univ _)
    rw [map_sub, map_sum] at hφv
    choose other hother using fun j => exists_ne (Q j)
    have hw (j : κ) : (edgeSum E k j (other j) : ℚ) = -(n * w j) := by
      rw [hL, heq j _ (hother j)]; ring
    have hsum : (2 * ∑ i, k i - ∑ j, edgeSum E k j (other j) : ℚ) = n * φ b := by
      simp only [b, hφ_apply, one_mul, hw, Int.cast_sum, hk,
        Finset.sum_neg_distrib, Finset.mul_sum, sub_neg_eq_add, mul_add]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨k, Q, fun j => edgeSum E k j (other j), fun j t ht => ?_, fun j => ?_, ?_, ?_⟩
    · exact_mod_cast show (edgeSum E k j t : ℚ) = edgeSum E k j (other j) by
        rw [hw, hL, heq j t ht]; ring
    · exact_mod_cast show (edgeSum E k j (other j) : ℚ) ≤ edgeSum E k j (Q j) by
        rw [hw, hL]; nlinarith [hle j (Q j)]
    · by_contra! hge
      have h0 (j : κ) : φ (col (j, Q j)) = 0 := by
        refine le_antisymm ?_ (hle j _)
        have : (edgeSum E k j (Q j) : ℚ) ≤ edgeSum E k j (other j) := by exact_mod_cast hge j
        rw [hw, hL] at this
        nlinarith
      have hzero (j : κ) (t : Fin 3) : edgeSum E k j t = edgeSum E k j (other j) := by
        have : φ (col (j, t)) = 0 := if ht : t = Q j then ht ▸ h0 j else heq j t ht
        exact_mod_cast show (edgeSum E k j t : ℚ) = edgeSum E k j (other j) by
          rw [hw, hL, this]; ring
      have := hker k fun j t => (hzero j t).trans (hzero j 0).symm
      rw [Finset.sum_congr rfl fun j _ => hzero j 0] at this
      simp only [h0, Finset.sum_const_zero, sub_zero] at hφv
      have hz : (n : ℚ) * φ b = 0 := by
        rw [← hsum, sub_eq_zero]; exact_mod_cast this
      nlinarith
    · have : (2 * ∑ i, k i - ∑ j, edgeSum E k j (other j) : ℚ) ≤ 0 := by
        rw [hsum]; exact mul_nonpos_of_nonneg_of_nonpos hn'.le hb
      exact sub_nonpos.1 (by exact_mod_cast this)

omit [Fintype ι] [Fintype κ] in
/-- The order of one tetrahedron, weighted by angles positive at its largest argument, grows at
least linearly in the spread of the arguments. -/
theorem argsOrder_add_angles_ge (α : Fin 3 → ℚ) (hα : ∑ t, α t = 1) (v : Fin 3 → ℤ) (Q : Fin 3)
    (hQ : ∀ t, v t ≤ v Q) :
    α Q * ((v Q : ℚ) - (min (v 0) (min (v 1) (v 2)) : ℤ)) - ∑ t, α t ^ 2 ≤
      argsOrder v + ∑ t, α t * v t := by
  have key (a b p r : ℚ) (hb : 0 ≤ b) (hab : b ≤ a) :
      p * a - r ^ 2 ≤ a * b + p * a + r * b := by
    rcases le_or_gt 0 (a + r) with h | h
    · nlinarith [mul_nonneg hb h]
    · nlinarith [mul_nonneg (hb.trans hab) hb]
  have key' (x y z p r s : ℚ) (hy : 0 ≤ y) (hz : 0 ≤ z) (hyx : y ≤ x) (hzx : z ≤ x)
      (h : x = 0 ∨ y = 0 ∨ z = 0) :
      p * x - (p ^ 2 + r ^ 2 + s ^ 2) ≤ x * y + y * z + z * x + p * x + r * y + s * z := by
    rcases h with rfl | rfl | rfl
    · obtain rfl : y = 0 := le_antisymm hyx hy
      obtain rfl : z = 0 := le_antisymm hzx hz
      nlinarith
    · nlinarith [key x z p s hz hzx]
    · nlinarith [key x y p r hy hyx]
  simp only [Fin.sum_univ_three] at hα ⊢
  have e : α 0 * v 0 + α 1 * v 1 + α 2 * v 2 =
      α 0 * ((v 0 : ℚ) - (min (v 0) (min (v 1) (v 2)) : ℤ)) +
      α 1 * ((v 1 : ℚ) - (min (v 0) (min (v 1) (v 2)) : ℤ)) +
      α 2 * ((v 2 : ℚ) - (min (v 0) (min (v 1) (v 2)) : ℤ)) +
      (min (v 0) (min (v 1) (v 2)) : ℤ) := by
    linear_combination ((min (v 0) (min (v 1) (v 2)) : ℤ) : ℚ) * hα
  rw [e]
  simp only [argsOrder, Int.cast_sub, Int.cast_add, Int.cast_mul]
  set m : ℤ := min (v 0) (min (v 1) (v 2)) with hm
  set a : ℚ := (v 0 : ℚ) - (m : ℚ) with ha'
  set b : ℚ := (v 1 : ℚ) - (m : ℚ) with hb'
  set c : ℚ := (v 2 : ℚ) - (m : ℚ) with hc'
  have hz : a = 0 ∨ b = 0 ∨ c = 0 := by
    have : m = v 0 ∨ m = v 1 ∨ m = v 2 := by omega
    rcases this with h | h | h <;> simp [ha', hb', hc', h]
  have hnn : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha', hb', hc', hm]
  obtain ⟨ha, hb, hc⟩ := hnn
  have hmax (t : Fin 3) : (v t : ℚ) - (m : ℚ) ≤ (v Q : ℚ) - (m : ℚ) :=
    sub_le_sub_right (by exact_mod_cast hQ t) _
  have h0 := hmax 0
  have h1 := hmax 1
  have h2 := hmax 2
  fin_cases Q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 h1 h2 ⊢ <;>
    simp only [← ha', ← hb', ← hc'] at h0 h1 h2 ⊢
  · linarith [key' a b c (α 0) (α 1) (α 2) hb hc h1 h2 hz]
  · linarith [key' b a c (α 1) (α 0) (α 2) ha hc h0 h2 (by tauto)]
  · linarith [key' c b a (α 2) (α 1) (α 0) hb ha h1 h0 (by tauto)]

/-- Without an obstruction the orders tend to infinity: for all turning numbers and every bound,
the differences of arguments of the edge weights with order at most the bound form a finite
set. -/
theorem finite_differences_of_summandOrder_le {E : ι → κ → Fin 3 → ℤ}
    (hker : ∀ k : ι → ℤ, (∀ j t, edgeSum E k j t = edgeSum E k j 0) →
      2 * ∑ i, k i = ∑ j, edgeSum E k j 0)
    (h : ¬HasObstruction E) (w : κ → Fin 3 → ℤ) (D : ℤ) :
    ((fun k j t => edgeSum E k j t - edgeSum E k j 0) ''
      {k | summandOrder E w k ≤ D}).Finite := by
  classical
  choose α hα1 hα2 hα0 using exists_angles_pos hker h
  let C (Q : κ → Fin 3) : ℚ := D + ∑ j, (∑ t, α Q j t * w j t + ∑ t, α Q j t ^ 2)
  let B (Q : κ → Fin 3) (j : κ) : ℤ := ⌈C Q / α Q j (Q j)⌉
  let R (Q : κ → Fin 3) : Set (κ → Fin 3 → ℤ) :=
    Set.pi Set.univ fun j => Set.pi Set.univ fun t =>
      Set.Icc (-B Q j - (w j t - w j 0)) (B Q j - (w j t - w j 0))
  refine (Set.finite_iUnion fun Q => (Set.Finite.pi fun j => Set.Finite.pi fun t =>
    Set.finite_Icc _ _ : (R Q).Finite)).subset ?_
  rintro _ ⟨k, hk, rfl⟩
  let v (j : κ) (t : Fin 3) : ℤ := edgeSum E k j t + w j t
  choose Q hQ using fun j => Finite.exists_max (v j)
  let u (j : κ) : ℚ := (v j (Q j) : ℚ) - (min (v j 0) (min (v j 1) (v j 2)) : ℤ)
  have htotal : ∑ j, α Q j (Q j) * u j ≤ C Q := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      argsOrder_add_angles_ge (α Q j) (hα1 Q j) (v j) (Q j) (hQ j)
    have h2 : 2 * ∑ i, (k i : ℚ) = ∑ j, ∑ t, α Q j t * (edgeSum E k j t : ℚ) := by
      rw [Finset.mul_sum]
      simp only [edgeSum, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hα2 Q i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
    have h3 : ((summandOrder E w k : ℤ) : ℚ) ≤ D := Int.cast_le.2 hk
    simp only [summandOrder, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, h2] at h3
    have h4 (j : κ) : ∑ t, α Q j t * (v j t : ℚ) =
        ∑ t, α Q j t * (edgeSum E k j t : ℚ) + ∑ t, α Q j t * w j t := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by simp [v]; ring
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h4] at h1
    simp only [C, u, Finset.sum_add_distrib]
    simp only [v] at h1 ⊢
    push_cast at h1 h3 ⊢
    linarith
  have hu (j : κ) : 0 ≤ u j := by
    simp only [u, sub_nonneg, Int.cast_le]
    exact (min_le_left _ _).trans (hQ j 0)
  refine Set.mem_iUnion.2 ⟨Q, fun j _ t _ => ?_⟩
  have hj : u j ≤ (B Q j : ℤ) := by
    refine le_trans ?_ (Int.le_ceil _)
    rw [le_div_iff₀ (hα0 Q j), mul_comm]
    exact (Finset.single_le_sum (fun i _ => mul_nonneg (hα0 Q i).le (hu i))
      (Finset.mem_univ j)).trans htotal
  have hj' : v j (Q j) - min (v j 0) (min (v j 1) (v j 2)) ≤ B Q j := by
    rw [← Int.cast_le (R := ℚ), Int.cast_sub]; exact hj
  have hlo : min (v j 0) (min (v j 1) (v j 2)) ≤ v j t ∧
      min (v j 0) (min (v j 1) (v j 2)) ≤ v j 0 := by
    refine ⟨?_, min_le_left _ _⟩
    fin_cases t <;> simp
  have := hQ j t
  have := hQ j 0
  simp only [v] at *
  simp only [Set.mem_Icc]
  omega

/-- The order is proper modulo the weights that change no difference of arguments, at every turning
vector, exactly when there is no obstruction. -/
theorem forall_finite_differences_iff {E : ι → κ → Fin 3 → ℤ}
    (hker : ∀ k : ι → ℤ, (∀ j t, edgeSum E k j t = edgeSum E k j 0) →
      2 * ∑ i, k i = ∑ j, edgeSum E k j 0) :
    (∀ w D, ((fun k j t => edgeSum E k j t - edgeSum E k j 0) ''
      {k | summandOrder E w k ≤ D}).Finite) ↔ ¬HasObstruction E := by
  refine ⟨fun h hobs => ?_, fun h w D => finite_differences_of_summandOrder_le hker h w D⟩
  obtain ⟨k, hk, hinj⟩ := exists_bounded_family_of_hasObstruction hobs
  refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) (h 0 0)
  exact ⟨k n, hk n, rfl⟩

end ThreeDIndex
