import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Sparse bipartite graphs with Hall's property on small sets

By counting triples of permutations of `n` points we show that, for `r ≤ n ≤ 6 r`, some bipartite
graph from `n` left to `r` right vertices has right degrees at most `18`, a matching that covers
the right side, and at least `|X|` neighbours for every left set `X` of at most `n / 50000`
vertices. This is the combinatorial input to the sparse witness of generic product expansion.

## Main results

* `Quantum.NLTS.exists_sparse_hall`: the graph.
-/

open Finset
open scoped Nat

namespace Quantum.NLTS

/-- At most `(|Z|) ^ x * (n - x)!` permutations of `n` points map a given set of `x` points into a
given set `Z`. -/
theorem card_perm_mapsTo_le {n : ℕ} (X Z : Finset (Fin n)) :
    #({π | ∀ a ∈ X, π a ∈ Z} : Finset (Equiv.Perm (Fin n))) ≤ Z.card ^ X.card * (n - X.card)! := by
  classical
  set P : Finset (Equiv.Perm (Fin n)) := {π | ∀ a ∈ X, π a ∈ Z} with hP
  let f : Equiv.Perm (Fin n) → (X → Fin n) := fun π a => π a
  have hfib : ∀ g ∈ P.image f, #{π ∈ P | f π = g} ≤ (n - X.card)! := by
    intro g hg
    obtain ⟨π₀, -, rfl⟩ := mem_image.1 hg
    let e := Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin n => a ∉ X)
    have hcard :
        Fintype.card {σ : Equiv.Perm (Fin n) // ∀ a, ¬a ∉ X → σ a = a} = (n - X.card)! := by
      rw [← Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_coe]
    rw [← hcard, ← Finset.card_univ]
    refine card_le_card_of_injOn
      (fun π => if h : f π = f π₀ then
        ⟨π₀⁻¹ * π, fun a ha => by
          have h' := congrFun h ⟨a, not_not.1 ha⟩
          simp only [f] at h'
          rw [Equiv.Perm.mul_apply, h', Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
        else ⟨1, fun a _ => rfl⟩) (fun π _ => mem_univ _) ?_
    intro π hπ π' hπ' h
    simp only [coe_filter, Set.mem_ofPred_eq] at hπ hπ'
    simp only [dif_pos hπ.2, dif_pos hπ'.2, Subtype.mk.injEq] at h
    exact mul_left_cancel h
  calc P.card ≤ (n - X.card)! * #(P.image f) := card_le_mul_card_image _ _ hfib
    _ ≤ (n - X.card)! * #(Fintype.piFinset fun _ : X => Z) := by
        gcongr
        intro g hg
        obtain ⟨π, hπ, rfl⟩ := mem_image.1 hg
        rw [Fintype.mem_piFinset]
        exact fun a => (mem_filter.1 hπ).2 a a.2
    _ = Z.card ^ X.card * (n - X.card)! := by simp [mul_comm]

/-- A binomial coefficient is at most `(3 N / x) ^ x`, with `N` above the upper index. -/
theorem choose_le_three_mul_div_pow {m N : ℕ} (hmN : m ≤ N) (x : ℕ) (hx : 0 < x) :
    (m.choose x : ℝ) ≤ (3 * N / x) ^ x := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h1 : (m.choose x : ℝ) * (x ! : ℕ) ≤ (N : ℝ) ^ x := by
    have h : m.choose x * x ! ≤ N ^ x := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact (m.descFactorial_le_pow x).trans (Nat.pow_le_pow_left hmN x)
    exact_mod_cast h
  have h2 : (x : ℝ) ^ x ≤ 3 ^ x * (x ! : ℕ) := by
    have h := Real.pow_div_factorial_le_exp (x : ℝ) hx'.le x
    rw [div_le_iff₀ (by positivity)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc Real.exp (x : ℝ) = Real.exp 1 ^ x := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ x := by gcongr; exact Real.exp_one_lt_three.le
  rw [div_pow, le_div_iff₀ (by positivity), mul_pow]
  calc (m.choose x : ℝ) * (x : ℝ) ^ x ≤ m.choose x * (3 ^ x * (x ! : ℕ)) := by gcongr
    _ = 3 ^ x * (m.choose x * (x ! : ℕ)) := by ring
    _ ≤ 3 ^ x * (N : ℝ) ^ x := by gcongr

/-- For `0 < r ≤ n ≤ 6 r` there is a bipartite graph from `n` left to `r` right vertices with
right degrees at most `18`, a matching covering all right vertices, and at least `|X|` neighbours
for every left set `X` of at most `D` vertices, where `50000 D ≤ n`. -/
theorem exists_sparse_hall {n r D : ℕ} (hr : 0 < r) (hrn : r ≤ n) (hn : n ≤ 6 * r)
    (hD : 50000 * D ≤ n) :
    ∃ (N : Fin n → Finset (Fin r)) (e : Fin r → Fin n), Function.Injective e ∧
      (∀ q, q ∈ N (e q)) ∧ (∀ q, #{j | q ∈ N j} ≤ 18) ∧
        ∀ X : Finset (Fin n), X.card ≤ D → X.card ≤ #(X.biUnion N) := by
  classical
  let fold : Fin n → Fin r := fun j => ⟨(j : ℕ) % r, Nat.mod_lt _ hr⟩
  have hfib : ∀ q, #{j | fold j = q} ≤ 6 := by
    intro q
    rw [← Finset.card_range 6]
    refine card_le_card_of_injOn (fun j : Fin n => (j : ℕ) / r) (fun j _ => ?_) ?_
    · simp only [coe_range, Set.mem_Iio]
      rw [Nat.div_lt_iff_lt_mul hr]
      exact j.2.trans_le hn
    · intro i hi j hj h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, fold, Fin.ext_iff] at hi hj
      apply Fin.ext
      rw [← Nat.div_add_mod (i : ℕ) r, ← Nat.div_add_mod (j : ℕ) r, show (i : ℕ) / r = j / r from h,
        hi, hj]
  let N : (Fin 3 → Equiv.Perm (Fin n)) → Fin n → Finset (Fin r) :=
    fun π j => univ.image fun t => fold (π t j)
  suffices h : ∃ π : Fin 3 → Equiv.Perm (Fin n),
      ∀ X : Finset (Fin n), X.card ≤ D → X.card ≤ #(X.biUnion (N π)) by
    obtain ⟨π, hπ⟩ := h
    refine ⟨N π, fun q => (π 0).symm ⟨q, q.2.trans_le hrn⟩, ?_, ?_, ?_, hπ⟩
    · intro q q' h
      simpa [Fin.ext_iff] using h
    · intro q
      simp only [N, mem_image, mem_univ, true_and]
      exact ⟨0, by simp [fold, Nat.mod_eq_of_lt q.2]⟩
    · intro q
      calc #{j | q ∈ N π j}
          ≤ #(univ.biUnion fun t => ({j | fold (π t j) = q} : Finset (Fin n))) := by
            refine card_le_card fun j hj => ?_
            simpa [N] using hj
        _ ≤ ∑ t : Fin 3, #{j | fold (π t j) = q} := card_biUnion_le
        _ ≤ ∑ _t : Fin 3, 6 := by
            refine sum_le_sum fun t _ => le_trans ?_ (hfib q)
            exact card_le_card_of_injOn (π t) (fun j hj => by simpa using hj)
              (π t).injective.injOn
        _ = 18 := by simp
  by_contra hbad
  push Not at hbad
  let Zs : Finset (Fin r) → Finset (Fin n) := fun Y => {j | fold j ∈ Y}
  have hZs : ∀ Y, #(Zs Y) ≤ 6 * Y.card := fun Y => by
    calc #(Zs Y) ≤ #(Y.biUnion fun q => ({j | fold j = q} : Finset (Fin n))) :=
          card_le_card fun j hj => by simpa [Zs] using hj
      _ ≤ ∑ q ∈ Y, #{j | fold j = q} := card_biUnion_le
      _ ≤ ∑ _q ∈ Y, 6 := sum_le_sum fun q _ => hfib q
      _ = 6 * Y.card := by simp [mul_comm]
  let Bad : ℕ → Finset (Fin 3 → Equiv.Perm (Fin n)) := fun x =>
    ((univ.powersetCard x ×ˢ univ.powersetCard x).biUnion fun XY =>
      Fintype.piFinset fun _ : Fin 3 => {π | ∀ a ∈ XY.1, π a ∈ Zs XY.2})
  have hcover : (univ : Finset (Fin 3 → Equiv.Perm (Fin n))) ⊆ (Icc 1 D).biUnion Bad := by
    intro π _
    obtain ⟨X, hX, hlt⟩ := hbad π
    obtain ⟨Y, hYsub, -, hYcard⟩ := exists_subsuperset_card_eq
      (subset_univ (X.biUnion (N π))) (n := X.card) hlt.le (by
        rw [card_univ, Fintype.card_fin]; omega)
    simp only [mem_biUnion, Bad, mem_product, mem_powersetCard, subset_univ, true_and,
      Fintype.mem_piFinset, mem_filter, mem_univ, Prod.exists, mem_Icc]
    refine ⟨X.card, ⟨by omega, hX⟩, X, Y, ⟨rfl, hYcard⟩, fun t a ha => ?_⟩
    simp only [Zs, mem_filter, mem_univ, true_and]
    exact hYsub (mem_biUnion.2 ⟨a, ha, mem_image_of_mem _ (mem_univ t)⟩)
  have hterm : ∀ x ∈ Icc 1 D, (#(Bad x) : ℝ) ≤ ((n ! : ℕ) : ℝ) ^ 3 * (1 / 3 : ℝ) ^ x := by
    intro x hx
    obtain ⟨hx1, hxD⟩ := mem_Icc.1 hx
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hr.trans_le hrn
    have hB : #(Bad x) ≤ n.choose x * r.choose x * ((6 * x) ^ x * (n - x)!) ^ 3 := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (((6 * x) ^ x * (n - x)!) ^ 3)
        fun XY hXY => ?_).trans_eq (by simp))
      simp only [mem_product, mem_powersetCard, subset_univ, true_and] at hXY
      rw [Fintype.card_piFinset_const]
      refine Nat.pow_le_pow_left ((card_perm_mapsTo_le _ _).trans ?_) 3
      rw [hXY.1]
      gcongr
      exact (hZs _).trans (le_of_eq (by rw [hXY.2]))
    have hA : (n : ℝ) ^ x * ((n - x)! : ℕ) ≤ 2 ^ x * (n ! : ℕ) := by
      have h : n ^ x * (n - x)! ≤ 2 ^ x * n ! := by
        rw [← Nat.factorial_mul_descFactorial (show x ≤ n by omega), mul_left_comm (2 ^ x),
          mul_comm (n ^ x)]
        refine Nat.mul_le_mul_left _ ?_
        calc n ^ x ≤ (2 * (n + 1 - x)) ^ x := Nat.pow_le_pow_left (by omega) x
          _ = 2 ^ x * (n + 1 - x) ^ x := mul_pow _ _ _
          _ ≤ 2 ^ x * n.descFactorial x := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      exact_mod_cast h
    calc (#(Bad x) : ℝ)
        ≤ (n.choose x : ℝ) * r.choose x * (((6 * x : ℕ) : ℝ) ^ x * ((n - x)! : ℕ)) ^ 3 := by
          exact_mod_cast hB
      _ ≤ (3 * n / x : ℝ) ^ x * (3 * n / x : ℝ) ^ x *
            (((6 * x : ℕ) : ℝ) ^ x * (2 ^ x * (n ! : ℕ) / (n : ℝ) ^ x)) ^ 3 := by
          gcongr
          · exact choose_le_three_mul_div_pow le_rfl x hx1
          · exact choose_le_three_mul_div_pow hrn x hx1
          · rw [le_div_iff₀ (by positivity), mul_comm]; exact hA
      _ = ((n ! : ℕ) : ℝ) ^ 3 * (15552 * x / n : ℝ) ^ x := by
          have hx0 : (x : ℝ) ≠ 0 := by positivity
          have e : (15552 * x / n : ℝ) = (3 * n / x) * (3 * n / x) * (12 * x / n) ^ 3 := by
            field_simp; ring
          rw [e, mul_pow, mul_pow, ← pow_mul _ 3 x, mul_comm 3 x, pow_mul]
          simp only [div_pow, mul_pow, Nat.cast_mul, Nat.cast_ofNat]
          rw [show (12 : ℝ) ^ x = 6 ^ x * 2 ^ x by rw [← mul_pow]; norm_num]
          field_simp
      _ ≤ ((n ! : ℕ) : ℝ) ^ 3 * (1 / 3 : ℝ) ^ x := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ x) (by positivity)
          rw [div_le_iff₀ hn0]
          have : (50000 : ℝ) * x ≤ n := by
            exact_mod_cast (Nat.mul_le_mul_left 50000 hxD).trans hD
          linarith
  have hgeom : ∀ k, ∑ x ∈ Icc 1 k, (1 / 3 : ℝ) ^ x = (1 - (1 / 3 : ℝ) ^ k) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [sum_Icc_succ_top (Nat.le_add_left _ _), ih, pow_succ]; ring
  have htot : ((n ! : ℕ) : ℝ) ^ 3 ≤ ((n ! : ℕ) : ℝ) ^ 3 * ((1 - (1 / 3 : ℝ) ^ D) / 2) := by
    calc ((n ! : ℕ) : ℝ) ^ 3 = (#(univ : Finset (Fin 3 → Equiv.Perm (Fin n))) : ℝ) := by
          simp [Fintype.card_perm]
      _ ≤ ∑ x ∈ Icc 1 D, (#(Bad x) : ℝ) := by
          exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ x ∈ Icc 1 D, ((n ! : ℕ) : ℝ) ^ 3 * (1 / 3 : ℝ) ^ x := sum_le_sum hterm
      _ = _ := by rw [← mul_sum, hgeom]
  have : (0 : ℝ) < (n ! : ℕ) ^ 3 := by positivity
  nlinarith [pow_pos (show (0 : ℝ) < 1 / 3 by norm_num) D]

end Quantum.NLTS
