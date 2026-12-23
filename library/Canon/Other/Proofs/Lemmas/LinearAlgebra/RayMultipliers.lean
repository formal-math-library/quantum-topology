import Canon.Other.Proofs.Lemmas.LinearAlgebra.Hadamard
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multipliers that certify a ray

An integral vector spans the integral solutions of a system of linear equations within its support
exactly when, for one coordinate `i` and every other coordinate `j` of the support, a combination
of the equations involves `j` and no coordinate of the support but `i` and `j`. Such combinations
have few terms and, by Hadamard's inequality, small multipliers.

## Main results

* `Canon.mul_eq_mul_of_combinations`: combinations show that the solutions are proportional.
* `Canon.exists_combinations`: a spanning vector has combinations of small size.
-/

open Finset

namespace Canon

variable {ι κ : Type*} [Fintype κ]

/-- If for each coordinate `j` of a support, other than `i`, a combination of the equations
involves `j` and, within the support, nothing else but `i`, then two solutions on the support are
proportional. -/
theorem mul_eq_mul_of_combinations (A : ι → κ → ℤ) {S : Finset κ} (i : κ)
    (h : ∀ j ∈ S, j ≠ i → ∃ C : κ → ℤ, C j ≠ 0 ∧ (∀ d ∈ S, d ≠ i → d ≠ j → C d = 0) ∧
      ∀ x : κ → ℤ, (∀ r, ∑ d, A r d * x d = 0) → ∑ d, C d * x d = 0)
    {x y : κ → ℤ} (hx : ∀ d ∉ S, x d = 0) (hy : ∀ d ∉ S, y d = 0)
    (hAx : ∀ r, ∑ d, A r d * x d = 0) (hAy : ∀ r, ∑ d, A r d * y d = 0) (d e : κ) :
    x d * y e = x e * y d := by
  classical
  have key : ∀ z : κ → ℤ, (∀ d ∉ S, z d = 0) → (∀ r, ∑ d, A r d * z d = 0) → z i = 0 →
      z = 0 := by
    intro z hz hAz hi
    funext j
    by_contra hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    have hjS : j ∈ S := by_contra fun h => hj (hz j h)
    obtain ⟨C, hC, hC0, hCz⟩ := h j hjS hji
    have hs := hCz z hAz
    rw [sum_eq_single j (fun d _ hd => ?_) (by simp)] at hs
    · exact hj ((mul_eq_zero.1 hs).resolve_left hC)
    · by_cases hdi : d = i
      · simp [hdi, hi]
      · by_cases hdS : d ∈ S
        · simp [hC0 d hdS hdi hd]
        · simp [hz d hdS]
  by_cases hxi : x i = 0
  · simp [key x hx hAx hxi]
  by_cases hyi : y i = 0
  · simp [key y hy hAy hyi]
  have hz := key (fun d => y i * x d - x i * y d) (fun d hd => by simp [hx d hd, hy d hd])
    (fun r => by
      simp only [mul_sub, sum_sub_distrib, mul_left_comm (A r _), ← mul_sum, hAx r, hAy r,
        mul_zero, sub_zero])
    (by ring)
  have hd := sub_eq_zero.1 (congrFun hz d)
  have he := sub_eq_zero.1 (congrFun hz e)
  refine mul_left_cancel₀ hxi ?_
  linear_combination (x e : ℤ) * hd - (x d : ℤ) * he

/-- Rows of a system whose only rational solution is zero, as many as the unknowns, with a
determinant that is not zero. -/
theorem exists_rows_det_ne_zero {k : ℕ} (M : ι → Fin k → ℤ)
    (h : ∀ y : Fin k → ℚ, (∀ r, ∑ j, (M r j : ℚ) * y j = 0) → y = 0) :
    ∃ f : Fin k → ι, (Matrix.of fun a b => M (f a) b).det ≠ 0 := by
  classical
  set rows : ι → Fin k → ℚ := fun r j => M r j
  have htop : Submodule.span ℚ (Set.range rows) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hφ'⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (Ne.lt_top hne) inferInstance
    refine hφ (LinearMap.ext fun w => ?_)
    have hy := h (fun j => φ (Pi.single j 1)) fun r => by
      have hr : φ (rows r) = 0 :=
        (Submodule.eq_bot_iff _).1 hφ' _ ⟨rows r, Submodule.subset_span ⟨r, rfl⟩, rfl⟩
      rw [LinearMap.pi_apply_eq_sum_univ φ] at hr
      rw [← hr]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul]
      exact congrArg (_ * φ ·) (funext fun l => by simp [Pi.single_apply, eq_comm])
    rw [LinearMap.pi_apply_eq_sum_univ φ w]
    refine sum_eq_zero fun j _ => ?_
    have := congrFun hy j
    simp only [Pi.zero_apply] at this
    rw [show (fun l => if j = l then (1 : ℚ) else 0) = Pi.single j 1 from
      funext fun l => by simp [Pi.single_apply, eq_comm], this, smul_zero]
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range rows)
  have : Fintype b := hli.setFinite.fintype
  rw [htop] at hspan
  have hcard : Fintype.card b = k := by
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe, hspan, finrank_top, Module.finrank_fin_fun] at h
    exact h.symm
  let e : Fin k ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose f hf using fun a => hb (e a).2
  refine ⟨f, fun h0 => ?_⟩
  let N : Matrix (Fin k) (Fin k) ℚ := (Matrix.of fun a c => M (f a) c).map (Int.castRingHom ℚ)
  have hN : IsUnit N := by
    refine Matrix.linearIndependent_rows_iff_isUnit.1 ?_
    have : N.row = fun a => ((e a : b) : Fin k → ℚ) := funext fun a => by
      rw [← hf a]; rfl
    rw [this]
    exact hli.comp e e.injective
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hN
  refine hN ?_
  change ((Int.castRingHom ℚ).mapMatrix _).det = 0
  rw [← RingHom.map_det, h0, map_zero]

/-- The cofactors of an integral matrix whose rows have squared norm at most `B²` are at most
`B ^ n`. -/
theorem abs_adjugate_le {n B : ℕ} (hB1 : 1 ≤ B) (M : Matrix (Fin n) (Fin n) ℤ)
    (hB : ∀ a, ∑ b, M a b ^ 2 ≤ (B : ℤ) ^ 2) (a b : Fin n) :
    |M.adjugate a b| ≤ (B : ℤ) ^ n := by
  rw [Matrix.adjugate_apply]
  set N : Matrix (Fin n) (Fin n) ℤ := M.updateRow b (Pi.single a 1) with hN
  have hrow : ∀ r, ∑ c, N r c ^ 2 ≤ (B : ℤ) ^ 2 := fun r => by
    rw [hN]
    simp only [Matrix.updateRow_apply]
    by_cases hr : r = b
    · simp only [hr, if_true]
      rw [sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
      simpa using one_le_pow₀ (n := 2) (show (1 : ℤ) ≤ B by exact_mod_cast hB1)
    · simp only [hr, if_false]
      exact hB r
  have h := (N.map (Int.castRingHom ℝ)).abs_det_le_pow_of_sum_sq_le (Nat.cast_nonneg B) fun r => by
    simp only [Matrix.map_apply, eq_intCast]
    exact_mod_cast hrow r
  rw [show (N.map (Int.castRingHom ℝ)).det = ((N.det : ℤ) : ℝ) from
    ((Int.castRingHom ℝ).map_det N).symm] at h
  exact_mod_cast h

/-- An integral vector which spans the integral solutions within its support has, for a
coordinate `i` and every other coordinate `j` of the support, a combination of at most as many
equations as there are coordinates, with multipliers at most `B ^ n`, that involves `j` and no
other coordinate of the support but `i`. -/
theorem exists_combinations (A : ι → κ → ℤ) {v : κ → ℕ} {i : κ} (hi : v i ≠ 0)
    (huniq : ∀ x : κ → ℤ, (∀ d, v d = 0 → x d = 0) → (∀ r, ∑ d, A r d * x d = 0) →
      ∀ d e, x d * v e = x e * v d)
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ r, ∑ d, A r d ^ 2 ≤ (B : ℤ) ^ 2)
    {j : κ} (hvj : v j ≠ 0) (hji : j ≠ i) :
    ∃ L : List (ι × ℤ), L.length ≤ Fintype.card κ ∧
      (∀ p ∈ L, |p.2| ≤ (B : ℤ) ^ Fintype.card κ) ∧
      (L.map fun p => p.2 * A p.1 j).sum ≠ 0 ∧
      ∀ d, v d ≠ 0 → d ≠ i → d ≠ j → (L.map fun p => p.2 * A p.1 d).sum = 0 := by
  classical
  let T : Finset κ := {d | v d ≠ 0 ∧ d ≠ i}
  have hmem : ∀ d, d ∈ T ↔ v d ≠ 0 ∧ d ≠ i := fun d => by simp [T]
  let e : Fin T.card ≃ T := T.equivFin.symm
  have hk : T.card ≤ Fintype.card κ := card_le_univ T
  obtain ⟨f, hdet⟩ := exists_rows_det_ne_zero (fun r a => A r (e a).1) fun y hy => by
    obtain ⟨⟨c, hc⟩, hcy⟩ := IsLocalization.exist_integer_multiples
      (nonZeroDivisors ℤ) univ y
    choose z hz using fun a => hcy a (mem_univ a)
    let x : κ → ℤ := fun d => if hd : d ∈ T then z (e.symm ⟨d, hd⟩) else 0
    have hxe : ∀ a, x (e a).1 = z a := fun a => by simp [x, (e a).2]
    have hx0 : ∀ d ∉ T, x d = 0 := fun d hd => dif_neg hd
    have hx : ∀ r, ∑ d, A r d * x d = 0 := fun r => by
      rw [← sum_subset (subset_univ T) fun d _ hd => by simp [hx0 d hd],
        ← sum_coe_sort T fun d => A r d * x d, ← e.sum_comp fun d : T => A r d.1 * x d.1]
      have h0 : ((∑ a, A r (e a).1 * x (e a).1 : ℤ) : ℚ) = (c : ℚ) * 0 := by
        rw [← hy r, Int.cast_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        have := hz a
        simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at this
        rw [Int.cast_mul, hxe, this]
        ring
      rw [mul_zero] at h0
      exact_mod_cast h0
    have hxi : x i = 0 := hx0 i fun h => ((hmem i).1 h).2 rfl
    funext a
    have h := huniq x (fun d hd => hx0 d fun h => ((hmem d).1 h).1 hd) hx (e a).1 i
    rw [hxi, zero_mul, mul_eq_zero] at h
    have hza : z a = 0 := (hxe a).symm.trans (h.resolve_right (by exact_mod_cast hi))
    have := hz a
    simp only [hza, algebraMap_int_eq, eq_intCast, Int.cast_zero, zsmul_eq_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (by
      exact_mod_cast nonZeroDivisors.ne_zero hc)
  let M : Matrix (Fin T.card) (Fin T.card) ℤ := Matrix.of fun a b => A (f a) (e b).1
  let j' : Fin T.card := e.symm ⟨j, (hmem j).2 ⟨hvj, hji⟩⟩
  have hsum : ∀ b, ((List.ofFn fun a => (f a, M.adjugate j' a)).map
      fun p => p.2 * A p.1 (e b).1).sum = if j' = b then M.det else 0 := fun b => by
    rw [List.map_ofFn, List.sum_ofFn]
    have := congrFun (congrFun M.adjugate_mul j') b
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, M] using this
  refine ⟨List.ofFn fun a => (f a, M.adjugate j' a), by simpa using hk, fun p hp => ?_, ?_,
    fun d hd hdi hdj => ?_⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hp
    refine (abs_adjugate_le hB1 M (fun r => ?_) j' a).trans (pow_le_pow_right₀
      (by exact_mod_cast hB1) hk)
    refine le_trans ?_ (hB (f r))
    rw [show ∑ b, M r b ^ 2 = ∑ d ∈ T, A (f r) d ^ 2 by
      rw [← sum_coe_sort T fun d => A (f r) d ^ 2]
      exact e.sum_comp fun d : T => A (f r) d.1 ^ 2]
    exact sum_le_univ_sum_of_nonneg fun d => sq_nonneg _
  · have := hsum j'
    simp only [j', Equiv.apply_symm_apply, if_true] at this
    rw [this]
    exact hdet
  · have := hsum (e.symm ⟨d, (hmem d).2 ⟨hd, hdi⟩⟩)
    simp only [Equiv.apply_symm_apply] at this
    rw [this, if_neg]
    exact fun h => hdj (congrArg Subtype.val (e.symm.injective h)).symm

end Canon
