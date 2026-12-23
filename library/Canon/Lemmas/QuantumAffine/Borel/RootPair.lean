import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.TripleBond
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# A pair of roots conjugate to two simple roots

Let `θ` be the highest root of a finite type datum, `α_i` a simple root with `⟨α_i, θ^∨⟩ = 1`.
Then `2θ - α_i` is a sum of two roots in one way only, and, unless there is a triple bond, a
product of simple reflections carries `θ` and `α_i - θ` to two simple roots.

## Main statements

* `CartanDatum.IsFiniteType.exists_foldr_nonneg_iff`: positive systems are conjugate.
* `CartanDatum.IsFiniteType.eq_or_eq_of_add_eq_two_highestRoot_sub`.
* `CartanDatum.IsFiniteType.exists_foldr_eq_single`.
* `CartanDatum.IsFiniteType.highestRoot_eq_of_cartan_eq_neg_three`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- A product of reflections is additive. -/
theorem foldr_rootReflection_add (L : List I) (β γ : I → ℤ) :
    L.foldr C.rootReflection (β + γ) = L.foldr C.rootReflection β + L.foldr C.rootReflection γ := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih, rootReflection_add]

/-- A product of reflections and the one in the opposite order are inverse. -/
theorem foldr_rootReflection_reverse (L : List I) (β : I → ℤ) :
    L.foldr C.rootReflection (L.reverse.foldr C.rootReflection β) = β := by
  induction L generalizing β with
  | nil => rfl
  | cons a L ih =>
    simp only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
    rw [ih, rootReflection_rootReflection]

/-- A product of reflections keeps the roots. -/
theorem foldr_rootReflection_mem_roots (L : List I) {β : I → ℤ} (hβ : β ∈ C.roots) :
    L.foldr C.rootReflection β ∈ C.roots := by
  induction L with
  | nil => exact hβ
  | cons a L ih => exact C.rootReflection_mem_roots a ih

/-- The pairings of a root in the span of `θ` and `α_i` with these two. -/
theorem pairing_cases (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 3) (s : ℤ) (hs : -2 ≤ s ∧ s ≤ 2) (t : ℤ)
    (ht : -4 ≤ t ∧ t ≤ 4) (hQ : k * s ^ 2 - k * s * t + t ^ 2 ≤ k * (4 - k)) :
    (4 - k < 2 * (3 * t + 2 * (1 - k) * s) ∨ 4 - k < -(2 * (3 * t + 2 * (1 - k) * s))) ∨
      (s = 0 ∧ t = 0) ∨ (k = 2 ∧ s = 1 ∧ t = 1) ∨ (k = 2 ∧ s = -1 ∧ t = -1) ∨
      (k = 1 ∧ t = 0 ∧ (s = 1 ∨ s = -1)) := by
  revert hQ
  have key : ∀ k ∈ Finset.Icc (1 : ℤ) 3, ∀ s ∈ Finset.Icc (-2 : ℤ) 2,
      ∀ t ∈ Finset.Icc (-4 : ℤ) 4, k * s ^ 2 - k * s * t + t ^ 2 ≤ k * (4 - k) →
      (4 - k < 2 * (3 * t + 2 * (1 - k) * s) ∨ 4 - k < -(2 * (3 * t + 2 * (1 - k) * s))) ∨
        (s = 0 ∧ t = 0) ∨ (k = 2 ∧ s = 1 ∧ t = 1) ∨ (k = 2 ∧ s = -1 ∧ t = -1) ∨
        (k = 1 ∧ t = 0 ∧ (s = 1 ∨ s = -1)) := by
    decide +kernel
  exact key k (Finset.mem_Icc.2 hk) s (Finset.mem_Icc.2 hs) t (Finset.mem_Icc.2 ht)

namespace IsFiniteType

variable (hC : C.IsFiniteType)
include hC

/-- A positive root that is not simple exceeds a simple root by a positive root. -/
theorem exists_single_add_positiveRoot {β : I → ℤ} (hβ : β ∈ C.positiveRoots)
    (hne : ∀ a, β ≠ Pi.single a 1) :
    ∃ a, ∃ γ ∈ C.positiveRoots, β = Pi.single a 1 + γ := by
  obtain ⟨a, ha⟩ : ∃ a, 0 < β a * C.toWeight β a := by
    by_contra h
    push Not at h
    refine (hC β (ne_zero_of_mem_roots hβ.1)).not_ge (Finset.sum_nonpos fun a _ => ?_)
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (h a)
  have hβa : 0 < β a := (hβ.2 a).lt_of_ne fun h => by simp [← h] at ha
  have hw : 0 < C.toWeight β a := pos_of_mul_pos_right ha (hβ.2 a)
  have hr := hC.sub_mem_roots hβ.1 (C.single_mem_roots a) (by
    rw [C.form_toWeight_comm, C.form_single_left]
    exact mul_pos (by exact_mod_cast C.d_pos a) hw) (hne a)
  refine ⟨a, _, ⟨hr, (hC.nonneg_or_nonpos_of_mem_roots hr).resolve_right fun h => ?_⟩,
    (add_sub_cancel _ _).symm⟩
  refine hne a (funext fun j => ?_)
  rcases eq_or_ne j a with rfl | hj
  · have := h j
    simp at this ⊢
    omega
  · have := h j
    have := hβ.2 j
    simp [Pi.single_eq_of_ne hj] at *
    omega

/-- A set with one of each pair of opposite roots that is closed under addition is carried to
the positive roots by a product of simple reflections. -/
theorem exists_foldr_nonneg_iff {P : Set (I → ℤ)} (hneg : ∀ x ∈ C.roots, -x ∈ P ↔ x ∉ P)
    (hadd : ∀ x ∈ C.roots, ∀ y ∈ C.roots, x + y ∈ C.roots → x ∈ P → y ∈ P → x + y ∈ P) :
    ∃ L : List I, ∀ x ∈ C.roots, x ∈ P ↔ 0 ≤ L.foldr C.rootReflection x := by
  induction hn : (C.positiveRoots \ P).ncard using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    have hfin : (C.positiveRoots \ P).Finite := hC.finite_positiveRoots.subset fun _ h => h.1
    by_cases hall : ∀ a, Pi.single a 1 ∈ P
    · refine ⟨[], fun x hx => ?_⟩
      have hpos : ∀ (N : ℕ) (y : I → ℤ), y ∈ C.positiveRoots → (∑ j, y j).toNat = N → y ∈ P := by
        intro N
        induction N using Nat.strong_induction_on with
        | _ N ihN =>
          intro y hy hN
          by_cases hs : ∃ a, y = Pi.single a 1
          · obtain ⟨a, rfl⟩ := hs
            exact hall a
          · push Not at hs
            obtain ⟨a, γ, hγ, rfl⟩ := hC.exists_single_add_positiveRoot hy hs
            refine hadd _ (C.single_mem_roots a) _ hγ.1 hy.1 (hall a) (ihN _ ?_ γ hγ rfl)
            have : 0 ≤ ∑ j, γ j := Finset.sum_nonneg fun j _ => hγ.2 j
            simp [Finset.sum_add_distrib] at hN
            omega
      refine ⟨fun h => ?_, fun h => hpos _ x ⟨hx, h⟩ rfl⟩
      refine (hC.nonneg_or_nonpos_of_mem_roots hx).resolve_right fun h' => ?_
      exact (hneg x hx).1 (hpos _ (-x) ⟨neg_mem_roots hx, neg_nonneg.2 h'⟩ rfl) h
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    set P' : Set (I → ℤ) := C.rootReflection a ⁻¹' P
    have hlin : ∀ x, C.rootReflection a (-x) = -C.rootReflection a x := fun x => by
      simpa using C.rootReflection_smul a (-1) x
    have hsub : C.positiveRoots \ P' ⊆
        C.rootReflection a '' ((C.positiveRoots \ P) \ {Pi.single a 1}) := by
      rintro x ⟨hx, hxP⟩
      have hxa : x ≠ Pi.single a 1 := fun h => hxP <| by
        show C.rootReflection a x ∈ P
        rw [h, rootReflection_single]
        exact (hneg _ (C.single_mem_roots a)).2 ha
      refine ⟨C.rootReflection a x, ⟨⟨hC.rootReflection_mem_positiveRoots hx hxa, hxP⟩, ?_⟩,
        rootReflection_rootReflection C a x⟩
      intro h
      have h' := congrArg (C.rootReflection a) (Set.mem_singleton_iff.1 h)
      rw [rootReflection_rootReflection, rootReflection_single] at h'
      have := hx.2 a
      simp [h'] at this
    have hlt : (C.positiveRoots \ P').ncard < n := by
      refine ((Set.ncard_le_ncard hsub ((hfin.subset fun _ h => h.1).image _)).trans
        (Set.ncard_image_le (hfin.subset fun _ h => h.1))).trans_lt ?_
      rw [← hn]
      exact Set.ncard_sdiff_singleton_lt_of_mem
        (show Pi.single a 1 ∈ C.positiveRoots \ P from
          ⟨⟨C.single_mem_roots a, Pi.single_nonneg.2 zero_le_one⟩, ha⟩) hfin
    obtain ⟨L, hL⟩ := ih _ hlt (P := P') (fun x hx => by
        show C.rootReflection a (-x) ∈ P ↔ C.rootReflection a x ∉ P
        rw [hlin]
        exact hneg _ (C.rootReflection_mem_roots a hx))
      (fun x hx y hy hxy h1 h2 => by
        show C.rootReflection a (x + y) ∈ P
        rw [rootReflection_add]
        exact hadd _ (C.rootReflection_mem_roots a hx) _ (C.rootReflection_mem_roots a hy)
          (rootReflection_add C a x y ▸ C.rootReflection_mem_roots a hxy) h1 h2) rfl
    refine ⟨L ++ [a], fun x hx => ?_⟩
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil,
      ← hL _ (C.rootReflection_mem_roots a hx), Set.mem_preimage, rootReflection_rootReflection]

omit [DecidableEq I] in
/-- Without a triple bond no symmetrizer is three times another. -/
theorem d_ne_three_mul (hind : C.IsIndecomposable) (h3 : ∀ a b, C.cartan a b ≠ -3) (i j : I) :
    C.d i ≠ 3 * C.d j := by
  intro hij
  have hS := hind.2 (Finset.univ.filter fun a => padicValNat 3 (C.d a) = padicValNat 3 (C.d i))
    ⟨i, by simp⟩ fun a ha b hb => by
      by_contra hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      refine hb (Eq.trans ?_ ha)
      have hne : a ≠ b := fun h => hb (h ▸ ha)
      have hba : C.cartan b a ≠ 0 := fun h => hab ((C.cartan_eq_zero_iff b a).1 h)
      have h4 := hC.cartan_mul_cartan_lt_four hne
      have h1 := C.cartan_nonpos a b hne
      have h2 := C.cartan_nonpos b a hne.symm
      have hs := C.symm a b
      have := h3 a b
      have := h3 b a
      have hcases : (C.d a = C.d b) ∨ (C.d a = 2 * C.d b) ∨ (C.d b = 2 * C.d a) := by
        obtain ⟨u, hu, hu1, hu2⟩ : ∃ u, C.cartan a b = -u ∧ 1 ≤ u ∧ u ≤ 2 :=
          ⟨-C.cartan a b, (neg_neg _).symm, by omega, by
            by_contra hlt
            have h5 : C.cartan a b ≤ -4 := by omega
            have h6 : C.cartan b a ≤ -1 := by omega
            nlinarith⟩
        obtain ⟨w, hw, hw1, hw2⟩ : ∃ w, C.cartan b a = -w ∧ 1 ≤ w ∧ w ≤ 2 :=
          ⟨-C.cartan b a, (neg_neg _).symm, by omega, by
            by_contra hlt
            have h5 : C.cartan b a ≤ -4 := by omega
            have h6 : C.cartan a b ≤ -1 := by omega
            nlinarith⟩
        rw [hu, hw] at hs h4
        interval_cases u <;> interval_cases w <;> omega
      rcases hcases with h | h | h
      · rw [h]
      · rw [h, padicValNat.mul two_ne_zero (C.d_pos b).ne', padicValNat.eq_zero_of_not_dvd
          (show ¬ 3 ∣ 2 by norm_num), zero_add]
      · rw [h, padicValNat.mul two_ne_zero (C.d_pos a).ne', padicValNat.eq_zero_of_not_dvd
          (show ¬ 3 ∣ 2 by norm_num), zero_add]
  have hj := (Finset.mem_filter.1 ((Finset.ext_iff.1 hS j).2 (Finset.mem_univ j))).2
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [hij, padicValNat.mul three_ne_zero (C.d_pos j).ne', padicValNat_self] at hj
  omega

/-- Twice a root is not a root. -/
theorem two_smul_notMem_roots {β : I → ℤ} (hβ : β ∈ C.roots) : (2 : ℤ) • β ∉ C.roots := by
  intro h
  obtain ⟨α, ⟨a, ha, ha'⟩, hchain⟩ := id hβ
  induction hchain with
  | refl =>
    obtain rfl : α = Pi.single a 1 := funext fun j => by
      rcases eq_or_ne j a with rfl | hj
      · rw [ha, Pi.single_eq_same]
      · rw [ha' j hj, Pi.single_eq_of_ne hj]
    rcases hC.eq_one_or_neg_one_of_smul_single_mem_roots h with h | h <;> omega
  | @tail γ δ hγ hstep ih =>
    obtain ⟨l, hl, hl'⟩ := hstep
    obtain rfl : δ = C.rootReflection l γ := funext fun j => by
      rcases eq_or_ne j l with rfl | hj
      · simp [rootReflection, hl]
      · simp [rootReflection, hl' j hj, Pi.single_eq_of_ne hj]
    refine ih ⟨α, ⟨a, ha, ha'⟩, hγ⟩ ?_
    have := C.rootReflection_mem_roots l h
    rwa [rootReflection_smul, rootReflection_rootReflection] at this

variable (hind : C.IsIndecomposable)
include hind

/-- `2θ - α_i` is a sum of two roots or zero in one way only. -/
theorem eq_or_eq_of_add_eq_two_highestRoot_sub {i : I} {x y : I → ℤ}
    (hx : x ∈ C.roots ∨ x = 0) (hy : y ∈ C.roots ∨ y = 0)
    (h : x + y = C.highestRoot + C.highestRoot - Pi.single i 1) :
    (x = C.highestRoot ∧ y = C.highestRoot - Pi.single i 1) ∨
      (y = C.highestRoot ∧ x = C.highestRoot - Pi.single i 1) := by
  have hθ := hC.isGreatest_highestRoot hind
  have hle : ∀ z, z ∈ C.roots ∨ z = 0 → z ≤ C.highestRoot := by
    rintro z (hz | rfl)
    · exact hθ.2 hz
    · exact (Pi.single_nonneg.2 zero_le_one).trans (hθ.2 (C.single_mem_roots i))
  have h1 := hle x hx
  have h2 := hle y hy
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hi
  have hoff : ∀ j, j ≠ i → x j = C.highestRoot j ∧ y j = C.highestRoot j := fun j hj => by
    have hj' := congrFun h j
    have hxj : x j ≤ C.highestRoot j := h1 j
    have hyj : y j ≤ C.highestRoot j := h2 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hj] at hj'
    omega
  have hxi' : x i ≤ C.highestRoot i := h1 i
  have hyi' : y i ≤ C.highestRoot i := h2 i
  rcases eq_or_ne (x i) (C.highestRoot i) with hxi | hxi
  · refine .inl ⟨funext fun j => ?_, funext fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
    · exact hxi
    · exact (hoff j hj).1
    · simp only [Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [(hoff j hj).2, Pi.single_eq_of_ne hj]
  · refine .inr ⟨funext fun j => ?_, funext fun j => ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
    · omega
    · exact (hoff j hj).2
    · simp; omega
    · simp [(hoff j hj).1, Pi.single_eq_of_ne hj]

/-- On the span of `θ` and `α_i` the linear form `θ ↦ T`, `α_i - θ ↦ T` takes no small value
at a root. -/
theorem lt_abs_of_mem_span (h3 : ∀ a b, C.cartan a b ≠ -3) {i : I} {θ : I → ℤ}
    (hpos : 0 < C.toWeight θ i) (hk : C.rootNorm θ = 2 * C.d i * C.toWeight θ i)
    (hk4 : C.toWeight θ i < 4) (hθdef : θ = C.highestRoot) {T M U : ℤ} (hT0 : 0 < T) {x : I → ℤ}
    (hx : x ∈ C.roots) (hTx : T • x = M • θ + U • Pi.single i 1) :
    T < 2 * (2 * U + M) ∨ T < -(2 * (2 * U + M)) := by
  subst hθdef
  have hθ := hC.isGreatest_highestRoot hind
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  obtain ⟨k, hkdef⟩ : ∃ k, k = C.toWeight C.highestRoot i := ⟨_, rfl⟩
  rw [← hkdef] at hpos hk hk4
  obtain ⟨s, hs⟩ : ∃ s, s = C.corootPairing C.highestRoot (C.toWeight x) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = C.toWeight x i := ⟨_, rfl⟩
  have hsN : s * (2 * C.d i * k) = 2 * C.form C.highestRoot (C.toWeight x) := by
    rw [hs, ← hk]
    exact C.corootPairing_mul_rootNorm hθ.1 _
  have hsT : s * T = 2 * M + U := by
    have h1 : T * C.form C.highestRoot (C.toWeight x) =
        M * (2 * C.d i * k) + U * (C.d i * k) := by
      rw [← hk, ← form_smul_right, ← toWeight_smul, hTx, toWeight_add, form_add_right,
        toWeight_smul, toWeight_smul, form_smul_right, form_smul_right,
        C.form_toWeight_comm C.highestRoot (Pi.single i 1),
        form_single_left, hkdef]
      rfl
    refine mul_left_cancel₀ (mul_pos two_pos (mul_pos hd hpos)).ne' ?_
    linear_combination 2 * h1 + T * hsN
  have htT : t * T = M * k + 2 * U := by
    have h1 := congrFun (congrArg C.toWeight hTx) i
    rw [toWeight_smul, toWeight_add, toWeight_smul, toWeight_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, Pi.smul_apply, toWeight_single, simpleRoot, C.cartan_diag, ← ht,
      ← hkdef] at h1
    simp only [smul_eq_mul] at h1
    linarith
  have hN : 2 * (T * C.rootNorm x) = M * (2 * C.d i * k) * s + U * (2 * C.d i) * t := by
    rw [rootNorm, ← form_smul_left, hTx, form_add_left, form_smul_left, form_smul_left,
      form_single_left, ← ht]
    linear_combination (-M) * hsN
  have hM : (4 - k) * M = T * (2 * s - t) := by linear_combination (-2) * hsT + htT
  have hU' : (4 - k) * U = T * (2 * t - k * s) := by linear_combination k * hsT - 2 * htT
  have hN' : (4 - k) * C.rootNorm x = 2 * C.d i * (k * s ^ 2 - k * s * t + t ^ 2) := by
    refine mul_left_cancel₀ (mul_pos two_pos hT0).ne' ?_
    linear_combination (4 - k) * hN + 2 * C.d i * k * s * hM + 2 * C.d i * t * hU'
  have hH' : (4 - k) * (2 * U + M) = T * (3 * t + 2 * (1 - k) * s) := by
    linear_combination 2 * hU' + hM
  have hle : C.rootNorm x ≤ 2 * C.d i * k :=
    hk ▸ IsFiniteType.rootNorm_le_rootNorm_highestRoot C hC hind hx
  have hQ : k * s ^ 2 - k * s * t + t ^ 2 ≤ k * (4 - k) := by
    refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hd)
    rw [← hN']
    nlinarith
  have hgoal : 4 - k < 2 * (3 * t + 2 * (1 - k) * s) ∨
      4 - k < -(2 * (3 * t + 2 * (1 - k) * s)) := by
    have hxne := hC x (ne_zero_of_mem_roots hx)
    have hkk := mul_pos hpos (sub_pos.2 hk4)
    have hs4 : s ^ 2 ≤ 4 := le_of_mul_le_mul_left
      (by nlinarith [sq_nonneg (2 * t - k * s)]) hkk
    have hs2 : -2 ≤ s ∧ s ≤ 2 := by constructor <;> nlinarith
    have ht16 : t ^ 2 ≤ 4 * k := le_of_mul_le_mul_left
      (by nlinarith [mul_nonneg hpos.le (sq_nonneg (2 * s - t))]) (sub_pos.2 hk4)
    have ht2 : -4 ≤ t ∧ t ≤ 4 := by constructor <;> nlinarith
    have hexc2 : ∀ e : ℤ, (e = 1 ∨ e = -1) → ¬ (k = 2 ∧ s = e ∧ t = e) := by
      rintro e he ⟨h2, rfl, hte⟩
      have hU0 : U = 0 := by rw [h2, hte] at hU'; linarith
      have h2M : 2 * M = T * s := by rw [h2, hte] at hM; linarith
      have h2x : (2 : ℤ) • x = s • C.highestRoot := funext fun a => by
        have h := congrFun hTx a
        simp [hU0] at h
        refine mul_left_cancel₀ hT0.ne' ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination 2 * h + C.highestRoot a * h2M
      refine hC.two_smul_notMem_roots hx ?_
      rcases he with rfl | rfl
      · rw [h2x, one_smul]; exact hθ.1
      · rw [h2x, neg_one_smul]; exact neg_mem_roots hθ.1
    have hexc1 : ¬ (k = 1 ∧ t = 0 ∧ (s = 1 ∨ s = -1)) := by
      rintro ⟨h1, h0, hs1⟩
      obtain ⟨a, ha⟩ := C.exists_rootNorm_eq_of_mem_roots hx
      rw [h1, h0] at hN'
      have h3' : 3 * C.rootNorm x = 2 * C.d i := by rcases hs1 with h | h <;> subst h <;> linarith
      refine hC.d_ne_three_mul hind h3 i a ?_
      rw [ha] at h3'
      omega
    rcases pairing_cases k ⟨hpos, by omega⟩ s hs2 t ht2 hQ with h | ⟨rfl, rfl⟩ | h | h | h
    · exact h
    · exfalso
      simp only [mul_zero, sub_zero, zero_pow two_ne_zero, add_zero] at hN'
      exact (mul_pos (sub_pos.2 hk4) hxne).ne' hN'
    · exact (hexc2 1 (.inl rfl) h).elim
    · exact (hexc2 (-1) (.inr rfl) h).elim
    · exact (hexc1 h).elim
  rcases hgoal with h | h
  · left
    refine lt_of_mul_lt_mul_left ?_ (by omega : (0 : ℤ) ≤ 4 - k)
    rw [mul_left_comm, hH']
    nlinarith
  · right
    refine lt_of_mul_lt_mul_left ?_ (by omega : (0 : ℤ) ≤ 4 - k)
    rw [mul_neg, mul_left_comm, hH']
    nlinarith

/-- **The pair `θ`, `α_i - θ` is conjugate to two simple roots**, unless there is a triple
bond. -/
theorem exists_foldr_eq_single (h3 : ∀ a b, C.cartan a b ≠ -3) {i : I}
    (hpos : 0 < C.toWeight C.highestRoot i)
    (hk : C.rootNorm C.highestRoot = 2 * C.d i * C.toWeight C.highestRoot i) :
    ∃ (L : List I) (j b : I), L.foldr C.rootReflection C.highestRoot = Pi.single j 1 ∧
      L.foldr C.rootReflection (Pi.single i 1 - C.highestRoot) = Pi.single b 1 := by
  classical
  have hθ := hC.isGreatest_highestRoot hind
  have hd : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
  set θ := C.highestRoot with hθdef
  set k := C.toWeight θ i with hkdef
  have hθne : θ ≠ Pi.single i 1 := fun h => by
    rw [hkdef, h, rootNorm_single, C.toWeight_single, simpleRoot, C.cartan_diag] at hk
    nlinarith
  have hk4 : k < 4 := by
    have h2 : θ - (2 : ℤ) • Pi.single i 1 ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      exact hC.two_smul_notMem_roots (C.single_mem_roots i) (h ▸ hθ.1)
    have h := hC _ h2
    rw [rootNorm_sub, rootNorm_smul, rootNorm_single, hk, C.form_toWeight_comm, form_smul_left,
      form_single_left, ← hkdef] at h
    nlinarith
  -- a node other than `i`
  obtain ⟨m, hmi⟩ : ∃ m, m ≠ i := by
    by_contra h
    push Not at h
    refine hθne (funext fun a => ?_)
    rw [h a]
    have hθi : θ = θ i • Pi.single i 1 := funext fun b => by rw [h b]; simp
    have h1 := hθ.2 (C.single_mem_roots i) i
    rcases hC.eq_one_or_neg_one_of_smul_single_mem_roots (hθi ▸ hθ.1) with h2 | h2
    · simp [h2]
    · simp [h2] at h1
  set T := θ m with hT
  have hT0 : 0 < T := by
    have := hθ.2 (C.single_mem_roots m) m
    simp at this
    omega
  -- the values on the span of `θ` and `α_i`
  set n := Fintype.card I
  set g : (I → ℤ) → Lex (Fin n → ℤ) := fun x => toLex fun t =>
    if (Fintype.equivFin I).symm t = i then 0
    else T * x ((Fintype.equivFin I).symm t) - θ ((Fintype.equivFin I).symm t) * x m with hg
  set H : (I → ℤ) → ℤ := fun x => 2 * T * x i + (1 - 2 * θ i) * x m with hH
  set Φ : (I → ℤ) → Lex (Lex (Fin n → ℤ) × ℤ) := fun x => toLex (g x, H x) with hΦ
  have hgadd : ∀ x y, g (x + y) = g x + g y := fun x y => by
    simp only [hg, ← toLex_add]
    congr 1
    funext t
    simp only [Pi.add_apply]
    split_ifs <;> ring
  have hΦadd : ∀ x y, Φ (x + y) = Φ x + Φ y := fun x y => by
    simp only [hΦ, ← toLex_add, Prod.mk_add_mk, hgadd]
    congr 2
    simp only [hH, Pi.add_apply]
    ring
  have hΦ0 : Φ 0 = 0 := by simpa using hΦadd 0 0
  have hΦneg : ∀ x, Φ (-x) = -Φ x := fun x =>
    eq_neg_of_add_eq_zero_left (by rw [← hΦadd, neg_add_cancel, hΦ0])
  have hspan : ∀ x ∈ C.roots, g x = 0 → T < 2 * H x ∨ T < -(2 * H x) := by
    intro x hx hgx
    set M := x m
    set U := T * x i - M * θ i with hU
    have hTx : T • x = M • θ + U • Pi.single i 1 := funext fun a => by
      rcases eq_or_ne a i with rfl | ha
      · simp [hU]
      · have h := congrFun (congrArg ofLex hgx) (Fintype.equivFin I a)
        simp only [hg, ofLex_toLex, Equiv.symm_apply_apply, if_neg ha, ofLex_zero,
          Pi.zero_apply] at h
        simp [Pi.single_eq_of_ne ha]
        linarith
    have h := hC.lt_abs_of_mem_span hind h3 hpos hk hk4 hθdef hT0 hx hTx
    have hH' : H x = 2 * U + M := by simp only [hH, hU]; ring
    rwa [hH']
  have hΦne : ∀ x ∈ C.roots, Φ x ≠ 0 := fun x hx h => by
    have h1 : g x = 0 := congrArg Prod.fst (congrArg ofLex h)
    have h2 : H x = 0 := congrArg Prod.snd (congrArg ofLex h)
    rcases hspan x hx h1 with h' | h' <;> omega
  obtain ⟨L, hL⟩ := hC.exists_foldr_nonneg_iff (P := {x | 0 < Φ x}) (fun x hx => by
      simp only [Set.mem_ofPred_eq, hΦneg, Left.neg_pos_iff, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hΦne x hx)⟩)
    fun x _ y _ _ h1 h2 => by
      rw [Set.mem_ofPred_eq, hΦadd]
      exact add_pos h1 h2
  have hiθ : Pi.single i 1 - θ ∈ C.roots := by
    rw [← neg_sub]
    refine neg_mem_roots (hC.sub_mem_roots hθ.1 (C.single_mem_roots i) ?_ hθne)
    rw [C.form_toWeight_comm, C.form_single_left, ← hkdef]
    exact mul_pos hd hpos
  have hkey : ∀ z ∈ C.roots, g z = 0 → H z = T →
      ∃ j, L.foldr C.rootReflection z = Pi.single j 1 := by
    intro z hz hgz hHz
    have hzP : 0 < Φ z := Prod.Lex.toLex_lt_toLex.2 (.inr ⟨hgz.symm, hHz ▸ hT0⟩)
    by_contra hno
    push Not at hno
    obtain ⟨a, γ, hγ, hsum⟩ := hC.exists_single_add_positiveRoot
      ⟨foldr_rootReflection_mem_roots L hz, (hL z hz).1 hzP⟩ hno
    have hinv : ∀ u, L.reverse.foldr C.rootReflection (L.foldr C.rootReflection u) = u :=
        fun u => by
      simpa using foldr_rootReflection_reverse L.reverse u
    set u := L.reverse.foldr C.rootReflection (Pi.single a 1)
    set w := L.reverse.foldr C.rootReflection γ
    have hu : u ∈ C.roots := foldr_rootReflection_mem_roots _ (C.single_mem_roots a)
    have hw : w ∈ C.roots := foldr_rootReflection_mem_roots _ hγ.1
    have hzuw : z = u + w := by rw [← hinv z, hsum, foldr_rootReflection_add]
    have huP : 0 < Φ u := (hL u hu).2 (by
      rw [foldr_rootReflection_reverse]; exact Pi.single_nonneg.2 zero_le_one)
    have hwP : 0 < Φ w := (hL w hw).2 (by rw [foldr_rootReflection_reverse]; exact hγ.2)
    have hfst : ∀ v, 0 < Φ v → 0 ≤ g v := fun v hv => by
      rcases Prod.Lex.toLex_lt_toLex.1 hv with h | ⟨h, -⟩
      · exact le_of_lt h
      · exact le_of_eq h
    have h0 := hgz
    rw [hzuw, hgadd] at h0
    have hu0 := (add_eq_zero_iff_of_nonneg (hfst u huP) (hfst w hwP)).1 h0
    have hbig : ∀ v ∈ C.roots, 0 < Φ v → g v = 0 → T < 2 * H v := by
      intro v hv hvP hgv
      refine (hspan v hv hgv).resolve_right fun h => ?_
      rcases Prod.Lex.toLex_lt_toLex.1 hvP with h' | ⟨-, h'⟩
      · exact h'.ne hgv.symm
      · change (0 : ℤ) < H v at h'
        omega
    have h1 := hbig u hu huP hu0.1
    have h2 := hbig w hw hwP hu0.2
    have hHadd : H z = H u + H w := by rw [hzuw]; simp only [hH, Pi.add_apply]; ring
    omega
  obtain ⟨j, hj⟩ := hkey θ hθ.1 (by
    simp only [hg]
    refine congrArg toLex (funext fun t => ?_)
    split_ifs with h
    · rfl
    · change T * θ _ - θ _ * θ m = 0; rw [hT]; ring) (by simp only [hH]; ring)
  obtain ⟨b, hb⟩ := hkey _ hiθ (by
    simp only [hg]
    refine congrArg toLex (funext fun t => ?_)
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hmi]
    split_ifs with h
    · rfl
    · rw [Pi.single_eq_of_ne h]; ring) (by
    simp only [hH, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hmi]; ring)
  exact ⟨L, j, b, hj, hb⟩

omit hC hind in
/-- A product of simple reflections carries a root to a simple root. -/
theorem exists_foldr_eq_single_of_mem_roots {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ (L : List I) (j : I), L.foldr C.rootReflection β = Pi.single j 1 := by
  refine C.roots_induction (P := fun β => ∃ (L : List I) (j : I),
    L.foldr C.rootReflection β = Pi.single j 1) (fun i => ⟨[], i, rfl⟩) ?_ hβ
  rintro i γ - ⟨L, j, hj⟩
  exact ⟨L ++ [i], j, by rw [List.foldr_append]; simp [rootReflection_rootReflection, hj]⟩

/-- With a triple bond there are two nodes and the highest root is `3 α_a + 2 α_b`. -/
theorem highestRoot_eq_of_cartan_eq_neg_three {a b : I} (hab : C.cartan a b = -3) :
    C.cartan b a = -1 ∧ (∀ x, x = a ∨ x = b) ∧
      C.highestRoot = (3 : ℤ) • Pi.single a 1 + (2 : ℤ) • Pi.single b 1 := by
  have hne : a ≠ b := fun h => by rw [h, C.cartan_diag] at hab; omega
  have hs := C.symm a b
  rw [hab] at hs
  have hda : (0 : ℤ) < C.d a := by exact_mod_cast C.d_pos a
  have hdb : (0 : ℤ) < C.d b := by exact_mod_cast C.d_pos b
  have hnp := C.cartan_nonpos b a hne.symm
  have hba : C.cartan b a = -1 := by
    have h := hC ((3 : ℤ) • Pi.single a 1 + (2 : ℤ) • Pi.single b 1 + (0 : ℤ) • Pi.single b 1)
      fun h0 => by have := congrFun h0 a; simp [hne] at this
    rw [rootNorm_smul_single_add, hab] at h
    rcases eq_or_ne (C.cartan b a) 0 with h0 | h0
    · rw [h0] at hs; nlinarith
    by_contra hne1
    have : C.cartan b a ≤ -2 := by omega
    nlinarith
  rw [hba] at hs
  have hd : (C.d b : ℤ) = 3 * C.d a := by linarith
  have hall : ∀ x, x = a ∨ x = b := by
    have hfull := hind.2 {a, b} ⟨a, by simp⟩ fun x hx k hk => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hk
      have hsk := C.symm x k
      by_contra hxk
      have hdk : (0 : ℤ) < C.d k := by exact_mod_cast C.d_pos k
      have hxne : x ≠ k := by rcases hx with rfl | rfl <;> [exact Ne.symm hk.1; exact Ne.symm hk.2]
      have hxk1 : C.cartan x k ≤ -1 := by have := C.cartan_nonpos x k hxne; omega
      have hkx1 : C.cartan k x ≤ -1 := by
        have := C.cartan_nonpos k x hxne.symm
        have : C.cartan k x ≠ 0 := fun h => hxk ((C.cartan_eq_zero_iff x k).2 h)
        omega
      have hdle : (C.d k : ℤ) ≤ -(C.d x * C.cartan x k) := by rw [hsk]; nlinarith
      rcases hx with rfl | rfl
      · have h := hC ((2 : ℤ) • Pi.single x 1 + (1 : ℤ) • Pi.single b 1 + (1 : ℤ) • Pi.single k 1)
          fun h0 => by have := congrFun h0 b; simp [hne, Ne.symm hk.2] at this
        rw [rootNorm_smul_single_add, hab, hd] at h
        have := mul_nonpos_of_nonneg_of_nonpos hdb.le (C.cartan_nonpos b k (Ne.symm hk.2))
        rw [hd] at this
        nlinarith
      · have h := hC ((3 : ℤ) • Pi.single a 1 + (2 : ℤ) • Pi.single x 1 + (1 : ℤ) • Pi.single k 1)
          fun h0 => by have := congrFun h0 a; simp [hne, Ne.symm hk.1] at this
        rw [rootNorm_smul_single_add, hab, hd] at h
        have := mul_nonpos_of_nonneg_of_nonpos hda.le (C.cartan_nonpos a k (Ne.symm hk.1))
        rw [hd] at hdle
        nlinarith
    intro x
    simpa using (Finset.ext_iff.1 hfull x).2 (Finset.mem_univ x)
  refine ⟨hba, hall, ?_⟩
  have hθ := hC.isGreatest_highestRoot hind
  set γ : I → ℤ := (3 : ℤ) • Pi.single a 1 + (2 : ℤ) • Pi.single b 1 with hγ
  have hγr : γ ∈ C.roots := by
    have h := C.rootReflection_mem_roots b (C.rootReflection_mem_roots a (C.single_mem_roots b))
    convert h using 1
    simp only [hγ, rootReflection, toWeight_sub, toWeight_smul, toWeight_single, simpleRoot,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hab, hba, C.cartan_diag]
    module
  have hx : C.highestRoot = C.highestRoot a • Pi.single a 1 + C.highestRoot b • Pi.single b 1 :=
    funext fun x => by rcases hall x with rfl | rfl <;> simp [hne, hne.symm]
  have hxa : 3 ≤ C.highestRoot a := by simpa [hγ, hne] using hθ.2 hγr a
  have hxb : 2 ≤ C.highestRoot b := by simpa [hγ, hne.symm] using hθ.2 hγr b
  have hdom : ∀ x, 0 ≤ C.toWeight C.highestRoot x := fun x => by
    have := hθ.2 (C.rootReflection_mem_roots x hθ.1) x
    simpa [rootReflection] using this
  have hwa := hdom a
  have hwb := hdom b
  obtain ⟨c, hc⟩ := C.exists_rootNorm_eq_of_mem_roots hθ.1
  have hc' : (C.d c : ℤ) ≤ 3 * C.d a := by rcases hall c with rfl | rfl <;> omega
  rw [hx] at hc hwa hwb
  rw [← add_zero (_ + _), ← zero_smul ℤ (Pi.single b (1 : ℤ) : I → ℤ),
    rootNorm_smul_single_add, hab, hd] at hc
  simp only [toWeight_add, toWeight_smul, toWeight_single, simpleRoot, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, hab, hba, C.cartan_diag] at hwa hwb
  have hN : C.highestRoot a ^ 2 - 3 * C.highestRoot a * C.highestRoot b +
      3 * C.highestRoot b ^ 2 ≤ 3 := le_of_mul_le_mul_left (by linarith) hda
  have hb2 : C.highestRoot b = 2 := le_antisymm (by
    nlinarith [sq_nonneg (2 * C.highestRoot a - 3 * C.highestRoot b)]) hxb
  rw [hb2] at hN hwb
  have ha3 : C.highestRoot a = 3 := le_antisymm (by nlinarith) hxa
  rw [hx, hγ, ha3, hb2]

end IsFiniteType

end QuantumGroup.CartanDatum
